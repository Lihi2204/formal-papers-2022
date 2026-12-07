module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v2),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_03328.IterateBounds
public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost

/-!
# Counterexamples for Compiled Statement Discrepancies

Constructs genuine-carrier counterexamples on `ProbabilityTheory.WeightedSupFun`,
`Matrix.IsUnichain`, `MeasureTheory.IsMartingaleDifference`,
`ProbabilityTheory.IsUnichainMDP`, and `Papers.«arxiv-2206.03328».CoupledMarkovSA`
documenting five mathematical statement discrepancies in the compiled source of
`arXiv:2206.03328v2` (`main.tex`, lines 1–473):

## Main declarations

* `Papers.«arxiv-2206.03328».unitSupWeight`: unit weight vector `v ≡ 1` on index type `ι`.
* `Papers.«arxiv-2206.03328».counterexample_curve_only_f_lip`: two-dimensional coupled system
  satisfying curve-restricted Lipschitz continuity of `f ∘ x^*` (`L₄ = 1`), root existence, and
  two-sided negative slope while `λ_n = 2` for all `n ≥ 1`, refuting slow-iterate concentration
  when global Lipschitz continuity of `f` is omitted.
* `Papers.«arxiv-2206.03328».not_forall_two_sided_slope_without_order`: concave piecewise-linear
  strictly decreasing curve `h(λ) = min(-λ, -2λ)` satisfying the oriented two-sided slope bound
  for `λ₂ ≤ λ₁` yet violating the unoriented two-sided slope display for every `0 < L₅ ≤ L₆`.
* `Papers.«arxiv-2206.03328».counterexample_no_strict_negative_slope`: coupled system with
  concave affine strictly decreasing `F(x, i, λ) = -λ` and globally Lipschitz constant `f = 1`
  driving `λ_n → 2` and refuting slow-iterate concentration around every `β ∈ (-2, 2)`.
* `Papers.«arxiv-2206.03328».counterexample_missing_root_and_slope`: combined refutation of
  unoriented two-sided slope bounds and automatic root/negative-slope existence.
* `Papers.«arxiv-2206.03328».counterexample_unbounded_xN_refutes_deterministic_constants`:
  stochastic `CoupledMarkovSA` system with `¬ MemLp (fastIter threshold) ∞ μ` refuting any
  deterministic scalar concentration constants `(c₁, c₂, D, norm_det)` (`D > 0`) for both
  `‖x_n - z_n‖` and `‖x_n - x^*(λ_n)‖` under standard Lean axioms.
* `Papers.«arxiv-2206.03328».counterexample_lemma2_non_unit_shift`: `CoupledMarkovSA` system
  with `F(x, i, λ) = -2λ` and `0 < α < 1` where `‖x^*(λ₁) - x^*(λ₀)‖ > (‖π‖ / (1 - α)) |λ₁ - λ₀|`.
* `Papers.«arxiv-2206.03328».counterexample_literal_line143_drift_mismatch`: two-state unichain
  MDP showing that omitting `(1 - I{Y_n = (i, u)}) Q_n(i, u)` from `F^{i,u}` breaks the recursion
  equivalence whenever `Y_n ≠ (i, u)` and makes the stationary fixed point depend on `π`.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v2`):
  * Section 2.2 (lines 129–130, 137, 143–144) and Section 3 (`\label{fixed_point}`, line 189):
    `Papers.«arxiv-2206.03328».counterexample_literal_line143_drift_mismatch`.
  * Section 3 (lines 198–201, eq. (8)), Section 3 (`\label{inequality_b}`, lines 238–248), and
    Section 4.2 (line 414): `Papers.«arxiv-2206.03328».counterexample_curve_only_f_lip`.
  * Section 3 (line 193) and Section 4.2 (lines 387–394):
    `Papers.«arxiv-2206.03328».not_forall_two_sided_slope_without_order`,
    `Papers.«arxiv-2206.03328».counterexample_no_strict_negative_slope`,
    `Papers.«arxiv-2206.03328».counterexample_missing_root_and_slope`.
  * Section 3 (`\label{inequality_a}`, lines 228–236) and Section 4.1 (`\label{chandak_th}`,
    lines 289–300):
    `Papers.«arxiv-2206.03328».counterexample_unbounded_xN_refutes_deterministic_constants`.
  * Section 4.1, Lemma 2 (lines 308–329):
    `Papers.«arxiv-2206.03328».counterexample_lemma2_non_unit_shift`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Papers.arxiv_2206_03328

/-- Unit weight vector `v ≡ 1` on index type `ι` for weighted supremum counterexample spaces. -/
@[expose] def unitSupWeight (ι : Type*) : ι → ℝ := fun _ ↦ 1

lemma unitSupWeight_def (ι : Type*) : unitSupWeight ι = fun _ ↦ 1 := rfl

@[simp, grind =]
lemma unitSupWeight_apply (ι : Type*) (i : ι) : unitSupWeight ι i = 1 := rfl

/-- Pointwise positivity instance for `unitSupWeight ι`. -/
instance instIsPosWeightUnitSupWeight (ι : Type*) :
    MeasureTheory.IsPosWeight (unitSupWeight ι) :=
  MeasureTheory.isPosWeight_iff.mpr fun _ ↦ one_pos

/-- Borel measurable space on `WeightedSupFun ι (unitSupWeight ι)`. -/
noncomputable local instance instMeasurableSpaceUnitSup (ι : Type*) :
    MeasurableSpace (WeightedSupFun ι (unitSupWeight ι)) :=
  borel (WeightedSupFun ι (unitSupWeight ι))

/-- `BorelSpace` instance matching `instMeasurableSpaceUnitSup`. -/
local instance instBorelSpaceUnitSup (ι : Type*) :
    BorelSpace (WeightedSupFun ι (unitSupWeight ι)) :=
  ⟨rfl⟩

/-! ### Shared Private Step-Size, Projection, and Unichain Helpers -/

private def clampTwo (u : ℝ) : ℝ := max (-2) (min 2 u)

private lemma clampTwo_mem (u : ℝ) : clampTwo u ∈ Set.Icc (-2 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampTwo_fix {u : ℝ} (hu : u ∈ Set.Icc (-2 : ℝ) 2) : clampTwo u = u := by
  rw [clampTwo, min_eq_right hu.2, max_eq_right hu.1]

private lemma clampTwo_lip (u v : ℝ) : |clampTwo u - clampTwo v| ≤ |u - v| := by
  have hmin : |min 2 u - min 2 v| ≤ |u - v| := by
    cases le_total 2 u <;> cases le_total 2 v <;>
      simp only [min_eq_left, min_eq_right, *] <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  dsimp only [clampTwo]
  cases le_total (-2) (min 2 u) <;> cases le_total (-2) (min 2 v) <;>
    simp only [max_eq_left, max_eq_right, *] <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (min 2 u - min 2 v), neg_le_abs (min 2 u - min 2 v)]

private lemma isUnichain_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsUnichain := by
  have hS : IsStochasticMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    ⟨fun i j ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp,
     fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp⟩
  exact (Matrix.isUnichain_iff_exists_forall_pow_pos hS).mpr
    ⟨0, fun x ↦ ⟨0, by obtain rfl : x = 0 := Subsingleton.elim x 0; simp⟩⟩

private lemma stationary_one_fin1 (hU : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsUnichain) :
    hU.stationary 0 = 1 := by
  simpa using hU.isProbDist_stationary.sum_eq_one

private lemma norm_saOneVec_unit (ι : Type*) [Fintype ι] [Nonempty ι] :
    ‖saOneVec ι (unitSupWeight ι)‖ = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  apply le_antisymm
  · exact (WeightedSupFun.norm_le_iff zero_le_one).mpr fun i ↦ by simp
  · simpa using WeightedSupFun.abs_apply_le_norm_mul (saOneVec ι (unitSupWeight ι)) i₀

private noncomputable def fastSqrtStep (n : ℕ) : ℝ := polyStepSize 1 4 (1 / 2) n
private noncomputable def slowHarmStep (n : ℕ) : ℝ := polyStepSize 1 4 1 n

private lemma fastSqrtStep_pos (n : ℕ) : 0 < fastSqrtStep n :=
  polyStepSize_pos one_pos (by norm_num) n

private lemma fastSqrtStep_nn (n : ℕ) : 0 ≤ fastSqrtStep n := (fastSqrtStep_pos n).le

private lemma fastSqrtStep_antitone : Antitone fastSqrtStep :=
  polyStepSize_antitone zero_le_one (by norm_num) (by norm_num)

private lemma fastSqrtStep_le_half (n : ℕ) : fastSqrtStep n ≤ 1 / 2 := by
  refine (fastSqrtStep_antitone (Nat.zero_le n)).trans_eq ?_
  rw [fastSqrtStep, polyStepSize_apply, Nat.cast_zero, zero_add,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]

private lemma fastSqrtStep_lt_one (n : ℕ) : fastSqrtStep n < 1 :=
  (fastSqrtStep_le_half n).trans_lt (by norm_num)

private lemma fastSqrtStep_not_summable : ¬ Summable fastSqrtStep := by
  change ¬ Summable (polyStepSize 1 4 (1 / 2))
  rw [summable_polyStepSize_iff one_pos (by norm_num)]; norm_num

private lemma slowHarmStep_nn (n : ℕ) : 0 ≤ slowHarmStep n :=
  polyStepSize_nonneg zero_le_one (by norm_num) n

private lemma slowHarmStep_apply (n : ℕ) : slowHarmStep n = 1 / ((n : ℝ) + 4) := by
  rw [slowHarmStep, polyStepSize_apply, Real.rpow_one]

private lemma slowHarmStep_not_summable : ¬ Summable slowHarmStep :=
  (isRobbinsMonroStepSize_polyStepSize_one one_pos (by norm_num)).not_summable

private lemma fastSqrtStep_sq (n : ℕ) : fastSqrtStep n ^ 2 = slowHarmStep n := by
  rw [fastSqrtStep, polyStepSize_apply, slowHarmStep_apply, div_pow, one_pow,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

private lemma fastSqrtStep_tendsto_zero : Tendsto fastSqrtStep atTop (𝓝 0) := by
  have hs : Tendsto slowHarmStep atTop (𝓝 0) :=
    (isRobbinsMonroStepSize_polyStepSize_one one_pos (by norm_num : (0 : ℝ) < 4)).tendsto_zero
  have h := (Real.continuous_sqrt.tendsto 0).comp hs
  rw [Real.sqrt_zero] at h
  exact h.congr fun n ↦ by
    rw [Function.comp_apply, ← fastSqrtStep_sq, Real.sqrt_sq (fastSqrtStep_nn n)]

private lemma slowHarm_div_fastSqrt (n : ℕ) :
    slowHarmStep n / fastSqrtStep n = fastSqrtStep n := by
  rw [← fastSqrtStep_sq, sq, mul_div_cancel_right₀ _ (fastSqrtStep_pos n).ne']

private lemma iSup_slowHarm_div_fastSqrt (k : ℕ) :
    (⨆ m : {m : ℕ // k ≤ m}, slowHarmStep m.1 / fastSqrtStep m.1) = fastSqrtStep k := by
  apply le_antisymm
  · refine ciSup_le fun ⟨m, hm⟩ ↦ ?_
    rw [slowHarm_div_fastSqrt]; exact fastSqrtStep_antitone hm
  · have hbdd : BddAbove (Set.range fun m : {m : ℕ // k ≤ m} ↦
        slowHarmStep m.1 / fastSqrtStep m.1) :=
      ⟨1 / 2, by rintro _ ⟨⟨m, _⟩, rfl⟩; dsimp only; rw [slowHarm_div_fastSqrt];
                 exact fastSqrtStep_le_half m⟩
    exact (slowHarm_div_fastSqrt k).symm.trans_le (le_ciSup hbdd ⟨k, le_rfl⟩)

private lemma summable_inv_sq_succ : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) := by
  have h := (summable_polyStepSize_iff one_pos one_pos (p := 2)).mpr one_lt_two
  exact h.congr fun j ↦ by rw [polyStepSize_apply, Real.rpow_two]

private lemma exp_neg_sqrt_sum_le_tail {A : ℝ} (hA : 0 < A) {k n : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc (k + 1) n, Real.exp (-A / saPolyScale (1 / 2) (1 / 2) k m) ≤
      (256 / A ^ 4) * ∑' j : ℕ, 1 / (((j + k : ℕ) : ℝ) + 1) ^ 2 := by
  have hterm : ∀ m ∈ Finset.Icc (k + 1) n,
      Real.exp (-A / saPolyScale (1 / 2) (1 / 2) k m) ≤ (256 / A ^ 4) * (1 / (m : ℝ) ^ 2) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by
      have : 1 ≤ m := le_trans hk (Nat.le_of_succ_le (Finset.mem_Icc.mp hm).1)
      exact_mod_cast this
    have hps : saPolyScale (1 / 2) (1 / 2) k m = 1 / √(m : ℝ) := by
      rw [saPolyScale_def]
      simp only [le_refl, ↓reduceIte, sub_self, Real.rpow_zero, one_mul, Real.sqrt_eq_rpow]
    rw [hps, show -A / (1 / √(m : ℝ)) = -(A * √(m : ℝ)) by
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne'], Real.exp_neg]
    set u : ℝ := A * √(m : ℝ)
    have hexp_ge : A ^ 4 * (m : ℝ) ^ 2 / 256 ≤ Real.exp u := by
      have h1 : u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
      have hsq : √(m : ℝ) ^ 4 = (m : ℝ) ^ 2 := by
        calc √(m : ℝ) ^ 4 = (√(m : ℝ) ^ 2) ^ 2 := by ring
          _ = (m : ℝ) ^ 2 := by rw [Real.sq_sqrt hm_pos.le]
      calc A ^ 4 * (m : ℝ) ^ 2 / 256 = (u / 4) ^ 4 := by dsimp only [u]; rw [← hsq]; ring
        _ ≤ (Real.exp (u / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = Real.exp ((4 : ℕ) * (u / 4)) := (Real.exp_nat_mul (u / 4) 4).symm
        _ = Real.exp u := by congr 1; push_cast; ring
    have hinv : (Real.exp u)⁻¹ ≤ (A ^ 4 * (m : ℝ) ^ 2 / 256)⁻¹ :=
      inv_anti₀ (by positivity) hexp_ge
    refine hinv.trans_eq ?_
    have hA4 : A ^ 4 ≠ 0 := pow_ne_zero 4 hA.ne'
    have hm2 : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
    field_simp [hA4, hm2]
  have hs : Summable (fun j : ℕ ↦ 1 / (((j + k : ℕ) : ℝ) + 1) ^ 2) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) k).mpr summable_inv_sq_succ
  calc ∑ m ∈ Finset.Icc (k + 1) n, Real.exp (-A / saPolyScale (1 / 2) (1 / 2) k m)
      ≤ (256 / A ^ 4) * ∑ m ∈ Finset.Icc (k + 1) n, 1 / (m : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (256 / A ^ 4) * ∑ j ∈ Finset.range (n - k), 1 / (((j + k : ℕ) : ℝ) + 1) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        let emb : ℕ ↪ ℕ := ⟨fun j ↦ j + k + 1, fun j₁ j₂ h ↦ by dsimp only at h; omega⟩
        have hemb : ∀ j, emb j = j + k + 1 := fun _ ↦ rfl
        have hIcc : Finset.Icc (k + 1) n = (Finset.range (n - k)).map emb := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, hemb]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - (k + 1), by omega, by omega⟩,
            fun ⟨j, hj, hm⟩ ↦ ⟨by omega, by omega⟩⟩
        rw [hIcc, Finset.sum_map]
        refine Finset.sum_le_sum fun j _ ↦ le_of_eq ?_
        change 1 / ((j + k + 1 : ℕ) : ℝ) ^ 2 = 1 / (((j + k : ℕ) : ℝ) + 1) ^ 2
        push_cast; ring
    _ ≤ (256 / A ^ 4) * ∑' j : ℕ, 1 / (((j + k : ℕ) : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)

private lemma tendsto_sum_Icc_atTop {s : ℕ → ℝ} (hnn : ∀ n, 0 ≤ s n) (hns : ¬ Summable s)
    (k : ℕ) : Tendsto (fun n ↦ ∑ m ∈ Finset.Icc k n, s m) atTop atTop := by
  have ht := (tendsto_stepClock_atTop_iff_not_summable hnn).mpr hns
  have hsh := (tendsto_atTop_add_const_right atTop (-stepClock s k) ht).comp
    (tendsto_add_atTop_nat 1)
  refine hsh.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [Function.comp_apply, ← sub_eq_add_neg, stepClock_sub_of_le (by omega : k ≤ n + 1)]
  exact Finset.sum_congr (by ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
    fun _ _ ↦ rfl

private lemma not_slow_conc_of_eventually_eq_two {E : Type*} [SeminormedAddCommGroup E]
    {xSeq : ℕ → E} {lamSeq : ℕ → ℝ} {xStar : ℝ → E} (d : ℕ) {β C_thresh : ℝ} (hβ : β < 2)
    {N_reach : ℕ} (hlam : ∀ n ≥ N_reach, lamSeq n = 2) :
    ¬ ∃ (c₁ c₃ c₄ c₅ D : ℝ) (N' : ℕ), 0 < c₄ ∧ 0 < D ∧ 2 ≤ N' ∧
      ∀ n_hat n : ℕ, N' ≤ n_hat → n_hat ≤ n → ∀ δ > 0,
        ((δ ≤ C_thresh → 0 < 1 - 2 * (d : ℝ) * ∑ m ∈ Finset.Icc (n_hat + 1) n,
            Real.exp (-D * δ ^ 2 / saPolyScale (1 / 2) (1 / 2) n_hat m)) ∧
         (C_thresh < δ → 0 < 1 - 2 * (d : ℝ) * ∑ m ∈ Finset.Icc (n_hat + 1) n,
            Real.exp (-D * δ / saPolyScale (1 / 2) (1 / 2) n_hat m))) →
        |lamSeq n - β| ≤ |lamSeq n_hat - β| *
            Real.exp (-(1 - (1 / 2 : ℝ)) * c₄ * ∑ m ∈ Finset.Icc n_hat n, slowHarmStep m) +
          c₅ * (Real.exp (-(1 - (1 / 2 : ℝ)) * ∑ m ∈ Finset.Icc n_hat n, fastSqrtStep m) *
              ‖xSeq n_hat - xStar (lamSeq n_hat)‖ +
            (δ + fastSqrtStep n_hat * c₁ + fastSqrtStep n_hat * c₃) / (1 - (1 / 2 : ℝ))) := by
  rintro ⟨c₁, c₃, c₄, c₅, D, N', hc₄, hD, hN', hconc⟩
  set gap : ℝ := 2 - β
  have hgap : 0 < gap := sub_pos.mpr hβ
  set δ : ℝ := gap / (12 * (|c₅| + 1))
  have hδ : 0 < δ := by positivity
  set A : ℝ := min (D * δ ^ 2) (D * δ)
  have hA : 0 < A := lt_min (by positivity) (by positivity)
  have ht_step : Tendsto (fun k ↦ (|c₅| * (|c₁| + |c₃|) * 2) * fastSqrtStep k) atTop (𝓝 0) := by
    simpa using fastSqrtStep_tendsto_zero.const_mul (|c₅| * (|c₁| + |c₃|) * 2)
  have ht_tail : Tendsto (fun k : ℕ ↦
      2 * (d : ℝ) * ((256 / A ^ 4) * ∑' j : ℕ, 1 / (((j + k : ℕ) : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    have h0 := (tendsto_sum_nat_add (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2)).const_mul
      (2 * (d : ℝ) * (256 / A ^ 4))
    rw [mul_zero] at h0
    exact h0.congr fun k ↦ by ring
  obtain ⟨n_hat, hn_max, hstep_lt, hprob_lt⟩ :=
    ((eventually_ge_atTop (max N' N_reach)).and
      ((ht_step.eventually (gt_mem_nhds (by positivity : 0 < gap / 6))).and
        (ht_tail.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  have hn_N' : N' ≤ n_hat := (le_max_left _ _).trans hn_max
  have hn_reach : N_reach ≤ n_hat := (le_max_right _ _).trans hn_max
  have hn_hat1 : 1 ≤ n_hat := by omega
  have hexp_slow : Tendsto (fun n ↦ |lamSeq n_hat - β| *
      Real.exp (-(1 - (1 / 2 : ℝ)) * c₄ * ∑ m ∈ Finset.Icc n_hat n, slowHarmStep m))
      atTop (𝓝 0) := by
    have hm := Filter.Tendsto.const_mul_atTop (by positivity : 0 < (1 - (1 / 2 : ℝ)) * c₄)
      (tendsto_sum_Icc_atTop slowHarmStep_nn slowHarmStep_not_summable n_hat)
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).const_mul |lamSeq n_hat - β|
    rw [mul_zero] at he
    exact he.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 2; ring
  have hexp_fast : Tendsto (fun n ↦ |c₅| * ‖xSeq n_hat - xStar (lamSeq n_hat)‖ *
      Real.exp (-(1 - (1 / 2 : ℝ)) * ∑ m ∈ Finset.Icc n_hat n, fastSqrtStep m)) atTop (𝓝 0) := by
    have hm := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 - 1 / 2)
      (tendsto_sum_Icc_atTop fastSqrtStep_nn fastSqrtStep_not_summable n_hat)
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).const_mul
      (|c₅| * ‖xSeq n_hat - xStar (lamSeq n_hat)‖)
    rw [mul_zero] at he
    exact he.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 2; ring
  obtain ⟨n, hnn, hslow_lt, hfast_lt⟩ :=
    ((eventually_ge_atTop n_hat).and
      ((hexp_slow.eventually (gt_mem_nhds (by positivity : 0 < gap / 6))).and
        (hexp_fast.eventually (gt_mem_nhds (by positivity : 0 < gap / 6))))).exists
  have hsum_bd : ∀ B ≥ A, 2 * (d : ℝ) * ∑ m ∈ Finset.Icc (n_hat + 1) n,
      Real.exp (-(B) / saPolyScale (1 / 2) (1 / 2) n_hat m) < 1 / 2 := fun B hBA ↦ by
    have hle : ∑ m ∈ Finset.Icc (n_hat + 1) n,
        Real.exp (-B / saPolyScale (1 / 2) (1 / 2) n_hat m) ≤
        ∑ m ∈ Finset.Icc (n_hat + 1) n,
          Real.exp (-A / saPolyScale (1 / 2) (1 / 2) n_hat m) := by
      refine Finset.sum_le_sum fun m hm ↦ Real.exp_le_exp.mpr ?_
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      exact div_le_div_of_nonneg_right (by linarith)
        (saPolyScale_pos (1 / 2) (1 / 2) (k := n_hat) (n := m) hn_hat1 hm1).le
    have h2 := mul_le_mul_of_nonneg_left
      (hle.trans (exp_neg_sqrt_sum_le_tail hA hn_hat1)) (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  have hineq := hconc n_hat n hn_N' hnn δ hδ
    ⟨fun _ ↦ by
      simp_rw [show -D * δ ^ 2 = -(D * δ ^ 2) by ring]
      linarith [hsum_bd (D * δ ^ 2) (min_le_left _ _)],
     fun _ ↦ by
      simp_rw [show -D * δ = -(D * δ) by ring]
      linarith [hsum_bd (D * δ) (min_le_right _ _)]⟩
  have hlam_n : |lamSeq n - β| = gap := by rw [hlam n (hn_reach.trans hnn), abs_of_pos hgap]
  have hc₅_δ : |c₅| * (2 * δ) ≤ gap / 6 := by
    dsimp only [δ]
    have hdiv : |c₅| / (|c₅| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc |c₅| * (2 * (gap / (12 * (|c₅| + 1))))
        = (|c₅| / (|c₅| + 1)) * (gap / 6) := by
          field_simp [(by positivity : 0 < |c₅| + 1).ne']; ring
      _ ≤ 1 * (gap / 6) := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = gap / 6 := one_mul _
  set E_f : ℝ := Real.exp (-(1 - (1 / 2 : ℝ)) * ∑ m ∈ Finset.Icc n_hat n, fastSqrtStep m) *
    ‖xSeq n_hat - xStar (lamSeq n_hat)‖
  have hE_nn : 0 ≤ E_f := by positivity
  have hfn := fastSqrtStep_nn n_hat
  have hrhs : c₅ * (E_f + (δ + fastSqrtStep n_hat * c₁ + fastSqrtStep n_hat * c₃) /
        (1 - (1 / 2 : ℝ))) ≤
      |c₅| * ‖xSeq n_hat - xStar (lamSeq n_hat)‖ *
        Real.exp (-(1 - (1 / 2 : ℝ)) * ∑ m ∈ Finset.Icc n_hat n, fastSqrtStep m) +
      |c₅| * (2 * δ) + (|c₅| * (|c₁| + |c₃|) * 2) * fastSqrtStep n_hat := by
    have hdiv2 : (δ + fastSqrtStep n_hat * c₁ + fastSqrtStep n_hat * c₃) / (1 - (1 / 2 : ℝ)) =
        2 * (δ + fastSqrtStep n_hat * c₁ + fastSqrtStep n_hat * c₃) := by ring
    rw [hdiv2]
    calc c₅ * (E_f + 2 * (δ + fastSqrtStep n_hat * c₁ + fastSqrtStep n_hat * c₃))
        ≤ |c₅| * |E_f + 2 * (δ + fastSqrtStep n_hat * c₁ + fastSqrtStep n_hat * c₃)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |c₅| * (E_f + 2 * (δ + fastSqrtStep n_hat * |c₁| + fastSqrtStep n_hat * |c₃|)) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
          rw [abs_of_nonneg hE_nn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have habs : |δ + fastSqrtStep n_hat * c₁ + fastSqrtStep n_hat * c₃| ≤
              δ + fastSqrtStep n_hat * |c₁| + fastSqrtStep n_hat * |c₃| := by
            refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
            · rw [abs_of_pos hδ, abs_mul, abs_of_nonneg hfn]
            · rw [abs_mul, abs_of_nonneg hfn]
          linarith
      _ = _ := by dsimp only [E_f]; ring
  linarith

/-! ### 1. Curve-Restricted vs. Global Lipschitz Continuity of `f` -/

/-- A two-dimensional coupled system on `WeightedSupFun (Fin 2) (unitSupWeight (Fin 2))`
satisfying every standing model hypothesis with curve-restricted Lipschitz continuity
`|f(x^*(λ₁)) - f(x^*(λ₂))| ≤ L₄ ‖x^*(λ₁) - x^*(λ₂)‖`, exact root `f(x^*(0)) = 0`, and exact
negative slope `-1`, for which `λ_n = 2` for all `n ≥ 1` so no constants `(c₁, c₂, c₃, c₄, c₅, D)`
with `c₄ > 0` and `D > 0` satisfy the slow-timescale concentration bound. -/
theorem counterexample_curve_only_f_lip :
    ∃ (P : WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) → Matrix (Fin 1) (Fin 1) ℝ)
      (hP_uni : ∀ w, (P w).IsUnichain)
      (F : WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) → Fin 1 → ℝ →
        WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)))
      (M : ℕ → Unit → WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) →
        WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)))
      (f : WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) → ℝ)
      (Γ : ℝ → ℝ) (a a' : ℕ → ℝ) (Y : ℕ → Unit → Fin 1)
      (x₀ : Unit → WeightedSupFun (Fin 2) (unitSupWeight (Fin 2))) (lam₀ : Unit → ℝ)
      (xStar : ℝ → WeightedSupFun (Fin 2) (unitSupWeight (Fin 2))),
      (∀ x z w lam, ‖∑ i : Fin 1, (hP_uni w).stationary i • (F x i lam - F z i lam)‖ ≤
          (1 / 2 : ℝ) * ‖x - z‖) ∧
      (∀ w lam, ∑ i : Fin 1, (hP_uni w).stationary i • F (xStar lam) i lam = xStar lam) ∧
      (∀ x i, ConcaveOn ℝ Set.univ (fun lam ↦ F x i lam 0) ∧ Antitone (fun lam ↦ F x i lam 0) ∧
        ConcaveOn ℝ Set.univ (fun lam ↦ F x i lam 1) ∧ Antitone (fun lam ↦ F x i lam 1)) ∧
      (∀ lam₁ lam₂, |f (xStar lam₁) - f (xStar lam₂)| ≤ 1 * ‖xStar lam₁ - xStar lam₂‖) ∧
      f (xStar 0) = 0 ∧
      (∀ lam₁ lam₂, lam₂ ≤ lam₁ →
        -1 * (lam₁ - lam₂) ≤ f (xStar lam₁) - f (xStar lam₂) ∧
          f (xStar lam₁) - f (xStar lam₂) ≤ -1 * (lam₁ - lam₂)) ∧
      (∀ n ≥ 1, saSlowIter F M f Γ a a' Y x₀ lam₀ n () = 2) ∧
      ¬ ∃ (c₁ c₂ c₃ c₄ c₅ D : ℝ) (N' : ℕ), 0 < c₄ ∧ 0 < D ∧ 2 ≤ N' ∧
        ∀ n_hat n : ℕ, N' ≤ n_hat → n_hat ≤ n → ∀ δ > 0,
          let C_thresh := Real.exp (1 * (1 * (1 +
            ‖saFastIter F M f Γ a a' Y x₀ lam₀ 2 ()‖ + 2 / (1 - (1 / 2 : ℝ))) + c₂))
          ((δ ≤ C_thresh → 0 < 1 - 4 * ∑ m ∈ Finset.Icc (n_hat + 1) n,
              Real.exp (-D * δ ^ 2 / saPolyScale (1 / 2) (1 / 2) n_hat m)) ∧
           (C_thresh < δ → 0 < 1 - 4 * ∑ m ∈ Finset.Icc (n_hat + 1) n,
              Real.exp (-D * δ / saPolyScale (1 / 2) (1 / 2) n_hat m))) →
          |saSlowIter F M f Γ a a' Y x₀ lam₀ n () - 0| ≤
            |saSlowIter F M f Γ a a' Y x₀ lam₀ n_hat () - 0| *
              Real.exp (-(1 - (1 / 2 : ℝ)) * c₄ * ∑ m ∈ Finset.Icc n_hat n, a' m) +
            c₅ * (Real.exp (-(1 - (1 / 2 : ℝ)) * ∑ m ∈ Finset.Icc n_hat n, a m) *
                ‖saFastIter F M f Γ a a' Y x₀ lam₀ n_hat () -
                  xStar (saSlowIter F M f Γ a a' Y x₀ lam₀ n_hat ())‖ +
              (δ + a n_hat * c₁ + (⨆ m : {m : ℕ // n_hat ≤ m}, a' m / a m) * c₃) /
                (1 - (1 / 2 : ℝ))) := by
  let mk2 : ℝ → ℝ → WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) := fun r₀ r₁ ↦
    WeightedSupFun.ofFun (fun i : Fin 2 ↦ if i = 0 then r₀ else r₁)
      (C := max |r₀| |r₁|) (le_max_of_le_left (abs_nonneg r₀)) fun i ↦ by
        fin_cases i <;> simp
  have hmk2_0 : ∀ r₀ r₁, mk2 r₀ r₁ 0 = r₀ := fun _ _ ↦ rfl
  have hmk2_1 : ∀ r₀ r₁, mk2 r₀ r₁ 1 = r₁ := fun _ _ ↦ rfl
  let P : WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let hP_uni : ∀ w, (P w).IsUnichain := fun _ ↦ isUnichain_one_fin1
  let F : WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) → Fin 1 → ℝ →
      WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) := fun _ _ lam ↦ mk2 (-lam) 0
  let M : ℕ → Unit → WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) →
      WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) := fun _ _ _ ↦ 0
  let f : WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) → ℝ :=
    fun x ↦ x 0 + if x 1 = 0 then 0 else 10
  let x₀ : Unit → WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) := fun _ ↦ mk2 0 1
  let lam₀ : Unit → ℝ := fun _ ↦ 0
  let xStar : ℝ → WeightedSupFun (Fin 2) (unitSupWeight (Fin 2)) := fun lam ↦ mk2 (-lam) 0
  have htraj : ∀ n : ℕ,
      -2 ≤ saFastIter F M f clampTwo fastSqrtStep slowHarmStep (fun _ _ ↦ 0) x₀ lam₀ n () 0 ∧
      0 < saFastIter F M f clampTwo fastSqrtStep slowHarmStep (fun _ _ ↦ 0) x₀ lam₀ n () 1 ∧
      saSlowIter F M f clampTwo fastSqrtStep slowHarmStep (fun _ _ ↦ 0) x₀ lam₀ n () ∈
        Set.Icc (-2 : ℝ) 2 := by
    intro n
    induction n with
    | zero => simp [saFastIter_zero, saSlowIter_zero, x₀, lam₀, hmk2_0, hmk2_1]
    | succ k ih =>
      rcases ih with ⟨hx0, hx1, hlam_mem⟩
      rw [saFastIter_succ_eq_one_sub, saSlowIter_succ]
      have ha_nn := fastSqrtStep_nn k
      have ha_lt := fastSqrtStep_lt_one k
      refine ⟨?_, ?_, clampTwo_mem _⟩
      · simp only [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, F, M, add_zero, hmk2_0]
        nlinarith [hlam_mem.2]
      · simp only [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, F, M, add_zero, hmk2_1,
          mul_zero]
        exact mul_pos (by linarith) hx1
  have hlam_eq : ∀ n ≥ 1,
      saSlowIter F M f clampTwo fastSqrtStep slowHarmStep (fun _ _ ↦ 0) x₀ lam₀ n () = 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [saSlowIter_succ, saSlowIter_zero, saFastIter_zero]
      have hs0 : slowHarmStep 0 = 1 / 4 := by rw [slowHarmStep_apply]; norm_num
      simp only [f, x₀, lam₀, hmk2_0, hmk2_1, hs0, clampTwo, one_ne_zero, ↓reduceIte]
      norm_num
    | succ k _ ih =>
      rw [saSlowIter_succ, ih]
      rcases htraj k with ⟨hx0, hx1, _⟩
      have hfk : 8 ≤ f (saFastIter F M f clampTwo fastSqrtStep slowHarmStep
          (fun _ _ ↦ 0) x₀ lam₀ k ()) := by
        dsimp only [f]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1.ne']; linarith
      have hge2 : 2 ≤ 2 + slowHarmStep k *
          f (saFastIter F M f clampTwo fastSqrtStep slowHarmStep (fun _ _ ↦ 0) x₀ lam₀ k ()) := by
        nlinarith [slowHarmStep_nn k]
      rw [clampTwo, min_eq_left hge2]; norm_num
  refine ⟨P, hP_uni, F, M, f, clampTwo, fastSqrtStep, slowHarmStep, (fun _ _ ↦ 0),
    x₀, lam₀, xStar, ?_, ?_, ?_, ?_, ?_, ?_, hlam_eq, ?_⟩
  · intro x z w lam; simp [F, sub_self, norm_nonneg]
  · intro w lam; ext j; simp [F, xStar, mk2, stationary_one_fin1 (hP_uni w)]
  · intro x i
    exact ⟨⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [F, hmk2_0]⟩,
      fun _ _ huv ↦ by simp [F, hmk2_0]; linarith,
      ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [F, hmk2_1]⟩,
      fun _ _ _ ↦ by simp [F, hmk2_1]⟩
  · intro lam₁ lam₂
    simpa [f, xStar, hmk2_0, hmk2_1] using
      WeightedSupFun.abs_apply_le_norm_mul (xStar lam₁ - xStar lam₂) 0
  · simp [f, xStar, hmk2_0, hmk2_1]
  · intro lam₁ lam₂ _
    simp only [f, xStar, hmk2_0, hmk2_1, ↓reduceIte, add_zero]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, D, N', hc₄, hD, hN', hconc⟩
    set C_t : ℝ := Real.exp (1 * (1 * (1 +
      ‖saFastIter F M f clampTwo fastSqrtStep slowHarmStep (fun _ _ ↦ 0) x₀ lam₀ 2 ()‖ +
      2 / (1 - (1 / 2 : ℝ))) + c₂))
    refine not_slow_conc_of_eventually_eq_two
      (xSeq := fun n ↦ saFastIter F M f clampTwo fastSqrtStep slowHarmStep
        (fun _ _ ↦ 0) x₀ lam₀ n ())
      (xStar := xStar) 2 (C_thresh := C_t) (by norm_num : (0 : ℝ) < 2)
      hlam_eq ⟨c₁, c₃, c₄, c₅, D, N', hc₄, hD, hN', fun n_hat n hn1 hn2 δ hδ hp ↦ ?_⟩
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num] at hp
    simpa only [iSup_slowHarm_div_fastSqrt n_hat] using hconc n_hat n hn1 hn2 δ hδ hp

/-! ### 2. Unoriented Two-Sided Slope Display and Missing Root/Negative-Slope Hypothesis -/

/-- The concave, piecewise-linear, strictly decreasing function `h(λ) = min(-λ, -2λ)` satisfies
the oriented two-sided slope bound `-2(λ₁ - λ₂) ≤ h(λ₁) - h(λ₂) ≤ -1(λ₁ - λ₂)` whenever
`λ₂ ≤ λ₁`, yet no constants `0 < L₅ ≤ L₆` can satisfy the unoriented two-sided bound across all
pairs `(λ₁, λ₂) ∈ ℝ × ℝ`. -/
theorem not_forall_two_sided_slope_without_order :
    let h : ℝ → ℝ := fun lam ↦ min (-lam) (-2 * lam)
    ConcaveOn ℝ Set.univ h ∧ StrictAnti h ∧
    (∀ lam₁ lam₂ : ℝ, lam₂ ≤ lam₁ →
      -2 * (lam₁ - lam₂) ≤ h lam₁ - h lam₂ ∧ h lam₁ - h lam₂ ≤ -1 * (lam₁ - lam₂)) ∧
    ∀ L₅ L₆ : ℝ, 0 < L₅ → L₅ ≤ L₆ →
      ¬ ∀ lam₁ lam₂ : ℝ,
        -L₆ * (lam₁ - lam₂) ≤ h lam₁ - h lam₂ ∧ h lam₁ - h lam₂ ≤ -L₅ * (lam₁ - lam₂) := by
  dsimp only
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_, ?_, ?_⟩
  · simp only [smul_eq_mul]
    exact le_min
      (by nlinarith [min_le_left (-x) (-2 * x), min_le_left (-y) (-2 * y)])
      (by nlinarith [min_le_right (-x) (-2 * x), min_le_right (-y) (-2 * y)])
  · intro x y hxy
    cases le_total (-x) (-2 * x) <;> cases le_total (-y) (-2 * y) <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  · intro lam₁ lam₂ hle
    cases le_total (-lam₁) (-2 * lam₁) <;> cases le_total (-lam₂) (-2 * lam₂) <;>
      simp only [min_eq_left, min_eq_right, *] <;> constructor <;> linarith
  · intro L₅ L₆ _ _ hall
    have h1 := hall 1 0
    have h2 := hall (-1) 0
    norm_num at h1 h2
    linarith [h1.1, h2.2]

/-- A coupled system on `WeightedSupFun (Fin 1) (unitSupWeight (Fin 1))` with concave affine
strictly decreasing fast drift `F(x, i, λ) = -λ` and globally Lipschitz constant slow drift
`f(x) = 1` drives `λ_n = 2` eventually and refutes the slow-timescale concentration bound around
every candidate `β ∈ (-2, 2)`. -/
theorem counterexample_no_strict_negative_slope :
    ∃ (P : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) → Matrix (Fin 1) (Fin 1) ℝ)
      (hP_uni : ∀ w, (P w).IsUnichain)
      (F : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) → Fin 1 → ℝ →
        WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)))
      (M : ℕ → Unit → WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) →
        WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)))
      (f : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) → ℝ)
      (Γ : ℝ → ℝ) (a a' : ℕ → ℝ) (Y : ℕ → Unit → Fin 1)
      (x₀ : Unit → WeightedSupFun (Fin 1) (unitSupWeight (Fin 1))) (lam₀ : Unit → ℝ)
      (xStar : ℝ → WeightedSupFun (Fin 1) (unitSupWeight (Fin 1))),
      (∀ x z w lam, ‖∑ i : Fin 1, (hP_uni w).stationary i • (F x i lam - F z i lam)‖ ≤
          (1 / 2 : ℝ) * ‖x - z‖) ∧
      (∀ w lam, ∑ i : Fin 1, (hP_uni w).stationary i • F (xStar lam) i lam = xStar lam) ∧
      (∀ x i, ConcaveOn ℝ Set.univ (fun lam ↦ F x i lam 0) ∧ StrictAnti (fun lam ↦ F x i lam 0)) ∧
      (∀ x y, |f x - f y| ≤ 1 * ‖x - y‖) ∧
      (∃ N_reach, ∀ n ≥ N_reach, saSlowIter F M f Γ a a' Y x₀ lam₀ n () = 2) ∧
      ∀ β ∈ Set.Ioo (-2 : ℝ) 2,
        ¬ ∃ (c₁ c₂ c₃ c₄ c₅ D : ℝ) (N' : ℕ), 0 < c₄ ∧ 0 < D ∧ 2 ≤ N' ∧
          ∀ n_hat n : ℕ, N' ≤ n_hat → n_hat ≤ n → ∀ δ > 0,
            let C_thresh := Real.exp (1 * (1 * (1 +
              ‖saFastIter F M f Γ a a' Y x₀ lam₀ 2 ()‖ + 2 / (1 - (1 / 2 : ℝ))) + c₂))
            ((δ ≤ C_thresh → 0 < 1 - 2 * ∑ m ∈ Finset.Icc (n_hat + 1) n,
                Real.exp (-D * δ ^ 2 / saPolyScale (1 / 2) (1 / 2) n_hat m)) ∧
             (C_thresh < δ → 0 < 1 - 2 * ∑ m ∈ Finset.Icc (n_hat + 1) n,
                Real.exp (-D * δ / saPolyScale (1 / 2) (1 / 2) n_hat m))) →
            |saSlowIter F M f Γ a a' Y x₀ lam₀ n () - β| ≤
              |saSlowIter F M f Γ a a' Y x₀ lam₀ n_hat () - β| *
                Real.exp (-(1 - (1 / 2 : ℝ)) * c₄ * ∑ m ∈ Finset.Icc n_hat n, a' m) +
              c₅ * (Real.exp (-(1 - (1 / 2 : ℝ)) * ∑ m ∈ Finset.Icc n_hat n, a m) *
                  ‖saFastIter F M f Γ a a' Y x₀ lam₀ n_hat () -
                    xStar (saSlowIter F M f Γ a a' Y x₀ lam₀ n_hat ())‖ +
                (δ + a n_hat * c₁ + (⨆ m : {m : ℕ // n_hat ≤ m}, a' m / a m) * c₃) /
                  (1 - (1 / 2 : ℝ))) := by
  let e1 : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) :=
    saOneVec (Fin 1) (unitSupWeight (Fin 1))
  let P : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let hP_uni : ∀ w, (P w).IsUnichain := fun _ ↦ isUnichain_one_fin1
  let F : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) → Fin 1 → ℝ →
      WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) := fun _ _ lam ↦ (-lam) • e1
  let M : ℕ → Unit → WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) →
      WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) := fun _ _ _ ↦ 0
  let f : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) → ℝ := fun _ ↦ 1
  let x₀ : Unit → WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) := fun _ ↦ 0
  let lam₀ : Unit → ℝ := fun _ ↦ 0
  let xStar : ℝ → WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) := fun lam ↦ (-lam) • e1
  have hlam_min : ∀ n : ℕ,
      saSlowIter F M f clampTwo fastSqrtStep slowHarmStep (fun _ _ ↦ 0) x₀ lam₀ n () =
        min 2 (stepClock slowHarmStep n) := by
    intro n
    induction n with
    | zero => simp [saSlowIter_zero, lam₀]
    | succ k ih =>
      rw [saSlowIter_succ, ih, stepClock_succ]
      change clampTwo (min 2 (stepClock slowHarmStep k) + slowHarmStep k * 1) = _
      rw [mul_one]
      have hclk_nn := stepClock_nonneg slowHarmStep_nn k
      have hs_nn := slowHarmStep_nn k
      dsimp only [clampTwo]
      cases le_total 2 (stepClock slowHarmStep k) with
      | inl hge =>
        rw [min_eq_left hge, min_eq_left (by linarith), min_eq_left (by linarith),
          max_eq_right (by norm_num)]
      | inr hle =>
        rw [min_eq_right hle]
        exact max_eq_right (le_min (by norm_num) (by linarith))
  have ht_clk := (tendsto_stepClock_atTop_iff_not_summable slowHarmStep_nn).mpr
    slowHarmStep_not_summable
  obtain ⟨N_reach, hN_reach⟩ :=
    (ht_clk.eventually (eventually_ge_atTop (2 : ℝ))).exists_forall_of_atTop
  have hlam_two : ∀ n ≥ N_reach,
      saSlowIter F M f clampTwo fastSqrtStep slowHarmStep (fun _ _ ↦ 0) x₀ lam₀ n () = 2 :=
    fun n hn ↦ by rw [hlam_min n, min_eq_left (hN_reach n hn)]
  refine ⟨P, hP_uni, F, M, f, clampTwo, fastSqrtStep, slowHarmStep, (fun _ _ ↦ 0),
    x₀, lam₀, xStar, fun _ _ _ _ ↦ by simp [F, sub_self, norm_nonneg],
    fun w lam ↦ by ext j; simp [F, xStar, e1, stationary_one_fin1 (hP_uni w)],
    fun _ _ ↦ ⟨⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [F, e1]⟩,
      fun _ _ huv ↦ by simp [F, e1]; linarith⟩,
    fun _ _ ↦ by simp [f, norm_nonneg], ⟨N_reach, hlam_two⟩, ?_⟩
  intro β hβ ⟨c₁, c₂, c₃, c₄, c₅, D, N', hc₄, hD, hN', hconc⟩
  set C_t : ℝ := Real.exp (1 * (1 * (1 +
    ‖saFastIter F M f clampTwo fastSqrtStep slowHarmStep (fun _ _ ↦ 0) x₀ lam₀ 2 ()‖ +
    2 / (1 - (1 / 2 : ℝ))) + c₂))
  refine not_slow_conc_of_eventually_eq_two
    (xSeq := fun n ↦ saFastIter F M f clampTwo fastSqrtStep slowHarmStep (fun _ _ ↦ 0) x₀ lam₀ n ())
    (xStar := xStar) 1 (C_thresh := C_t) hβ.2 hlam_two
    ⟨c₁, c₃, c₄, c₅, D, N', hc₄, hD, hN', fun n_hat n hn1 hn2 δ hδ hp ↦ ?_⟩
  rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) = 2 by norm_num] at hp
  simpa only [iSup_slowHarm_div_fastSqrt n_hat] using hconc n_hat n hn1 hn2 δ hδ hp

/-- Combined statement-sharpness theorem showing both failure of the unoriented two-sided slope
display without `λ₂ ≤ λ₁` on `h(λ) = min(-λ, -2λ)` and failure of slow-iterate concentration under
concave affine decreasing `F(x, i, λ) = -λ` when `f` has no root with strictly negative slope. -/
theorem counterexample_missing_root_and_slope :
    (∀ L₅ L₆ : ℝ, 0 < L₅ → L₅ ≤ L₆ →
      ¬ ∀ lam₁ lam₂ : ℝ,
        -L₆ * (lam₁ - lam₂) ≤ min (-lam₁) (-2 * lam₁) - min (-lam₂) (-2 * lam₂) ∧
          min (-lam₁) (-2 * lam₁) - min (-lam₂) (-2 * lam₂) ≤ -L₅ * (lam₁ - lam₂)) ∧
    ∃ (F : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) → Fin 1 → ℝ →
        WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)))
      (M : ℕ → Unit → WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) →
        WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)))
      (f : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) → ℝ)
      (Γ : ℝ → ℝ) (a a' : ℕ → ℝ) (Y : ℕ → Unit → Fin 1)
      (x₀ : Unit → WeightedSupFun (Fin 1) (unitSupWeight (Fin 1))) (lam₀ : Unit → ℝ),
      (∀ x i, ConcaveOn ℝ Set.univ (fun lam ↦ F x i lam 0) ∧ StrictAnti (fun lam ↦ F x i lam 0)) ∧
      (∀ x y, |f x - f y| ≤ 1 * ‖x - y‖) ∧
      ∃ N_reach, ∀ n ≥ N_reach, saSlowIter F M f Γ a a' Y x₀ lam₀ n () = 2 := by
  obtain ⟨_, _, _, hslope⟩ := not_forall_two_sided_slope_without_order
  obtain ⟨_, _, F, M, f, Γ, a, a', Y, x₀, lam₀, _, _, _, hF, hf, hreach, _⟩ :=
    counterexample_no_strict_negative_slope
  exact ⟨hslope, F, M, f, Γ, a, a', Y, x₀, lam₀, hF, hf, hreach⟩

/-! ### 3. Unbounded Threshold Iterate `x_N` vs. Deterministic Scalar Constants -/

private noncomputable def geomCoinMeasure : Measure (ℕ × Bool) :=
  Measure.sum fun ω : ℕ × Bool ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (ω.1 + 2)) • Measure.dirac ω

private lemma geomCoinMeasure_singleton (k : ℕ) (b : Bool) :
    geomCoinMeasure {(k, b)} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
  rw [geomCoinMeasure, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single (k, b)]
  · simp
  · intro ω hω
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem, hω]

private lemma isProbabilityMeasure_geomCoinMeasure : IsProbabilityMeasure geomCoinMeasure := by
  refine ⟨?_⟩
  rw [geomCoinMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : (fun ω : ℕ × Bool ↦
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ (ω.1 + 2)) • Measure.dirac ω) Set.univ) =
      fun ω ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (ω.1 + 2)) :=
    funext fun _ ↦ by simp
  rw [hterm, tsum_prod']
  have hbool : ∀ k : ℕ, (∑' _b : Bool, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2))) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := fun k ↦ by
    rw [tsum_fintype, Fintype.sum_bool, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  simp_rw [hbool]
  have hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (1 / 2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
  have hval : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    have hgeom : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = (1 - (1 / 2 : ℝ))⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    simp_rw [pow_succ]
    rw [tsum_mul_right, hgeom]
    norm_num
  rw [hval, ENNReal.ofReal_one]

private lemma exists_delta_violation_geomCoin {err : ℕ × Bool → ℝ} {η B D C_det off : ℝ}
    (hη : 0 < η) (hB : 0 < B) (hD : 0 < D) (herr : ∀ k, η * (4 : ℝ) ^ k ≤ err (k, true)) :
    ∃ δ > max C_det 0, 0 < 1 - 2 * Real.exp (-D * δ / B) ∧
      geomCoinMeasure.real {ω | err ω ≤ 2 * (δ + off)} < 1 - 2 * Real.exp (-D * δ / B) := by
  have _instProb : IsProbabilityMeasure geomCoinMeasure := isProbabilityMeasure_geomCoinMeasure
  set S_need : ℝ := max ((4 / η) * (max C_det 0 + 1 + |off|))
    ((4 / η) * (8 * B / D + 2 * |off|)) + 1
  obtain ⟨k, hk⟩ := exists_nat_gt S_need
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    have hpow := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k
    rw [show (1 + 1 : ℝ) = 2 by norm_num] at hpow
    linarith
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h4k_ge : S_need * (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by
    rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_right (hk.le.trans hk2) (by positivity)
  have hS_pos : 0 < S_need := by
    have hle := le_max_left ((4 / η) * (max C_det 0 + 1 + |off|))
      ((4 / η) * (8 * B / D + 2 * |off|))
    have hnn : 0 ≤ (4 / η) * (max C_det 0 + 1 + |off|) := by
      have : 0 ≤ max C_det 0 := le_max_right _ _
      positivity
    linarith
  set δ : ℝ := (η / 4) * (4 : ℝ) ^ k - off
  have hδ_gt : max C_det 0 < δ := by
    have h1 : (4 / η) * (max C_det 0 + 1 + |off|) < (4 : ℝ) ^ k := by
      have hle := le_max_left ((4 / η) * (max C_det 0 + 1 + |off|))
        ((4 / η) * (8 * B / D + 2 * |off|))
      have hS_lt : (4 / η) * (max C_det 0 + 1 + |off|) < S_need := by linarith
      nlinarith
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < η / 4)
    rw [show (η / 4) * ((4 / η) * (max C_det 0 + 1 + |off|)) = max C_det 0 + 1 + |off| by
      field_simp [hη.ne']] at h2
    dsimp only [δ]; linarith [le_abs_self off]
  have hu_gt : 8 * (2 : ℝ) ^ k < D * δ / B := by
    have h1 : (4 / η) * (8 * B / D + 2 * |off|) * (2 : ℝ) ^ k < (4 : ℝ) ^ k := by
      have hle := le_max_right ((4 / η) * (max C_det 0 + 1 + |off|))
        ((4 / η) * (8 * B / D + 2 * |off|))
      have hS_lt : (4 / η) * (8 * B / D + 2 * |off|) < S_need := by linarith
      nlinarith
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < η / 4)
    rw [show (η / 4) * ((4 / η) * (8 * B / D + 2 * |off|) * (2 : ℝ) ^ k) =
        (8 * B / D + 2 * |off|) * (2 : ℝ) ^ k by field_simp [hη.ne']] at h2
    have h3 : 8 * B / D * (2 : ℝ) ^ k < δ := by
      dsimp only [δ]
      have habs : -off ≥ -2 * |off| * (2 : ℝ) ^ k := by nlinarith [le_abs_self off, abs_nonneg off]
      linarith
    rw [lt_div_iff₀ hB]
    calc 8 * (2 : ℝ) ^ k * B = D * (8 * B / D * (2 : ℝ) ^ k) := by field_simp [hD.ne']
      _ < D * δ := mul_lt_mul_of_pos_left h3 hD
  have hexp_lt : 2 * Real.exp (-D * δ / B) < (1 / 2 : ℝ) ^ (k + 2) := by
    rw [show -D * δ / B = -(D * δ / B) by ring, Real.exp_neg,
      show (1 / 2 : ℝ) ^ (k + 2) = 1 / (4 * (2 : ℝ) ^ k) by rw [div_pow, one_pow, pow_add]; ring,
      mul_inv_lt_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)]
    linarith [Real.add_one_le_exp (D * δ / B)]
  have hsub : {ω | err ω ≤ 2 * (δ + off)} ⊆ ({(k, true)} : Set (ℕ × Bool))ᶜ := by
    intro ω hω hmem
    rw [Set.mem_singleton_iff.mp hmem] at hω
    have hle : err (k, true) ≤ 2 * (δ + off) := hω
    have hge := herr k
    have h4p : 0 < η * (4 : ℝ) ^ k := by positivity
    dsimp only [δ] at hle
    linarith
  have hprob_le : geomCoinMeasure.real {ω | err ω ≤ 2 * (δ + off)} ≤ 1 - (1 / 2 : ℝ) ^ (k + 2) := by
    calc geomCoinMeasure.real {ω | err ω ≤ 2 * (δ + off)}
        ≤ geomCoinMeasure.real ({(k, true)} : Set (ℕ × Bool))ᶜ :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = geomCoinMeasure.real Set.univ - geomCoinMeasure.real {(k, true)} :=
          measureReal_compl (measurableSet_singleton _)
      _ = 1 - (1 / 2 : ℝ) ^ (k + 2) := by
          simp [Measure.real, geomCoinMeasure_singleton]
  have hpow_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  exact ⟨δ, hδ_gt, by linarith, by linarith⟩

/-- There exists a coupled Markov stochastic approximation system `sys` on `ℕ × Bool` satisfying
every axiom of `CoupledMarkovSA` with `¬ MemLp (sys.fastIter sys.threshold) ∞ sys.μ` such that no
deterministic scalar constants `(c₁, c₂, D, norm_det)` (nor `(c₁, c₂, c₃, D, norm_det)`) with
`D > 0` and scalar threshold `C = exp (κ (K₀ (1 + norm_det + K / (1 - α)) + c₂))` can satisfy
either the single-timescale comparison bound for `‖x_n - z_n‖` or the fast-timescale concentration
bound for `‖x_n - x^*(λ_n)‖` at `n₀ = sys.threshold` and `n = sys.threshold + 1`. -/
theorem counterexample_unbounded_xN_refutes_deterministic_constants :
    ∃ (mW : MeasurableSpace (WeightedSupFun (Fin 1) (unitSupWeight (Fin 1))))
      (hB : @BorelSpace (WeightedSupFun (Fin 1) (unitSupWeight (Fin 1))) _ mW)
      (sys : @CoupledMarkovSA (ℕ × Bool) (Fin 1) (Fin 1) _ _ _ (unitSupWeight (Fin 1)) _
        mW hB _ _ _ _),
      ¬ MemLp (sys.fastIter sys.threshold) ∞ sys.μ ∧
      (∀ c₁ c₂ D norm_det : ℝ, 0 < D →
        let C_thresh := Real.exp (sys.kappa *
          (sys.K₀ * (1 + norm_det + sys.K / (1 - sys.α)) + c₂))
        ∃ δ > C_thresh,
        0 < 1 - 2 * Real.exp (-D * δ / sys.polyScale sys.threshold (sys.threshold + 1)) ∧
        sys.μ.real {ω | ‖sys.fastIter (sys.threshold + 1) ω -
            sys.detIter sys.threshold (sys.threshold + 1) ω‖ ≤
            (δ + sys.a sys.threshold * c₁) / (1 - sys.α)} <
          1 - 2 * Real.exp (-D * δ / sys.polyScale sys.threshold (sys.threshold + 1))) ∧
      (∀ c₁ c₂ c₃ D norm_det : ℝ, 0 < D →
        let C_thresh := Real.exp (sys.kappa *
          (sys.K₀ * (1 + norm_det + sys.K / (1 - sys.α)) + c₂))
        ∃ δ > C_thresh,
        0 < 1 - 2 * Real.exp (-D * δ / sys.polyScale sys.threshold (sys.threshold + 1)) ∧
        sys.μ.real {ω | ‖sys.fastIter (sys.threshold + 1) ω -
            sys.xStar (sys.slowIter (sys.threshold + 1) ω)‖ ≤
            Real.exp (-(1 - sys.α) * sys.fastClockSum sys.threshold (sys.threshold + 1)) *
              ‖sys.fastIter sys.threshold ω - sys.xStar (sys.slowIter sys.threshold ω)‖ +
            (δ + sys.a sys.threshold * c₁ + sys.supStepRatio sys.threshold * c₃) /
              (1 - sys.α)} <
          1 - 2 * Real.exp (-D * δ / sys.polyScale sys.threshold (sys.threshold + 1))) := by
  have _instProb : IsProbabilityMeasure geomCoinMeasure := isProbabilityMeasure_geomCoinMeasure
  let e1 : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) :=
    saOneVec (Fin 1) (unitSupWeight (Fin 1))
  have he1_norm : ‖e1‖ = 1 := norm_saOneVec_unit (Fin 1)
  have hmFst_le : MeasurableSpace.comap (Prod.fst : ℕ × Bool → ℕ) ⊤ ≤
      (inferInstance : MeasurableSpace (ℕ × Bool)) :=
    fun _ ⟨_, _, hs⟩ ↦ hs ▸ MeasurableSet.of_discrete
  let filt : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × Bool)) :=
    { seq := fun n ↦ if n ≤ 1 then MeasurableSpace.comap Prod.fst ⊤ else ⊤
      mono' := fun i j hij ↦ by
        change (if i ≤ 1 then _ else _) ≤ (if j ≤ 1 then _ else _)
        split_ifs with hi hj
        · exact le_rfl
        · exact hmFst_le.trans le_top
        · omega
        · exact le_rfl
      le' := fun _ ↦ by
        split_ifs
        · exact hmFst_le
        · exact fun _ _ ↦ MeasurableSet.of_discrete }
  let sgn : ℕ × Bool → ℝ := fun ω ↦ if ω.2 then 1 / 2 else -(1 / 2)
  let M_fn : ℕ → (ℕ × Bool) → WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) →
      WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) :=
    fun n ω x ↦ if n = 2 then sgn ω • x else 0
  let a_seq : ℕ → ℝ := polyStepSize 1 2 1
  have ha_apply : ∀ n, a_seq n = 1 / ((n : ℝ) + 2) := fun n ↦ by
    change polyStepSize 1 2 1 n = _
    rw [polyStepSize_apply, Real.rpow_one]
  have hM_meas_std : ∀ n x, Measurable (fun ω ↦ M_fn n ω x) := fun n x ↦
    measurable_of_countable _
  have hM_mds_proof : ∀ x, IsMartingaleDifference (fun n ω ↦ M_fn (n + 1) ω x) filt
      geomCoinMeasure := by
    intro x; rw [isMartingaleDifference_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · by_cases hn : n = 1
      · subst hn
        have hm : @Measurable (ℕ × Bool) _ ⊤ _ (fun ω ↦ M_fn 2 ω x) := fun _ _ ↦ trivial
        exact hm.stronglyMeasurable
      · have hzero : (fun ω ↦ M_fn (n + 1) ω x) = 0 :=
          funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega : n = 1) hn
        rw [hzero]; exact stronglyMeasurable_const
    · refine Integrable.of_bound (hM_meas_std (n + 1) x).aestronglyMeasurable ‖x‖
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [M_fn]; split_ifs
      · rw [norm_smul, Real.norm_eq_abs]; dsimp only [sgn]
        cases ω.2 <;> norm_num <;> linarith [norm_nonneg x]
      · rw [norm_zero]; exact norm_nonneg x
    · by_cases hn : n = 1
      · subst hn; symm
        refine ae_eq_condExp_of_forall_setIntegral_eq (filt.le' 1)
          (Integrable.of_bound (hM_meas_std 2 x).aestronglyMeasurable ‖x‖
            (Filter.Eventually.of_forall fun ω ↦ by
              change ‖sgn ω • x‖ ≤ ‖x‖; rw [norm_smul, Real.norm_eq_abs]
              dsimp only [sgn]; cases ω.2 <;> norm_num <;> linarith [norm_nonneg x]))
          (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_) aestronglyMeasurable_zero
        simp only [Pi.zero_apply, integral_zero]
        rcases (hA : MeasurableSet[MeasurableSpace.comap Prod.fst ⊤] A) with ⟨B, _, rfl⟩
        symm
        change ∫ ω in Prod.fst ⁻¹' B, sgn ω • x ∂geomCoinMeasure = 0
        rw [integral_smul_const]
        suffices h0 : ∫ ω in Prod.fst ⁻¹' B, sgn ω ∂geomCoinMeasure = 0 by rw [h0, zero_smul]
        rw [← integral_indicator (measurable_fst MeasurableSet.of_discrete)]
        let A₁ : Set (ℕ × Bool) := {ω | ω.1 ∈ B ∧ ω.2 = true}
        let A₂ : Set (ℕ × Bool) := {ω | ω.1 ∈ B ∧ ω.2 = false}
        have hind_eq : (Prod.fst ⁻¹' B).indicator sgn = fun ω ↦
            A₁.indicator (fun _ ↦ (1 / 2 : ℝ)) ω - A₂.indicator (fun _ ↦ (1 / 2 : ℝ)) ω := by
          ext ⟨k, b⟩; by_cases hk : k ∈ B <;> cases b <;> simp [A₁, A₂, sgn, hk]
        rw [hind_eq, integral_sub ((integrable_const _).indicator MeasurableSet.of_discrete)
          ((integrable_const _).indicator MeasurableSet.of_discrete),
          integral_indicator_const _ MeasurableSet.of_discrete,
          integral_indicator_const _ MeasurableSet.of_discrete]
        have hμ_eq : geomCoinMeasure A₁ = geomCoinMeasure A₂ := by
          rw [geomCoinMeasure, Measure.sum_apply _ MeasurableSet.of_discrete,
            Measure.sum_apply _ MeasurableSet.of_discrete, tsum_prod', tsum_prod']
          refine tsum_congr fun k ↦ ?_
          rw [tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
          by_cases hk : k ∈ B <;> simp [A₁, A₂, hk]
        simp [Measure.real, hμ_eq]
      · have hzero : (fun ω ↦ M_fn (n + 1) ω x) = 0 :=
          funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega : n = 1) hn
        rw [hzero]; exact Filter.EventuallyEq.of_eq condExp_zero
  let sys : CoupledMarkovSA (ℕ × Bool) (Fin 1) (Fin 1) (unitSupWeight (Fin 1)) :=
    { μ := geomCoinMeasure, ℱ := filt, P := fun _ ↦ 1, F := fun _ _ lam ↦ (-lam) • e1,
      M := M_fn, f := fun x ↦ x 0, Γ := clampTwo, a := a_seq, a' := fun _ ↦ 0,
      Y := fun _ _ ↦ 0, x₀ := fun ω ↦ ((4 : ℝ) ^ ω.1) • e1, lam₀ := fun _ ↦ 0,
      xStar := fun lam ↦ (-lam) • e1, β := 0, L₁ := 1, K₀ := 1 / 2, α := 1 / 2,
      L₃ := 1, L_lam := 1, K := 2, g := 2, L₄ := 1, L₅ := 1, L₆ := 1,
      d₁ := 1 / 3, d₂ := 1, d₃ := 1, nStar := 1, nDagger := 0, n₁ := 1, n₂ := 1,
      hP_uni := fun _ ↦ isUnichain_one_fin1, hL₁ := zero_le_one,
      hP_lip := fun _ _ _ ↦ by simp [norm_nonneg], hY_meas := fun _ ↦ measurable_const,
      hx₀_meas := fun t _ ↦ ⟨(fun k : ℕ ↦ ((4 : ℝ) ^ k) • e1) ⁻¹' t, trivial, rfl⟩,
      hlam₀_meas := measurable_const,
      hM_meas := fun n x ↦ by
        by_cases hn : n = 2
        · subst hn; exact fun _ _ ↦ trivial
        · rw [show (fun ω ↦ M_fn n ω x) = fun _ ↦ 0 from
            funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn]
          exact measurable_const,
      hM_cont := fun n ω ↦ by dsimp only [M_fn]; split_ifs <;>
        first | exact continuous_const_smul _ | exact continuous_const,
      hY_markov := fun n j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [show Set.indicator {ω : ℕ × Bool | (0 : Fin 1) = 0} (1 : (ℕ × Bool) → ℝ) =
          fun _ ↦ (1 : ℝ) by ext; simp]
        exact Filter.Eventually.of_forall fun ω ↦ by
          simpa using congrFun (condExp_const (filt.le' n) (1 : ℝ) (μ := geomCoinMeasure)) ω,
      hM_mds := hM_mds_proof, hK₀ := by norm_num,
      hM_bd := fun n x ℓ ↦ Filter.Eventually.of_forall fun ω ↦ by
        obtain rfl : ℓ = 0 := Subsingleton.elim ℓ 0
        dsimp only [M_fn]; split_ifs
        · rw [WeightedSupFun.coe_smul, abs_mul]
          have hs : |sgn ω| = 1 / 2 := by dsimp only [sgn]; cases ω.2 <;> norm_num
          have hx_le : |x 0| ≤ ‖x‖ := by simpa using WeightedSupFun.abs_apply_le_norm_mul x 0
          rw [hs]; linarith [norm_nonneg x]
        · rw [WeightedSupFun.coe_zero, abs_zero]; positivity,
      hα_nn := by norm_num, hα_lt := by norm_num,
      hF_contr := fun _ _ _ _ ↦ by simp [sub_self, norm_nonneg],
      hF_fp := fun _ _ ↦ by ext j; simp [e1, stationary_one_fin1 isUnichain_one_fin1],
      hL₃ := zero_le_one, hF_lip_x := fun _ _ _ _ _ ↦ by simp [norm_nonneg],
      hL_lam := zero_le_one,
      hF_lip_lam := fun _ _ lam₁ lam₂ ↦ by
        rw [show (-lam₁) • e1 - (-lam₂) • e1 = (-(lam₁ - lam₂)) • e1 by module,
          norm_smul, Real.norm_eq_abs, abs_neg, he1_norm, mul_one, one_mul],
      hK := by norm_num, hg := by norm_num, hΓ_mem := clampTwo_mem,
      hΓ_fix := fun _ hu ↦ clampTwo_fix hu, hΓ_lip := clampTwo_lip,
      hF_tilde := fun n x lam hlam ↦ Filter.Eventually.of_forall fun ω ↦ by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_neg, he1_norm, mul_one]; exact abs_le.mpr hlam
        · dsimp only [M_fn]; split_ifs
          · rw [norm_smul, Real.norm_eq_abs]; dsimp only [sgn]; cases ω.2 <;> norm_num
          · rw [norm_zero]; positivity,
      hL₄ := zero_le_one,
      hf_lip := fun x y ↦ by simpa [dist_eq_norm] using WeightedSupFun.abs_sub_le_dist_mul x y 0,
      hβ_mem := ⟨by norm_num, by norm_num⟩, hf_root := by simp [e1],
      hL₅ := one_pos, hL₅₆ := le_rfl,
      hf_slope_ge := fun _ _ ↦ by simp [e1], hf_slope_le := fun _ _ ↦ by simp [e1],
      ha_nn := polyStepSize_nonneg zero_le_one (by norm_num),
      ha_tendsto := (isRobbinsMonroStepSize_polyStepSize_one one_pos (by norm_num)).tendsto_zero,
      ha_not_summable :=
        (isRobbinsMonroStepSize_polyStepSize_one one_pos (by norm_num)).not_summable,
      hnStar := le_rfl,
      ha_antitone := fun n _ ↦
        polyStepSize_antitone zero_le_one (by norm_num) zero_le_one (Nat.le_succ n),
      ha_lt_one := fun n _ ↦ by rw [ha_apply]; exact (div_lt_one (by positivity)).mpr (by linarith),
      hd₁ := by norm_num,
      ha_lower := fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [ha_apply, div_le_div_iff₀ hn_pos (by positivity)]; linarith,
      hd₂_pos := one_pos, hd₂_le := le_rfl, hd₃ := one_pos,
      ha_upper := fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [ha_apply, Real.rpow_one, one_mul]; exact one_div_le_one_div_of_le hn_pos (by linarith),
      ha'_nn := fun _ ↦ le_rfl,
      ha'_ratio := by simp [zero_div] }
  have hthresh : sys.threshold = 1 := rfl
  have hslow0 : ∀ n ω, sys.slowIter n ω = 0 := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro ω; rw [sys.slowIter_succ, ih ω]
      change clampTwo (0 + 0 * _) = 0; simp [clampTwo_fix]
  have hfast1 : ∀ ω : ℕ × Bool, sys.fastIter 1 ω = ((1 / 2 : ℝ) * (4 : ℝ) ^ ω.1) • e1 := fun ω ↦ by
    rw [sys.fastIter_succ_eq_one_sub, sys.fastIter_zero, hslow0 0 ω]
    have ha0 : sys.a 0 = 1 / 2 := by change a_seq 0 = 1 / 2; rw [ha_apply]; norm_num
    have hF0 : sys.F (sys.x₀ ω) (sys.Y 0 ω) 0 = 0 := by change (-(0 : ℝ)) • e1 = 0; simp
    rw [ha0, hF0, show sys.M 1 ω (sys.x₀ ω) = 0 from rfl, add_zero, smul_zero, add_zero]
    change ((1 - (1 / 2 : ℝ)) : ℝ) • (((4 : ℝ) ^ ω.1) • e1) = _
    rw [smul_smul]; congr 1; ring
  have hfast2 : ∀ k : ℕ, sys.fastIter 2 (k, true) = ((5 / 12 : ℝ) * (4 : ℝ) ^ k) • e1 := fun k ↦ by
    rw [sys.fastIter_succ_eq_one_sub, hfast1 (k, true), hslow0 1 (k, true)]
    have ha1 : sys.a 1 = 1 / 3 := by change a_seq 1 = 1 / 3; rw [ha_apply]; norm_num
    have hF0 : sys.F (((1 / 2 : ℝ) * (4 : ℝ) ^ k) • e1) (sys.Y 1 (k, true)) 0 = 0 := by
      change (-(0 : ℝ)) • e1 = 0; simp
    have hM2 : sys.M 2 (k, true) (((1 / 2 : ℝ) * (4 : ℝ) ^ k) • e1) =
        (1 / 2 : ℝ) • (((1 / 2 : ℝ) * (4 : ℝ) ^ k) • e1) := rfl
    rw [ha1, hF0, zero_add, hM2, smul_smul, smul_smul, smul_smul, ← add_smul]; congr 1; ring
  have hdet2 : ∀ ω : ℕ × Bool, sys.detIter 1 2 ω = ((1 / 3 : ℝ) * (4 : ℝ) ^ ω.1) • e1 := fun ω ↦ by
    rw [sys.detIter_succ_eq_one_sub (le_rfl : 1 ≤ 1), sys.detIter_self, hfast1 ω, hslow0 1 ω]
    have ha1 : sys.a 1 = 1 / 3 := by change a_seq 1 = 1 / 3; rw [ha_apply]; norm_num
    have hf0 : ∀ i, sys.F (((1 / 2 : ℝ) * (4 : ℝ) ^ ω.1) • e1) i 0 = 0 :=
      fun _ ↦ by change (-(0 : ℝ)) • e1 = 0; simp
    have hF0 : ∑ i : Fin 1, sys.stationary (((1 / 2 : ℝ) * (4 : ℝ) ^ ω.1) • e1) i •
        sys.F (((1 / 2 : ℝ) * (4 : ℝ) ^ ω.1) • e1) i 0 = 0 := by
      simp only [hf0, smul_zero, Finset.sum_const_zero]
    rw [ha1, hF0, smul_zero, add_zero, smul_smul]; congr 1; ring
  refine ⟨instMeasurableSpaceUnitSup (Fin 1), instBorelSpaceUnitSup (Fin 1), sys, ?_, ?_, ?_⟩
  · intro hxN
    have hae := sys.ae_norm_fastIter_threshold_le_normXThreshold hxN
    rw [hthresh] at hae
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * sys.normXThreshold + 1)
    have hpow : (k : ℝ) ≤ (4 : ℝ) ^ k := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 3) k
      rw [show (1 + 3 : ℝ) = 4 by norm_num] at h1
      linarith
    have hgt : sys.normXThreshold < ‖sys.fastIter 1 (k, true)‖ := by
      rw [hfast1 (k, true), norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he1_norm]
      linarith [sys.normXThreshold_nonneg]
    have hsub : ({(k, true)} : Set (ℕ × Bool)) ⊆
        {ω | ¬ ‖sys.fastIter 1 ω‖ ≤ sys.normXThreshold} :=
      fun ω hω ↦ by rw [Set.mem_singleton_iff.mp hω]; exact not_le.mpr hgt
    have hpos : sys.μ {(k, true)} ≠ 0 := by
      change geomCoinMeasure {(k, true)} ≠ 0
      rw [geomCoinMeasure_singleton]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact hpos (measure_mono_null hsub (ae_iff.mp hae))
  · intro c₁ c₂ D norm_det hD
    dsimp only
    set C_t : ℝ := Real.exp (sys.kappa * (sys.K₀ * (1 + norm_det + sys.K / (1 - sys.α)) + c₂))
    rw [hthresh]
    obtain ⟨δ, hδ, hp1, hp2⟩ := exists_delta_violation_geomCoin
      (err := fun ω ↦ ‖sys.fastIter 2 ω - sys.detIter 1 2 ω‖) (η := 1 / 12)
      (B := sys.polyScale 1 2) (D := D) (C_det := C_t) (off := sys.a 1 * c₁)
      (by norm_num) (sys.polyScale_pos le_rfl (by decide)) hD fun k ↦ by
        rw [hfast2 k, hdet2 (k, true), ← sub_smul, norm_smul, Real.norm_eq_abs, he1_norm, mul_one,
          show (5 / 12 : ℝ) * (4 : ℝ) ^ k - (1 / 3 : ℝ) * (4 : ℝ) ^ k =
            (1 / 12 : ℝ) * (4 : ℝ) ^ k by ring, abs_of_pos (by positivity)]
    refine ⟨δ, (le_max_left _ _).trans_lt hδ, hp1, ?_⟩
    have hdiv : (δ + sys.a 1 * c₁) / (1 - sys.α) = 2 * (δ + sys.a 1 * c₁) := by
      change (δ + sys.a 1 * c₁) / (1 - (1 / 2 : ℝ)) = _; ring
    simpa only [hdiv] using hp2
  · intro c₁ c₂ c₃ D norm_det hD
    dsimp only
    set C_t : ℝ := Real.exp (sys.kappa * (sys.K₀ * (1 + norm_det + sys.K / (1 - sys.α)) + c₂))
    rw [hthresh]
    have hsup0 : sys.supStepRatio 1 = 0 := by
      rw [sys.supStepRatio_def]
      have hsr : ∀ m : {m : ℕ // 1 ≤ m}, sys.stepRatio m.1 = 0 := fun m ↦ by
        rw [sys.stepRatio_def]; change (0 : ℝ) / a_seq m.1 = 0; simp
      simp [hsr]
    have hexp_clk : Real.exp (-(1 - sys.α) * sys.fastClockSum 1 2) ≤ 24 / 31 := by
      have hclk : sys.fastClockSum 1 2 = 7 / 12 := by
        rw [CoupledMarkovSA.fastClockSum, show Finset.Icc 1 2 = {1, 2} from rfl,
          Finset.sum_pair (by decide)]
        change a_seq 1 + a_seq 2 = 7 / 12; rw [ha_apply, ha_apply]; norm_num
      have hα : sys.α = 1 / 2 := rfl
      rw [hα, hclk, show -(1 - (1 / 2 : ℝ)) * (7 / 12 : ℝ) = -(7 / 24 : ℝ) by ring, Real.exp_neg]
      have hle : (31 / 24 : ℝ) ≤ Real.exp (7 / 24 : ℝ) := by
        linarith [Real.add_one_le_exp (7 / 24 : ℝ)]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 31 / 24) hle).trans_eq (by norm_num)
    obtain ⟨δ, hδ, hp1, hp2⟩ := exists_delta_violation_geomCoin
      (err := fun ω ↦ ‖sys.fastIter 2 ω - sys.xStar (sys.slowIter 2 ω)‖ -
        Real.exp (-(1 - sys.α) * sys.fastClockSum 1 2) *
          ‖sys.fastIter 1 ω - sys.xStar (sys.slowIter 1 ω)‖)
      (η := 11 / 372) (B := sys.polyScale 1 2) (D := D) (C_det := C_t) (off := sys.a 1 * c₁)
      (by norm_num) (sys.polyScale_pos le_rfl (by decide)) hD fun k ↦ by
        have hs0 : sys.xStar 0 = 0 := by change (-(0 : ℝ)) • e1 = 0; simp
        rw [hslow0 2 (k, true), hslow0 1 (k, true), hs0, sub_zero, sub_zero, hfast2 k,
          hfast1 (k, true), norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity), abs_of_pos (by positivity), he1_norm, mul_one, mul_one]
        nlinarith [mul_le_mul_of_nonneg_right hexp_clk (by positivity : 0 ≤ (1 / 2 : ℝ) * 4 ^ k)]
    refine ⟨δ, (le_max_left _ _).trans_lt hδ, hp1, ?_⟩
    have hdiv : (δ + sys.a 1 * c₁) / (1 - sys.α) = 2 * (δ + sys.a 1 * c₁) := by
      change (δ + sys.a 1 * c₁) / (1 - (1 / 2 : ℝ)) = _; ring
    have hset : {ω | ‖sys.fastIter 2 ω - sys.xStar (sys.slowIter 2 ω)‖ ≤
        Real.exp (-(1 - sys.α) * sys.fastClockSum 1 2) *
          ‖sys.fastIter 1 ω - sys.xStar (sys.slowIter 1 ω)‖ +
        (δ + sys.a 1 * c₁ + sys.supStepRatio 1 * c₃) / (1 - sys.α)} =
      {ω | ‖sys.fastIter 2 ω - sys.xStar (sys.slowIter 2 ω)‖ -
        Real.exp (-(1 - sys.α) * sys.fastClockSum 1 2) *
          ‖sys.fastIter 1 ω - sys.xStar (sys.slowIter 1 ω)‖ ≤ 2 * (δ + sys.a 1 * c₁)} := by
      ext ω; simp only [Set.mem_ofPred_eq, hsup0, zero_mul, add_zero, hdiv, sub_le_iff_le_add']
    rw [hset]; exact hp2

/-! ### 4. Fixed-Point Lipschitz Constant Under Non-Unit `λ`-Slope -/

/-- There exists a coupled Markov stochastic approximation system `sys` on `Unit` with concave
affine strictly decreasing fast drift `F(x, i, λ) = -2λ` and contraction factor `0 < sys.α < 1`
for which `‖sys.xStar (sys.slowIter 1 ()) - sys.xStar (sys.slowIter 0 ())‖` strictly exceeds
`(‖∑_i π_w(i) 1‖ / (1 - sys.α)) * |sys.slowIter 1 () - sys.slowIter 0 ()|`. -/
theorem counterexample_lemma2_non_unit_shift :
    ∃ (mW : MeasurableSpace (WeightedSupFun (Fin 1) (unitSupWeight (Fin 1))))
      (hB : @BorelSpace (WeightedSupFun (Fin 1) (unitSupWeight (Fin 1))) _ mW)
      (sys : @CoupledMarkovSA Unit (Fin 1) (Fin 1) _ _ _ (unitSupWeight (Fin 1)) _
        mW hB _ _ _ _),
      0 < sys.α ∧
      (∀ x i, ConcaveOn ℝ Set.univ (fun lam ↦ sys.F x i lam 0) ∧
        StrictAnti (fun lam ↦ sys.F x i lam 0)) ∧
      (∀ w, (‖∑ i : Fin 1, sys.stationary w i • saOneVec (Fin 1) (unitSupWeight (Fin 1))‖ /
          (1 - sys.α)) * |sys.slowIter 1 () - sys.slowIter 0 ()| <
        ‖sys.xStar (sys.slowIter 1 ()) - sys.xStar (sys.slowIter 0 ())‖) ∧
      (sys.kappa / (1 - sys.α)) * |(1 : ℝ) - 0| < ‖sys.xStar 1 - sys.xStar 0‖ := by
  let e1 : WeightedSupFun (Fin 1) (unitSupWeight (Fin 1)) :=
    saOneVec (Fin 1) (unitSupWeight (Fin 1))
  have he1_norm : ‖e1‖ = 1 := norm_saOneVec_unit (Fin 1)
  let sys : CoupledMarkovSA Unit (Fin 1) (Fin 1) (unitSupWeight (Fin 1)) :=
    { μ := Measure.dirac (), ℱ := Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl,
      P := fun _ ↦ 1, F := fun _ _ lam ↦ (-2 * lam) • e1, M := fun _ _ _ ↦ 0, f := fun x ↦ x 0,
      Γ := clampTwo, a := fastSqrtStep, a' := slowHarmStep, Y := fun _ _ ↦ 0,
      x₀ := fun _ ↦ (-2 : ℝ) • e1, lam₀ := fun _ ↦ 1, xStar := fun lam ↦ (-2 * lam) • e1,
      β := 0, L₁ := 1, K₀ := 1, α := 1 / 4, L₃ := 1, L_lam := 2, K := 4, g := 2,
      L₄ := 1, L₅ := 2, L₆ := 2, d₁ := 1 / 2, d₂ := 1 / 2, d₃ := 1,
      nStar := 1, nDagger := 0, n₁ := 2, n₂ := 1,
      hP_uni := fun _ ↦ isUnichain_one_fin1, hL₁ := zero_le_one,
      hP_lip := fun _ _ _ ↦ by simp [norm_nonneg], hY_meas := fun _ ↦ measurable_const,
      hx₀_meas := measurable_const, hlam₀_meas := measurable_const,
      hM_meas := fun _ _ ↦ measurable_const, hM_cont := fun _ _ ↦ continuous_const,
      hY_markov := fun _ j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [show Set.indicator {ω : Unit | (0 : Fin 1) = 0} (1 : Unit → ℝ) = fun _ ↦ (1 : ℝ)
          by ext; simp]
        exact Filter.Eventually.of_forall fun ω ↦ by
          simpa using congrFun (condExp_const (le_rfl : (⊤ : MeasurableSpace Unit) ≤ ⊤)
            (1 : ℝ) (μ := Measure.dirac ())) ω,
      hM_mds := fun _ ↦ isMartingaleDifference_zero _ _, hK₀ := zero_le_one,
      hM_bd := fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
        simp only [WeightedSupFun.coe_zero, abs_zero, one_mul]; positivity,
      hα_nn := by norm_num, hα_lt := by norm_num,
      hF_contr := fun _ _ _ _ ↦ by simp [sub_self, norm_nonneg],
      hF_fp := fun _ _ ↦ by ext j; simp [e1, stationary_one_fin1 isUnichain_one_fin1],
      hL₃ := zero_le_one, hF_lip_x := fun _ _ _ _ _ ↦ by simp [norm_nonneg],
      hL_lam := by norm_num,
      hF_lip_lam := fun _ _ lam₁ lam₂ ↦ by
        rw [show (-2 * lam₁) • e1 - (-2 * lam₂) • e1 = (-2 * (lam₁ - lam₂)) • e1 by module,
          norm_smul, Real.norm_eq_abs, abs_mul, he1_norm, mul_one]; norm_num,
      hK := by norm_num, hg := by norm_num, hΓ_mem := clampTwo_mem,
      hΓ_fix := fun _ hu ↦ clampTwo_fix hu, hΓ_lip := clampTwo_lip,
      hF_tilde := fun _ x lam hlam ↦ Filter.Eventually.of_forall fun _ ↦ by
        have hlam_abs : |lam| ≤ 2 := abs_le.mpr hlam
        have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
        rw [add_zero, show (-2 * lam) = -(2 * lam) by ring, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), he1_norm, mul_one]
        linarith,
      hL₄ := zero_le_one,
      hf_lip := fun x y ↦ by simpa [dist_eq_norm] using WeightedSupFun.abs_sub_le_dist_mul x y 0,
      hβ_mem := ⟨by norm_num, by norm_num⟩, hf_root := by simp [e1],
      hL₅ := by norm_num, hL₅₆ := le_rfl,
      hf_slope_ge := fun _ _ ↦ by simp [e1], hf_slope_le := fun _ _ ↦ by simp [e1],
      ha_nn := fastSqrtStep_nn, ha_tendsto := fastSqrtStep_tendsto_zero,
      ha_not_summable := fastSqrtStep_not_summable, hnStar := le_rfl,
      ha_antitone := fun n _ ↦ fastSqrtStep_antitone (Nat.le_succ n),
      ha_lt_one := fun n _ ↦ fastSqrtStep_lt_one n, hd₁ := by norm_num,
      ha_lower := fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
        have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
        rw [fastSqrtStep, polyStepSize_apply, ← Real.sqrt_eq_rpow, div_div]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
          ((Real.sqrt_le_sqrt (by nlinarith : (n : ℝ) + 4 ≤ (2 * n) ^ 2)).trans_eq
            (Real.sqrt_sq (by positivity))),
      hd₂_pos := by norm_num, hd₂_le := by norm_num, hd₃ := one_pos,
      ha_upper := fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [fastSqrtStep, polyStepSize_apply, one_mul, Real.div_rpow zero_le_one hn_pos.le,
          Real.one_rpow]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _)
          (Real.rpow_le_rpow hn_pos.le (by linarith) (by norm_num)),
      ha'_nn := slowHarmStep_nn,
      ha'_ratio := by simpa only [slowHarm_div_fastSqrt] using fastSqrtStep_tendsto_zero }
  have hlam0 : sys.slowIter 0 () = 1 := rfl
  have hlam1 : sys.slowIter 1 () = 1 / 2 := by
    rw [sys.slowIter_succ, hlam0, sys.fastIter_zero]
    have ha'0 : sys.a' 0 = 1 / 4 := by
      change slowHarmStep 0 = 1 / 4; rw [slowHarmStep_apply]; norm_num
    have hfx0 : sys.f (sys.x₀ ()) = -2 := by simp [sys, e1]
    rw [ha'0, hfx0, show (1 : ℝ) + 1 / 4 * (-2) = 1 / 2 by ring]
    exact clampTwo_fix ⟨by norm_num, by norm_num⟩
  refine ⟨instMeasurableSpaceUnitSup (Fin 1), instBorelSpaceUnitSup (Fin 1), sys,
    by norm_num, ?_, ?_, ?_⟩
  · intro _ _
    exact ⟨⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [sys, e1]; linarith⟩,
      fun _ _ huv ↦ by simp [sys, e1]; linarith⟩
  · intro w
    rw [hlam0, hlam1]
    have hstat : ∑ i : Fin 1, sys.stationary w i • e1 = e1 := by
      ext j; simp [sys, CoupledMarkovSA.stationary_def, stationary_one_fin1 isUnichain_one_fin1]
    have hdiff : sys.xStar (1 / 2) - sys.xStar 1 = (1 : ℝ) • e1 := by
      change (-2 * (1 / 2 : ℝ)) • e1 - (-2 * (1 : ℝ)) • e1 = (1 : ℝ) • e1; module
    have hα : sys.α = 1 / 4 := rfl
    rw [hstat, hdiff, one_smul, he1_norm, hα]; norm_num
  · have hdiff : sys.xStar 1 - sys.xStar 0 = (-2 : ℝ) • e1 := by
      change (-2 * (1 : ℝ)) • e1 - (-2 * (0 : ℝ)) • e1 = (-2 : ℝ) • e1; module
    have hkap : sys.kappa = 1 := by rw [sys.kappa_def]; exact he1_norm
    have hα : sys.α = 1 / 4 := rfl
    rw [hdiff, norm_smul, Real.norm_eq_abs, he1_norm, hkap, hα]; norm_num

/-! ### 5. Omitted Off-Visited Diagonal Retention in SSP Q-Learning Drift -/

/-- On a concrete two-state unichain Markov decision process (`S = Fin 2`, `U = Fin 1`, reference
state `i₀ = 0`), defining `F^{i,u}(Q, y, λ)` without the off-visited retention term
`(1 - I{y = (i, u)}) Q(i, u)` both breaks the recursion identity at every unvisited state-action
pair `(i, u) ≠ y` with `Q(i, u) ≠ 0` and `a_step ≠ 0`, and causes the stationary fixed points of
`Q ↦ ∑_y π(y) F(Q, y, 0)` across unichain exploration kernels to depend nontrivially on `π`. -/
theorem counterexample_literal_line143_drift_mismatch :
    ∃ (p : Fin 2 → Fin 1 → Fin 2 → ℝ) (k : Fin 2 → Fin 1 → ℝ)
      (P₁ P₂ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
      (hP₁ : P₁.IsUnichain) (hP₂ : P₂.IsUnichain),
      IsUnichainMDP p ∧ (∀ i u, 0 < p i u 0) ∧
      let F_lit : WeightedSupFun (Fin 2 × Fin 1) (unitSupWeight (Fin 2 × Fin 1)) →
          (Fin 2 × Fin 1) → ℝ →
          WeightedSupFun (Fin 2 × Fin 1) (unitSupWeight (Fin 2 × Fin 1)) :=
        fun Q y lam ↦ (WeightedSupFun.toFunLinearEquiv (Fin 2 × Fin 1)
          (unitSupWeight (Fin 2 × Fin 1))).symm fun iu ↦
            if y = iu then k iu.1 iu.2 + (∑ j ∈ Finset.univ.erase (0 : Fin 2),
              p iu.1 iu.2 j * Finset.univ.inf' Finset.univ_nonempty (fun u' ↦ Q (j, u'))) - lam
            else 0
      let M_lit : WeightedSupFun (Fin 2 × Fin 1) (unitSupWeight (Fin 2 × Fin 1)) →
          (Fin 2 × Fin 1) → Fin 2 →
          WeightedSupFun (Fin 2 × Fin 1) (unitSupWeight (Fin 2 × Fin 1)) :=
        fun Q y x_next ↦ (WeightedSupFun.toFunLinearEquiv (Fin 2 × Fin 1)
          (unitSupWeight (Fin 2 × Fin 1))).symm fun iu ↦
            if y = iu then (if x_next ≠ (0 : Fin 2) then
                Finset.univ.inf' Finset.univ_nonempty (fun u' ↦ Q (x_next, u')) else 0) -
              (∑ j ∈ Finset.univ.erase (0 : Fin 2),
                p iu.1 iu.2 j * Finset.univ.inf' Finset.univ_nonempty (fun u' ↦ Q (j, u')))
            else 0
      (∀ (Q : WeightedSupFun (Fin 2 × Fin 1) (unitSupWeight (Fin 2 × Fin 1)))
          (y iu : Fin 2 × Fin 1) (x_next : Fin 2) (lam a_step : ℝ),
        y ≠ iu → a_step ≠ 0 → Q iu ≠ 0 →
        Q iu + a_step * (F_lit Q y lam iu - Q iu + M_lit Q y x_next iu) ≠
          Q iu + a_step * (if y = iu then k iu.1 iu.2 + (if x_next ≠ (0 : Fin 2) then
              Finset.univ.inf' Finset.univ_nonempty (fun u' ↦ Q (x_next, u')) else 0) - lam - Q iu
            else 0)) ∧
      (¬ ∃ QStar : WeightedSupFun (Fin 2 × Fin 1) (unitSupWeight (Fin 2 × Fin 1)),
        (∑ y : Fin 2 × Fin 1, hP₁.stationary y • F_lit QStar y 0 = QStar) ∧
        (∑ y : Fin 2 × Fin 1, hP₂.stationary y • F_lit QStar y 0 = QStar)) := by
  let p : Fin 2 → Fin 1 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2
  let k : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 2
  let mkRank1 : ℝ → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    fun r ↦ Matrix.of fun _ z ↦ if z = (0, 0) then r else 1 - r
  have hStoch : ∀ r ∈ Set.Ioo (0 : ℝ) 1, IsStochasticMatrix (mkRank1 r) := fun r hr ↦
    ⟨fun _ z ↦ by dsimp only [mkRank1, Matrix.of_apply]; split_ifs <;> linarith [hr.1, hr.2],
     fun _ ↦ by
       rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
       simp [mkRank1, (by decide : ((1 : Fin 2), (0 : Fin 1)) ≠ (0, 0))]⟩
  have hUni : ∀ r (hr : r ∈ Set.Ioo (0 : ℝ) 1), (mkRank1 r).IsUnichain := fun r hr ↦
    (Matrix.isUnichain_iff_exists_forall_pow_pos (hStoch r hr)).mpr
      ⟨(0, 0), fun _ ↦ ⟨1, by rw [pow_one]; simp [mkRank1, hr.1]⟩⟩
  have hStat : ∀ r (hr : r ∈ Set.Ioo (0 : ℝ) 1), (hUni r hr).stationary (1, 0) = 1 - r := by
    intro r hr
    let ν : Fin 2 × Fin 1 → ℝ := fun z ↦ if z = (0, 0) then r else 1 - r
    have hprob : IsProbDist ν :=
      ⟨fun z ↦ by dsimp only [ν]; split_ifs <;> linarith [hr.1, hr.2],
       by rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
          simp [ν, (by decide : ((1 : Fin 2), (0 : Fin 1)) ≠ (0, 0))]⟩
    have hst : IsStationaryMeasure (mkRank1 r) ν := by
      ext z; change (ν ᵥ* mkRank1 r) z = ν z
      rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.sum_univ_one]
      have h10 : ((1 : Fin 2), (0 : Fin 1)) ≠ (0, 0) := by decide
      by_cases hz : z = (0, 0) <;> simp [mkRank1, ν, hz, h10] <;> ring
    rw [← (hUni r hr).eq_stationary hprob hst]
    simp [ν, (by decide : ((1 : Fin 2), (0 : Fin 1)) ≠ (0, 0))]
  have hS_half : IsStochasticMatrix (Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    ⟨fun _ _ ↦ by norm_num, fun _ ↦ by rw [Fin.sum_univ_two]; norm_num⟩
  have hMDP : IsUnichainMDP p := by
    rw [isUnichainMDP_iff_forall_deterministic_matrix]
    refine ⟨fun _ ↦ hS_half, fun _ ↦ ?_⟩
    exact (Matrix.isUnichain_iff_exists_forall_pow_pos hS_half).mpr
      ⟨0, fun _ ↦ ⟨1, by rw [pow_one]; simp⟩⟩
  have hr₁ : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hr₂ : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨p, k, mkRank1 (1 / 3), mkRank1 (2 / 3), hUni _ hr₁, hUni _ hr₂, hMDP,
    fun _ _ ↦ by simp [p], ?_⟩
  dsimp only
  have hEq : ∀ (fn : Fin 2 × Fin 1 → ℝ) (iu : Fin 2 × Fin 1),
      ((WeightedSupFun.toFunLinearEquiv (Fin 2 × Fin 1)
        (unitSupWeight (Fin 2 × Fin 1))).symm fn) iu = fn iu :=
    fun fn iu ↦ congrFun ((WeightedSupFun.toFunLinearEquiv (Fin 2 × Fin 1)
      (unitSupWeight (Fin 2 × Fin 1))).right_inv fn) iu
  refine ⟨fun Q y iu x_next lam a_step hne ha hQ heq ↦ ?_, ?_⟩
  · simp only [hEq, hne, ↓reduceIte] at heq
    rcases mul_eq_zero.mp (by linarith : a_step * (-Q iu) = 0) with h | h
    · exact ha h
    · exact hQ (neg_eq_zero.mp h)
  · rintro ⟨QStar, hfp₁, hfp₂⟩
    have h1 := DFunLike.congr_fun hfp₁ (1, 0)
    have h2 := DFunLike.congr_fun hfp₂ (1, 0)
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun u' : Fin 1 ↦ QStar (1, u')) =
        QStar (1, 0) :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1)))
        (Finset.le_inf' _ _ fun u' _ ↦ by fin_cases u'; exact le_rfl)
    have heval : ∀ π : Fin 2 × Fin 1 → ℝ,
        (∑ y : Fin 2 × Fin 1, π y • ((WeightedSupFun.toFunLinearEquiv (Fin 2 × Fin 1)
          (unitSupWeight (Fin 2 × Fin 1))).symm fun iu ↦
            if y = iu then k iu.1 iu.2 + (∑ j ∈ Finset.univ.erase (0 : Fin 2),
              p iu.1 iu.2 j * Finset.univ.inf' Finset.univ_nonempty (fun u' ↦ QStar (j, u'))) - 0
            else 0)) (1, 0) = π (1, 0) * (2 + (1 / 2) * QStar (1, 0)) := fun π ↦ by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, hEq,
        (by decide : ((0 : Fin 2), (0 : Fin 1)) ≠ (1, 0)), ↓reduceIte, mul_zero, zero_add,
        herase, Finset.sum_singleton, hinf]
      simp [k, p]
    rw [heval, hStat _ hr₁] at h1
    rw [heval, hStat _ hr₂] at h2
    linarith

end Papers.arxiv_2206_03328

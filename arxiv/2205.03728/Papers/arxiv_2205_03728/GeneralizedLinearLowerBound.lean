module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm",
arXiv:2205.03728 (v1, 2022), https://arxiv.org/abs/2205.03728.
Original paper copyright (c) 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and
Wojciech Szpankowski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03728.BayesianPredictor
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalized Linear Lower Bounds (`arXiv:2205.03728v1`, Section 3 Part 3 & Appendix E)

Formalizes the Bernoulli Shtarkov interval lower bound (Lemma 7 `\label{lem6}` / `\label{eq:Pf}`),
the sequential minimax regret lower bound for generalized linear classes over unit $\ell_s$ balls
$\mathcal{B}_s^d(1)$ directly as feature spaces (Theorem 5 `\label{th5}` / `\label{eq-th5}`), its
specializations to $\ell_1$, $\ell_2$, and $\ell_\infty$ balls, the non-vanishing derivative
criterion, and the concrete logistic model witness from Section 3 and Appendix E of Changlong Wu,
Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
*"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* (`arXiv:2205.03728v1`).

## Main declarations

- **Bernoulli Shtarkov interval lower bound (Lemma 7 `\label{lem6}`)**:
  `Papers.«arxiv-2205.03728».lem6_bernoulli_shtarkov_interval_lower`.
- **Generalized linear lower bound (Theorem 5 `\label{th5}`)**:
  `Papers.«arxiv-2205.03728».lpUnitBall`,
  `Papers.«arxiv-2205.03728».lpUnitBall_def`,
  `Papers.«arxiv-2205.03728».linfUnitBall`,
  `Papers.«arxiv-2205.03728».linfUnitBall_def`,
  `Papers.«arxiv-2205.03728».th5_generalizedLinear_seqRegret_ge`,
  `Papers.«arxiv-2205.03728».th5_l1_ball`,
  `Papers.«arxiv-2205.03728».th5_l2_ball`,
  `Papers.«arxiv-2205.03728».th5_linf_ball`,
  `Papers.«arxiv-2205.03728».th5_of_deriv_ne_zero`,
  `Papers.«arxiv-2205.03728».logisticScalar_satisfies_th5_interval`,
  `Papers.«arxiv-2205.03728».th5_logistic_l2_ball`.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - `\label{lem6}` / `\label{eq:Pf}` (Appendix E lines 1396–1427):
    `lem6_bernoulli_shtarkov_interval_lower`.
  - `\label{th5}` / `\label{eq-th5}` (lines 944–959 & Appendix E lines 1429–1465):
    `lpUnitBall`, `th5_generalizedLinear_seqRegret_ge`.
  - Specializations, logistic example & derivative condition (lines 961–969):
    `th5_l1_ball`, `th5_l2_ball`, `th5_linf_ball`, `th5_of_deriv_ne_zero`,
    `logisticScalar_satisfies_th5_interval`, `th5_logistic_l2_ball`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2205_03728

/-! ### 1. Bernoulli Shtarkov Interval Lower Bound (Lemma 7 `\label{lem6}`) -/

private def boolTrueCount {m : ℕ} (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun t ↦ y t = true)).card

private lemma boolTrueCount_le {m : ℕ} (y : Fin m → Bool) :
    boolTrueCount y ≤ m := by
  calc
    boolTrueCount y ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := by simp

private lemma prod_bernProb_eq_pow {m : ℕ} (w : ℝ) (y : Fin m → Bool) :
    (∏ t : Fin m, bernProb w (y t)) =
      w ^ boolTrueCount y * (1 - w) ^ (m - boolTrueCount y) := by
  let S := Finset.univ.filter (fun t : Fin m ↦ y t = true)
  have hCompl : Finset.univ \ S = Finset.univ.filter (fun t : Fin m ↦ y t ≠ true) := by
    ext t; simp [S]
  have hCard : (Finset.univ \ S).card = m - boolTrueCount y := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]; simp [S, boolTrueCount]
  rw [← Finset.prod_sdiff (Finset.subset_univ S)]
  have hS : (∏ t ∈ S, bernProb w (y t)) = w ^ boolTrueCount y := by
    have hEq : ∀ t ∈ S, bernProb w (y t) = w := fun t ht ↦ by
      simp [(Finset.mem_filter.mp ht).2]
    rw [Finset.prod_congr rfl hEq, Finset.prod_const]; rfl
  have hSc : (∏ t ∈ Finset.univ \ S, bernProb w (y t)) = (1 - w) ^ (m - boolTrueCount y) := by
    have hEq : ∀ t ∈ Finset.univ \ S, bernProb w (y t) = 1 - w := fun t ht ↦ by
      rw [hCompl] at ht
      simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp ht).2]
    rw [Finset.prod_congr rfl hEq, Finset.prod_const, hCard]
  rw [hS, hSc, mul_comm]

private lemma card_bool_trueCount_eq_choose (m k : ℕ) :
    ((Finset.univ : Finset (Fin m → Bool)).filter (fun y ↦ boolTrueCount y = k)).card =
      Nat.choose m k := by
  let e : {y : Fin m → Bool // boolTrueCount y = k} ≃
      {S : Finset (Fin m) // S.card = k} :=
    { toFun := fun y ↦ ⟨Finset.univ.filter (fun t ↦ y.1 t = true), y.2⟩
      invFun := fun S ↦ ⟨fun t ↦ decide (t ∈ S.1), by
        dsimp [boolTrueCount]; convert S.2 using 2; ext t; simp⟩
      left_inv := fun y ↦ by ext t; rcases y with ⟨y, _⟩; cases y t <;> simp
      right_inv := fun S ↦ by ext t; simp }
  let e2 : {S : Finset (Fin m) // S.card = k} ≃
      {S : Finset (Fin m) // S ∈ (Finset.univ : Finset (Fin m)).powersetCard k} :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_congr e2,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hAnti := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Stirling.stirlingSeq_one] at hAnti
  have hDef : Stirling.stirlingSeq (m + 1) =
      ((m + 1).factorial : ℝ) /
        (Real.sqrt (2 * (m + 1 : ℕ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := rfl
  rw [hDef] at hAnti
  have hDenomPos :
      0 < Real.sqrt (2 * (m + 1 : ℕ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  rw [div_le_iff₀ hDenomPos] at hAnti
  have hSqrt : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) =
      Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_mul (by positivity) _
  have hSimplify :
      (Real.exp 1 / Real.sqrt 2) *
        (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) =
      Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    rw [hSqrt]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
  have hBound : ((m + 1).factorial : ℝ) ≤
      Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    linarith
  simpa using hBound

private lemma stirling_binomial_ml_lower {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (Real.sqrt (2 * Real.pi) / Real.exp 2) *
        Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) ≤
      (Nat.choose m k : ℝ) * ((k : ℝ) / (m : ℝ)) ^ k *
        (1 - (k : ℝ) / (m : ℝ)) ^ (m - k) := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (le_trans hk1 hkm.le)
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hmk1 : 1 ≤ m - k := Nat.sub_pos_of_lt hkm
  have hmkPos : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr hmk1
  have hOneSub : 1 - (k : ℝ) / (m : ℝ) = ((m - k : ℕ) : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub hkm.le]; field_simp [hmPos.ne']
  rw [hOneSub]
  have hChoose : (Nat.choose m k : ℝ) =
      (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
    have hNat : Nat.choose m k * (k.factorial * (m - k).factorial) = m.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hkm.le
    have hCast : (Nat.choose m k : ℝ) * ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) =
        (m.factorial : ℝ) := by exact_mod_cast hNat
    rw [eq_div_iff (by positivity)]
    exact hCast
  rw [hChoose]
  have hNum := Stirling.le_factorial_stirling m
  have hDen1 := factorial_le_stirling_upper hk1
  have hDen2 := factorial_le_stirling_upper hmk1
  have hDenProd :
      (k.factorial : ℝ) * ((m - k).factorial : ℝ) ≤
        (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
        (Real.exp 1 * Real.sqrt ((m - k : ℕ) : ℝ) *
          (((m - k : ℕ) : ℝ) / Real.exp 1) ^ (m - k)) :=
    mul_le_mul hDen1 hDen2 (by positivity) (by positivity)
  have hFrac :
      (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) /
        ((Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
         (Real.exp 1 * Real.sqrt ((m - k : ℕ) : ℝ) *
           (((m - k : ℕ) : ℝ) / Real.exp 1) ^ (m - k))) ≤
      (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) :=
    div_le_div₀ (by positivity) hNum (by positivity) hDenProd
  have hMulLe := mul_le_mul_of_nonneg_right hFrac
    (show 0 ≤ ((k : ℝ) / (m : ℝ)) ^ k * (((m - k : ℕ) : ℝ) / (m : ℝ)) ^ (m - k) by positivity)
  refine le_trans (le_of_eq ?_) (hMulLe.trans (le_of_eq (by ring)))
  have hExpAdd : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
    rw [← Real.exp_add]
    norm_num
  have hPowM : ((m : ℝ) / Real.exp 1) ^ m =
      ((m : ℝ) / Real.exp 1) ^ k * ((m : ℝ) / Real.exp 1) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm.le]
  have hSqrtNum : Real.sqrt (2 * Real.pi * (m : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hSqrtFrac : Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) =
      Real.sqrt (m : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt ((m - k : ℕ) : ℝ)) := by
    rw [Real.sqrt_div hmPos.le, Real.sqrt_mul hkPos.le]
  rw [hSqrtFrac, hSqrtNum, hPowM, div_pow, div_pow, div_pow, div_pow, ← hExpAdd]
  field_simp [hkPos.ne', hmPos.ne', hmkPos.ne']
  have hInv1 : (↑m : ℝ) ^ k * (↑m : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hmPos.ne', one_pow]
  have hInv2 : (↑m : ℝ) ^ (m - k) * (↑m : ℝ)⁻¹ ^ (m - k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hmPos.ne', one_pow]
  calc
    (↑k : ℝ) ^ k * (↑(m - k) : ℝ) ^ (m - k) =
        (↑k : ℝ) ^ k * (↑(m - k) : ℝ) ^ (m - k) *
          ((↑m : ℝ) ^ k * (↑m : ℝ)⁻¹ ^ k) * ((↑m : ℝ) ^ (m - k) * (↑m : ℝ)⁻¹ ^ (m - k)) := by
      rw [hInv1, hInv2]; ring
    _ = _ := by ring

private lemma bernoulli_shtarkov_interval_core {c₁ ε : ℝ} (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hεPos : 0 < ε) (hISub : Set.Icc (c₁ - ε) (c₁ + ε) ⊆ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) (hWidth : 1 ≤ ε * (m : ℝ)) :
    let I : Set ℝ := Set.Icc (c₁ - ε) (c₁ + ε)
    (ε * (Real.sqrt (2 * Real.pi) / Real.exp 2)) * Real.sqrt (m : ℝ) ≤
      ∑ y : Fin m → Bool, ⨆ w : I,
        w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) := by
  let I : Set ℝ := Set.Icc (c₁ - ε) (c₁ + ε)
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw0 : c₁ ∈ I := ⟨by linarith, by linarith⟩
  have hBdd : ∀ y : Fin m → Bool, BddAbove (Set.range fun w : I ↦
      w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y)) := by
    intro y
    refine ⟨1, Set.forall_mem_range.2 fun w ↦ ?_⟩
    have hw01 := hISub w.2
    calc
      w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) ≤
          1 * (1 - w.1) ^ (m - boolTrueCount y) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hw01.1 hw01.2)
          (pow_nonneg (by linarith [hw01.2]) _)
      _ ≤ 1 := by
        rw [one_mul]
        exact pow_le_one₀ (by linarith [hw01.2]) (by linarith [hw01.1])
  let a : ℝ := c₁ * (m : ℝ) - ε * (m : ℝ)
  let b : ℝ := c₁ * (m : ℝ) + ε * (m : ℝ)
  have hLeftNonneg : 0 ≤ c₁ - ε := (hISub ⟨le_rfl, by linarith⟩).1
  have hRightLeOne : c₁ + ε ≤ 1 := (hISub ⟨by linarith, le_rfl⟩).2
  have haNonneg : 0 ≤ a := by dsimp [a]; nlinarith
  have hbLeM : b ≤ (m : ℝ) := by dsimp [b]; nlinarith
  have hLen : 2 ≤ b - a := by dsimp [a, b]; linarith
  have hbNonneg : 0 ≤ b := by linarith
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  let lo : ℕ := max 1 (Nat.ceil a)
  let hi : ℕ := min (m - 1) (Nat.floor b)
  let Kset : Finset ℕ := Finset.Icc lo hi
  have hLoLe : (lo : ℝ) ≤ a + 1 := by
    dsimp [lo]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one haNonneg).le
  have hHiGe : b - 1 ≤ (hi : ℝ) := by
    dsimp [hi]
    rw [Nat.cast_min, Nat.cast_sub (by omega), Nat.cast_one]
    exact le_min (by linarith) (Nat.sub_one_lt_floor b).le
  have hKCard : ε * (m : ℝ) ≤ (Kset.card : ℝ) := by
    have hLoLeHi : lo ≤ hi := by
      have : (lo : ℝ) ≤ (hi : ℝ) := by linarith
      exact_mod_cast this
    have hSub : (Kset.card : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      rw [Nat.card_Icc, Nat.cast_sub (Nat.le_add_right_of_le hLoLeHi), Nat.cast_add, Nat.cast_one]
    have hBA : b - a = 2 * (ε * (m : ℝ)) := by dsimp [a, b]; ring
    linarith
  have hFiberLower : ∀ k ∈ Kset,
      (Real.sqrt (2 * Real.pi) / Real.exp 2) * (1 / Real.sqrt (m : ℝ)) ≤
        ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y ↦ boolTrueCount y = k),
          ⨆ w : I, w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) := by
    intro k hk
    have hkMem := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hkMem.1
    have hkm1 : k ≤ m - 1 := le_trans hkMem.2 (min_le_left _ _)
    have hkm : k < m := by omega
    have haLeK : a ≤ (k : ℝ) :=
      le_trans (Nat.ceil_le.mp (le_trans (le_max_right _ _) hkMem.1)) le_rfl
    have hkLeB : (k : ℝ) ≤ b :=
      le_trans (Nat.cast_le.mpr (le_trans hkMem.2 (min_le_right _ _))) (Nat.floor_le hbNonneg)
    have hwMem : (k : ℝ) / (m : ℝ) ∈ I := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hmPos]; dsimp [a] at haLeK; linarith
      · rw [div_le_iff₀ hmPos]; dsimp [b] at hkLeB; linarith
    have hEach : ∀ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y ↦ boolTrueCount y = k),
        ((k : ℝ) / (m : ℝ)) ^ k * (1 - (k : ℝ) / (m : ℝ)) ^ (m - k) ≤
          ⨆ w : I, w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) := by
      intro y hy
      have hyk : boolTrueCount y = k := (Finset.mem_filter.mp hy).2
      rw [hyk]
      exact le_ciSup (by simpa [hyk] using hBdd y) (⟨(k : ℝ) / (m : ℝ), hwMem⟩ : I)
    have hSumGe :
        (Nat.choose m k : ℝ) * (((k : ℝ) / (m : ℝ)) ^ k * (1 - (k : ℝ) / (m : ℝ)) ^ (m - k)) ≤
          ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y ↦ boolTrueCount y = k),
            ⨆ w : I, w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) := by
      calc
        (Nat.choose m k : ℝ) * (((k : ℝ) / (m : ℝ)) ^ k * (1 - (k : ℝ) / (m : ℝ)) ^ (m - k)) =
            ∑ _ ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y ↦ boolTrueCount y = k),
              (((k : ℝ) / (m : ℝ)) ^ k * (1 - (k : ℝ) / (m : ℝ)) ^ (m - k)) := by
          rw [Finset.sum_const, card_bool_trueCount_eq_choose, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hEach
    have hProdLe : (k : ℝ) * ((m - k : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hkLeM : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm.le
      have hmkLeM : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m k)
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) (m - k)]
    have hSqrtGe : 1 / Real.sqrt (m : ℝ) ≤
        Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) := by
      have hmkPos : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkm)
      have hkPos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      calc
        1 / Real.sqrt (m : ℝ) = Real.sqrt ((m : ℝ) / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_div hmPos.le, Real.sqrt_sq hmPos.le]
          field_simp [hmPos.ne']
          exact (Real.sq_sqrt hmPos.le).symm
        _ ≤ Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hmPos.le (by positivity) hProdLe)
    calc
      (Real.sqrt (2 * Real.pi) / Real.exp 2) * (1 / Real.sqrt (m : ℝ)) ≤
          (Real.sqrt (2 * Real.pi) / Real.exp 2) *
            Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hSqrtGe (by positivity)
      _ ≤ (Nat.choose m k : ℝ) * ((k : ℝ) / (m : ℝ)) ^ k *
            (1 - (k : ℝ) / (m : ℝ)) ^ (m - k) := stirling_binomial_ml_lower hk1 hkm
      _ = (Nat.choose m k : ℝ) *
            (((k : ℝ) / (m : ℝ)) ^ k * (1 - (k : ℝ) / (m : ℝ)) ^ (m - k)) := by ring
      _ ≤ _ := hSumGe
  have hSubsets : Kset ⊆ Finset.range (m + 1) := by
    intro k hk
    have hkm1 : k ≤ m - 1 := le_trans (Finset.mem_Icc.mp hk).2 (min_le_left _ _)
    exact Finset.mem_range.mpr (by omega)
  have hPartition :
      (∑ y : Fin m → Bool, ⨆ w : I, w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y)) =
      ∑ k ∈ Finset.range (m + 1),
        ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y ↦ boolTrueCount y = k),
          ⨆ w : I, w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext y
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨boolTrueCount y, Nat.lt_succ_of_le (boolTrueCount_le y), rfl⟩
    · intro i _ j _ hij
      exact Finset.disjoint_filter.mpr fun y _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hNonnegTerm : ∀ k ∈ Finset.range (m + 1),
      0 ≤ ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y ↦ boolTrueCount y = k),
        ⨆ w : I, w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) := by
    intro k _
    refine Finset.sum_nonneg fun y _ ↦ ?_
    have hAtC1 : 0 ≤ c₁ ^ boolTrueCount y * (1 - c₁) ^ (m - boolTrueCount y) :=
      mul_nonneg (pow_nonneg hc₁.1.le _) (pow_nonneg (sub_nonneg.mpr hc₁.2.le) _)
    exact le_trans hAtC1 (le_ciSup (hBdd y) ⟨c₁, hw0⟩)
  have hM : (m : ℝ) * (1 / Real.sqrt (m : ℝ)) = Real.sqrt (m : ℝ) := by
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hmPos.le
    field_simp [Real.sqrt_ne_zero'.mpr hmPos]; linarith
  calc
    (ε * (Real.sqrt (2 * Real.pi) / Real.exp 2)) * Real.sqrt (m : ℝ) =
        (ε * (m : ℝ)) *
          ((Real.sqrt (2 * Real.pi) / Real.exp 2) * (1 / Real.sqrt (m : ℝ))) := by
      calc
        _ = ε * ((m : ℝ) * (1 / Real.sqrt (m : ℝ))) * (Real.sqrt (2 * Real.pi) / Real.exp 2) := by
          rw [hM]; ring
        _ = _ := by ring
    _ ≤ (Kset.card : ℝ) *
          ((Real.sqrt (2 * Real.pi) / Real.exp 2) * (1 / Real.sqrt (m : ℝ))) :=
      mul_le_mul_of_nonneg_right hKCard (by positivity)
    _ = ∑ _ ∈ Kset, ((Real.sqrt (2 * Real.pi) / Real.exp 2) * (1 / Real.sqrt (m : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Kset,
          ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y ↦ boolTrueCount y = k),
            ⨆ w : I, w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) :=
      Finset.sum_le_sum hFiberLower
    _ ≤ ∑ k ∈ Finset.range (m + 1),
          ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y ↦ boolTrueCount y = k),
            ⨆ w : I, w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubsets (fun k hk _ ↦ hNonnegTerm k hk)
    _ = ∑ y : Fin m → Bool,
          ⨆ w : I, w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) := hPartition.symm

private lemma bernoulli_shtarkov_interval_lower_aux {r c₁ c₂ : ℝ} (hr : 0 < r)
    (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : 0 < c₂) :
    ∃ c₀ > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ m ≥ Nat.ceil ((d : ℝ) ^ (2 * r)),
      let I : Set ℝ := Set.Icc (c₁ - c₂ * (d : ℝ) ^ (-r)) (c₁ + c₂ * (d : ℝ) ^ (-r))
      I ⊆ Set.Icc (0 : ℝ) 1 ∧
      c₀ * Real.sqrt ((m : ℝ) / (d : ℝ) ^ (2 * r)) ≤
        ∑ y : Fin m → Bool, ⨆ w : I,
          w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) := by
  let δ := min (c₁ / 2) ((1 - c₁) / 2)
  have hδ : 0 < δ := lt_min (half_pos hc₁.1) (half_pos (sub_pos.mpr hc₁.2))
  let B₁ := max 1 (c₂ / δ)
  let B₂ := max 1 (1 / c₂)
  let d₀ := max 1 (max (Nat.ceil (B₁ ^ (1 / r))) (Nat.ceil (B₂ ^ (1 / r))))
  refine ⟨c₂ * (Real.sqrt (2 * Real.pi) / Real.exp 2), by positivity, d₀, fun d hd m hm ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hPow1 : B₁ ≤ (d : ℝ) ^ r := by
    have hLe := Nat.ceil_le.mp (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd))
    calc
      B₁ = (B₁ ^ (1 / r)) ^ r := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
      _ ≤ (d : ℝ) ^ r := Real.rpow_le_rpow (by positivity) hLe hr.le
  have hPow2 : B₂ ≤ (d : ℝ) ^ r := by
    have hLe := Nat.ceil_le.mp (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd))
    calc
      B₂ = (B₂ ^ (1 / r)) ^ r := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
      _ ≤ (d : ℝ) ^ r := Real.rpow_le_rpow (by positivity) hLe hr.le
  have hc₂Rpow : c₂ * (d : ℝ) ^ (-r) ≤ δ := by
    rw [Real.rpow_neg hdPos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hδ).mp (le_trans (le_max_right _ _) hPow1); linarith
  have hc₂RpowGe : 1 ≤ c₂ * (d : ℝ) ^ r := by
    have := (div_le_iff₀ hc₂).mp (le_trans (le_max_right _ _) hPow2); linarith
  have hISub :
      Set.Icc (c₁ - c₂ * (d : ℝ) ^ (-r)) (c₁ + c₂ * (d : ℝ) ^ (-r)) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro w hw
    exact ⟨by linarith [hw.1, hc₁.1, min_le_left (c₁ / 2) ((1 - c₁) / 2)],
      by linarith [hw.2, hc₁.2, min_le_right (c₁ / 2) ((1 - c₁) / 2)]⟩
  refine ⟨hISub, ?_⟩
  have hmGe : (d : ℝ) ^ (2 * r) ≤ (m : ℝ) := Nat.ceil_le.mp hm
  have hmPos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmGe
  have hm1 : 1 ≤ m :=
    Nat.one_le_iff_ne_zero.mpr ((Nat.ceil_pos.mpr (by positivity)).trans_le hm).ne'
  have hWidth : 1 ≤ (c₂ * (d : ℝ) ^ (-r)) * (m : ℝ) := by
    have hRpow : (d : ℝ) ^ (-r) = (d : ℝ) ^ r / (d : ℝ) ^ (2 * r) := by
      rw [← Real.rpow_sub hdPos]; congr 1; ring
    have hRatio : 1 ≤ (m : ℝ) / (d : ℝ) ^ (2 * r) := (one_le_div (by positivity)).mpr hmGe
    have hEq : (c₂ * (d : ℝ) ^ (-r)) * (m : ℝ) =
        (c₂ * (d : ℝ) ^ r) * ((m : ℝ) / (d : ℝ) ^ (2 * r)) := by rw [hRpow]; ring
    rw [hEq]; nlinarith
  have hCore := bernoulli_shtarkov_interval_core hc₁ (by positivity) hISub hm1 hWidth
  have hSqrt : Real.sqrt ((m : ℝ) / (d : ℝ) ^ (2 * r)) =
      Real.sqrt (m : ℝ) * (d : ℝ) ^ (-r) := by
    rw [Real.sqrt_div hmPos.le, show (2 : ℝ) * r = r * 2 by ring,
      Real.rpow_mul hdPos.le, Real.rpow_two, Real.sqrt_sq (by positivity),
      Real.rpow_neg hdPos.le, div_eq_mul_inv]
  calc
    c₂ * (Real.sqrt (2 * Real.pi) / Real.exp 2) * Real.sqrt ((m : ℝ) / (d : ℝ) ^ (2 * r)) =
        ((c₂ * (d : ℝ) ^ (-r)) * (Real.sqrt (2 * Real.pi) / Real.exp 2)) * Real.sqrt (m : ℝ) := by
      rw [hSqrt]; ring
    _ ≤ _ := hCore

/-- Lemma 7 (`\label{lem6}` / `\label{eq:Pf}`, Appendix E lines 1396–1427): for any $r > 0$,
$c_1 \in (0, 1)$, and $c_2 > 0$, there exist $c_0 > 0$ and $d_0 \in \mathbb{N}$ such that for all
$d \ge d_0$ and $m \ge \lceil d^{2r+1} \rceil$, the Bernoulli Shtarkov sum over
$I = [c_1 - c_2 d^{-r}, c_1 + c_2 d^{-r}]$ satisfies
$$\sum_{y \in \{0, 1\}^m} \sup_{w \in I} w^{k(y)} (1 - w)^{m - k(y)} \ge c_0 \sqrt{m / d^{2r}}.$$ -/
theorem lem6_bernoulli_shtarkov_interval_lower {r c₁ c₂ : ℝ} (hr : 0 < r)
    (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : 0 < c₂) :
    ∃ c₀ > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ m ≥ Nat.ceil ((d : ℝ) ^ (2 * r + 1)),
      let I : Set ℝ := Set.Icc (c₁ - c₂ * (d : ℝ) ^ (-r)) (c₁ + c₂ * (d : ℝ) ^ (-r))
      I ⊆ Set.Icc (0 : ℝ) 1 ∧
      c₀ * Real.sqrt ((m : ℝ) / (d : ℝ) ^ (2 * r)) ≤
        ∑ y : Fin m → Bool, ⨆ w : I,
          w.1 ^ (Finset.univ.filter (fun t ↦ y t = true)).card *
            (1 - w.1) ^ (m - (Finset.univ.filter (fun t ↦ y t = true)).card) := by
  obtain ⟨c₀, hc₀, d₀, hAux⟩ := bernoulli_shtarkov_interval_lower_aux hr hc₁ hc₂
  refine ⟨c₀, hc₀, max 1 d₀, fun d hd m hm ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
  have hd0 : d₀ ≤ d := le_trans (le_max_right _ _) hd
  have hm' : Nat.ceil ((d : ℝ) ^ (2 * r)) ≤ m := by
    refine le_trans (Nat.ceil_mono ?_) hm
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hd1) (by linarith)
  exact hAux d hd0 m hm'

/-! ### 2. Generalized Linear Lower Bound (Theorem 5 `\label{th5}`) -/

/-- Unit $\ell_s$ ball $\mathcal{B}_s^d(1) = \{w \in \mathbb{R}^d : \sum_{i=1}^d |w_i|^s \le 1\}$
for $s > 0$. -/
@[expose] def lpUnitBall (d : ℕ) (s : ℝ) : Set (Fin d → ℝ) :=
  {w | ∑ i : Fin d, |w i| ^ s ≤ 1}

lemma lpUnitBall_def (d : ℕ) (s : ℝ) :
    lpUnitBall d s = {w | ∑ i : Fin d, |w i| ^ s ≤ 1} :=
  rfl

/-- Unit $\ell_\infty$ ball $\mathcal{B}_\infty^d(1) = [-1, 1]^d \subset \mathbb{R}^d$. -/
@[expose] def linfUnitBall (d : ℕ) : Set (Fin d → ℝ) :=
  {w | ∀ i : Fin d, w i ∈ Set.Icc (-1 : ℝ) 1}

lemma linfUnitBall_def (d : ℕ) :
    linfUnitBall d = {w | ∀ i : Fin d, w i ∈ Set.Icc (-1 : ℝ) 1} :=
  rfl

private lemma zero_mem_lpUnitBall (d : ℕ) {s : ℝ} (hs : 0 < s) :
    (0 : Fin d → ℝ) ∈ lpUnitBall d s := by
  simp [lpUnitBall, Real.zero_rpow hs.ne']

private lemma single_one_mem_lpUnitBall {d : ℕ} (i : Fin d) {s : ℝ} (hs : 0 < s) :
    Pi.single i (1 : ℝ) ∈ lpUnitBall d s := by
  rw [lpUnitBall_def, Set.mem_ofPred_eq, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji, Real.zero_rpow hs.ne']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma single_one_mem_linfUnitBall {d : ℕ} (i : Fin d) :
    Pi.single i (1 : ℝ) ∈ linfUnitBall d := by
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.single_eq_of_ne hji]

private lemma hypercube_subset_lpUnitBall {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    {w : Fin d → ℝ | ∀ i : Fin d,
      w i ∈ Set.Icc (-((d : ℝ) ^ (-1 / s))) ((d : ℝ) ^ (-1 / s))} ⊆ lpUnitBall d s := by
  intro w hw
  rw [lpUnitBall_def, Set.mem_ofPred_eq]
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hEach : ∀ i : Fin d, |w i| ^ s ≤ (d : ℝ)⁻¹ := by
    intro i
    have hAbs : |w i| ≤ (d : ℝ) ^ (-1 / s) := abs_le.mpr (hw i)
    calc
      |w i| ^ s ≤ ((d : ℝ) ^ (-1 / s)) ^ s :=
        Real.rpow_le_rpow (abs_nonneg _) hAbs hs.le
      _ = (d : ℝ) ^ ((-1 / s) * s) := by
        rw [← Real.rpow_mul hdPos.le]
      _ = (d : ℝ) ^ (-1 : ℝ) := by
        congr 1
        field_simp [hs.ne']
      _ = (d : ℝ)⁻¹ := Real.rpow_neg_one (d : ℝ)
  calc
    ∑ i : Fin d, |w i| ^ s ≤ ∑ _ : Fin d, (d : ℝ)⁻¹ :=
      Finset.sum_le_sum fun i _ ↦ hEach i
    _ = (d : ℝ) * (d : ℝ)⁻¹ := by simp
    _ = 1 := mul_inv_cancel₀ hdPos.ne'

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma prod_iSup_le_iSup_prod {d : ℕ} {S : Type*} [Nonempty S]
    (A : Fin d → S → ℝ) (hNonneg : ∀ i u, 0 ≤ A i u) :
    (∏ i : Fin d, ⨆ u : S, A i u) ≤ ⨆ w : Fin d → S, ∏ i : Fin d, A i (w i) := by
  rcases Nat.eq_zero_or_pos d with rfl | hdNatPos
  · simp
  · by_cases hAllBdd : ∀ i : Fin d, BddAbove (Set.range (A i))
    · have hBddProd : BddAbove (Set.range fun w : Fin d → S ↦ ∏ i : Fin d, A i (w i)) := by
        choose M hM using hAllBdd
        refine ⟨∏ i : Fin d, M i, Set.forall_mem_range.2 fun w ↦ ?_⟩
        exact finset_prod_le_prod Finset.univ
          (fun i _ ↦ hNonneg i (w i)) (fun i _ ↦ hM i ⟨w i, rfl⟩)
      by_cases hAnyZero : ∃ i : Fin d, (⨆ u : S, A i u) = 0
      · obtain ⟨i₀, hi₀⟩ := hAnyZero
        have hProdZero : (∏ i : Fin d, ⨆ u : S, A i u) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
        rw [hProdZero]
        obtain ⟨u₀⟩ := ‹Nonempty S›
        exact le_trans (Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ hNonneg i u₀)
          (le_ciSup hBddProd (fun _ ↦ u₀))
      · push Not at hAnyZero
        have hSupPos : ∀ i : Fin d, 0 < ⨆ u : S, A i u := by
          intro i
          obtain ⟨u₀⟩ := ‹Nonempty S›
          have hGe := le_trans (hNonneg i u₀) (le_ciSup (hAllBdd i) u₀)
          exact lt_of_le_of_ne hGe (Ne.symm (hAnyZero i))
        refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
        by_cases hcPos : c ≤ 0
        · obtain ⟨u₀⟩ := ‹Nonempty S›
          exact le_trans
            (le_trans hcPos (Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ hNonneg i u₀))
            (le_ciSup hBddProd (fun _ ↦ u₀))
        · push Not at hcPos
          let P := ∏ i : Fin d, ⨆ u : S, A i u
          have hPPos : 0 < P := Finset.prod_pos fun i _ ↦ hSupPos i
          let ratio := c / P
          have hRatioPos : 0 < ratio := div_pos hcPos hPPos
          have hRatioLt : ratio < 1 := (div_lt_one hPPos).mpr hc
          let θ := ratio ^ (1 / (d : ℝ))
          have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hdNatPos
          have hθPos : 0 < θ := Real.rpow_pos_of_pos hRatioPos _
          have hθLt : θ < 1 := Real.rpow_lt_one hRatioPos.le hRatioLt (one_div_pos.mpr hdPos)
          have hEx : ∀ i : Fin d, ∃ u : S, θ * (⨆ v : S, A i v) < A i u := by
            intro i
            exact exists_lt_of_lt_ciSup
              (mul_lt_of_lt_one_left (hSupPos i) hθLt)
          choose w hw using hEx
          have hProdGe : c ≤ ∏ i : Fin d, A i (w i) := by
            calc
              c = ratio * P := (div_mul_cancel₀ c hPPos.ne').symm
              _ = θ ^ d * P := by
                dsimp [θ]
                rw [← Real.rpow_natCast, ← Real.rpow_mul hRatioPos.le,
                  one_div_mul_cancel hdPos.ne', Real.rpow_one]
              _ = ∏ i : Fin d, (θ * ⨆ v : S, A i v) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              _ ≤ ∏ i : Fin d, A i (w i) :=
                finset_prod_le_prod Finset.univ
                  (fun i _ ↦ mul_nonneg hθPos.le (hSupPos i).le) (fun i _ ↦ (hw i).le)
          exact le_trans hProdGe (le_ciSup hBddProd w)
    · push Not at hAllBdd
      obtain ⟨i₀, hi₀⟩ := hAllBdd
      have hProdZero : (∏ i : Fin d, ⨆ u : S, A i u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Real.iSup_of_not_bddAbove hi₀)
      rw [hProdZero]
      by_cases hBddProd : BddAbove (Set.range fun w : Fin d → S ↦ ∏ i : Fin d, A i (w i))
      · obtain ⟨u₀⟩ := ‹Nonempty S›
        exact le_trans (Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ hNonneg i u₀)
          (le_ciSup hBddProd (fun _ ↦ u₀))
      · rw [Real.iSup_of_not_bddAbove hBddProd]

private lemma shtarkovSum_block_cube_lower {d m T : ℕ} (_hd : 1 ≤ d) (hm : 1 ≤ m) (hdm : d * m ≤ T)
    {X : Type*} (x₀ : X) (e : Fin d → X) {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    {S : Set ℝ} (hS : S.Nonempty)
    (hCube : ∀ u : Fin d → S, ∃ h ∈ H, (h x₀ = f 0) ∧ ∀ i : Fin d, h (e i) = f (u i).1) :
    (∑ y : Fin m → Bool, ⨆ u : S,
        f u.1 ^ boolTrueCount y * (1 - f u.1) ^ (m - boolTrueCount y)) ^ d ≤
      shtarkovSum T H (fun t : Fin T ↦
        if h : t.1 < d * m then
          e ⟨t.1 / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)⟩
        else x₀) := by
  have hmPos : 0 < m := hm
  let x : Fin T → X := fun t ↦
    if h : t.1 < d * m then
      e ⟨t.1 / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)⟩
    else x₀
  let idxBlk : Fin d → Fin m → Fin T := fun i j ↦
    ⟨i.1 * m + j.1, Nat.lt_of_lt_of_le
      (by
        calc
          i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
          _ = (i.1 + 1) * m := by ring
          _ ≤ d * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)) hdm⟩
  let idxRem : Fin (T - d * m) → Fin T := fun r ↦
    ⟨d * m + r.1, by omega⟩
  have hBlkLt : ∀ (i : Fin d) (j : Fin m), (idxBlk i j).1 < d * m := by
    intro i j
    dsimp [idxBlk]
    calc
      i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * m := by ring
      _ ≤ d * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)
  have hBlkDiv : ∀ (i : Fin d) (j : Fin m), (idxBlk i j).1 / m = i.1 := by
    intro i j
    dsimp [idxBlk]
    rw [Nat.mul_comm i.1 m, Nat.mul_add_div hmPos, Nat.div_eq_of_lt j.2, add_zero]
  have hBlkMod : ∀ (i : Fin d) (j : Fin m), (idxBlk i j).1 % m = j.1 := by
    intro i j
    dsimp [idxBlk]
    rw [Nat.mul_comm i.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have hRemNotLt : ∀ r : Fin (T - d * m), ¬ (idxRem r).1 < d * m := by
    intro r; dsimp [idxRem]; omega
  let eSeq : (Fin T → Bool) ≃ (Fin d → Fin m → Bool) × (Fin (T - d * m) → Bool) :=
    { toFun := fun y ↦ (fun i j ↦ y (idxBlk i j), fun r ↦ y (idxRem r))
      invFun := fun p t ↦
        if h : t.1 < d * m then
          p.1 ⟨t.1 / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)⟩
            ⟨t.1 % m, Nat.mod_lt _ hmPos⟩
        else
          p.2 ⟨t.1 - d * m, Nat.sub_lt_sub_right (le_of_not_gt h) t.2⟩
      left_inv := fun y ↦ by
        ext t
        by_cases h : t.1 < d * m
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp [idxBlk]; rw [Nat.mul_comm (t.1 / m) m]; exact Nat.div_add_mod t.1 m
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp [idxRem]; exact Nat.add_sub_of_le (le_of_not_gt h)
      right_inv := fun p ↦ Prod.ext
        (funext fun i ↦ funext fun j ↦ by
          simp only [hBlkLt i j, ↓reduceDIte]
          have hFst :
              (⟨(idxBlk i j).1 / m,
                Nat.div_lt_of_lt_mul (Nat.mul_comm d m ▸ hBlkLt i j)⟩ : Fin d) = i :=
            Fin.ext (hBlkDiv i j)
          have hSnd : (⟨(idxBlk i j).1 % m, Nat.mod_lt _ hmPos⟩ : Fin m) = j :=
            Fin.ext (hBlkMod i j)
          rw [hFst, hSnd])
        (funext fun r ↦ by
          simp only [hRemNotLt r, ↓reduceDIte]
          refine congrArg p.2 (Fin.ext ?_)
          dsimp [idxRem]; omega) }
  let eIdx : (Fin d × Fin m) ⊕ Fin (T - d * m) ≃ Fin T :=
    { toFun := fun z ↦ match z with | Sum.inl p => idxBlk p.1 p.2 | Sum.inr r => idxRem r
      invFun := fun t ↦
        if ht : t.1 < d * m then
          Sum.inl (⟨t.1 / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)⟩,
            ⟨t.1 % m, Nat.mod_lt _ hmPos⟩)
        else Sum.inr ⟨t.1 - d * m, Nat.sub_lt_sub_right (le_of_not_gt ht) t.2⟩
      left_inv := fun z ↦ by
        cases z with
        | inl p =>
          simp only [hBlkLt p.1 p.2, ↓reduceDIte]
          exact congrArg Sum.inl (Prod.ext (Fin.ext (hBlkDiv p.1 p.2)) (Fin.ext (hBlkMod p.1 p.2)))
        | inr r =>
          simp only [hRemNotLt r, ↓reduceDIte]
          congr 1; ext; dsimp [idxRem]; omega
      right_inv := fun t ↦ by
        by_cases ht : t.1 < d * m
        · simp only [ht, ↓reduceDIte]
          ext; dsimp [idxBlk]; rw [Nat.mul_comm (t.1 / m) m]; exact Nat.div_add_mod t.1 m
        · simp only [ht, ↓reduceDIte]
          ext; dsimp [idxRem]; exact Nat.add_sub_of_le (le_of_not_gt ht) }
  have hExpertFactor : ∀ (u : Fin d → S) (y : Fin T → Bool),
      (∏ r : Fin (T - d * m), bernProb (f 0) ((eSeq y).2 r)) *
        (∏ i : Fin d,
          f (u i).1 ^ boolTrueCount ((eSeq y).1 i) *
            (1 - f (u i).1) ^ (m - boolTrueCount ((eSeq y).1 i))) ≤
      ⨆ h : H, expertProb h.1 x y := by
    intro u y
    obtain ⟨h, hhH, hh0, hhe⟩ := hCube u
    refine le_trans (le_of_eq ?_) (le_ciSup (bddAbove_expertProb hH_bound x y) ⟨h, hhH⟩)
    rw [expertProb_def, seqProb_def]
    have hProdEq :
        (∏ t : Fin T, bernProb (h (x t)) (y t)) =
          (∏ r : Fin (T - d * m), bernProb (h (x (idxRem r))) (y (idxRem r))) *
          (∏ p : Fin d × Fin m, bernProb (h (x (idxBlk p.1 p.2))) (y (idxBlk p.1 p.2))) := by
      rw [← Fintype.prod_equiv eIdx
        (fun z ↦ bernProb (h (x (eIdx z))) (y (eIdx z)))
        (fun t ↦ bernProb (h (x t)) (y t)) (fun _ ↦ rfl),
        Fintype.prod_sum_type, mul_comm]
      rfl
    rw [hProdEq]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [x, hRemNotLt r, hh0, eSeq]
    · rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← prod_bernProb_eq_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hIdx : (⟨(idxBlk i j).1 / m,
          Nat.div_lt_of_lt_mul (Nat.mul_comm d m ▸ hBlkLt i j)⟩ : Fin d) = i :=
        Fin.ext (hBlkDiv i j)
      simp [x, hBlkLt i j, hIdx, hhe i, eSeq]
  have : Nonempty S := hS.to_subtype
  have hSupFactor : ∀ y : Fin T → Bool,
      (∏ r : Fin (T - d * m), bernProb (f 0) ((eSeq y).2 r)) *
        (∏ i : Fin d, ⨆ u : S,
          f u.1 ^ boolTrueCount ((eSeq y).1 i) *
            (1 - f u.1) ^ (m - boolTrueCount ((eSeq y).1 i))) ≤
      ⨆ h : H, expertProb h.1 x y := by
    intro y
    have hRemNonneg : 0 ≤ ∏ r : Fin (T - d * m), bernProb (f 0) ((eSeq y).2 r) :=
      Finset.prod_nonneg fun r _ ↦ bernProb_nonneg (hf 0) _
    have hBlkNonneg : ∀ (i : Fin d) (u : S),
        0 ≤ f u.1 ^ boolTrueCount ((eSeq y).1 i) *
          (1 - f u.1) ^ (m - boolTrueCount ((eSeq y).1 i)) :=
      fun i u ↦ mul_nonneg (pow_nonneg (hf u.1).1 _) (pow_nonneg (by linarith [(hf u.1).2]) _)
    have hProdSup := prod_iSup_le_iSup_prod
      (fun (i : Fin d) (u : S) ↦ f u.1 ^ boolTrueCount ((eSeq y).1 i) *
        (1 - f u.1) ^ (m - boolTrueCount ((eSeq y).1 i))) hBlkNonneg
    calc
      (∏ r : Fin (T - d * m), bernProb (f 0) ((eSeq y).2 r)) *
          (∏ i : Fin d, ⨆ u : S,
            f u.1 ^ boolTrueCount ((eSeq y).1 i) *
              (1 - f u.1) ^ (m - boolTrueCount ((eSeq y).1 i))) ≤
        (∏ r : Fin (T - d * m), bernProb (f 0) ((eSeq y).2 r)) *
          (⨆ u : Fin d → S, ∏ i : Fin d,
            f (u i).1 ^ boolTrueCount ((eSeq y).1 i) *
              (1 - f (u i).1) ^ (m - boolTrueCount ((eSeq y).1 i))) :=
        mul_le_mul_of_nonneg_left hProdSup hRemNonneg
      _ ≤ ⨆ h : H, expertProb h.1 x y := by
        by_cases hRemZero : (∏ r : Fin (T - d * m), bernProb (f 0) ((eSeq y).2 r)) = 0
        · rw [hRemZero, zero_mul]
          exact iSup_expertProb_nonneg hH_bound x y
        · have hRemPos : 0 < ∏ r : Fin (T - d * m), bernProb (f 0) ((eSeq y).2 r) :=
            lt_of_le_of_ne hRemNonneg (Ne.symm hRemZero)
          rw [← le_div_iff₀' hRemPos]
          refine ciSup_le fun u ↦ ?_
          rw [le_div_iff₀' hRemPos]
          exact hExpertFactor u y
  change _ ≤ ∑ y : Fin T → Bool, ⨆ h : H, expertProb h.1 x y
  calc
    (∑ y : Fin m → Bool, ⨆ u : S,
        f u.1 ^ boolTrueCount y * (1 - f u.1) ^ (m - boolTrueCount y)) ^ d =
      ∏ _ : Fin d, ∑ y : Fin m → Bool, ⨆ u : S,
        f u.1 ^ boolTrueCount y * (1 - f u.1) ^ (m - boolTrueCount y) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∑ yBlk : Fin d → Fin m → Bool, ∏ i : Fin d, ⨆ u : S,
          f u.1 ^ boolTrueCount (yBlk i) * (1 - f u.1) ^ (m - boolTrueCount (yBlk i)) :=
      Fintype.prod_sum
        (fun (_ : Fin d) (y : Fin m → Bool) ↦ ⨆ u : S,
          f u.1 ^ boolTrueCount y * (1 - f u.1) ^ (m - boolTrueCount y))
    _ = (∑ yRem : Fin (T - d * m) → Bool, ∏ r : Fin (T - d * m), bernProb (f 0) (yRem r)) *
          (∑ yBlk : Fin d → Fin m → Bool, ∏ i : Fin d, ⨆ u : S,
            f u.1 ^ boolTrueCount (yBlk i) * (1 - f u.1) ^ (m - boolTrueCount (yBlk i))) := by
      have hSumRem :
          (∑ yRem : Fin (T - d * m) → Bool,
            ∏ r : Fin (T - d * m), bernProb (f 0) (yRem r)) = 1 := by
        rw [← Fintype.prod_sum]
        simp
      rw [hSumRem, one_mul]
    _ = ∑ p : (Fin d → Fin m → Bool) × (Fin (T - d * m) → Bool),
          (∏ r : Fin (T - d * m), bernProb (f 0) (p.2 r)) *
          (∏ i : Fin d, ⨆ u : S,
            f u.1 ^ boolTrueCount (p.1 i) * (1 - f u.1) ^ (m - boolTrueCount (p.1 i))) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun yBlk _ ↦ ?_
      rw [Finset.sum_mul]
    _ = ∑ y : Fin T → Bool,
          (∏ r : Fin (T - d * m), bernProb (f 0) ((eSeq y).2 r)) *
          (∏ i : Fin d, ⨆ u : S,
            f u.1 ^ boolTrueCount ((eSeq y).1 i) *
              (1 - f u.1) ^ (m - boolTrueCount ((eSeq y).1 i))) := by
      let F : (Fin d → Fin m → Bool) × (Fin (T - d * m) → Bool) → ℝ := fun p ↦
        (∏ r : Fin (T - d * m), bernProb (f 0) (p.2 r)) *
          (∏ i : Fin d, ⨆ u : S,
            f u.1 ^ boolTrueCount (p.1 i) * (1 - f u.1) ^ (m - boolTrueCount (p.1 i)))
      exact (Fintype.sum_equiv eSeq (fun y ↦ F (eSeq y)) F (fun _ ↦ rfl)).symm
    _ ≤ ∑ y : Fin T → Bool, ⨆ h : H, expertProb h.1 x y :=
      Finset.sum_le_sum fun y _ ↦ hSupFactor y

private lemma generalizedLinear_block_regret_lower {d T : ℕ} (hd : 1 ≤ d)
    {B : Set (Fin d → ℝ)} (hZero : (0 : Fin d → ℝ) ∈ B)
    (hBasis : ∀ i : Fin d, Pi.single i (1 : ℝ) ∈ B)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hCubeSub : {w : Fin d → ℝ | ∀ i : Fin d, w i ∈ Set.Icc (-ε) ε} ⊆ B)
    {f : ℝ → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    {I : Set ℝ} (hINe : I.Nonempty) (hISubImg : I ⊆ f '' Set.Icc (-ε) ε)
    {c₀ scale : ℝ} (hc₀ : 0 < c₀) (hScale : 0 < scale)
    (hm1 : 1 ≤ T / d)
    (hBlockSum : c₀ * Real.sqrt (((T / d : ℕ) : ℝ) / scale) ≤
      ∑ y : Fin (T / d) → Bool, ⨆ w : I,
        w.1 ^ boolTrueCount y * (1 - w.1) ^ (T / d - boolTrueCount y)) :
    let C : ℝ := max 1 (-Real.log (c₀ / Real.sqrt 2))
    (d / 2 : ℝ) * Real.log ((T : ℝ) / ((d : ℝ) * scale)) - C * (d : ℝ) ≤
      seqRegret T {h : (Fin d → ℝ) → ℝ | ∃ w ∈ B,
        h = fun x ↦ @ite _ (x ∈ B) (Classical.propDecidable _) (f (∑ i, w i * x i)) (1 / 2)} := by
  let C : ℝ := max 1 (-Real.log (c₀ / Real.sqrt 2))
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let m := T / d
  have hdm : d * m ≤ T := Nat.mul_div_le T d
  let S : Set ℝ := Set.Icc (-ε) ε
  let H : Set ((Fin d → ℝ) → ℝ) :=
    {h | ∃ w ∈ B,
      h = fun x ↦ @ite _ (x ∈ B) (Classical.propDecidable _) (f (∑ i, w i * x i)) (1 / 2)}
  have hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro h ⟨w, _, rfl⟩ x
    by_cases hx : x ∈ B
    · simp [hx, hf]
    · simp only [hx, ↓reduceIte]
      constructor <;> norm_num
  have hH_ne : H.Nonempty := ⟨_, 0, hZero, rfl⟩
  let x : Fin T → (Fin d → ℝ) := fun t ↦
    if h : t.1 < d * m then
      Pi.single ⟨t.1 / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)⟩ 1
    else 0
  have hShtarkovGe : (c₀ * Real.sqrt ((m : ℝ) / scale)) ^ d ≤ shtarkovSum T H x := by
    have hSNonempty : S.Nonempty := ⟨0, ⟨neg_nonpos.mpr hε, hε⟩⟩
    have hCube : ∀ u : Fin d → S, ∃ h ∈ H,
        (h 0 = f 0) ∧ ∀ i : Fin d, h (Pi.single i 1) = f (u i).1 := by
      intro u
      let w : Fin d → ℝ := fun i ↦ (u i).1
      refine ⟨_, ⟨w, hCubeSub (fun i ↦ (u i).2), rfl⟩, ?_, ?_⟩
      · simp [hZero]
      · intro i
        simp only [hBasis i, ↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [w]
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    have hProd := shtarkovSum_block_cube_lower hd hm1 hdm (0 : Fin d → ℝ)
      (fun i : Fin d ↦ Pi.single i (1 : ℝ)) hH_bound hf hSNonempty hCube
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ d) hProd
    refine le_trans hBlockSum (Finset.sum_le_sum fun y _ ↦ ?_)
    have hBddS : BddAbove (Set.range fun u : S ↦
        f u.1 ^ boolTrueCount y * (1 - f u.1) ^ (m - boolTrueCount y)) := by
      refine ⟨1, Set.forall_mem_range.2 fun u ↦ ?_⟩
      calc
        f u.1 ^ boolTrueCount y * (1 - f u.1) ^ (m - boolTrueCount y) ≤
            1 * (1 - f u.1) ^ (m - boolTrueCount y) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (hf u.1).1 (hf u.1).2)
            (pow_nonneg (by linarith [(hf u.1).2]) _)
        _ ≤ 1 := by
          rw [one_mul]
          exact pow_le_one₀ (by linarith [(hf u.1).2]) (by linarith [(hf u.1).1])
    have : Nonempty I := hINe.to_subtype
    refine ciSup_le fun v ↦ ?_
    obtain ⟨u, huS, huv⟩ := hISubImg v.2
    rw [← huv]
    exact le_ciSup hBddS ⟨u, huS⟩
  have hTLe : (T : ℝ) ≤ 2 * (d : ℝ) * (m : ℝ) := by
    have hLt : T < d * (m + 1) := Nat.lt_mul_div_succ T hd
    have hCast : (T : ℝ) ≤ (d : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hLt.le
    have hmGe1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
    nlinarith
  have hRatioGe : (1 / 2 : ℝ) * ((T : ℝ) / ((d : ℝ) * scale)) ≤ (m : ℝ) / scale := by
    rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hTPos : (0 : ℝ) < T :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos hd hm1) hdm)
  have hBasePos : 0 < (c₀ / Real.sqrt 2) * Real.sqrt ((T : ℝ) / ((d : ℝ) * scale)) := by
    positivity
  have hShtarkovFinal :
      ((c₀ / Real.sqrt 2) * Real.sqrt ((T : ℝ) / ((d : ℝ) * scale))) ^ d ≤
        shtarkovSum T H x := by
    refine le_trans (pow_le_pow_left₀ hBasePos.le ?_ d) hShtarkovGe
    calc
      (c₀ / Real.sqrt 2) * Real.sqrt ((T : ℝ) / ((d : ℝ) * scale)) =
          c₀ * Real.sqrt ((1 / 2 : ℝ) * ((T : ℝ) / ((d : ℝ) * scale))) := by
        rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv, div_eq_mul_inv]
        ring
      _ ≤ c₀ * Real.sqrt ((m : ℝ) / scale) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRatioGe) hc₀.le
  have hLogLe :
      Real.log (((c₀ / Real.sqrt 2) * Real.sqrt ((T : ℝ) / ((d : ℝ) * scale))) ^ d) ≤
        seqRegret T H :=
    le_trans
      (Real.log_le_log (pow_pos hBasePos d) hShtarkovFinal)
      (log_shtarkovSum_le_seqRegret hH_ne hH_bound x)
  have hLogExpand :
      Real.log (((c₀ / Real.sqrt 2) * Real.sqrt ((T : ℝ) / ((d : ℝ) * scale))) ^ d) =
        (d / 2 : ℝ) * Real.log ((T : ℝ) / ((d : ℝ) * scale)) +
          (d : ℝ) * Real.log (c₀ / Real.sqrt 2) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity)]
    ring
  have hMulConst : -C * (d : ℝ) ≤ (d : ℝ) * Real.log (c₀ / Real.sqrt 2) := by
    have hConstLe : -C ≤ Real.log (c₀ / Real.sqrt 2) := by
      linarith [le_max_right (1 : ℝ) (-Real.log (c₀ / Real.sqrt 2))]
    nlinarith
  rw [hLogExpand] at hLogLe
  linarith

/-- Theorem 5 (`\label{th5}` / `\label{eq-th5}`, lines 944–959 & Appendix E lines 1429–1465):
for any $s > 0$ and $f : \mathbb{R} \to [0, 1]$ such that there exist $c_1, c_2 \in (0, 1)$ with
$[c_1 - c_2 d^{-r}, c_1 + c_2 d^{-r}] \subseteq f([-d^{-r}, d^{-r}])$ for every $r > 0$ and all
sufficiently large $d$, the generalized linear class over $\mathcal{B}_s^d(1)$ satisfies
$$r_T^a(\mathcal{H}_f) \ge \frac{d}{2} \log\left(\frac{T}{d^{(s+2)/s}}\right) - C d$$
for all sufficiently large $d$ and all $T \ge d \lceil d^{2/s} \rceil$. -/
theorem th5_generalizedLinear_seqRegret_ge {s : ℝ} (hs : 0 < s)
    {f : ℝ → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (hInterval : ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ r : ℝ, 0 < r → ∃ d₀ : ℕ, ∀ d ≥ d₀,
        Set.Icc (c₁ - c₂ * (d : ℝ) ^ (-r)) (c₁ + c₂ * (d : ℝ) ^ (-r)) ⊆
          f '' Set.Icc (-((d : ℝ) ^ (-r))) ((d : ℝ) ^ (-r))) :
    ∃ C > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ T ≥ d * Nat.ceil ((d : ℝ) ^ (2 / s)),
      (d / 2 : ℝ) * Real.log ((T : ℝ) / (d : ℝ) ^ ((s + 2) / s)) - C * (d : ℝ) ≤
        seqRegret T {h : (Fin d → ℝ) → ℝ | ∃ w ∈ lpUnitBall d s,
          h = fun x ↦ @ite _ (x ∈ lpUnitBall d s) (Classical.propDecidable _)
            (f (∑ i, w i * x i)) (1 / 2)} := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hInt⟩ := hInterval
  have hr : 0 < 1 / s := one_div_pos.mpr hs
  obtain ⟨c₀, hc₀, d₀₁, hLem6⟩ := bernoulli_shtarkov_interval_lower_aux hr hc₁ hc₂.1
  obtain ⟨d₀₂, hIntR⟩ := hInt (1 / s) hr
  let C : ℝ := max 1 (-Real.log (c₀ / Real.sqrt 2))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), max 1 (max d₀₁ d₀₂),
    fun d hd T hT ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd01 : d₀₁ ≤ d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd)
  have hd02 : d₀₂ ≤ d := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd)
  have hmCeil : Nat.ceil ((d : ℝ) ^ (2 * (1 / s))) ≤ T / d := by
    rw [show 2 * (1 / s) = 2 / s by ring]
    exact (Nat.le_div_iff_mul_le hd1).mpr (by simpa [Nat.mul_comm] using hT)
  have hm1 : 1 ≤ T / d := le_trans
    (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne') hmCeil
  obtain ⟨_, hBlockSum⟩ := hLem6 d hd01 (T / d) hmCeil
  let I : Set ℝ := Set.Icc (c₁ - c₂ * (d : ℝ) ^ (-(1 / s))) (c₁ + c₂ * (d : ℝ) ^ (-(1 / s)))
  have hINe : I.Nonempty := ⟨c₁,
    ⟨by have := Real.rpow_pos_of_pos hdPos (-(1 / s)); nlinarith [hc₂.1],
     by have := Real.rpow_pos_of_pos hdPos (-(1 / s)); nlinarith [hc₂.1]⟩⟩
  have hISubImg : I ⊆ f '' Set.Icc (-((d : ℝ) ^ (-1 / s))) ((d : ℝ) ^ (-1 / s)) := by
    simpa [I, neg_div] using hIntR d hd02
  have hPowSplit : (d : ℝ) * (d : ℝ) ^ (2 * (1 / s)) = (d : ℝ) ^ ((s + 2) / s) := by
    have hExp : (s + 2) / s = 1 + 2 * (1 / s) := by field_simp [hs.ne']
    rw [hExp, Real.rpow_add hdPos, Real.rpow_one]
  have hMain := generalizedLinear_block_regret_lower hd1 (zero_mem_lpUnitBall d hs)
    (fun i ↦ single_one_mem_lpUnitBall i hs) (Real.rpow_nonneg hdPos.le _)
    (hypercube_subset_lpUnitBall hd1 hs) hf hINe hISubImg hc₀ (by positivity) hm1 hBlockSum
  dsimp only at hMain
  rw [hPowSplit] at hMain
  exact hMain

/-- Specialization of Theorem 5 to the $\ell_1$ ball ($s = 1$, line 963):
$r_T^a(\mathcal{H}_f) \ge \frac{d}{2} \log(T / d^3) - C d$. -/
theorem th5_l1_ball {f : ℝ → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (hInterval : ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ r : ℝ, 0 < r → ∃ d₀ : ℕ, ∀ d ≥ d₀,
        Set.Icc (c₁ - c₂ * (d : ℝ) ^ (-r)) (c₁ + c₂ * (d : ℝ) ^ (-r)) ⊆
          f '' Set.Icc (-((d : ℝ) ^ (-r))) ((d : ℝ) ^ (-r))) :
    ∃ C > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ T ≥ d * Nat.ceil ((d : ℝ) ^ (2 : ℕ)),
      (d / 2 : ℝ) * Real.log ((T : ℝ) / (d : ℝ) ^ (3 : ℕ)) - C * (d : ℝ) ≤
        seqRegret T {h : (Fin d → ℝ) → ℝ | ∃ w ∈ lpUnitBall d 1,
          h = fun x ↦ @ite _ (x ∈ lpUnitBall d 1) (Classical.propDecidable _)
            (f (∑ i, w i * x i)) (1 / 2)} := by
  obtain ⟨C, hC, d₀, hTh5⟩ := th5_generalizedLinear_seqRegret_ge zero_lt_one hf hInterval
  refine ⟨C, hC, d₀, fun d hd T hT ↦ ?_⟩
  have hT' : d * Nat.ceil ((d : ℝ) ^ ((2 : ℝ) / 1)) ≤ T := by
    simpa [Real.rpow_natCast] using hT
  have hBound := hTh5 d hd T hT'
  have hExp3 : ((1 : ℝ) + 2) / 1 = (3 : ℕ) := by norm_num
  rw [hExp3, Real.rpow_natCast] at hBound
  exact hBound

/-- Specialization of Theorem 5 to the $\ell_2$ ball ($s = 2$, line 965):
$r_T^a(\mathcal{H}_f) \ge \frac{d}{2} \log(T / d^2) - C d$. -/
theorem th5_l2_ball {f : ℝ → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (hInterval : ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ r : ℝ, 0 < r → ∃ d₀ : ℕ, ∀ d ≥ d₀,
        Set.Icc (c₁ - c₂ * (d : ℝ) ^ (-r)) (c₁ + c₂ * (d : ℝ) ^ (-r)) ⊆
          f '' Set.Icc (-((d : ℝ) ^ (-r))) ((d : ℝ) ^ (-r))) :
    ∃ C > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ T ≥ d * d,
      (d / 2 : ℝ) * Real.log ((T : ℝ) / (d : ℝ) ^ (2 : ℕ)) - C * (d : ℝ) ≤
        seqRegret T {h : (Fin d → ℝ) → ℝ | ∃ w ∈ lpUnitBall d 2,
          h = fun x ↦ @ite _ (x ∈ lpUnitBall d 2) (Classical.propDecidable _)
            (f (∑ i, w i * x i)) (1 / 2)} := by
  obtain ⟨C, hC, d₀, hTh5⟩ := th5_generalizedLinear_seqRegret_ge (by norm_num : (0 : ℝ) < 2) hf
    hInterval
  refine ⟨C, hC, d₀, fun d hd T hT ↦ ?_⟩
  have hT' : d * Nat.ceil ((d : ℝ) ^ ((2 : ℝ) / 2)) ≤ T := by
    have hDiv : (2 : ℝ) / 2 = 1 := by norm_num
    rw [hDiv, Real.rpow_one, Nat.ceil_natCast]
    exact hT
  have hBound := hTh5 d hd T hT'
  have hExp2 : ((2 : ℝ) + 2) / 2 = (2 : ℕ) := by norm_num
  rw [hExp2, Real.rpow_natCast] at hBound
  exact hBound

private lemma bernoulli_shtarkov_fixed_interval_lower {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hc₂ : 0 < c₂) (hISub : Set.Icc (c₁ - c₂) (c₁ + c₂) ⊆ Set.Icc (0 : ℝ) 1) :
    ∃ c₀ > 0, ∀ m : ℕ, 1 ≤ m →
      let I : Set ℝ := Set.Icc (c₁ - c₂) (c₁ + c₂)
      c₀ * Real.sqrt (m : ℝ) ≤
        ∑ y : Fin m → Bool, ⨆ w : I,
          w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) := by
  let M₀ := max 2 (Nat.ceil (1 / c₂))
  let cStirl := c₂ * (Real.sqrt (2 * Real.pi) / Real.exp 2)
  let c₀ := min cStirl (1 / Real.sqrt (M₀ : ℝ))
  have hM₀Pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  refine ⟨c₀, lt_min (by positivity) (by positivity), fun m hm ↦ ?_⟩
  let I : Set ℝ := Set.Icc (c₁ - c₂) (c₁ + c₂)
  have hw0 : c₁ ∈ I := ⟨by linarith, by linarith⟩
  have hBdd : ∀ y : Fin m → Bool, BddAbove (Set.range fun w : I ↦
      w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y)) := by
    intro y
    refine ⟨1, Set.forall_mem_range.2 fun w ↦ ?_⟩
    have hw01 := hISub w.2
    calc
      w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) ≤
          1 * (1 - w.1) ^ (m - boolTrueCount y) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hw01.1 hw01.2)
          (pow_nonneg (by linarith [hw01.2]) _)
      _ ≤ 1 := by
        rw [one_mul]
        exact pow_le_one₀ (by linarith [hw01.2]) (by linarith [hw01.1])
  by_cases hmLarge : M₀ ≤ m
  · have hCeil : 1 / c₂ ≤ (M₀ : ℝ) := Nat.ceil_le.mp (le_max_right _ _)
    have hc₂M₀ : 1 ≤ c₂ * (M₀ : ℝ) := by
      have := (div_le_iff₀ hc₂).mp hCeil
      linarith
    have hMLe : (M₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmLarge
    have hWidth : 1 ≤ c₂ * (m : ℝ) := by nlinarith
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
      (bernoulli_shtarkov_interval_core hc₁ hc₂ hISub hm hWidth)
  · push Not at hmLarge
    have hSqrtLe : Real.sqrt (m : ℝ) ≤ Real.sqrt (M₀ : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hmLarge.le)
    have hOneGe : c₀ * Real.sqrt (m : ℝ) ≤ 1 := by
      calc
        c₀ * Real.sqrt (m : ℝ) ≤ (1 / Real.sqrt (M₀ : ℝ)) * Real.sqrt (M₀ : ℝ) :=
          mul_le_mul (min_le_right _ _) hSqrtLe (Real.sqrt_nonneg _) (by positivity)
        _ = 1 := one_div_mul_cancel (Real.sqrt_ne_zero'.mpr hM₀Pos)
    calc
      c₀ * Real.sqrt (m : ℝ) ≤ 1 := hOneGe
      _ = ∑ y : Fin m → Bool, (∏ t : Fin m, bernProb c₁ (y t)) := by
        have := sum_expertProb (fun _ : Unit ↦ c₁) (fun _ : Fin m ↦ ())
        simpa [expertProb_def, seqProb_def] using this.symm
      _ = ∑ y : Fin m → Bool, c₁ ^ boolTrueCount y * (1 - c₁) ^ (m - boolTrueCount y) := by
        refine Finset.sum_congr rfl fun y _ ↦ prod_bernProb_eq_pow c₁ y
      _ ≤ ∑ y : Fin m → Bool, ⨆ w : I,
            w.1 ^ boolTrueCount y * (1 - w.1) ^ (m - boolTrueCount y) :=
        Finset.sum_le_sum fun y _ ↦ le_ciSup (hBdd y) (⟨c₁, hw0⟩ : I)

/-- Specialization of Theorem 5 to the $\ell_\infty$ ball ($s = \infty$, line 967):
$r_T^a(\mathcal{H}_f) \ge \frac{d}{2} \log(T / d) - C d$ for all $T \ge d$. -/
theorem th5_linf_ball {f : ℝ → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (hInterval : ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ r : ℝ, 0 < r → ∃ d₀ : ℕ, ∀ d ≥ d₀,
        Set.Icc (c₁ - c₂ * (d : ℝ) ^ (-r)) (c₁ + c₂ * (d : ℝ) ^ (-r)) ⊆
          f '' Set.Icc (-((d : ℝ) ^ (-r))) ((d : ℝ) ^ (-r))) :
    ∃ C > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ T ≥ d,
      (d / 2 : ℝ) * Real.log ((T : ℝ) / (d : ℝ)) - C * (d : ℝ) ≤
        seqRegret T {h : (Fin d → ℝ) → ℝ | ∃ w ∈ linfUnitBall d,
          h = fun x ↦ @ite _ (x ∈ linfUnitBall d) (Classical.propDecidable _)
            (f (∑ i, w i * x i)) (1 / 2)} := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hInt⟩ := hInterval
  obtain ⟨d₀Fixed, hIntOne⟩ := hInt 1 zero_lt_one
  let dFix := max 1 d₀Fixed
  have hdFixPos : (0 : ℝ) < dFix := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_max_left _ _))
  let c₂' : ℝ := c₂ * (dFix : ℝ) ^ (-1 : ℝ)
  have hc₂' : 0 < c₂' := mul_pos hc₂.1 (Real.rpow_pos_of_pos hdFixPos _)
  let δ := min (c₁ / 2) ((1 - c₁) / 2)
  have hδ : 0 < δ := lt_min (half_pos hc₁.1) (half_pos (sub_pos.mpr hc₁.2))
  let c₂'' : ℝ := min c₂' δ
  have hc₂'' : 0 < c₂'' := lt_min hc₂' hδ
  have hSubOne : Set.Icc (c₁ - c₂'') (c₁ + c₂'') ⊆ f '' Set.Icc (-1 : ℝ) 1 := by
    intro v hv
    have hv' : v ∈ Set.Icc (c₁ - c₂ * (dFix : ℝ) ^ (-(1 : ℝ)))
        (c₁ + c₂ * (dFix : ℝ) ^ (-(1 : ℝ))) :=
      ⟨by linarith [hv.1, min_le_left c₂' δ], by linarith [hv.2, min_le_left c₂' δ]⟩
    obtain ⟨u, hu, huv⟩ := hIntOne dFix (le_max_right _ _) hv'
    have hPow : (dFix : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (le_max_left _ _))
    exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, huv⟩
  have hISub01 : Set.Icc (c₁ - c₂'') (c₁ + c₂'') ⊆ Set.Icc (0 : ℝ) 1 := by
    intro w hw
    exact ⟨by linarith [hw.1, hc₁.1, min_le_right c₂' δ, min_le_left (c₁ / 2) ((1 - c₁) / 2)],
      by linarith [hw.2, hc₁.2, min_le_right c₂' δ, min_le_right (c₁ / 2) ((1 - c₁) / 2)]⟩
  obtain ⟨c₀, hc₀, hFixed⟩ := bernoulli_shtarkov_fixed_interval_lower hc₁ hc₂'' hISub01
  let C : ℝ := max 1 (-Real.log (c₀ / Real.sqrt 2))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), 1, fun d hd T hT ↦ ?_⟩
  have hm1 : 1 ≤ T / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hT)
  have hZeroMem : (0 : Fin d → ℝ) ∈ linfUnitBall d := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hINe : (Set.Icc (c₁ - c₂'') (c₁ + c₂'')).Nonempty := ⟨c₁, ⟨by linarith, by linarith⟩⟩
  have hMain := generalizedLinear_block_regret_lower hd hZeroMem single_one_mem_linfUnitBall
    zero_le_one (fun _ hw ↦ hw) hf hINe hSubOne hc₀ zero_lt_one hm1
    (by simpa using hFixed (T / d) hm1)
  simpa [C] using hMain

/-- Sufficient derivative condition for Theorem 5 (line 969): if $f$ is continuous in a
neighborhood of $0$, differentiable at $0$ with $f(0) \in (0, 1)$, and $f'(0) \neq 0$, then the
interval-image hypothesis of Theorem 5 holds with $c_1 = f(0)$. -/
theorem th5_of_deriv_ne_zero {f : ℝ → ℝ} (hcont : ∀ᶠ x in nhds (0 : ℝ), ContinuousAt f x)
    (hdiff : DifferentiableAt ℝ f 0) (hf0 : f 0 ∈ Set.Ioo (0 : ℝ) 1)
    (hderiv : deriv f 0 ≠ 0) :
    ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ r : ℝ, 0 < r → ∃ d₀ : ℕ, ∀ d ≥ d₀,
        Set.Icc (c₁ - c₂ * (d : ℝ) ^ (-r)) (c₁ + c₂ * (d : ℝ) ^ (-r)) ⊆
          f '' Set.Icc (-((d : ℝ) ^ (-r))) ((d : ℝ) ^ (-r)) := by
  let a := deriv f 0
  have haPos : 0 < |a| := abs_pos.mpr hderiv
  have hLinear : ∀ᶠ x in nhds (0 : ℝ), ‖f x - f 0 - x • a‖ ≤ (|a| / 2) * ‖x‖ := by
    simpa [a] using hdiff.hasDerivAt.isLittleO.bound (half_pos haPos)
  obtain ⟨δ, hδPos, hBall⟩ := Metric.eventually_nhds_iff.mp (hcont.and hLinear)
  let c₂ : ℝ := min (1 / 2) (min (f 0 / 2) (min ((1 - f 0) / 2) (|a| / 2)))
  have hc₂Pos : 0 < c₂ :=
    lt_min (by norm_num) (lt_min (half_pos hf0.1) (lt_min (half_pos (sub_pos.mpr hf0.2))
      (half_pos haPos)))
  have hc₂Lt : c₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨f 0, hf0, c₂, ⟨hc₂Pos, hc₂Lt⟩, fun r hr ↦ ?_⟩
  let B := max 1 ((2 / δ) ^ (1 / r))
  refine ⟨max 1 (Nat.ceil B), fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  let ε : ℝ := (d : ℝ) ^ (-r)
  have hεPos : 0 < ε := by positivity
  have hεLe : ε ≤ δ / 2 := by
    have hGe : (2 / δ) ^ (1 / r) ≤ (d : ℝ) :=
      le_trans (le_max_right _ _) (Nat.ceil_le.mp (le_trans (le_max_right _ _) hd))
    have hPow : 2 / δ ≤ (d : ℝ) ^ r := by
      calc
        2 / δ = ((2 / δ) ^ (1 / r)) ^ r := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
        _ ≤ (d : ℝ) ^ r := Real.rpow_le_rpow (by positivity) hGe hr.le
    dsimp [ε]
    rw [Real.rpow_neg hdPos.le, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ hδPos).mp hPow
    linarith
  have hContOn : ContinuousOn f (Set.Icc (-ε) ε) := by
    intro x hx
    have hxAbs : |x| ≤ ε := abs_le.mpr hx
    have hDist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      linarith
    exact (hBall hDist).1.continuousWithinAt
  have hApproxPos : ‖f ε - f 0 - ε • a‖ ≤ (|a| / 2) * |ε| := by
    have hDist : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hεPos]
      linarith
    simpa [Real.norm_eq_abs] using (hBall hDist).2
  have hApproxNeg : ‖f (-ε) - f 0 - (-ε) • a‖ ≤ (|a| / 2) * |(-ε)| := by
    have hDist : dist (-ε) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hεPos]
      linarith
    simpa [Real.norm_eq_abs] using (hBall hDist).2
  rw [Real.norm_eq_abs, smul_eq_mul, abs_of_pos hεPos, abs_le] at hApproxPos
  rw [Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos hεPos, abs_le] at hApproxNeg
  have hc₂Le : c₂ ≤ |a| / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  by_cases haSign : 0 < a
  · have hAbsA : |a| = a := abs_of_pos haSign
    rw [hAbsA] at hApproxPos hApproxNeg hc₂Le
    have hMul : c₂ * ε ≤ (a / 2) * ε := mul_le_mul_of_nonneg_right hc₂Le hεPos.le
    exact Set.Subset.trans
      (Set.Icc_subset_Icc (by linarith [hApproxNeg.2]) (by linarith [hApproxPos.1]))
      (intermediate_value_Icc (by linarith) hContOn)
  · have haNeg : a < 0 := lt_of_le_of_ne (le_of_not_gt haSign) hderiv
    have hAbsA : |a| = -a := abs_of_neg haNeg
    rw [hAbsA] at hApproxPos hApproxNeg hc₂Le
    have hMul : c₂ * ε ≤ (-a / 2) * ε := mul_le_mul_of_nonneg_right hc₂Le hεPos.le
    exact Set.Subset.trans
      (Set.Icc_subset_Icc (by linarith [hApproxPos.2]) (by linarith [hApproxNeg.1]))
      (intermediate_value_Icc' (by linarith) hContOn)

/-- Logistic function verification for Theorem 5 (lines 961–962): for
$f(x) = (1 + e^{-x})^{-1}$, the interval-image condition holds with explicit constants
$c_1 = \frac{1}{2}$ and $c_2 = \frac{1}{5}$. -/
theorem logisticScalar_satisfies_th5_interval :
    let f : ℝ → ℝ := fun z ↦ (1 + Real.exp (-z))⁻¹
    ∀ r : ℝ, 0 < r → ∃ d₀ : ℕ, ∀ d ≥ d₀,
      Set.Icc ((1 / 2 : ℝ) - (1 / 5 : ℝ) * (d : ℝ) ^ (-r))
        ((1 / 2 : ℝ) + (1 / 5 : ℝ) * (d : ℝ) ^ (-r)) ⊆
        f '' Set.Icc (-((d : ℝ) ^ (-r))) ((d : ℝ) ^ (-r)) := by
  intro f r hr
  refine ⟨max 1 (Nat.ceil ((2 : ℝ) ^ (1 / r))), fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  let ε : ℝ := (d : ℝ) ^ (-r)
  have hεPos : 0 < ε := by positivity
  have hεLe : ε ≤ 1 / 2 := by
    have hGe : (2 : ℝ) ^ (1 / r) ≤ (d : ℝ) :=
      Nat.ceil_le.mp (le_trans (le_max_right _ _) hd)
    have hPow : (2 : ℝ) ≤ (d : ℝ) ^ r := by
      calc
        (2 : ℝ) = ((2 : ℝ) ^ (1 / r)) ^ r := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
        _ ≤ (d : ℝ) ^ r := Real.rpow_le_rpow (by positivity) hGe hr.le
    dsimp [ε]
    rw [Real.rpow_neg hdPos.le, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hExpGe : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  have hRatio : 5 + 2 * ε ≤ Real.exp ε * (5 - 2 * ε) := by
    have h1 : 5 + 2 * ε ≤ (1 + ε) * (5 - 2 * ε) := by nlinarith
    have h2 : (1 + ε) * (5 - 2 * ε) ≤ Real.exp ε * (5 - 2 * ε) :=
      mul_le_mul_of_nonneg_right hExpGe (by linarith)
    exact le_trans h1 h2
  have hLower : f (-ε) ≤ (1 / 2 : ℝ) - (1 / 5 : ℝ) * ε := by
    dsimp [f]
    rw [neg_neg, inv_le_comm₀ (by positivity) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hUpper : (1 / 2 : ℝ) + (1 / 5 : ℝ) * ε ≤ f ε := by
    dsimp [f]
    have hExpPos : 0 < Real.exp ε := Real.exp_pos ε
    have hMul : ((1 / 2 : ℝ) + (1 / 5 : ℝ) * ε) * (1 + Real.exp (-ε)) * Real.exp ε ≤
        1 * Real.exp ε := by
      have hId : ((1 / 2 : ℝ) + (1 / 5 : ℝ) * ε) * (1 + Real.exp (-ε)) * Real.exp ε =
          ((1 / 2 : ℝ) + (1 / 5 : ℝ) * ε) * (Real.exp ε + 1) := by
        rw [Real.exp_neg]
        field_simp [hExpPos.ne']
      rw [hId]
      linarith
    have hMul1 : ((1 / 2 : ℝ) + (1 / 5 : ℝ) * ε) * (1 + Real.exp (-ε)) ≤ 1 :=
      le_of_mul_le_mul_right hMul hExpPos
    have hDenPos : 0 < 1 + Real.exp (-ε) := by positivity
    have hProd : ((1 / 2 : ℝ) + (1 / 5 : ℝ) * ε) * (1 + Real.exp (-ε)) ≤
        (1 + Real.exp (-ε))⁻¹ * (1 + Real.exp (-ε)) := by
      rw [inv_mul_cancel₀ hDenPos.ne']
      exact hMul1
    exact le_of_mul_le_mul_right hProd hDenPos
  have hCont : Continuous f := by
    dsimp [f]
    refine Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp continuous_neg)) ?_
    intro x
    linarith [Real.exp_pos (-x)]
  exact Set.Subset.trans
    (Set.Icc_subset_Icc hLower hUpper)
    (intermediate_value_Icc (by linarith) hCont.continuousOn)

/-- Concrete logistic regression lower bound on $\mathcal{B}_2^d(1)$ (Theorem 5 & lines
961–966): for $f(x) = (1 + e^{-x})^{-1}$ over the unit $\ell_2$ ball, there exist $C > 0$ and
$d_0 \in \mathbb{N}$ such that $r_T^a(\mathcal{H}_f) \ge \frac{d}{2} \log(T / d^2) - C d$ for
all $d \ge d_0$ and $T \ge d^2$. -/
theorem th5_logistic_l2_ball :
    ∃ C > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ T ≥ d * d,
      (d / 2 : ℝ) * Real.log ((T : ℝ) / (d : ℝ) ^ (2 : ℕ)) - C * (d : ℝ) ≤
        seqRegret T {h : (Fin d → ℝ) → ℝ | ∃ w ∈ lpUnitBall d 2,
          h = fun x ↦ @ite _ (x ∈ lpUnitBall d 2) (Classical.propDecidable _)
            ((1 + Real.exp (-(∑ i, w i * x i)))⁻¹) (1 / 2)} :=
  th5_l2_ball
    (fun z ↦ ⟨(inv_pos.mpr (by linarith [Real.exp_pos (-z)])).le,
      (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-z)]))⟩)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 5, ⟨by norm_num, by norm_num⟩,
      logisticScalar_satisfies_th5_interval⟩

end Papers.arxiv_2205_03728

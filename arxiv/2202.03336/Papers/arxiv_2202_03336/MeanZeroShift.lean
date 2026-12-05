module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sinan Ozkan, İbrahim Adalar, "Inverse
   nodal problems for Sturm-Liouville equation with nonlocal boundary conditions",
   arXiv:2202.03336, https://arxiv.org/abs/2202.03336, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126904. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03336.EigenfnAsymp

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Potential Shift Invariance and Mean-Zero Reduction (`arXiv:2202.03336`)

This module formalizes the mean-zero potential shift invariance used throughout Section 3 of
`main.tex` (`arXiv:2202.03336`): shifting the potential `q` by a
constant `c` (in particular `c = ∫₀¹ q`) translates `eigenvalSeq` by `-c` eventually while
preserving `eigenfn`, `IsNodalZeroSeq`, and `nodalZeroSeq` eventually.

## Main declarations

* `Papers.arxiv_2202_03336.meanZeroPot`: mean-zero shifted potential `x ↦ q x - ∫₀¹ q`.
* `Papers.arxiv_2202_03336.sturmFundSol_potSub`, `Papers.arxiv_2202_03336.charFun_potSub`,
  `Papers.arxiv_2202_03336.eigenfn_potSub`: exact invariance of fundamental solutions,
  characteristic function, and eigenfunctions under `q ↦ q - c`, `λ ↦ λ - c`.
* `Papers.arxiv_2202_03336.eigenvalSeq_potSub_eventually`: eventual translation
  `λ_n(q - c) = λ_n(q) - c`.
* `Papers.arxiv_2202_03336.nodalZeroSeq_potSub_eventually`,
  `Papers.arxiv_2202_03336.nodalZeroSeq_meanZeroPot_eventually`: eventual equality of interior
  nodal zero sequences under constant potential shifts.

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), Section 3 (`lines 443–446`:
  reduction to `∫₀¹ q(x) dx = 0`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2202_03336

/-! ### Mean-Zero Shift Invariance -/

section MeanZeroShift

/-- Mean-zero shifted potential `x ↦ q x - ∫ t in 0..1, q t`. -/
def meanZeroPot (q : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ q x - ∫ t in (0 : ℝ)..1, q t

/-- Definitional unfolding of `meanZeroPot`. -/
theorem meanZeroPot_def (q : ℝ → ℝ) :
    meanZeroPot q = fun x ↦ q x - ∫ t in (0 : ℝ)..1, q t := by
  rfl

/-- Evaluation formula for `meanZeroPot`. -/
@[simp, grind =]
theorem meanZeroPot_apply (q : ℝ → ℝ) (x : ℝ) :
    meanZeroPot q x = q x - ∫ t in (0 : ℝ)..1, q t := by
  rfl

/-- Continuity of `meanZeroPot q` on `[0, 1]`. -/
theorem continuousOn_meanZeroPot {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ContinuousOn (meanZeroPot q) (Icc 0 1) :=
  hq.sub continuousOn_const

/-- `ContDiffOn ℝ 1` regularity of `meanZeroPot q` on `[0, 1]`. -/
theorem contDiffOn_meanZeroPot {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) :
    ContDiffOn ℝ 1 (meanZeroPot q) (Icc 0 1) :=
  hq.sub contDiffOn_const

/-- `meanZeroPot q` has integral `0` over `[0, 1]`. -/
theorem integral_meanZeroPot {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, meanZeroPot q t = 0 := by
  have hint : IntervalIntegrable q MeasureTheory.volume 0 1 :=
    (hq.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [meanZeroPot_def, intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, sub_self]

/-- Half-integral of `meanZeroPot q`: `Q₀(x) = Q(x) - (1 / 2) * (∫₀¹ q) * x`. -/
theorem sturmHalfInt_meanZeroPot {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ODE.sturmHalfInt (meanZeroPot q) x =
      ODE.sturmHalfInt q x - (1 / 2) * (∫ s in (0 : ℝ)..1, q s) * x := by
  rw [ODE.sturmHalfInt_def, ODE.sturmHalfInt_def, meanZeroPot_def]
  have hint : IntervalIntegrable q MeasureTheory.volume 0 x :=
    (hq.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

private lemma isSturmEqOn_potSub {q : ℝ → ℝ} (c : ℝ) (lam : ℂ) {y y' : ℝ → ℂ}
    (hy : IsSturmEqOn q lam y y') :
    IsSturmEqOn (fun t ↦ q t - c) (lam - (c : ℂ)) y y' := by
  refine ⟨hy.1, fun x hx ↦ (hy.2 x hx).congr_deriv ?_⟩
  push_cast; ring

/-- Shifting `q` by constant `c` and `lam` by `c` preserves `ODE.sturmCos`, `ODE.sturmCosDeriv`,
`ODE.sturmSin`, and `ODE.sturmSinDeriv` on `[0, 1]`. -/
theorem sturmFundSol_potSub {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (c : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (lam : ℂ) :
    ODE.sturmCos (fun t ↦ q t - c) x (lam - (c : ℂ)) = ODE.sturmCos q x lam ∧
      ODE.sturmCosDeriv (fun t ↦ q t - c) x (lam - (c : ℂ)) = ODE.sturmCosDeriv q x lam ∧
      ODE.sturmSin (fun t ↦ q t - c) x (lam - (c : ℂ)) = ODE.sturmSin q x lam ∧
      ODE.sturmSinDeriv (fun t ↦ q t - c) x (lam - (c : ℂ)) = ODE.sturmSinDeriv q x lam := by
  have hqc : ContinuousOn (fun t ↦ q t - c) (Icc 0 1) := hq.sub continuousOn_const
  have hcEq := isSturmEqOn_potSub c lam (isSturmEqOn_sturmCos hq lam)
  have hsEq := isSturmEqOn_potSub c lam (isSturmEqOn_sturmSin hq lam)
  have hc1 := ODE.eq_sturmCos_add_sturmSin_of_hasDerivWithinAt hqc hcEq.1 hcEq.2 hx
  have hc2 := ODE.eq_sturmCosDeriv_add_sturmSinDeriv_of_hasDerivWithinAt hqc hcEq.1 hcEq.2 hx
  have hs1 := ODE.eq_sturmCos_add_sturmSin_of_hasDerivWithinAt hqc hsEq.1 hsEq.2 hx
  have hs2 := ODE.eq_sturmCosDeriv_add_sturmSinDeriv_of_hasDerivWithinAt hqc hsEq.1 hsEq.2 hx
  simp only [ODE.sturmCos_zero, ODE.sturmCosDeriv_zero, ODE.sturmSin_zero,
    ODE.sturmSinDeriv_zero, one_mul, zero_mul, add_zero, zero_add] at hc1 hc2 hs1 hs2
  exact ⟨hc1.symm, hc2.symm, hs1.symm, hs2.symm⟩

/-- Characteristic function invariance under constant potential shift `q ↦ q - c`, `λ ↦ λ - c`. -/
theorem charFun_potSub {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (c : ℝ)
    (h H : WithTop ℝ) (γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℝ}
    (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) (lam : ℂ) :
    charFun (fun t ↦ q t - c) h H γ₀ γ₁ ξ₀ ξ₁ (lam - (c : ℂ)) =
      charFun q h H γ₀ γ₁ ξ₀ ξ₁ lam := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have f1 := sturmFundSol_potSub hq c h1 lam
  have fξ₀ := sturmFundSol_potSub hq c hξ₀ lam
  have fξ₁ := sturmFundSol_potSub hq c hξ₁ lam
  induction h using WithTop.recTopCoe <;> induction H using WithTop.recTopCoe
  · rw [charFun_def, charFun_def]
    change bdryLeft ⊤ γ₀ ξ₀ _ _ * bdryRight ⊤ γ₁ ξ₁ _ _ -
        bdryLeft ⊤ γ₀ ξ₀ _ _ * bdryRight ⊤ γ₁ ξ₁ _ _ =
      bdryLeft ⊤ γ₀ ξ₀ _ _ * bdryRight ⊤ γ₁ ξ₁ _ _ -
        bdryLeft ⊤ γ₀ ξ₀ _ _ * bdryRight ⊤ γ₁ ξ₁ _ _
    simp only [bdryLeft_top, bdryLeftDirichlet_apply, bdryRight_top, bdryRightDirichlet_apply,
      ODE.sturmCos_zero, ODE.sturmSin_zero, zero_mul, f1.2.2.1]
  · simp [charFun_top_coe, f1.2.2.2, f1.2.2.1, fξ₁.2.2.1]
  · simp [charFun_coe_top, fξ₀.1, fξ₀.2.2.1, f1.1, f1.2.2.1]
  · simp [charFun_coe_coe, f1.1, f1.2.1, f1.2.2.1, f1.2.2.2,
      fξ₀.1, fξ₀.2.2.1, fξ₁.1, fξ₁.2.2.1]

/-- Eigenfunction invariance under constant potential shift `q ↦ q - c`, `λ ↦ λ - c`. -/
theorem eigenfn_potSub {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) (c : ℝ)
    (h : WithTop ℝ) (γ₀ : ℝ) {ξ₀ x : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (lam : ℂ) :
    eigenfn (fun t ↦ q t - c) h γ₀ ξ₀ x (lam - (c : ℂ)) = eigenfn q h γ₀ ξ₀ x lam := by
  have fx := sturmFundSol_potSub hq c hx lam
  have fξ₀ := sturmFundSol_potSub hq c hξ₀ lam
  induction h using WithTop.recTopCoe
  · simp [eigenfn_top, fx.2.2.1]
  · simp [eigenfn_coe, fx.1, fx.2.2.1, fξ₀.1, fξ₀.2.2.1]

private lemma exists_abs_lemma1Kappa_le (q : ℝ → ℝ) (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤)
    (γ₀ γ₁ ξ₀ ξ₁ : ℝ) :
    ∃ M ≥ (0 : ℝ), ∀ n : ℕ, |lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n| ≤ M := by
  induction h using WithTop.recTopCoe with
  | top =>
    induction H using WithTop.recTopCoe with
    | top => exact absurd hCase (by simp)
    | coe H₀ =>
      exact ⟨|H₀ + ODE.sturmHalfInt q 1| + |γ₁|, by positivity,
        fun n ↦ by simpa using abs_kappaCaseTwo_le q H₀ γ₁ ξ₁ n⟩
  | coe h₀ =>
    induction H using WithTop.recTopCoe with
    | top =>
      exact ⟨|ODE.sturmHalfInt q 1 - h₀| + |γ₀|, by positivity,
        fun n ↦ by simpa using abs_kappaCaseThree_le q h₀ γ₀ ξ₀ n⟩
    | coe H₀ =>
      exact ⟨|ODE.sturmHalfInt q 1 + H₀ - h₀| + |γ₁| + |γ₀|, by positivity,
        fun n ↦ by simpa using abs_kappaCaseOne_le q h₀ H₀ γ₀ γ₁ ξ₀ ξ₁ n⟩

private lemma nat_mul_pi_le_lemma1BaseFreq {h H : WithTop ℝ} (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (n : ℕ) :
    (n : ℝ) * π ≤ lemma1BaseFreq h H n := by
  induction h using WithTop.recTopCoe with
  | top =>
    induction H using WithTop.recTopCoe with
    | top => exact absurd hCase (by simp)
    | coe H₀ => simp only [lemma1BaseFreq_top_coe]; nlinarith [Real.pi_pos]
  | coe h₀ =>
    induction H using WithTop.recTopCoe with
    | top => simp only [lemma1BaseFreq_coe_top]; nlinarith [Real.pi_pos]
    | coe H₀ => simp only [lemma1BaseFreq_coe_coe]; exact le_rfl

private lemma eventually_eigenFreq_sub_baseFreq_lt {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n - lemma1BaseFreq h H n| < ε ∧
        (n : ℝ) ≤ eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n := by
  obtain ⟨N₁, C₁, hC₁, hL1⟩ := lemma1 hq h H hCase γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨M, hM, hκ⟩ := exists_abs_lemma1Kappa_le q h H hCase γ₀ γ₁ ξ₀ ξ₁
  let N_cut : ℕ := max 1 (Nat.ceil ((M / π + C₁ + 1) / min ε (1 / 4)))
  refine (eventually_ge_atTop (max N₁ N_cut)).mono fun n hn ↦ ?_
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hnc : N_cut ≤ n := (le_max_right _ _).trans hn
  have hn_1 : 1 ≤ n := (le_max_left 1 _).trans hnc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_1
  have hmin_pos : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hceil : (M / π + C₁ + 1) / min ε (1 / 4) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hnc)
  have hb_ge : (n : ℝ) * π ≤ lemma1BaseFreq h H n := nat_mul_pi_le_lemma1BaseFreq hCase n
  have hb_pos : 0 < lemma1BaseFreq h H n := lt_of_lt_of_le (mul_pos hn_pos Real.pi_pos) hb_ge
  have h1 : |lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n / lemma1BaseFreq h H n| ≤ (M / π) / (n : ℝ) := by
    rw [abs_div, abs_of_pos hb_pos]
    exact (div_le_div₀ hM (hκ n) (mul_pos hn_pos Real.pi_pos) hb_ge).trans_eq (by ring)
  have h2 : |eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n -
      (lemma1BaseFreq h H n + lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n / lemma1BaseFreq h H n)| ≤
      C₁ / (n : ℝ) :=
    (hL1 n hn1).2.2.2.2.trans (div_le_div_of_nonneg_left hC₁ hn_pos (by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn_1; nlinarith))
  have htri := abs_add_le
    (eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n -
      (lemma1BaseFreq h H n + lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n / lemma1BaseFreq h H n))
    (lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n / lemma1BaseFreq h H n)
  have heq : eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n - lemma1BaseFreq h H n =
      (eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n -
        (lemma1BaseFreq h H n + lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n / lemma1BaseFreq h H n)) +
      lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n / lemma1BaseFreq h H n := by ring
  have hdiff : |eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n - lemma1BaseFreq h H n| < min ε (1 / 4) := by
    rw [heq]
    calc |(_ + _)| ≤ C₁ / (n : ℝ) + (M / π) / (n : ℝ) := htri.trans (add_le_add h2 h1)
      _ = (M / π + C₁) / (n : ℝ) := by ring
      _ < min ε (1 / 4) := by
          rw [div_lt_iff₀ hn_pos]
          have hmul := (div_le_iff₀ hmin_pos).1 hceil
          linarith
  have hbn : 2 * (n : ℝ) ≤ lemma1BaseFreq h H n := by nlinarith [Real.two_le_pi, hb_ge]
  have hge_n : (n : ℝ) ≤ eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n := by
    have hlow : lemma1BaseFreq h H n - min ε (1 / 4) < eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n := by
      linarith [(abs_lt.1 hdiff).1]
    have h14 : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn_1
    linarith
  exact ⟨lt_of_lt_of_le hdiff (min_le_left _ _), hge_n⟩

private lemma exists_unique_root_near_baseFreq {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ w ∈ ball ((lemma1BaseFreq h H n : ℝ) : ℂ) (1 / 4),
        charFun q h H γ₀ γ₁ ξ₀ ξ₁ (w ^ 2) = 0 →
          w = (eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n : ℂ) := by
  have hqc := hq.continuousOn
  let Δ := charFun q h H γ₀ γ₁ ξ₀ ξ₁
  have hΔ : AnalyticOnNhd ℂ Δ univ := analyticOnNhd_charFun hqc _ _ _ _ _ _
  have hconj : ∀ z : ℂ, Δ (star z) = star (Δ z) := charFun_conj hqc _ _ _ _ _ _
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1 hq h H hCase γ₀ γ₁ hξ₀ hξ₁
  have hbase := eventually_eigenFreq_sub_baseFreq_lt hq h H hCase γ₀ γ₁ hξ₀ hξ₁
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hloc_ex : ∃ N₂ : ℕ, ∀ n ≥ N₂,
      ∃ k : ℝ, k ∈ Ioo (lemma1BaseFreq h H n - 1 / 4) (lemma1BaseFreq h H n + 1 / 4) ∧
        Δ ((k : ℂ) ^ 2) = 0 ∧
        (∀ w ∈ ball ((lemma1BaseFreq h H n : ℝ) : ℂ) (1 / 4), Δ (w ^ 2) = 0 → w = (k : ℂ)) := by
    induction h using WithTop.recTopCoe with
    | top =>
      induction H using WithTop.recTopCoe with
      | top => exact absurd hCase (by simp)
      | coe H₀ =>
        obtain ⟨K₀, hK₀, hcoarse⟩ := charFun_top_coe_sub_cos_le hq H₀ γ₀ γ₁ ξ₀ hξ₁
        obtain ⟨N₂, _, hloc⟩ :=
          exists_unique_real_root_sq_near_cos hΔ hconj hK₀ hcoarse (ε := 1 / 4) (by norm_num) le_rfl
        exact ⟨N₂, fun n hn ↦ let ⟨k, hk, h0, hu, _⟩ := hloc n hn; ⟨k, hk, h0, hu⟩⟩
    | coe h₀ =>
      induction H using WithTop.recTopCoe with
      | top =>
        obtain ⟨K₀, hK₀, hcoarse⟩ := charFun_coe_top_add_cos_le hq h₀ γ₀ γ₁ hξ₀ ξ₁
        obtain ⟨N₂, _, hloc⟩ := exists_unique_real_root_sq_near_neg_cos
          hΔ hconj hK₀ hcoarse (ε := 1 / 4) (by norm_num) le_rfl
        exact ⟨N₂, fun n hn ↦ let ⟨k, hk, h0, hu, _⟩ := hloc n hn; ⟨k, hk, h0, hu⟩⟩
      | coe H₀ =>
        obtain ⟨_, _, hcoarse⟩ := charFun_coe_coe_sub_mul_sin_le hq h₀ H₀ γ₀ γ₁ hξ₀ hξ₁
        obtain ⟨N₂, _, hloc⟩ :=
          exists_unique_real_root_sq_near_sin hΔ hconj hcoarse (ε := 1 / 4) (by norm_num) le_rfl
        exact ⟨N₂, fun n hn ↦ let ⟨k, hk, h0, hu, _⟩ := hloc n hn; ⟨k, hk, h0, hu⟩⟩
  obtain ⟨N₂, hloc2⟩ := hloc_ex
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hbase
  refine ⟨max N₁ (max N₂ N₃), fun n hn w hw hΔw ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn3 : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨k, _, _, huniq⟩ := hloc2 n hn2
  have hfreq_ball : (eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n : ℂ) ∈
      ball ((lemma1BaseFreq h H n : ℝ) : ℂ) (1 / 4) := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hN₃ n hn3).1
  have hfreq_zero : Δ ((eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n : ℂ) ^ 2) = 0 := by
    rw [← (hL1 n hn1).2.1]
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by rw [(hL1 n hn1).2.2.2.1]; omega)
  exact (huniq w hw hΔw).trans (huniq _ hfreq_ball hfreq_zero).symm

/-- Shifting `q` by constant `c` translates `eigenvalSeq` by `-(c : ℂ)` eventually. -/
theorem eigenvalSeq_potSub_eventually {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (c : ℝ)
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      eigenvalSeq (fun t ↦ q t - c) h H γ₀ γ₁ ξ₀ ξ₁ n =
        eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n - (c : ℂ) := by
  have hqc_cont : ContDiffOn ℝ 1 (fun t ↦ q t - c) (Icc 0 1) := hq.sub contDiffOn_const
  obtain ⟨N₁, _, _, hk1⟩ := lemma1 hq h H hCase γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨N₂, _, _, hk2⟩ := lemma1 hqc_cont h H hCase γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨N₃, hloc⟩ := exists_unique_root_near_baseFreq hqc_cont h H hCase γ₀ γ₁ hξ₀ hξ₁
  have hbase := eventually_eigenFreq_sub_baseFreq_lt hq h H hCase γ₀ γ₁ hξ₀ hξ₁
    (by norm_num : (0 : ℝ) < 1 / 8)
  let N_c : ℕ := Nat.ceil (8 * |c| + 2)
  filter_upwards [hbase, eventually_ge_atTop N₁, eventually_ge_atTop N₂,
    eventually_ge_atTop N₃, eventually_ge_atTop N_c] with n ⟨hdiff, hn_le_k⟩ hn1 hn2 hn3 hn_c
  let k_n := eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n
  have hL1 := hk1 n hn1
  have hL2 := hk2 n hn2
  have hceil : 8 * |c| + 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hn_c)
  have hn_pos : (0 : ℝ) < n := by linarith [abs_nonneg c]
  have hk_pos : 0 < k_n := hL1.1
  have hc_lt : |c| < k_n ^ 2 := by
    have h1 : |c| + 1 ≤ k_n := by linarith [abs_nonneg c]
    nlinarith [sq_nonneg k_n]
  have hsq_pos : 0 < k_n ^ 2 - c := by linarith [(abs_lt.1 hc_lt).2]
  let w : ℝ := Real.sqrt (k_n ^ 2 - c)
  have hw_pos : 0 < w := Real.sqrt_pos.2 hsq_pos
  have hw_sq : w ^ 2 = k_n ^ 2 - c := Real.sq_sqrt hsq_pos.le
  have hwk_diff : |w - k_n| < 1 / 8 := by
    have hid : w - k_n = (-c) / (w + k_n) := by
      rw [eq_div_iff (add_pos hw_pos hk_pos).ne']
      nlinarith [hw_sq]
    rw [hid, abs_div, abs_neg, abs_of_pos (add_pos hw_pos hk_pos),
      div_lt_iff₀ (add_pos hw_pos hk_pos)]
    have h8 : 8 * |c| < k_n := by linarith
    linarith
  have hw_ball : (w : ℂ) ∈ ball ((lemma1BaseFreq h H n : ℝ) : ℂ) (1 / 4) := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have htri := abs_add_le (w - k_n) (k_n - lemma1BaseFreq h H n)
    have hid : w - lemma1BaseFreq h H n = (w - k_n) + (k_n - lemma1BaseFreq h H n) := by ring
    rw [hid]
    linarith
  have hw_c_sq : (w : ℂ) ^ 2 = eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n - (c : ℂ) := by
    rw [← Complex.ofReal_pow, hw_sq, Complex.ofReal_sub, Complex.ofReal_pow, ← hL1.2.1]
  have hΔq0 : charFun q h H γ₀ γ₁ ξ₀ ξ₁ (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n) = 0 :=
    apply_eq_zero_of_analyticOrderNatAt_ne_zero (by rw [hL1.2.2.2.1]; omega)
  have hΔqc0 : charFun (fun t ↦ q t - c) h H γ₀ γ₁ ξ₀ ξ₁ ((w : ℂ) ^ 2) = 0 := by
    rw [hw_c_sq, charFun_potSub hq.continuousOn c h H γ₀ γ₁ hξ₀ hξ₁, hΔq0]
  have hw_eq := hloc n hn3 w hw_ball hΔqc0
  rw [hL2.2.1, ← hw_eq, hw_c_sq]

/-- Shifting `q` by constant `c` preserves `eigenfn` at `eigenvalSeq` on `[0, 1]` eventually. -/
theorem eigenfn_potSub_eventually {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (c : ℝ)
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      eigenfn (fun t ↦ q t - c) h γ₀ ξ₀ x
          (eigenvalSeq (fun t ↦ q t - c) h H γ₀ γ₁ ξ₀ ξ₁ n) =
        eigenfn q h γ₀ ξ₀ x (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n) := by
  filter_upwards [eigenvalSeq_potSub_eventually hq c h H hCase γ₀ γ₁ hξ₀ hξ₁] with n hn x hx
  rw [hn, eigenfn_potSub hq.continuousOn c h γ₀ hξ₀ hx]

/-- Shifting `q` by constant `c` preserves `nodalZeroSeq` eventually. -/
theorem nodalZeroSeq_potSub_eventually {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (c : ℝ)
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      nodalZeroSeq (fun t ↦ q t - c) h H γ₀ γ₁ ξ₀ ξ₁ n =
        nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n := by
  filter_upwards [eigenfn_potSub_eventually hq c h H hCase γ₀ γ₁ hξ₀ hξ₁] with n hn
  have hpred : (fun x : Fin n → ℝ ↦
      IsNodalZeroSeq (fun t ↦ q t - c) h H γ₀ γ₁ ξ₀ ξ₁ n x) =
      fun x : Fin n → ℝ ↦ IsNodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n x := by
    ext x
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun y hy ↦ ?_))
    rw [hn y (Ioo_subset_Icc_self hy)]
  by_cases hex : ∃ x : Fin n → ℝ, IsNodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n x
  · obtain ⟨x, hx⟩ := hex
    have hx' : IsNodalZeroSeq (fun t ↦ q t - c) h H γ₀ γ₁ ξ₀ ξ₁ n x := by
      simpa only [hpred] using hx
    exact (nodalZeroSeq_eq_of_isNodalZeroSeq hx').symm.trans (nodalZeroSeq_eq_of_isNodalZeroSeq hx)
  · have hex' : ¬ ∃ x : Fin n → ℝ,
        IsNodalZeroSeq (fun t ↦ q t - c) h H γ₀ γ₁ ξ₀ ξ₁ n x := by
      rwa [hpred]
    rw [nodalZeroSeq_def, nodalZeroSeq_def,
      (@dite_eq_right_iff _ _ (Classical.propDecidable _) _ _).2 (fun h ↦ absurd h hex'),
      (@dite_eq_right_iff _ _ (Classical.propDecidable _) _ _).2 (fun h ↦ absurd h hex)]

/-- Replacing `q` by `meanZeroPot q` preserves `nodalZeroSeq` eventually. -/
theorem nodalZeroSeq_meanZeroPot_eventually {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      nodalZeroSeq (meanZeroPot q) h H γ₀ γ₁ ξ₀ ξ₁ n =
        nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n := by
  simpa only [meanZeroPot_def] using
    nodalZeroSeq_potSub_eventually hq (∫ t in (0 : ℝ)..1, q t) h H hCase γ₀ γ₁ hξ₀ hξ₁

end MeanZeroShift

end Papers.arxiv_2202_03336

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, "A Robust Version of
   Hegedűs's Lemma, with Applications", arXiv:2202.04982, https://arxiv.org/abs/2202.04982, DOI:
   https://doi.org/10.46298/theoretics.23.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04982.MainLemma

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Application to the `δ`-Coin Problem (`arXiv:2202.04982`, §4.1)

Formalizes Section 4.1 (`sec:cp`) of Srikanth Srinivasan, *"A Robust Version of Hegedűs's Lemma,
with Applications"* (`arXiv:2202.04982`, TheoretiCS 2 (2023)), solely under standard Lean axioms.

## Main definitions

* `bernoulliProb`: the `μ_α^N`-probability `Pr_{x ~ μ_α^N}[g(x) = 1]`.
* `SolvesCoinProblem` (`def:coinproblem`, `main.tex:852–861`): solving the `δ`-coin problem with
  error `ε`.
* `PolyComputes` and `PolySolvesCoinProblem`: exact and non-vanishing polynomial computation of the
  `δ`-coin problem.

## Main results

* `theorem_coin_problem_nonvanish` (`thm:coinproblem`, `main.tex:869–894`): the
  `Ω_p((1 / δ) log(1 / ε))` degree lower bound for general non-vanishing polynomials in the
  small-error regime.
* `theorem_coin_problem` (`thm:coinproblem`, `main.tex:869–872`): tight `Ω_p((1 / δ) log(1 / ε))`
  degree lower bound for all `δ ∈ (0, 1 / 2]` and `ε ∈ (0, 1 / 3]`.
* `theorem_coin_problem_nonvacuous`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2202_04982

open Finset Real MvPolynomial Cslib Cslib.BitString PaperLib PaperLib.BooleanCube
  PaperLib.Probability
open scoped BigOperators

/-! ### Section 4.1: Tight degree lower bounds for the `δ`-coin problem -/

/-- The `μ_α^N`-probability `Pr_{x ~ μ_α^N}[g(x) = 1]` under the `α`-biased product distribution
on `{0, 1}^N` (`def:coinproblem`, `main.tex:854`). -/
noncomputable def bernoulliProb {N : ℕ} (α : ℝ) (g : BooleanFunction N) : ℝ :=
  bernoulliAverage α (fun x : BitString N ↦ if g x then (1 : ℝ) else 0)

/-- **Definition 4.1 (`def:coinproblem`, `main.tex:852–861`, the `δ`-coin problem)**: a Boolean
function `g : {0, 1}^N → {0, 1}` solves the `δ`-coin problem with error `ε` if
`Pr_{x ~ μ_{1/2 - δ}^N}[g(x) = 1] ≤ ε` and `Pr_{x ~ μ_{1/2}^N}[g(x) = 1] ≥ 1 - ε`. -/
def SolvesCoinProblem {N : ℕ} (δ ε : ℝ) (g : BooleanFunction N) : Prop :=
  bernoulliProb (1 / 2 - δ) g ≤ ε ∧ 1 - ε ≤ bernoulliProb (1 / 2) g

/-- A polynomial `P ∈ F[x₁, …, x_N]` computes `g : {0, 1}^N → {0, 1}` on the Boolean cube if
`P(x) = g(x) ∈ {0, 1}` for every `x ∈ {0, 1}^N`. -/
def PolyComputes {R : Type*} [CommRing R] {N : ℕ} (P : MvPolynomial (Fin N) R)
    (g : BooleanFunction N) : Prop :=
  ∀ x : BitString N, evalBitString P x = if g x then 1 else 0

/-- Non-vanishing formulation of solving the `δ`-coin problem (`main.tex:879–880`):
`Pr_{x ~ μ_{1/2 - δ}^N}[P(x) ≠ 0] ≤ ε` and `Pr_{x ~ μ_{1/2}^N}[P(x) ≠ 0] ≥ 1 - ε`. -/
def PolySolvesCoinProblem {R : Type*} [CommRing R] {N : ℕ} (δ ε : ℝ)
    (P : MvPolynomial (Fin N) R) : Prop := by
  classical
  exact SolvesCoinProblem δ ε (fun x ↦ decide (evalBitString P x ≠ 0))

theorem PolyComputes.polySolvesCoinProblem {F : Type*} [Field F] {N : ℕ} {δ ε : ℝ}
    {P : MvPolynomial (Fin N) F} {g : BooleanFunction N}
    (hP : PolyComputes P g) (hg : SolvesCoinProblem δ ε g) :
    PolySolvesCoinProblem δ ε P := by
  classical
  have heq : (fun x : BitString N ↦ decide (evalBitString P x ≠ 0)) = g := by
    funext x; rw [hP x]; cases g x <;> simp
  unfold PolySolvesCoinProblem; convert hg using 1

private lemma bernoulliWeight_nonneg {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (x : BitString N) : 0 ≤ bernoulliWeight α x := by
  unfold bernoulliWeight
  exact Finset.prod_nonneg fun i _ ↦ by cases x i <;> simp <;> linarith

private lemma sum_bernoulliWeight {N : ℕ} (α : ℝ) :
    ∑ x : BitString N, bernoulliWeight α x = 1 := by
  unfold bernoulliWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) ↦ if b then α else 1 - α)]
  simp

private lemma bernoulliProb_nonneg {N : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (g : BooleanFunction N) : 0 ≤ bernoulliProb α g :=
  sum_nonneg fun x _ ↦ mul_nonneg (bernoulliWeight_nonneg h0 h1 x)
    (by dsimp only; split_ifs <;> norm_num)

private lemma bernoulliProb_not {N : ℕ} (α : ℝ) (g : BooleanFunction N) :
    bernoulliProb α (fun x ↦ !g x) = 1 - bernoulliProb α g := by
  have hsum : bernoulliProb α (fun x ↦ !g x) + bernoulliProb α g = 1 := by
    unfold bernoulliProb bernoulliAverage
    rw [← sum_add_distrib]
    calc
      ∑ x : BitString N, (bernoulliWeight α x * (if !g x then 1 else 0) +
          bernoulliWeight α x * (if g x then 1 else 0))
        = ∑ x : BitString N, bernoulliWeight α x :=
          sum_congr rfl fun x _ ↦ by cases g x <;> simp
      _ = 1 := sum_bernoulliWeight α
  linarith

/-- Independent Bernoulli XOR convolution: if `x ~ μ_γ^N` and `y ~ μ_β^N` independently, then
`x ⊕ y ~ μ_{β + γ (1 - 2 β)}^N` (`main.tex:887–891`). -/
private lemma bernoulliAverage_xor {N : ℕ} (β γ : ℝ) (h : BitString N → ℝ) :
    bernoulliAverage β (fun y ↦ bernoulliAverage γ (fun x ↦ h (fun i ↦ xor (x i) (y i)))) =
      bernoulliAverage (β + γ * (1 - 2 * β)) h := by
  unfold bernoulliAverage
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  have hbij : ∀ y : BitString N,
      ∑ x : BitString N, bernoulliWeight β y * bernoulliWeight γ x *
          h (fun i ↦ xor (x i) (y i)) =
        ∑ z : BitString N, bernoulliWeight β y *
          bernoulliWeight γ (fun i ↦ xor (z i) (y i)) * h z := by
    intro y
    refine Fintype.sum_equiv (Function.Involutive.toPerm (fun x i ↦ xor (x i) (y i))
      (fun x ↦ by funext i; dsimp only; cases x i <;> cases y i <;> rfl)) _ _ fun x ↦ by
        congr 3; funext i
        change x i = xor (xor (x i) (y i)) (y i)
        cases x i <;> cases y i <;> rfl
  rw [sum_comm, sum_congr rfl fun y _ ↦ hbij y, sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← sum_mul]
  congr 1
  unfold bernoulliWeight
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin N) (b : Bool) ↦
    (if b then β else 1 - β) * (if xor (z i) b then γ else 1 - γ))]
  refine prod_congr rfl fun i _ ↦ ?_
  cases z i <;> simp <;> ring

/-- Uniform coordinate sampling from `{0, 1}^n_w` simulates `μ_{w / n}^N` (`main.tex:877–881`). -/
private lemma avg_sample_eq_bernoulliAverage {N n w : ℕ} (hn : 1 ≤ n)
    {a : BitString n} (ha : weight a = w) (h : BitString N → ℝ) :
    (∑ σ : Fin N → Fin n, h (a ∘ σ)) / ((n : ℝ) ^ N) =
      bernoulliAverage ((w : ℝ) / n) h := by
  classical
  change (∑ σ : Fin N → Fin n, h (fun j ↦ a (σ j))) / ((n : ℝ) ^ N) = _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (#(univ.filter (fun i : Fin n ↦ a i = true)) : ℝ) = (w : ℝ) := by exact_mod_cast ha
  have h0 : (#(univ.filter (fun i : Fin n ↦ a i = false)) : ℝ) = (n : ℝ) - (w : ℝ) := by
    have hp := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i ↦ a i = true)
    have hcomp : univ.filter (fun i : Fin n ↦ ¬(a i = true)) =
        univ.filter (fun i : Fin n ↦ a i = false) := by ext i; cases a i <;> simp
    rw [hcomp, card_univ, Fintype.card_fin] at hp
    have hpr : ((#(filter (fun i : Fin n ↦ a i = true) univ) : ℝ)) +
        ((#(filter (fun i : Fin n ↦ a i = false) univ) : ℝ)) = (n : ℝ) := by exact_mod_cast hp
    linarith
  unfold bernoulliAverage
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin N → Fin n)))
    (t := (univ : Finset (BitString N))) (g := fun σ j ↦ a (σ j))
    (fun _ _ ↦ mem_univ _), Finset.sum_div]
  refine sum_congr rfl fun z _ ↦ ?_
  have hcongr : ∑ σ ∈ univ.filter (fun σ : Fin N → Fin n ↦ (fun j ↦ a (σ j)) = z),
      h (fun j ↦ a (σ j)) =
      (#(univ.filter (fun σ : Fin N → Fin n ↦ ∀ j, a (σ j) = z j)) : ℝ) * h z := by
    have hf : univ.filter (fun σ : Fin N → Fin n ↦ (fun j ↦ a (σ j)) = z) =
        univ.filter (fun σ : Fin N → Fin n ↦ ∀ j, a (σ j) = z j) := by
      ext σ; simp [funext_iff]
    calc
      ∑ σ ∈ univ.filter (fun σ : Fin N → Fin n ↦ (fun j ↦ a (σ j)) = z), h (fun j ↦ a (σ j))
        = ∑ _σ ∈ univ.filter (fun σ : Fin N → Fin n ↦ (fun j ↦ a (σ j)) = z), h z :=
          sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.mp hσ).2]
      _ = (#(univ.filter (fun σ : Fin N → Fin n ↦ ∀ j, a (σ j) = z j)) : ℝ) * h z := by
          simp [hf]
  rw [hcongr, mul_div_right_comm]
  congr 1
  have hfib : (#(univ.filter (fun σ : Fin N → Fin n ↦ ∀ j, a (σ j) = z j)) : ℝ) =
      ∏ j : Fin N, (#(univ.filter (fun i : Fin n ↦ a i = z j)) : ℝ) := by
    have hpi : univ.filter (fun σ : Fin N → Fin n ↦ ∀ j, a (σ j) = z j) =
        Fintype.piFinset (fun j : Fin N ↦ univ.filter (fun i : Fin n ↦ a i = z j)) := by
      ext σ; simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
  rw [hfib, show (n : ℝ) ^ N = ∏ _j : Fin N, (n : ℝ) by simp, ← prod_div_distrib]
  unfold bernoulliWeight
  refine prod_congr rfl fun j _ ↦ ?_
  cases z j
  · simp [h0, one_sub_div (ne_of_gt hn_pos)]
  · simp [h1]

/-- Coordinate-sampling transfer from `{0, 1}^N` under `(μ_{1/2 - 1/k}^N, μ_{1/2}^N)` to the
adjacent-prime-power layers `(n / 2 - q, n / 2)` of `{0, 1}^n`, followed by `lemma_special_case`. -/
private lemma coin_problem_sample_step {F : Type*} [Field F] [DecidableEq F] {p : ℕ}
    (hp : p.Prime) [CharP F p]
    {N m a : ℕ} (hm_ge : 20 * p ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε_hi : ε ≤ Real.exp (-300 * (p : ℝ)))
    (hlogε₂_200p : 200 * (p : ℝ) ≤ Real.log (1 / (8 * ε)))
    (ha_lo : (p : ℝ) ^ a ≤ (((2 * m : ℕ) : ℝ) / 2) * Real.log (1 / (8 * ε)))
    (hpa_gt : (((2 * m : ℕ) : ℝ) / 2) * Real.log (1 / (8 * ε)) / (p : ℝ) < (p : ℝ) ^ a)
    {R : MvPolynomial (Fin N) F}
    (hu₀ : bernoulliProb (1 / 2 - 1 / ((2 * m : ℕ) : ℝ))
      (fun x ↦ decide (evalBitString R x ≠ 0)) ≤ 2 * ε)
    (hw₀ : bernoulliProb (1 / 2)
      (fun x ↦ !decide (evalBitString R x ≠ 0)) ≤ 2 * ε) :
    ((p ^ a : ℕ) : ℝ) / 25 ≤ (R.totalDegree : ℝ) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hm1 : 1 ≤ m := by have := hp.pos; omega
  set k := 2 * m
  have hk_ge : 40 * p ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ' : ℝ := 1 / (k : ℝ)
  set ε₂ := 8 * ε
  set M : ℝ := ((k : ℝ) / 2) * Real.log (1 / ε₂)
  set q := p ^ a
  have hq_r : (q : ℝ) = (p : ℝ) ^ a := by dsimp only [q]; push_cast; rfl
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero a hp.ne_zero)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set n := k * q
  have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) (pow_pos hp.pos a)
  have hn_half : n / 2 = m * q := by
    dsimp [n, k]; rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  have hn_sub : n / 2 - q = (m - 1) * q := by rw [hn_half, Nat.sub_mul, one_mul]
  have hwn1 : ((n / 2 : ℕ) : ℝ) / (n : ℝ) = 1 / 2 := by
    rw [hn_half]; dsimp only [n, k]; push_cast; field_simp
  have hwn0 : ((n / 2 - q : ℕ) : ℝ) / (n : ℝ) = 1 / 2 - δ' := by
    rw [hn_sub]; dsimp only [n, k, δ']
    rw [Nat.cast_mul, Nat.cast_sub hm1]; push_cast; field_simp
  let Ω := Fin N → Fin n
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hcardΩ : (Fintype.card Ω : ℝ) = (n : ℝ) ^ N := by simp [Ω]
  have havg0 : (∑ σ : Ω, layerNonzeroProb (n / 2 - q) (rename σ R)) / (Fintype.card Ω : ℝ) ≤
      2 * ε := by
    have hch : (0 : ℝ) < (n.choose (n / 2 - q) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpt : ∀ x ∈ weightLayer n (n / 2 - q),
        (∑ σ : Ω, (if evalBitString (rename σ R) x ≠ 0 then (1 : ℝ) else 0)) / ((n : ℝ) ^ N) =
          bernoulliProb (1 / 2 - δ') (fun z ↦ decide (evalBitString R z ≠ 0)) := by
      intro x hx
      simp only [evalBitString_rename]
      have hs := avg_sample_eq_bernoulliAverage (N := N) hn_pos (mem_weightLayer.mp hx)
        (fun z ↦ if evalBitString R z ≠ 0 then (1 : ℝ) else 0)
      rw [hs, hwn0]; unfold bernoulliProb bernoulliAverage
      exact sum_congr rfl fun z _ ↦ by simp
    calc (∑ σ : Ω, layerNonzeroProb (n / 2 - q) (rename σ R)) / (Fintype.card Ω : ℝ)
        = (∑ x ∈ weightLayer n (n / 2 - q),
            (∑ σ : Ω, (if evalBitString (rename σ R) x ≠ 0 then (1 : ℝ) else 0)) /
              ((n : ℝ) ^ N)) / (n.choose (n / 2 - q) : ℝ) := by
            rw [hcardΩ]; simp_rw [layerNonzeroProb_eq_sum]
            rw [← Finset.sum_div, div_div, mul_comm (n.choose _ : ℝ), ← div_div, ← Finset.sum_div]
            congr 2; exact sum_comm
      _ = _ := by
          rw [sum_congr rfl hpt, sum_const, card_weightLayer, nsmul_eq_mul,
            mul_div_cancel_left₀ _ (ne_of_gt hch)]
      _ ≤ 2 * ε := hu₀
  have havg1 : (∑ σ : Ω, (1 - layerNonzeroProb (n / 2) (rename σ R))) / (Fintype.card Ω : ℝ) ≤
      2 * ε := by
    have hch : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have hpt : ∀ x ∈ weightLayer n (n / 2),
        (∑ σ : Ω, (if evalBitString (rename σ R) x = 0 then (1 : ℝ) else 0)) / ((n : ℝ) ^ N) =
          bernoulliProb (1 / 2) (fun z ↦ !decide (evalBitString R z ≠ 0)) := by
      intro x hx
      simp only [evalBitString_rename]
      have hs := avg_sample_eq_bernoulliAverage (N := N) hn_pos (mem_weightLayer.mp hx)
        (fun z ↦ if evalBitString R z = 0 then (1 : ℝ) else 0)
      rw [hs, hwn1]; unfold bernoulliProb bernoulliAverage
      exact sum_congr rfl fun z _ ↦ by by_cases hz : evalBitString R z = 0 <;> simp [hz]
    have h1sub : ∀ σ : Ω, 1 - layerNonzeroProb (n / 2) (rename σ R) =
        (∑ x ∈ weightLayer n (n / 2),
          (if evalBitString (rename σ R) x = 0 then (1 : ℝ) else 0)) / (n.choose (n / 2) : ℝ) :=
      fun σ ↦ one_sub_layerNonzeroProb_eq_sum (Nat.div_le_self n 2) (rename σ R)
    calc (∑ σ : Ω, (1 - layerNonzeroProb (n / 2) (rename σ R))) / (Fintype.card Ω : ℝ)
        = (∑ x ∈ weightLayer n (n / 2),
            (∑ σ : Ω, (if evalBitString (rename σ R) x = 0 then (1 : ℝ) else 0)) /
              ((n : ℝ) ^ N)) / (n.choose (n / 2) : ℝ) := by
            simp only [h1sub, hcardΩ]
            rw [← Finset.sum_div, div_div, mul_comm (n.choose _ : ℝ), ← div_div, sum_comm,
              Finset.sum_div]
      _ = _ := by
          rw [sum_congr rfl hpt, sum_const, card_weightLayer, nsmul_eq_mul,
            mul_div_cancel_left₀ _ (ne_of_gt hch)]
      _ ≤ 2 * ε := hw₀
  obtain ⟨σ₀, hσ₀_0, hσ₀_1⟩ := exists_of_avg_le_two
    (fun σ : Ω ↦ layerNonzeroProb_nonneg (n / 2 - q) (rename σ R))
    (fun σ : Ω ↦ sub_nonneg.mpr (layerNonzeroProb_le_one (Nat.div_le_self n 2) (rename σ R)))
    havg0 havg1
  set Q := rename σ₀ R
  set ℓ : ℝ := (q : ℝ) / (k : ℝ)
  have hM_ge : 100 * (p : ℝ) * (k : ℝ) ≤ M := by
    dsimp only [M]
    have h0 := mul_le_mul_of_nonneg_left hlogε₂_200p (half_pos hk_pos).le
    linarith only [h0]
  have hℓ_lo : 100 ≤ ℓ := by
    rw [le_div_iff₀ hk_pos, hq_r]
    have h1 : 100 * (k : ℝ) ≤ M / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith only [hM_ge])
    linarith only [h1, hpa_gt]
  have hℓ_hi : ℓ ≤ (1 / 2) * Real.log (1 / ε₂) := by
    rw [div_le_iff₀ hk_pos, hq_r]; exact ha_lo.trans_eq (by dsimp only [M]; ring)
  have hq_sqrt : (q : ℝ) = Real.sqrt ((n : ℝ) * ℓ) := by
    have : (n : ℝ) * ℓ = (q : ℝ) ^ 2 := by dsimp [n, ℓ]; push_cast; field_simp
    rw [this, Real.sqrt_sq (Nat.cast_nonneg q)]
  have hlog_neg : Real.log (1 / ε₂) = -Real.log ε₂ := by rw [one_div, Real.log_inv]
  have hε₂_lo : (2 : ℝ) ^ (-(n : ℝ) / 100) ≤ ε₂ := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk_r : 40 * (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hn_ge : 200 * Real.log (1 / ε₂) ≤ (n : ℝ) := by
      have h1 : (k : ℝ) * (M / (p : ℝ)) ≤ (n : ℝ) := by
        dsimp only [n]; push_cast; rw [hq_r]; exact mul_le_mul_of_nonneg_left hpa_gt.le hk_pos.le
      have hk2 : 400 * (p : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_r, hp2]
      have hk_div : 200 ≤ (k : ℝ) ^ 2 / (2 * (p : ℝ)) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith only [hk2])
      have h2 : 200 * Real.log (1 / ε₂) ≤ (k : ℝ) * (M / (p : ℝ)) := by
        rw [show (k : ℝ) * (M / (p : ℝ)) = ((k : ℝ) ^ 2 / (2 * (p : ℝ))) * Real.log (1 / ε₂) by
          dsimp only [M]; ring]
        exact mul_le_mul_of_nonneg_right hk_div (by linarith only [hlogε₂_200p, hp2])
      linarith only [h1, h2]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log (by positivity : 0 < ε₂)]
    refine Real.exp_le_exp.mpr ?_
    have hn_nn : 0 ≤ (n : ℝ) / 100 := by positivity
    have hm2 : (1 / 2) * ((n : ℝ) / 100) ≤ Real.log 2 * ((n : ℝ) / 100) :=
      mul_le_mul_of_nonneg_right hlog2 hn_nn
    rw [show Real.log 2 * (-(n : ℝ) / 100) = -(Real.log 2 * ((n : ℝ) / 100)) by ring]
    linarith only [hn_ge, hm2, hlog_neg]
  have hε₂_hi : ε₂ ≤ Real.exp (-200) := by
    rw [← Real.exp_log (by positivity : 0 < ε₂)]
    exact Real.exp_le_exp.mpr (by linarith only [hlogε₂_200p, hp2, hlog_neg])
  have hQ_hi : Real.exp (-ℓ / 2) ≤ layerNonzeroProb (n / 2) Q := by
    have h1 : Real.exp (-ℓ / 2) ≤ Real.exp (-50) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [hℓ_lo])
    have h3 : Real.exp (-50) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (50 : ℝ)])
    have hε_small : ε ≤ 1 / 20 :=
      (hε_hi.trans (Real.exp_le_exp.mpr (by linarith only [hp2] : -300 * (p : ℝ) ≤ -600))).trans
        (by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num)
            (by linarith [Real.add_one_le_exp (600 : ℝ)]))
    linarith only [h1, h3, hε_small, hσ₀_1]
  have hQ_deg := lemma_special_case hp hε₂_lo hε₂_hi (rfl : q = p ^ a) hq_sqrt hℓ_lo hℓ_hi
    (hσ₀_0.trans (by dsimp only [ε₂]; linarith only [hε0])) hQ_hi
  exact hQ_deg.trans (by exact_mod_cast totalDegree_rename_le σ₀ R)

/-- **Theorem 4.2 (non-vanishing small-error regime, `thm:coinproblem`, `main.tex:869–894`)**:
over any field `F` of prime characteristic `p`, for any `N : ℕ`, `δ ∈ (0, 1 / (40 p)]`,
`ε ∈ (0, e^{-300 p}]`, and ANY polynomial `P ∈ F[x₁, …, x_N]` (not necessarily `{0, 1}`-valued)
satisfying `PolySolvesCoinProblem δ ε P`, `deg(P) ≥ (1 / (200 p)) (1 / δ) ln (1 / ε)`. -/
theorem theorem_coin_problem_nonvanish {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {N : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / (40 * (p : ℝ)))
    (hε0 : 0 < ε) (hε_hi : ε ≤ Real.exp (-300 * (p : ℝ)))
    {P : MvPolynomial (Fin N) F} (hP : PolySolvesCoinProblem δ ε P) :
    (1 / (200 * (p : ℝ))) * ((1 / δ) * Real.log (1 / ε)) ≤ (P.totalDegree : ℝ) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  -- Step 1: XOR-noise reduction to `δ' = 1 / k` with `k = 2 * ⌊1 / (2 δ)⌋` even and `k ≥ 40 * p`
  set m := Nat.floor (1 / (2 * δ))
  have hm_ge : 20 * p ≤ m := Nat.le_floor (by
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity)).mp hδ_hi
    push_cast; linarith)
  set k := 2 * m
  have hk_ge : 40 * p ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := hp.pos; omega)
  have hkeq : (k : ℝ) = 2 * (m : ℝ) := by dsimp only [k]; push_cast; rfl
  set δ' : ℝ := 1 / (k : ℝ)
  have hδ_le_δ' : δ ≤ δ' := by
    have hm_le : (m : ℝ) ≤ 1 / (2 * δ) := Nat.floor_le (by positivity)
    have h2m : 2 * (m : ℝ) ≤ 1 / δ := by
      have hid : 1 / (2 * δ) = (1 / δ) / 2 := by ring
      linarith
    have hk_le : (k : ℝ) ≤ 1 / δ := hkeq ▸ h2m
    dsimp only [δ']; rw [le_div_iff₀ hk_pos]
    have hmul := (le_div_iff₀ hδ0).mp hk_le; linarith
  have hk_ge_inv : 1 / (2 * δ) ≤ (k : ℝ) := by
    have hlt : 1 / (2 * δ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by have := hp.two_le; omega)
    linarith
  set α := δ / δ'
  set β := 1 / 2 - α / 2
  have hβ0 : 0 ≤ β := by
    have : α ≤ 1 := (div_le_one (by positivity)).mpr hδ_le_δ'
    dsimp [β]; linarith
  have hβ1 : β ≤ 1 := by
    have : 0 < α := by positivity
    dsimp [β]; linarith
  have hconv1 : β + (1 / 2 - δ') * (1 - 2 * β) = 1 / 2 - δ := by
    have h12 : 1 - 2 * β = α := by dsimp [β]; ring
    rw [h12]; dsimp [β, α]
    have : δ' ≠ 0 := by positivity
    field_simp; ring
  have hconv2 : β + (1 / 2) * (1 - 2 * β) = 1 / 2 := by dsimp [β]; ring
  let xorPoly : BitString N → MvPolynomial (Fin N) F := fun y ↦
    bind₁ (fun i : Fin N ↦ if y i then 1 - X i else X i) P
  have hxor_eval : ∀ y x : BitString N,
      evalBitString (xorPoly y) x = evalBitString P (fun i ↦ xor (x i) (y i)) := by
    intro y x
    simp only [xorPoly, evalBitString_bind₁]
    exact congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ by
      cases hyi : y i
      · simp [hyi, bitPoint]
      · cases hxi : x i <;> simp [hyi, hxi, bitPoint, bitVal])
  have hxor_deg : ∀ y : BitString N, (xorPoly y).totalDegree ≤ P.totalDegree := fun y ↦ by
    simpa [xorPoly] using totalDegree_bind₁_le_mul (b := 1)
      (fun i : Fin N ↦ if y i then (1 : MvPolynomial (Fin N) F) - X i else X i) P fun i ↦ by
        split_ifs
        · rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
          rw [totalDegree_neg]; exact MvPolynomial.totalDegree_X_le i
        · exact MvPolynomial.totalDegree_X_le i
  let gP : BooleanFunction N := fun x ↦ decide (evalBitString P x ≠ 0)
  have hP0 : bernoulliProb (1 / 2 - δ) gP ≤ ε := hP.1
  have hP1 : bernoulliProb (1 / 2) (fun x ↦ !gP x) ≤ ε := by
    rw [bernoulliProb_not]; have := hP.2; linarith
  let uFn : BitString N → ℝ := fun y ↦
    bernoulliProb (1 / 2 - δ') (fun x ↦ decide (evalBitString (xorPoly y) x ≠ 0))
  let wFn : BitString N → ℝ := fun y ↦
    bernoulliProb (1 / 2) (fun x ↦ !decide (evalBitString (xorPoly y) x ≠ 0))
  have havg_uw : bernoulliAverage β (fun y ↦ uFn y + wFn y) ≤ 2 * ε := by
    have hadd : bernoulliAverage β (fun y ↦ uFn y + wFn y) =
        bernoulliAverage β uFn + bernoulliAverage β wFn := by
      simp [bernoulliAverage, mul_add, sum_add_distrib]
    have hu : bernoulliAverage β uFn = bernoulliProb (1 / 2 - δ) gP := by
      rw [bernoulliProb, ← hconv1, ← bernoulliAverage_xor]
      exact congrArg (bernoulliAverage β) (funext fun y ↦
        congrArg (bernoulliAverage (1 / 2 - δ')) (funext fun x ↦ by simp only [gP, hxor_eval]))
    have hw : bernoulliAverage β wFn = bernoulliProb (1 / 2) (fun x ↦ !gP x) := by
      rw [bernoulliProb, ← hconv2, ← bernoulliAverage_xor]
      exact congrArg (bernoulliAverage β) (funext fun y ↦
        congrArg (bernoulliAverage (1 / 2)) (funext fun x ↦ by simp only [gP, hxor_eval]))
    linarith
  have hex_y : ∃ y₀ : BitString N, uFn y₀ + wFn y₀ ≤ 2 * ε := by
    by_contra hnone
    push Not at hnone
    have hgt : 2 * ε < bernoulliAverage β (fun y ↦ uFn y + wFn y) := by
      have hex_pos : ∃ y : BitString N, 0 < bernoulliWeight β y := by
        by_contra hall
        push Not at hall
        have h0 : ∑ y : BitString N, bernoulliWeight β y = 0 :=
          sum_eq_zero fun y _ ↦ le_antisymm (hall y) (bernoulliWeight_nonneg hβ0 hβ1 y)
        linarith [sum_bernoulliWeight (N := N) β]
      obtain ⟨y₁, hy₁⟩ := hex_pos
      calc
        2 * ε = ∑ y : BitString N, bernoulliWeight β y * (2 * ε) := by
            rw [← sum_mul, sum_bernoulliWeight, one_mul]
        _ < ∑ y : BitString N, bernoulliWeight β y * (uFn y + wFn y) :=
            sum_lt_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (hnone y).le
              (bernoulliWeight_nonneg hβ0 hβ1 y))
              ⟨y₁, mem_univ y₁, mul_lt_mul_of_pos_left (hnone y₁) hy₁⟩
    linarith
  obtain ⟨y₀, hy₀⟩ := hex_y
  set R := xorPoly y₀
  have hδ'_lt : 0 ≤ 1 / 2 - δ' ∧ 1 / 2 - δ' ≤ 1 := by
    have : δ' ≤ 1 / 4 := by
      dsimp only [δ']; rw [div_le_div_iff₀ hk_pos (by norm_num)]
      have h4k : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by have := hp.two_le; omega)
      linarith
    constructor <;> linarith
  have hw₀_nn : 0 ≤ wFn y₀ := bernoulliProb_nonneg (by norm_num) (by norm_num) _
  have hu₀_nn : 0 ≤ uFn y₀ := bernoulliProb_nonneg hδ'_lt.1 hδ'_lt.2 _
  have hu₀ : uFn y₀ ≤ 2 * ε := by linarith
  have hw₀ : wFn y₀ ≤ 2 * ε := by linarith
  -- Step 2: Choose largest prime power `q = p ^ a ≤ (k / 2) * log (1 / (8 * ε))` and `n = k * q`
  set ε₂ := 8 * ε
  have hlog8 : Real.log 8 ≤ 3 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      have hp3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
      rw [← Real.exp_nat_mul] at hp3; norm_num at hp3 ⊢; linarith
    simpa using Real.log_le_log (by norm_num) h8
  have hlogε_ge : 300 * (p : ℝ) ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hε0 hε_hi; rw [Real.log_exp] at this; linarith
  have hlogε₂_ge : (1 / 2) * Real.log (1 / ε) ≤ Real.log (1 / ε₂) := by
    have heq : Real.log (1 / ε₂) = Real.log (1 / ε) - Real.log 8 := by
      rw [show 1 / ε₂ = (1 / ε) / 8 by dsimp [ε₂]; ring,
        Real.log_div (by positivity) (by norm_num)]
    linarith
  have hlogε₂_200p : 200 * (p : ℝ) ≤ Real.log (1 / ε₂) := by
    have heq : Real.log (1 / ε₂) = Real.log (1 / ε) - Real.log 8 := by
      rw [show 1 / ε₂ = (1 / ε) / 8 by dsimp [ε₂]; ring,
        Real.log_div (by positivity) (by norm_num)]
    linarith
  set M : ℝ := ((k : ℝ) / 2) * Real.log (1 / ε₂)
  have hM_ge : 100 * (p : ℝ) * (k : ℝ) ≤ M := by dsimp [M]; nlinarith
  have hex_a : ∃ a : ℕ, M < ((p : ℝ) ^ (a + 1)) := by
    obtain ⟨B, hB⟩ := exists_nat_gt M
    refine ⟨B, lt_of_lt_of_le hB ?_⟩
    have : B + 1 ≤ p ^ (B + 1) := by
      have : B + 1 < p ^ (B + 1) := Nat.lt_pow_self hp.one_lt; omega
    exact_mod_cast (show B ≤ p ^ (B + 1) by omega)
  let a := Nat.find hex_a
  have ha_hi : M < (p : ℝ) ^ (a + 1) := Nat.find_spec hex_a
  have hm1 : 1 ≤ m := by have := hp.pos; omega
  have ha_lo : (p : ℝ) ^ a ≤ M := by
    by_cases ha0 : a = 0
    · rw [ha0, pow_zero]
      have : (1 : ℝ) ≤ 100 * (p : ℝ) * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith
      linarith
    · exact not_lt.mp (Nat.find_min hex_a (show a - 1 < a by omega) |> fun h ↦ by
        rwa [show a - 1 + 1 = a by omega] at h)
  have hpa_gt : M / (p : ℝ) < (p : ℝ) ^ a := by
    rw [div_lt_iff₀ hp_pos]; simpa [pow_succ] using ha_hi
  have hR_deg := coin_problem_sample_step hp hm_ge hε0 hε_hi hlogε₂_200p ha_lo hpa_gt hu₀ hw₀
  have hdeg_le : (R.totalDegree : ℝ) ≤ (P.totalDegree : ℝ) := by exact_mod_cast hxor_deg y₀
  calc
    (1 / (200 * (p : ℝ))) * ((1 / δ) * Real.log (1 / ε))
      = ((1 / (2 * δ)) * ((1 / 2) * Real.log (1 / ε))) / (50 * (p : ℝ)) := by ring
    _ ≤ ((k : ℝ) * Real.log (1 / ε₂)) / (50 * (p : ℝ)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hk_ge_inv hlogε₂_ge (by linarith only [hlogε_ge, hp2]) hk_pos.le)
          (by positivity)
    _ = (M / (p : ℝ)) / 25 := by dsimp [M]; ring
    _ ≤ ((p ^ a : ℕ) : ℝ) / 25 := by push_cast; linarith only [hpa_gt]
    _ ≤ (P.totalDegree : ℝ) := hR_deg.trans hdeg_le

/-- **Theorem 4.2 (`thm:coinproblem`, `main.tex:869–872`, tight degree lower bound for the
`δ`-coin problem for all errors)**: over any field `F` of prime characteristic `p`, for EVERY
`N ≥ 1`, EVERY `δ ∈ (0, 1 / 2]`, EVERY `ε ∈ (0, 1 / 3]`, and EVERY polynomial
`P ∈ F[x₁, …, x_N]` computing a Boolean function `g` that solves the `δ`-coin problem with error
`ε`, `deg(P) ≥ (1 / (1200000 p²)) · (1 / δ) ln (1 / ε)` (i.e. `deg(P) = Ω_p((1 / δ) log(1 / ε))`).
-/
theorem theorem_coin_problem {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {N : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 2)
    (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 3)
    {P : MvPolynomial (Fin N) F} {g : BooleanFunction N}
    (hcomp : PolyComputes P g) (hsolve : SolvesCoinProblem δ ε g) :
    (1 / (1200000 * (p : ℝ) ^ 2)) * ((1 / δ) * Real.log (1 / ε)) ≤ (P.totalDegree : ℝ) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  by_cases hδ_small : δ ≤ 1 / (40 * (p : ℝ))
  · by_cases hε_small : ε ≤ Real.exp (-300 * (p : ℝ))
    · refine le_trans ?_ (theorem_coin_problem_nonvanish hp hδ0 hδ_small hε0 hε_small
        (hcomp.polySolvesCoinProblem hsolve))
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · -- Constant-error regime `exp (-300 p) < ε ≤ 1 / 3`: amplify via `(2 r + 1)`-block Majority
      have hlog_lt : Real.log (1 / ε) < 300 * (p : ℝ) := by
        rw [one_div, Real.log_inv]
        have := Real.log_lt_log (Real.exp_pos _) (not_le.mp hε_small)
        rw [Real.log_exp] at this; linarith
      set r := 2800 * p
      set m := 2 * r + 1
      let e : Fin m × Fin N ≃ Fin (m * N) := finProdFinEquiv
      let Mpoly : MvPolynomial (Fin m) F :=
        multilinearExtension (fun y : BitString m ↦ bitVal F (strictMajority m y))
      let blockPoly : Fin m → MvPolynomial (Fin (m * N)) F := fun j ↦
        rename (fun i : Fin N ↦ e (j, i)) P
      let Pr : MvPolynomial (Fin (m * N)) F := bind₁ blockPoly Mpoly
      let gr : BooleanFunction (m * N) := fun z ↦
        strictMajority m (fun j : Fin m ↦ g (fun i ↦ z (e (j, i))))
      have hPr_deg : Pr.totalDegree ≤ m * P.totalDegree := by
        have hM : Mpoly.totalDegree ≤ m :=
          (totalDegree_multilinearExtension_le _).trans (by simp)
        refine (totalDegree_bind₁_le_mul blockPoly Mpoly (fun j ↦
          totalDegree_rename_le _ P)).trans ?_
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hM
      have hPr_comp : PolyComputes Pr gr := by
        intro z
        simp only [Pr, blockPoly, evalBitString_bind₁, evalBitString_rename]
        have hbits : (fun j : Fin m ↦ evalBitString P (z ∘ fun i ↦ e (j, i))) =
            bitPoint (R := F) (fun j : Fin m ↦ g (fun i ↦ z (e (j, i)))) := by
          funext j
          change evalBitString P (fun i ↦ z (e (j, i))) = _
          rw [hcomp]
          cases hgj : g (fun i ↦ z (e (j, i))) <;> simp [hgj, bitPoint, bitVal]
        change MvPolynomial.eval (fun j : Fin m ↦ evalBitString P (z ∘ fun i ↦ e (j, i))) Mpoly = _
        rw [hbits, eval_multilinearExtension]; rfl
      -- Block-product probability: `bernoulliProb α gr = bernoulliProb (bernoulliProb α g) Maj_m`
      have hblock_prob : ∀ α : ℝ,
          bernoulliProb α gr = bernoulliProb (bernoulliProb α g) (strictMajority m) := by
        intro α
        let block : BitString (m * N) → (Fin m → BitString N) := fun z j i ↦ z (e (j, i))
        have hwt_prod : ∀ z : BitString (m * N),
            bernoulliWeight α z = ∏ j : Fin m, bernoulliWeight α (block z j) := by
          intro z; unfold bernoulliWeight
          rw [← Fintype.prod_equiv e (fun p ↦ if z (e p) then α else 1 - α)
            (fun idx ↦ if z idx then α else 1 - α) (fun _ ↦ rfl), Fintype.prod_prod_type]
        let bvec : (Fin m → BitString N) → BitString m := fun xs j ↦ g (xs j)
        let blockEquiv : BitString (m * N) ≃ (Fin m → BitString N) :=
          (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
        have hsum_eq : bernoulliProb α gr =
            ∑ xs : Fin m → BitString N, (∏ j : Fin m, bernoulliWeight α (xs j)) *
              (if strictMajority m (bvec xs) then (1 : ℝ) else 0) := by
          unfold bernoulliProb bernoulliAverage
          refine Fintype.sum_equiv blockEquiv _ _ fun z ↦ ?_
          rw [hwt_prod z]; rfl
        rw [hsum_eq, ← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin m → BitString N)))
          (t := (univ : Finset (BitString m))) (g := bvec) (fun _ _ ↦ mem_univ _)]
        unfold bernoulliProb bernoulliAverage
        refine sum_congr rfl fun y _ ↦ ?_
        have hc : ∑ xs ∈ (univ : Finset (Fin m → BitString N)).filter (fun xs ↦ bvec xs = y),
            (∏ j : Fin m, bernoulliWeight α (xs j)) * (if strictMajority m (bvec xs) then 1 else 0)
            = (∑ xs ∈ (univ : Finset (Fin m → BitString N)).filter
                  (fun xs ↦ ∀ j, g (xs j) = y j),
                ∏ j : Fin m, bernoulliWeight α (xs j)) *
              (if strictMajority m y then 1 else 0) := by
          have hf : univ.filter (fun xs ↦ bvec xs = y) =
              univ.filter (fun xs : Fin m → BitString N ↦ ∀ j, g (xs j) = y j) := by
            ext xs; simp [bvec, funext_iff]
          calc
            ∑ xs ∈ univ.filter (fun xs ↦ bvec xs = y),
                (∏ j, bernoulliWeight α (xs j)) * (if strictMajority m (bvec xs) then 1 else 0)
              = ∑ xs ∈ univ.filter (fun xs ↦ bvec xs = y),
                  (∏ j, bernoulliWeight α (xs j)) * (if strictMajority m y then 1 else 0) :=
                sum_congr rfl fun xs hxs ↦ by rw [(mem_filter.mp hxs).2]
            _ = _ := by rw [← sum_mul, hf]
        rw [hc]; congr 1
        have hpi : univ.filter (fun xs : Fin m → BitString N ↦ ∀ j, g (xs j) = y j) =
            Fintype.piFinset (fun j : Fin m ↦ univ.filter (fun x : BitString N ↦ g x = y j)) := by
          ext xs; simp [Fintype.mem_piFinset]
        rw [hpi, ← Finset.prod_univ_sum]
        change (∏ j : Fin m, _) =
          ∏ j : Fin m, (if y j then bernoulliProb α g else 1 - bernoulliProb α g)
        refine prod_congr rfl fun j _ ↦ ?_
        have ht : bernoulliProb α g =
            ∑ x ∈ univ.filter (fun x ↦ g x = true), bernoulliWeight α x := by
          unfold bernoulliProb bernoulliAverage; rw [sum_filter]
          exact sum_congr rfl fun x _ ↦ by dsimp only; split_ifs <;> ring
        cases hyj : y j
        · have hp' : (∑ x ∈ univ.filter (fun x ↦ g x = false), bernoulliWeight α x) +
              (∑ x ∈ univ.filter (fun x ↦ g x = true), bernoulliWeight α x) = 1 := by
            have hc' : univ.filter (fun x ↦ g x = false) =
                univ.filter (fun x ↦ ¬(g x = true)) := by ext x; cases g x <;> simp
            rw [hc', add_comm, sum_filter_add_sum_filter_not, sum_bernoulliWeight]
          simp only [Bool.false_eq_true, ↓reduceIte, ht]; linarith only [hp']
        · simp only [↓reduceIte, ht]
      -- Majority tail bound: for `q ≤ 1 / 3`, `bernoulliProb q Maj_{2r+1} ≤ exp (-300 p)`
      set ε₀ := Real.exp (-300 * (p : ℝ))
      have hmaj_tail : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 3 →
          bernoulliProb q (strictMajority m) ≤ ε₀ := by
        intro q hq0 hq13
        have h1 : bernoulliProb q (strictMajority m) ≤ 4 * (8 / 9 : ℝ) ^ r := by
          unfold bernoulliProb
          have hsym : bernoulliAverage q (fun y : BitString m ↦
              if strictMajority m y then (1 : ℝ) else 0) =
              ∑ j ∈ Icc (r + 1) m, (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) := by
            have hmaj_wt : ∀ y : BitString m,
                (if strictMajority m y then (1 : ℝ) else 0) =
                  (if r + 1 ≤ weight y then (1 : ℝ) else 0) := by
              intro y
              have : (strictMajority m y = true) ↔ r + 1 ≤ weight y := by
                simp only [strictMajority, threshold, decide_eq_true_eq]
                dsimp only [m]; omega
              by_cases h : r + 1 ≤ weight y
              · simp [this.mpr h, h]
              · have hf : strictMajority m y = false :=
                  Bool.eq_false_iff.mpr fun ht ↦ h (this.mp ht)
                simp [hf, h]
            simp_rw [hmaj_wt]
            rw [bernoulliAverage_comp_weight q (fun w ↦ if r + 1 ≤ w then (1 : ℝ) else 0)]
            simp only [Fintype.card_fin]
            have hfilt : (range (m + 1)).filter (fun w ↦ r + 1 ≤ w) = Icc (r + 1) m := by
              ext w; simp only [mem_filter, mem_range, mem_Icc]; omega
            rw [← hfilt, sum_filter]
            exact sum_congr rfl fun w _ ↦ by split_ifs <;> ring
          rw [hsym]
          have hterm : ∀ j ∈ Icc (r + 1) m,
              (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) ≤
                (m.choose j : ℝ) * (q * (1 - q)) ^ r := by
            intro j hj
            rw [mem_Icc] at hj
            have hmj : m - j ≤ r := by dsimp [m] at hj ⊢; omega
            have hj_eq : j = r + (r - (m - j)) + 1 := by dsimp [m] at hj ⊢; omega
            have h1q : 0 ≤ 1 - q := by linarith only [hq13]
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            calc q ^ j * (1 - q) ^ (m - j)
                = q ^ r * (q ^ (r - (m - j)) * q) * (1 - q) ^ (m - j) := by
                  rw [show q ^ j = q ^ (r + (r - (m - j)) + 1) from congrArg (q ^ ·) hj_eq,
                    pow_add, pow_add, pow_one]; ring
              _ ≤ q ^ r * ((1 - q) ^ (r - (m - j)) * 1) * (1 - q) ^ (m - j) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (mul_le_mul (pow_le_pow_left₀ hq0 (by linarith only [hq13]) _)
                      (by linarith only [hq13]) hq0 (pow_nonneg h1q _))
                    (pow_nonneg hq0 r)) (pow_nonneg h1q _)
              _ = q ^ r * ((1 - q) ^ (r - (m - j)) * (1 - q) ^ (m - j)) := by ring
              _ = (q * (1 - q)) ^ r := by
                  rw [← pow_add, Nat.sub_add_cancel hmj, ← mul_pow]
          have hq_prod : q * (1 - q) ≤ 2 / 9 := by
            have : 2 / 9 - q * (1 - q) = (1 / 3 - q) * (2 / 3 - q) := by ring
            nlinarith
          calc
            ∑ j ∈ Icc (r + 1) m, (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j)
              ≤ ∑ j ∈ Icc (r + 1) m, (m.choose j : ℝ) * (q * (1 - q)) ^ r := sum_le_sum hterm
            _ = (∑ j ∈ Icc (r + 1) m, (m.choose j : ℝ)) * (q * (1 - q)) ^ r := (sum_mul _ _ _).symm
            _ ≤ (2 : ℝ) ^ m * (2 / 9 : ℝ) ^ r := by
                have hq_nn : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith)
                refine mul_le_mul ?_ (pow_le_pow_left₀ hq_nn hq_prod r)
                  (pow_nonneg hq_nn r) (by positivity)
                have hsub : Icc (r + 1) m ⊆ range (m + 1) := fun j hj ↦
                  mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
                calc
                  ∑ j ∈ Icc (r + 1) m, (m.choose j : ℝ)
                    ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ) :=
                      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
                  _ = (2 : ℝ) ^ m := by exact_mod_cast Nat.sum_range_choose m
            _ = 2 * ((2 : ℝ) ^ 2) ^ r * (2 / 9 : ℝ) ^ r := by
                dsimp only [m]; rw [pow_add, pow_one, pow_mul]; ring
            _ = 2 * (8 / 9 : ℝ) ^ r := by rw [mul_assoc, ← mul_pow]; norm_num
            _ ≤ 4 * (8 / 9 : ℝ) ^ r := by linarith [show (0 : ℝ) ≤ (8 / 9) ^ r by positivity]
        have h89 : (8 / 9 : ℝ) ≤ Real.exp (-1 / 9) := by
          linarith [Real.add_one_le_exp (-1 / 9 : ℝ)]
        have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
        refine h1.trans ?_
        calc
          4 * (8 / 9 : ℝ) ^ r ≤ Real.exp 4 * (Real.exp (-1 / 9)) ^ r :=
            mul_le_mul h4 (pow_le_pow_left₀ (by norm_num) h89 r) (by positivity)
              (Real.exp_nonneg _)
          _ = Real.exp (4 + (r : ℝ) * (-1 / 9)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
          _ ≤ Real.exp (-300 * (p : ℝ)) := Real.exp_le_exp.mpr (by
              have hr : (r : ℝ) = 2800 * (p : ℝ) := by dsimp [r]; push_cast; ring
              rw [hr]; linarith)
      have hPr_solve : SolvesCoinProblem δ ε₀ gr := by
        refine ⟨?_, ?_⟩
        · rw [hblock_prob]
          exact hmaj_tail _ (bernoulliProb_nonneg (by linarith) (by linarith) g)
            (hsolve.1.trans hε_hi)
        · have hnot : bernoulliProb (1 / 2) (fun z ↦ !gr z) =
              bernoulliProb (1 - bernoulliProb (1 / 2) g) (strictMajority m) := by
            rw [bernoulliProb_not, hblock_prob, ← bernoulliProb_not]
            unfold bernoulliProb bernoulliAverage
            let neg : BitString m → BitString m := fun y j ↦ !y j
            have hinvol : Function.Involutive neg := fun y ↦ funext fun j ↦ Bool.not_not (y j)
            refine Fintype.sum_equiv (Function.Involutive.toPerm neg hinvol) _ _ fun y ↦ ?_
            have hwt : bernoulliWeight (bernoulliProb (1 / 2) g) y =
                bernoulliWeight (1 - bernoulliProb (1 / 2) g) (neg y) := by
              unfold bernoulliWeight; refine prod_congr rfl fun j _ ↦ ?_
              dsimp only [neg]; by_cases hyj : y j = true <;> simp [hyj]
            have hwc : weight (neg y) = m - weight y := by
              have hp' := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
                (fun j ↦ y j = true)
              have hc' : univ.filter (fun j : Fin m ↦ ¬(y j = true)) =
                  univ.filter (fun j : Fin m ↦ (neg y) j = true) := by
                ext j; dsimp only [neg]; cases y j <;> simp
              rw [hc', card_univ, Fintype.card_fin] at hp'
              change weight y + weight (neg y) = m at hp'; omega
            have hmaj_c : strictMajority m (neg y) = !strictMajority m y := by
              have hwy := weight_le_dim y
              have hiff : (strictMajority m (neg y) = true) ↔ ¬(strictMajority m y = true) := by
                simp only [strictMajority, threshold, decide_eq_true_eq, hwc]
                dsimp only [m]; omega
              cases h1 : strictMajority m (neg y) <;>
                cases h2 : strictMajority m y <;> simp_all
            exact congrArg₂ (· * ·) hwt (by
              change (if (!strictMajority m y) = true then (1 : ℝ) else 0) =
                (if strictMajority m (neg y) = true then 1 else 0)
              rw [hmaj_c])
          have htail := hmaj_tail (1 - bernoulliProb (1 / 2) g)
            (by
              have : bernoulliProb (1 / 2) g ≤ 1 := by
                have hnn := bernoulliProb_nonneg (α := 1 / 2) (by norm_num) (by norm_num)
                  (fun x ↦ !g x)
                rw [bernoulliProb_not] at hnn; linarith
              linarith)
            (by linarith [hsolve.2])
          rw [bernoulliProb_not] at hnot; linarith
      have hPr_lbd := theorem_coin_problem_nonvanish hp hδ0 hδ_small (Real.exp_pos _) le_rfl
        (hPr_comp.polySolvesCoinProblem hPr_solve)
      have hlog_ε₀ : Real.log (1 / ε₀) = 300 * (p : ℝ) := by
        dsimp [ε₀]; rw [one_div, Real.log_inv, Real.log_exp]; ring
      rw [hlog_ε₀] at hPr_lbd
      have hPr_r : (Pr.totalDegree : ℝ) ≤ (5600 * (p : ℝ) + 1) * (P.totalDegree : ℝ) := by
        have hm_eq : (m : ℝ) = 5600 * (p : ℝ) + 1 := by dsimp [m, r]; push_cast; ring
        rw [← hm_eq]; exact_mod_cast hPr_deg
      have h32 : (3 / 2 : ℝ) * (1 / δ) ≤ (5600 * (p : ℝ) + 1) * (P.totalDegree : ℝ) := by
        have hid : (1 / (200 * (p : ℝ))) * ((1 / δ) * (300 * (p : ℝ))) = (3 / 2) * (1 / δ) := by
          field_simp; ring
        linarith
      have h5601 : 5600 * (p : ℝ) + 1 ≤ 5601 * (p : ℝ) := by linarith
      have hdeg_ge : (3 / (2 * 5601 * (p : ℝ))) * (1 / δ) ≤ (P.totalDegree : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : (P.totalDegree : ℝ) * (2 * 5601 * (p : ℝ)) =
            2 * ((5601 * (p : ℝ)) * (P.totalDegree : ℝ)) := by ring
        nlinarith [show (0 : ℝ) ≤ (P.totalDegree : ℝ) from Nat.cast_nonneg _]
      calc
        (1 / (1200000 * (p : ℝ) ^ 2)) * ((1 / δ) * Real.log (1 / ε))
          ≤ (1 / (1200000 * (p : ℝ) ^ 2)) * ((1 / δ) * (300 * (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_lt.le (by positivity))
              (by positivity)
        _ = (1 / (4000 * (p : ℝ))) * (1 / δ) := by field_simp; ring
        _ ≤ (3 / (2 * 5601 * (p : ℝ))) * (1 / δ) :=
            mul_le_mul_of_nonneg_right (div_le_div_iff₀ (by positivity) (by positivity) |>.mpr
              (by linarith)) (by positivity)
        _ ≤ (P.totalDegree : ℝ) := hdeg_ge
  · -- Large-bias regime `δ ∈ (1 / (40 p), 1 / 2]`: cube non-vanishing on `1 - P` gives `log₂(1/ε)`
    have hδ_gt : 1 / (40 * (p : ℝ)) < δ := not_le.mp hδ_small
    set Q : MvPolynomial (Fin N) F := 1 - P
    have hQ_deg : Q.totalDegree ≤ P.totalDegree := by
      dsimp [Q]; rw [sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      rw [totalDegree_neg]
    have hQ_nz : ∃ x₀ : BitString N, evalBitString Q x₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hg1 : ∀ x, g x = true := by
        intro x; specialize hall x
        dsimp only [Q] at hall
        rw [evalBitString_sub, evalBitString_one, hcomp x] at hall
        cases hx : g x
        · simp [hx] at hall
        · rfl
      have hprob1 : bernoulliProb (1 / 2 - δ) g = 1 := by
        simp [bernoulliProb, bernoulliAverage, hg1, sum_bernoulliWeight]
      linarith [hsolve.1]
    obtain ⟨x₀, hx₀⟩ := hQ_nz
    have hcube := PaperLib.BooleanCube.two_pow_le_card_ne_zero_mul
      (evalBitString_mem_lowDegree Q le_rfl) (fun h0 ↦ hx₀ (congrFun h0 x₀))
    have hcard_half : bernoulliProb (1 / 2) (fun x ↦ !g x) =
        (#(univ.filter (fun x : BitString N ↦ evalBitString Q x ≠ 0)) : ℝ) / ((2 : ℝ) ^ N) := by
      have hfilt : ∀ x : BitString N, (evalBitString Q x ≠ 0) ↔ ((!g x) = true) := by
        intro x; dsimp only [Q]; rw [evalBitString_sub, evalBitString_one, hcomp x]
        cases g x <;> simp
      unfold bernoulliProb bernoulliAverage
      have hwt : ∀ x : BitString N, bernoulliWeight (1 / 2) x = 1 / ((2 : ℝ) ^ N) := by
        intro x; unfold bernoulliWeight
        calc
          ∏ i : Fin N, (if x i then (1 / 2 : ℝ) else 1 - 1 / 2)
            = ∏ _i : Fin N, (1 / 2 : ℝ) := prod_congr rfl fun i _ ↦ by cases x i <;> norm_num
          _ = 1 / ((2 : ℝ) ^ N) := by simp [one_div]
      simp_rw [hwt]
      rw [← mul_sum, one_div_mul_eq_div]
      congr 1
      have hf : univ.filter (fun x : BitString N ↦ (!g x) = true) =
          univ.filter (fun x : BitString N ↦ evalBitString Q x ≠ 0) := by
        ext x; simp [hfilt x]
      rw [← sum_filter, hf, sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : (#(univ.filter (fun x : BitString N ↦ evalBitString Q x ≠ 0)) : ℝ) ≤
        ε * (2 : ℝ) ^ N := by
      have h1 : bernoulliProb (1 / 2) (fun x ↦ !g x) ≤ ε := by
        rw [bernoulliProb_not]; linarith [hsolve.2]
      rw [hcard_half, div_le_iff₀ (by positivity)] at h1; exact h1
    have h1_le : (1 : ℝ) ≤ ε * (2 : ℝ) ^ P.totalDegree := by
      have hc_r : (2 : ℝ) ^ N ≤
          (#(univ.filter (fun x : BitString N ↦ evalBitString Q x ≠ 0)) : ℝ) *
            (2 : ℝ) ^ Q.totalDegree := by exact_mod_cast hcube
      have hpow : (2 : ℝ) ^ Q.totalDegree ≤ (2 : ℝ) ^ P.totalDegree :=
        pow_le_pow_right₀ (by norm_num) hQ_deg
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have : (2 : ℝ) ^ N ≤ (ε * (2 : ℝ) ^ P.totalDegree) * (2 : ℝ) ^ N := by
        calc
          (2 : ℝ) ^ N ≤
              (#(univ.filter (fun x : BitString N ↦ evalBitString Q x ≠ 0)) : ℝ) *
                (2 : ℝ) ^ P.totalDegree :=
            hc_r.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
          _ ≤ (ε * (2 : ℝ) ^ N) * (2 : ℝ) ^ P.totalDegree :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (ε * (2 : ℝ) ^ P.totalDegree) * (2 : ℝ) ^ N := by ring
      nlinarith
    have hlog_le : Real.log (1 / ε) ≤ (P.totalDegree : ℝ) := by
      have hle : 1 / ε ≤ (2 : ℝ) ^ P.totalDegree := (div_le_iff₀ hε0).mpr (by linarith)
      have hl := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at hl
      have hlog2 : Real.log 2 < 1 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by
          have h0 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
        simpa using Real.log_lt_log (by norm_num) h2e
      nlinarith [show (0 : ℝ) ≤ (P.totalDegree : ℝ) from Nat.cast_nonneg _]
    have hinv_δ : 1 / δ ≤ 40 * (p : ℝ) := by
      rw [div_le_iff₀ hδ0]; have := (div_lt_iff₀ (by positivity)).mp hδ_gt; linarith
    calc
      (1 / (1200000 * (p : ℝ) ^ 2)) * ((1 / δ) * Real.log (1 / ε))
        ≤ (1 / (1200000 * (p : ℝ) ^ 2)) * ((40 * (p : ℝ)) * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_δ hlog_pos.le) (by positivity)
      _ = (1 / (30000 * (p : ℝ))) * Real.log (1 / ε) := by field_simp; ring
      _ ≤ 1 * Real.log (1 / ε) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) hlog_pos.le
      _ ≤ (P.totalDegree : ℝ) := by linarith

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_coin_problem` over any field
`F`: for every `d ≥ 2`, `N = d`, `δ = 1 / 2`, and `ε = 2^{-d} ≤ 1 / 3`,
`P(x) = 1 - ∏_{i < d} (1 - xᵢ)` computes `OR_d`, has exact degree `d ≥ 2`, and satisfies
`SolvesCoinProblem (1 / 2) (2^{-d}) OR_d`. -/
theorem theorem_coin_problem_nonvacuous (F : Type*) [Field F]
    (d : ℕ) (hd : 2 ≤ d) :
    let δ : ℝ := 1 / 2
    let ε : ℝ := 1 / (2 : ℝ) ^ d
    0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < ε ∧ ε ≤ 1 / 3 ∧
    ∃ (P : MvPolynomial (Fin d) F) (g : BooleanFunction d),
      1 ≤ P.totalDegree ∧ P.totalDegree ≤ d ∧
      PolyComputes P g ∧ SolvesCoinProblem δ ε g := by
  intro δ ε
  have hε_le : ε ≤ 1 / 3 := by
    dsimp [ε]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc
      (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  refine ⟨by norm_num, le_rfl, by positivity, hε_le, ?_⟩
  let P : MvPolynomial (Fin d) F := 1 - ∏ i : Fin d, (1 - X i)
  let g : BooleanFunction d := fun x ↦ decide (∃ i : Fin d, x i = true)
  have hcomp : PolyComputes P g := by
    intro x
    simp only [P, g, evalBitString_sub, evalBitString_one, evalBitString_prod]
    by_cases hx : ∃ i : Fin d, x i = true
    · obtain ⟨i₀, hi₀⟩ := hx
      have h0 : (∏ i : Fin d, (1 - evalBitString (X i : MvPolynomial (Fin d) F) x)) = 0 :=
        prod_eq_zero (mem_univ i₀) (by simp [hi₀, bitVal])
      have hex : ∃ i : Fin d, x i = true := ⟨i₀, hi₀⟩
      rw [h0, sub_zero]; simp [hex]
    · have hall : ¬ ∃ i : Fin d, x i = true := hx
      push Not at hx
      have h1 : (∏ i : Fin d, (1 - evalBitString (X i : MvPolynomial (Fin d) F) x)) = 1 :=
        prod_eq_one fun i _ ↦ by cases hxi : x i <;> simp_all [bitVal]
      rw [h1, sub_self]; simp [hall]
  have hdeg_le : P.totalDegree ≤ d := by
    dsimp [P]; rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [totalDegree_neg]
    have hfac : ∀ i ∈ (univ : Finset (Fin d)),
        ((1 : MvPolynomial (Fin d) F) - X i).totalDegree ≤ 1 := fun i _ ↦ by
      rw [sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      rw [totalDegree_neg]; exact MvPolynomial.totalDegree_X_le i
    exact (totalDegree_finsetProd univ (fun i : Fin d ↦ (1 : MvPolynomial (Fin d) F) - X i)).trans
      ((sum_le_sum hfac).trans (by simp))
  have hdeg_ge : 1 ≤ P.totalDegree := by
    by_contra h0
    have hC := totalDegree_eq_zero_iff_eq_C.mp (show P.totalDegree = 0 by omega)
    have hf := hcomp (fun _ ↦ false)
    have ht := hcomp (fun _ ↦ true)
    have hi0 : Fin d := ⟨0, by omega⟩
    have htr : g (fun _ ↦ true) = true := decide_eq_true ⟨hi0, rfl⟩
    have hfl : g (fun _ ↦ false) = false := by simp [g]
    rw [hC, evalBitString_C] at hf ht
    simp only [htr, ↓reduceIte] at ht
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hf
    exact one_ne_zero (ht.symm.trans hf)
  have hsolve : SolvesCoinProblem δ ε g := by
    refine ⟨?_, ?_⟩
    · have h0 : bernoulliProb 0 g = 0 := by
        unfold bernoulliProb bernoulliAverage
        refine sum_eq_zero fun x _ ↦ ?_
        by_cases hx : ∃ i : Fin d, x i = true
        · obtain ⟨i₀, hi₀⟩ := hx
          have hw0 : bernoulliWeight 0 x = 0 :=
            prod_eq_zero (mem_univ i₀) (by simp [hi₀])
          simp [hw0]
        · simp [g, hx]
      rw [show 1 / 2 - δ = 0 by dsimp [δ]; norm_num, h0]; positivity
    · have hnot : bernoulliProb (1 / 2) (fun x ↦ !g x) = ε := by
        unfold bernoulliProb bernoulliAverage
        rw [sum_eq_single (fun _ : Fin d ↦ false)]
        · have htr : (!g (fun _ ↦ false)) = true := by simp [g]
          dsimp only; simp only [htr, ↓reduceIte, mul_one]
          unfold bernoulliWeight; norm_num [ε]
        · intro x _ hne
          have hex : ∃ i : Fin d, x i = true := by
            by_contra hall; push Not at hall
            exact hne (funext fun i ↦ by cases hxi : x i <;> simp_all)
          simp [g, hex]
        · intro h; exact (h (mem_univ _)).elim
      rw [bernoulliProb_not] at hnot; linarith
  exact ⟨P, g, hdeg_ge, hdeg_le, hcomp, hsolve⟩

end Papers.arxiv_2202_04982

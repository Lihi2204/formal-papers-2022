module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the theta
   function", arXiv:2208.05405, https://arxiv.org/abs/2208.05405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05405.DiscreteGaussianSlices

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Coordinate-Window Truncation Radius and Schur-Complement Gaussian Factorization (Section 7.3)

This module formalizes the initial coordinate-window truncation analysis (`samplerCutoff`,
`samplerCutoff_le`, `step_0_tail_bound`) and the Schur-complement coordinate conditional
factorization (`coordDiscreteGaussianPMF`, `schurShift`, `schurDistSq`,
`coordDiscreteGaussianPMF_succ_eq_bind`, `coordMarginalPMF_le_exp`) underlying Algorithm 7.3 of
Alexander Barvinok, *Computing the theta function* (`arXiv:2208.05405`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2208_05405

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Real InnerProductSpace Matrix.Norms.L2Operator Topology

public section

/-! ## Section 7.3 Step 0: Truncation Cutoff `l` and Union Tail Bound -/

/-- Explicit integer truncation cutoff `l` for Step 0 of Algorithm 7.3 (`main.tex:666-668`). -/
@[nolint defsWithUnderscore]
noncomputable def samplerCutoff (n : ℕ) (lamMin lamMax ε : ℝ) : ℕ :=
  Nat.ceil (((n : ℝ) * lamMax / 4 + Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) + 2) / lamMin) + 2

theorem samplerCutoff_def (n : ℕ) (lamMin lamMax ε : ℝ) :
    samplerCutoff n lamMin lamMax ε =
      Nat.ceil
        (((n : ℝ) * lamMax / 4 + Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) + 2) / lamMin) + 2 := by
  rfl

theorem two_le_samplerCutoff (n : ℕ) (lamMin lamMax ε : ℝ) :
    2 ≤ samplerCutoff n lamMin lamMax ε := by
  rw [samplerCutoff_def]; omega

/-- Logarithmic growth bound `samplerCutoff n lamMin lamMax ε = O(((n lamMax + ln(n/ε)) / lamMin))`
(`main.tex:667`, specializing to `O((n / lamMin) ln(n / ε))` when `lamMax ≤ π²`). -/
theorem samplerCutoff_le (n : ℕ) {lamMin lamMax ε : ℝ} (hlam0 : 0 < lamMin) (hlamMax : 0 ≤ lamMax)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (samplerCutoff n lamMin lamMax ε : ℝ) ≤
      ((n : ℝ) * lamMax / 4 + 2 * Real.log (((n : ℝ) + 1) / ε) + 6) / lamMin + 3 := by
  have hdiv_ge1 : 1 ≤ ((n : ℝ) + 1) / ε := by
    rw [one_le_div hε₀]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h40 : Real.log 40 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (2.718 : ℝ) ^ 4 ≤ Real.exp 4 := by
      calc (2.718 : ℝ) ^ 4
          ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (40 : ℝ) ≤ (2.718 : ℝ) ^ 4 by norm_num]
  have hlog_le : Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) ≤
      4 + 2 * Real.log (((n : ℝ) + 1) / ε) := by
    have hle_sq : 40 * ((n : ℝ) + 1) ^ 2 / ε ≤ 40 * (((n : ℝ) + 1) / ε) ^ 2 := by
      have hε_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε₀).mpr hε₁
      calc 40 * ((n : ℝ) + 1) ^ 2 / ε
          = 40 * ((n : ℝ) + 1) ^ 2 * ε⁻¹ * 1 := by ring
        _ ≤ 40 * ((n : ℝ) + 1) ^ 2 * ε⁻¹ * ε⁻¹ :=
            mul_le_mul_of_nonneg_left hε_inv (by have := inv_pos.mpr hε₀; positivity)
        _ = 40 * (((n : ℝ) + 1) / ε) ^ 2 := by ring
    calc Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε)
        ≤ Real.log (40 * (((n : ℝ) + 1) / ε) ^ 2) :=
          Real.log_le_log (by positivity) hle_sq
      _ = Real.log 40 + 2 * Real.log (((n : ℝ) + 1) / ε) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; rfl
      _ ≤ 4 + 2 * Real.log (((n : ℝ) + 1) / ε) := by linarith
  have harg_nn : 0 ≤ ((n : ℝ) * lamMax / 4 + Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) + 2) /
      lamMin := by
    have hlog_pos : 0 ≤ Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hε₀]
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    exact div_nonneg (by positivity) hlam0.le
  have hceil := Nat.ceil_lt_add_one harg_nn
  have hfrac : ((n : ℝ) * lamMax / 4 + Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) + 2) / lamMin ≤
      ((n : ℝ) * lamMax / 4 + 2 * Real.log (((n : ℝ) + 1) / ε) + 6) / lamMin :=
    div_le_div_of_nonneg_right (by linarith) hlam0.le
  rw [samplerCutoff_def]
  push_cast
  linarith

/-- Single-coordinate tail sum bound: if `1 ≤ l`, `1 ≤ lamMin * l`, and every `α : ℤ` satisfies
`p α ≤ exp(A - lamMin * (η₀ - α)^2)`, then `∑_{|α - η₀| > l} p α ≤ 4 * exp(A - lamMin * l)`. -/
lemma tsum_tail_exp_quad_le {p : ℤ → ℝ} (_hp_nn : ∀ α, 0 ≤ p α) (hp_sum : Summable p)
    {A lamMin η₀ : ℝ} {l : ℕ} (hl : 1 ≤ l) (hlam0 : 0 < lamMin) (hlaml : 1 ≤ lamMin * (l : ℝ))
    (hp_le : ∀ α : ℤ, p α ≤ Real.exp (A - lamMin * (η₀ - (α : ℝ)) ^ 2)) :
    (∑' α : {α : ℤ // (l : ℝ) < |(α : ℝ) - η₀|}, p α.1) ≤ 4 * Real.exp (A - lamMin * (l : ℝ)) := by
  let ν₀ : ℤ := Int.floor (η₀ + 1 / 2)
  have hν₀ : |η₀ - (ν₀ : ℝ)| ≤ 1 / 2 := abs_sub_roundInt_le_half η₀
  have hq1 : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ ≤ (5 / 2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = 2 / 5 := by norm_num
  let S : Set ℤ := {α : ℤ | (l : ℝ) < |(α : ℝ) - η₀|}
  -- Every `α ∈ S` has `(α - ν₀).natAbs ≥ l`
  have hnat_ge : ∀ α : S, l ≤ (α.1 - ν₀).natAbs := fun ⟨α, hα⟩ ↦ by
    have htri : |(α : ℝ) - η₀| ≤ |(α : ℝ) - (ν₀ : ℝ)| + |(ν₀ : ℝ) - η₀| :=
      abs_sub_le (α : ℝ) (ν₀ : ℝ) η₀
    rw [abs_sub_comm (ν₀ : ℝ) η₀] at htri
    have hgt : (l : ℝ) - 1 / 2 < |(α : ℝ) - (ν₀ : ℝ)| := by linarith [show (l : ℝ) < _ from hα]
    have hcast : |(α : ℝ) - (ν₀ : ℝ)| = (((α - ν₀).natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hcast] at hgt
    by_contra hlt
    push Not at hlt
    have hle : (((α - ν₀).natAbs : ℕ) : ℝ) ≤ (l : ℝ) - 1 := by
      have : ((α - ν₀).natAbs + 1 : ℕ) ≤ l := hlt
      have hr : (((α - ν₀).natAbs + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast this
      push_cast at hr
      linarith
    linarith
  -- Inject `S` into `Bool × ℕ` via `(decide (ν₀ ≤ α), natAbs (α - ν₀) - l)`
  let enc : S → Bool × ℕ := fun α ↦ (decide (ν₀ ≤ α.1), (α.1 - ν₀).natAbs - l)
  have henc_inj : Function.Injective enc := by
    intro x₁ x₂ heq
    obtain ⟨α₁, h₁⟩ := x₁
    obtain ⟨α₂, h₂⟩ := x₂
    apply Subtype.ext
    dsimp only
    have hge₁ : l ≤ (α₁ - ν₀).natAbs := hnat_ge ⟨α₁, h₁⟩
    have hge₂ : l ≤ (α₂ - ν₀).natAbs := hnat_ge ⟨α₂, h₂⟩
    have hn_eq : (α₁ - ν₀).natAbs = (α₂ - ν₀).natAbs := by
      have h2 : (α₁ - ν₀).natAbs - l = (α₂ - ν₀).natAbs - l := congrArg Prod.snd heq
      omega
    have hb_eq : decide (ν₀ ≤ α₁) = decide (ν₀ ≤ α₂) := congrArg Prod.fst heq
    rcases Int.natAbs_eq_natAbs_iff.mp hn_eq with hpos | hneg
    · omega
    · by_cases hs₁ : ν₀ ≤ α₁
      · have hs₂ : ν₀ ≤ α₂ := of_decide_eq_true (hb_eq ▸ decide_eq_true hs₁)
        omega
      · have hs₂ : ¬ ν₀ ≤ α₂ := of_decide_eq_false (hb_eq ▸ decide_eq_false hs₁)
        omega
  let dom : Bool × ℕ → ℝ := fun bj ↦ Real.exp (A - lamMin * (l : ℝ)) * Real.exp (-1) ^ bj.2
  have hgeom_c : Summable fun j : ℕ ↦ Real.exp (A - lamMin * (l : ℝ)) * Real.exp (-1) ^ j :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
  have hdom_sum : Summable dom := by
    refine (summable_prod_of_nonneg fun bj ↦ ?_).mpr ⟨fun _ ↦ hgeom_c, (hasSum_fintype _).summable⟩
    dsimp [dom]; positivity
  have hterm_le : ∀ α : S, p α.1 ≤ dom (enc α) := fun α ↦ by
    let j : ℕ := (α.1 - ν₀).natAbs - l
    have hge := hnat_ge α
    have hnat_eq : (α.1 - ν₀).natAbs = l + j := by omega
    have hsq_ge : (l : ℝ) ^ 2 + (l : ℝ) * (j : ℝ) ≤ (η₀ - (α.1 : ℝ)) ^ 2 := by
      have hsq_abs : (η₀ - (α.1 : ℝ)) ^ 2 = |(α.1 : ℝ) - η₀| ^ 2 := by rw [sq_abs]; ring
      rw [hsq_abs]
      rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
      · rw [hj0]
        simp only [Nat.cast_zero, mul_zero, add_zero]
        have hgt : (l : ℝ) < |(α.1 : ℝ) - η₀| := α.2
        have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
        nlinarith
      · have habs_ν : |(α.1 : ℝ) - (ν₀ : ℝ)| = (l : ℝ) + (j : ℝ) := by
          rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, hnat_eq]
          push_cast; ring
        have htri : |(α.1 : ℝ) - (ν₀ : ℝ)| ≤ |(α.1 : ℝ) - η₀| + |η₀ - (ν₀ : ℝ)| :=
          abs_sub_le (α.1 : ℝ) η₀ (ν₀ : ℝ)
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
        have h1 : (l : ℝ) + (j : ℝ) / 2 ≤ |(α.1 : ℝ) - η₀| := by linarith
        have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
        nlinarith
    have hmul_ge : lamMin * (l : ℝ) + (j : ℝ) ≤ lamMin * (η₀ - (α.1 : ℝ)) ^ 2 := by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hl_sq : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
      have hlj : (j : ℝ) ≤ (lamMin * (l : ℝ)) * (j : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg j) hlaml
      calc lamMin * (l : ℝ) + (j : ℝ)
          ≤ lamMin * (l : ℝ) ^ 2 + lamMin * ((l : ℝ) * (j : ℝ)) := by nlinarith
        _ = lamMin * ((l : ℝ) ^ 2 + (l : ℝ) * (j : ℝ)) := by ring
        _ ≤ lamMin * (η₀ - (α.1 : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq_ge hlam0.le
    calc p α.1
        ≤ Real.exp (A - lamMin * (η₀ - (α.1 : ℝ)) ^ 2) := hp_le α.1
      _ ≤ Real.exp ((A - lamMin * (l : ℝ)) - (j : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = dom (enc α) := by
          dsimp [dom, enc, j]
          rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]
          congr 2; ring
  have htsum_dom : (∑' bj : Bool × ℕ, dom bj) ≤ 4 * Real.exp (A - lamMin * (l : ℝ)) := by
    rw [hdom_sum.tsum_prod' (fun _ ↦ hgeom_c), tsum_fintype]
    have hinner : ∀ b : Bool, (∑' j : ℕ, dom (b, j)) =
        Real.exp (A - lamMin * (l : ℝ)) / (1 - Real.exp (-1)) := fun _ ↦ by
      dsimp [dom]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
      ring
    simp_rw [hinner]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    have hden : (3 / 5 : ℝ) ≤ 1 - Real.exp (-1) := by linarith
    calc Real.exp (A - lamMin * (l : ℝ)) / (1 - Real.exp (-1)) +
          Real.exp (A - lamMin * (l : ℝ)) / (1 - Real.exp (-1))
        = 2 * Real.exp (A - lamMin * (l : ℝ)) / (1 - Real.exp (-1)) := by ring
      _ ≤ 2 * Real.exp (A - lamMin * (l : ℝ)) / (3 / 5) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = (10 / 3 : ℝ) * Real.exp (A - lamMin * (l : ℝ)) := by ring
      _ ≤ 4 * Real.exp (A - lamMin * (l : ℝ)) := by
          linarith [Real.exp_pos (A - lamMin * (l : ℝ))]
  calc (∑' α : S, p α.1)
      ≤ ∑' α : S, dom (enc α) :=
        (hp_sum.comp_injective Subtype.val_injective).tsum_le_tsum hterm_le
          (hdom_sum.comp_injective henc_inj)
    _ ≤ ∑' bj : Bool × ℕ, dom bj :=
        (hdom_sum.comp_injective henc_inj).tsum_le_tsum_of_inj enc henc_inj
          (fun _ _ ↦ by dsimp [dom]; positivity) (fun _ ↦ le_rfl) hdom_sum
    _ ≤ 4 * Real.exp (A - lamMin * (l : ℝ)) := htsum_dom

/-- **Step 0 Tail Inequality (`main.tex:668`)**: For `n ≥ 1`, `0 < lamMin ≤ lamMax`,
`lamMin I ≼ B ≼ lamMax I`, `0 < ε ≤ 1`, and `l = samplerCutoff n lamMin lamMax ε`,
`Pr_{w ~ D_{Λ, v}}(∃ i, |ξ_i - η_i| > l) < ε / (10 n)`. -/
theorem step_0_tail_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {n : ℕ} (hn : 1 ≤ n) (u : Module.Basis (Fin n) ℤ Λ) {lamMin lamMax ε : ℝ}
    (hlam0 : 0 < lamMin) (hlam : lamMin ≤ lamMax)
    (hlo : loewnerLE (lamMin • 1) (Matrix.gram ℝ fun i : Fin n ↦ (u i : E)))
    (hhi : loewnerLE (Matrix.gram ℝ fun i : Fin n ↦ (u i : E)) (lamMax • 1))
    (v : E) (hε₀ : 0 < ε) (_hε₁ : ε ≤ 1) :
    let l := samplerCutoff n lamMin lamMax ε
    let η := (u.ofZLatticeBasis ℝ Λ).repr v
    ((latticeDiscreteGaussianPMF Λ v).toOuterMeasure
        {w : Λ | ∃ i : Fin n, (l : ℝ) < |(u.repr w i : ℝ) - η i|}).toReal <
      ε / (10 * (n : ℝ)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  subst hm
  intro l η
  let P := latticeDiscreteGaussianPMF Λ v
  have hl1 : 1 ≤ l := le_trans (by norm_num) (two_le_samplerCutoff (m + 1) lamMin lamMax ε)
  have hlaml_ge : ((m + 1 : ℕ) : ℝ) * lamMax / 4 +
      Real.log (40 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / ε) + 2 ≤ lamMin * (l : ℝ) := by
    have hceil : (((m + 1 : ℕ) : ℝ) * lamMax / 4 +
        Real.log (40 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / ε) + 2) / lamMin ≤ (l : ℝ) := by
      dsimp [l, samplerCutoff]
      calc _ ≤ (Nat.ceil _ : ℝ) := Nat.le_ceil _
        _ ≤ (Nat.ceil _ : ℝ) + 2 := le_add_of_nonneg_right (by norm_num)
        _ = _ := by push_cast; ring
    have hmul := (div_le_iff₀ hlam0).mp hceil
    linarith only [hmul]
  have hlaml_one : 1 ≤ lamMin * (l : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (40 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / ε) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hε₀]
      have hsq1 : (1 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
      linarith only [_hε₁, hsq1]
    have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hlam0 hlam
    have hterm_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * lamMax / 4 := by positivity
    linarith only [hlaml_ge, hlog_nn, hterm_nn]
  -- Coordinate bound for arbitrary `i : Fin (m + 1)` by swapping `i` with `Fin.last m`
  have hcoord_tail : ∀ i : Fin (m + 1),
      (P.toOuterMeasure {w : Λ | (l : ℝ) < |(u.repr w i : ℝ) - η i|}).toReal <
        ε / (10 * ((m + 1 : ℕ) : ℝ) ^ 2) := fun i ↦ by
    let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap i (Fin.last m)
    let u' : Module.Basis (Fin (m + 1)) ℤ Λ := u.reindex σ
    have hu'_last : u' (Fin.last m) = u i := by simp [u', σ]
    have hgram_sub : Matrix.gram ℝ (fun j : Fin (m + 1) ↦ (u' j : E)) =
        (Matrix.gram ℝ fun j : Fin (m + 1) ↦ (u j : E)).submatrix σ.symm σ.symm := by
      ext j k; simp [u', Matrix.gram_apply]
    have hlo' : loewnerLE (lamMin • 1) (Matrix.gram ℝ fun j : Fin (m + 1) ↦ (u' j : E)) := by
      have hH : (Matrix.gram ℝ fun j : Fin (m + 1) ↦ (u' j : E)).IsHermitian := by
        ext j k; simp [Matrix.gram_apply, real_inner_comm]
      rw [loewnerLE_iff_forall_quadForm_le (by simp [IsHermitian]) hH]
      intro x
      let x' : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (x.ofLp ∘ σ)
      have hnorm_eq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact σ.sum_comp fun j ↦ ‖x j‖ ^ 2
      have hquad_eq : quadForm (Matrix.gram ℝ fun j : Fin (m + 1) ↦ (u' j : E)) x =
          quadForm (Matrix.gram ℝ fun j : Fin (m + 1) ↦ (u j : E)) x' := by
        rw [hgram_sub, quadForm_eq_dotProduct, quadForm_eq_dotProduct]
        simp only [dotProduct, mulVec, submatrix_apply]
        rw [← σ.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [x', Function.comp_apply, σ.symm_apply_apply]
        congr 1
        rw [← σ.sum_comp]
        simp
      have h := quadForm_le_of_loewnerLE hlo x'
      rwa [quadForm_smul, quadForm_one, hnorm_eq, ← hquad_eq, ← quadForm_one,
        ← quadForm_smul] at h
    have hhi' : loewnerLE (Matrix.gram ℝ fun j : Fin (m + 1) ↦ (u' j : E)) (lamMax • 1) := by
      have hH : (Matrix.gram ℝ fun j : Fin (m + 1) ↦ (u' j : E)).IsHermitian := by
        ext j k; simp [Matrix.gram_apply, real_inner_comm]
      rw [loewnerLE_iff_forall_quadForm_le hH (by simp [IsHermitian])]
      intro x
      let x' : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (x.ofLp ∘ σ)
      have hnorm_eq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact σ.sum_comp fun j ↦ ‖x j‖ ^ 2
      have hquad_eq : quadForm (Matrix.gram ℝ fun j : Fin (m + 1) ↦ (u' j : E)) x =
          quadForm (Matrix.gram ℝ fun j : Fin (m + 1) ↦ (u j : E)) x' := by
        rw [hgram_sub, quadForm_eq_dotProduct, quadForm_eq_dotProduct]
        simp only [dotProduct, mulVec, submatrix_apply]
        rw [← σ.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [x', Function.comp_apply, σ.symm_apply_apply]
        congr 1
        rw [← σ.sum_comp]
        simp
      have h := quadForm_le_of_loewnerLE hhi x'
      rwa [quadForm_smul, quadForm_one, hnorm_eq, ← hquad_eq, ← quadForm_one,
        ← quadForm_smul] at h
    have hrepr_w : ∀ w : Λ, u'.repr w (Fin.last m) = u.repr w i := fun w ↦ by
      simp [u', σ]
    have hrepr_v : (u'.ofZLatticeBasis ℝ Λ).repr v (Fin.last m) = η i := by
      have hv1 : v = ∑ j : Fin (m + 1),
          ((u'.ofZLatticeBasis ℝ Λ).repr v j) • (u' j : E) := by
        conv_lhs => rw [← (u'.ofZLatticeBasis ℝ Λ).sum_repr v]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [u'.ofZLatticeBasis_apply ℝ Λ]
      have hv2 : v = ∑ j : Fin (m + 1),
          ((u'.ofZLatticeBasis ℝ Λ).repr v (σ j)) • (u j : E) := by
        conv_lhs => rw [hv1, ← σ.sum_comp]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [u']
      have hv_apply := congrArg (fun x : E ↦ (u.ofZLatticeBasis ℝ Λ).coord i x) hv2
      rw [map_sum] at hv_apply
      simp_rw [Module.Basis.coord_apply] at hv_apply
      have hrhs : (∑ j : Fin (m + 1),
          ((u.ofZLatticeBasis ℝ Λ).repr (((u'.ofZLatticeBasis ℝ Λ).repr v (σ j)) • (u j : E))) i) =
          (u'.ofZLatticeBasis ℝ Λ).repr v (Fin.last m) := by
        have hstep : ∀ j : Fin (m + 1),
            ((u.ofZLatticeBasis ℝ Λ).repr
              (((u'.ofZLatticeBasis ℝ Λ).repr v (σ j)) • (u j : E))) i =
            if j = i then (u'.ofZLatticeBasis ℝ Λ).repr v (σ j) else 0 := fun j ↦ by
          have huj : (u j : E) = (u.ofZLatticeBasis ℝ Λ) j :=
            (u.ofZLatticeBasis_apply ℝ Λ j).symm
          rw [map_smul, huj, (u.ofZLatticeBasis ℝ Λ).repr_self, Finsupp.smul_apply,
            Finsupp.single_apply]
          by_cases hji : j = i <;> simp [hji]
        simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp [σ]
      exact hrhs.symm.trans hv_apply.symm
    let p_coord : ℤ → ℝ := fun α ↦ (P.toOuterMeasure {w : Λ | u.repr w i = α}).toReal
    have hp_nn : ∀ α, 0 ≤ p_coord α := fun _ ↦ ENNReal.toReal_nonneg
    let fib : Λ → ℤ := fun w ↦ u.repr w i
    have hmap_fib : ∀ α : ℤ, P.map fib α = P.toOuterMeasure {w : Λ | u.repr w i = α} := fun α ↦ by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      rfl
    have hp_sum_one : HasSum p_coord 1 := by
      have h1 : p_coord = fun α : ℤ ↦ ((P.map fib) α).toReal := funext fun α ↦ by rw [hmap_fib]
      rw [h1, ← tsum_pmf_toReal (P.map fib)]
      exact (summable_pmf_toReal (P.map fib)).hasSum
    have hp_le : ∀ α : ℤ, p_coord α ≤
        Real.exp (((m + 1 : ℕ) : ℝ) * lamMax / 4 - lamMin * (η i - (α : ℝ)) ^ 2) := fun α ↦ by
      have h73 := lemma_7_2_part3 Λ u' hlam0 hlam hlo' hhi' v α
      simp_rw [hrepr_w, hrepr_v] at h73
      exact h73
    have htail_eq : (P.toOuterMeasure {w : Λ | (l : ℝ) < |(u.repr w i : ℝ) - η i|}).toReal =
        ∑' α : {α : ℤ // (l : ℝ) < |(α : ℝ) - η i|}, p_coord α.1 := by
      let Tset : Set ℤ := {α : ℤ | (l : ℝ) < |(α : ℝ) - η i|}
      have hpre : {w : Λ | (l : ℝ) < |(u.repr w i : ℝ) - η i|} = fib ⁻¹' Tset := rfl
      have hmap_apply : ∀ α : ℤ, p_coord α = ((P.map fib) α).toReal := fun α ↦ by
        dsimp [p_coord]
        rw [hmap_fib α]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
        ENNReal.tsum_toReal_eq (fun α ↦ by
          by_cases hα : α ∈ Tset
          · rw [Set.indicator_of_mem hα]; exact (P.map fib).apply_ne_top α
          · rw [Set.indicator_of_notMem hα]; simp)]
      classical
      have htoR : ∀ α : ℤ, (Tset.indicator (P.map fib) α).toReal =
          Tset.indicator p_coord α := fun α ↦ by
        by_cases hα : α ∈ Tset <;> simp [hα, hmap_apply]
      simp_rw [htoR]
      have hsplit := (hp_sum_one.summable.indicator Tset).tsum_subtype_add_tsum_subtype_compl Tset
      have hon : (∑' α : Tset, Tset.indicator p_coord α.1) = ∑' α : Tset, p_coord α.1 :=
        tsum_congr fun α ↦ Set.indicator_of_mem α.2 _
      have hoff : (∑' α : (Tsetᶜ : Set ℤ), Tset.indicator p_coord α.1) = 0 := by
        have h0 : ∀ α : (Tsetᶜ : Set ℤ), Tset.indicator p_coord α.1 = 0 := fun α ↦
          Set.indicator_of_notMem α.2 _
        simp_rw [h0]
        exact tsum_zero
      rw [← hsplit, hon, hoff, add_zero]
      rfl
    rw [htail_eq]
    have h4 := tsum_tail_exp_quad_le hp_nn hp_sum_one.summable hl1 hlam0 hlaml_one hp_le
    have hexp_lt : 4 * Real.exp (((m + 1 : ℕ) : ℝ) * lamMax / 4 - lamMin * (l : ℝ)) <
        ε / (10 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      have hexp_le : ((m + 1 : ℕ) : ℝ) * lamMax / 4 - lamMin * (l : ℝ) ≤
          -Real.log (40 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / ε) - 2 := by linarith only [hlaml_ge]
      have hexp_neg2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      calc 4 * Real.exp (((m + 1 : ℕ) : ℝ) * lamMax / 4 - lamMin * (l : ℝ))
          ≤ 4 * Real.exp (-Real.log (40 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / ε) - 2) := by gcongr
        _ = 4 * (ε / (40 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) * Real.exp (-2) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div]
            ring
        _ < 4 * (ε / (40 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) * 1 := by
            exact mul_lt_mul_of_pos_left hexp_neg2 (by positivity)
        _ = ε / (10 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by field_simp; ring
        _ ≤ ε / (10 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
            refine div_le_div_of_nonneg_left hε₀.le (by positivity) ?_
            have hsq_le : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
            linarith only [hsq_le]
    exact h4.trans_lt hexp_lt
  -- Union bound over `i : Fin (m + 1)`
  let E_i : Fin (m + 1) → Set Λ := fun i ↦ {w : Λ | (l : ℝ) < |(u.repr w i : ℝ) - η i|}
  have hunion : {w : Λ | ∃ i : Fin (m + 1), (l : ℝ) < |(u.repr w i : ℝ) - η i|} =
      ⋃ i : Fin (m + 1), E_i i := by ext w; simp [E_i]
  rw [hunion]
  have hsub_enn : P.toOuterMeasure (⋃ i : Fin (m + 1), E_i i) ≤
      ∑ i : Fin (m + 1), P.toOuterMeasure (E_i i) :=
    measure_iUnion_fintype_le P.toOuterMeasure E_i
  have hterm_ne_top : ∀ i : Fin (m + 1), P.toOuterMeasure (E_i i) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((P.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
        ((P.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)))
  have hsum_ne_top : (∑ i : Fin (m + 1), P.toOuterMeasure (E_i i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ hterm_ne_top i
  have hreal_le : (P.toOuterMeasure (⋃ i : Fin (m + 1), E_i i)).toReal ≤
      ∑ i : Fin (m + 1), (P.toOuterMeasure (E_i i)).toReal :=
    (ENNReal.toReal_mono hsum_ne_top hsub_enn).trans_eq
      (ENNReal.toReal_sum fun i _ ↦ hterm_ne_top i)
  have hstrict_sum : (∑ i : Fin (m + 1), (P.toOuterMeasure (E_i i)).toReal) <
      ∑ _i : Fin (m + 1), (ε / (10 * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hcoord_tail i
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hstrict_sum
  have hrhs_eq : ((m + 1 : ℕ) : ℝ) * (ε / (10 * ((m + 1 : ℕ) : ℝ) ^ 2)) =
      ε / (10 * ((m + 1 : ℕ) : ℝ)) := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm1]
  exact hreal_le.trans_lt (hstrict_sum.trans_eq hrhs_eq)

/-! ## Section 7.3 & Section 2.4: Constructive Coordinate-Slicing Sampler and Theorem 7.4 -/

/-- Coordinate discrete Gaussian PMF on `Fin m → ℤ` for a positive-definite `B` and shift `η`. -/
@[nolint defsWithUnderscore]
noncomputable def coordDiscreteGaussianPMF {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (η : EuclideanSpace ℝ (Fin m)) : PMF (Fin m → ℤ) := by
  classical
  exact if hB : B.PosDef then
    pmfOfNormalizedReal
      (fun ξ : Fin m → ℤ ↦
        Real.exp (-((fun i ↦ (ξ i : ℝ) - η i) ⬝ᵥ (B *ᵥ fun i ↦ (ξ i : ℝ) - η i))) /
          B.posDefThetaShift η)
      (fun _ ↦ div_nonneg (Real.exp_pos _).le (hB.posDefThetaShift_pos η).le)
      (by
        have hpos := hB.posDefThetaShift_pos η
        have hsum : HasSum (fun ξ : Fin m → ℤ ↦
            Real.exp (-((fun i ↦ (ξ i : ℝ) - η i) ⬝ᵥ (B *ᵥ fun i ↦ (ξ i : ℝ) - η i))))
            (B.posDefThetaShift η) := by
          rw [Matrix.posDefThetaShift_def]
          exact (hB.summable_posDefThetaShift η).hasSum
        have hdiv := hsum.div_const (B.posDefThetaShift η)
        rwa [div_self hpos.ne'] at hdiv)
  else PMF.pure 0

theorem toReal_coordDiscreteGaussianPMF_apply {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.PosDef) (η : EuclideanSpace ℝ (Fin m)) (ξ : Fin m → ℤ) :
    (coordDiscreteGaussianPMF B η ξ).toReal =
      Real.exp (-((fun i ↦ (ξ i : ℝ) - η i) ⬝ᵥ (B *ᵥ fun i ↦ (ξ i : ℝ) - η i))) /
        B.posDefThetaShift η := by
  classical
  simp only [coordDiscreteGaussianPMF, hB, ↓reduceDIte, toReal_pmfOfNormalizedReal_apply]

/-- Bijection `(Fin n → ℤ) → Λ` mapping integer coordinates `ξ` to `∑ i, ξ i • u i`. -/
@[nolint defsWithUnderscore]
noncomputable def basisVecMap {E : Type*} [NormedAddCommGroup E] {Λ : Submodule ℤ E} {n : ℕ}
    (u : Module.Basis (Fin n) ℤ Λ) (ξ : Fin n → ℤ) : Λ :=
  ∑ i : Fin n, ξ i • u i

theorem basisVecMap_def {E : Type*} [NormedAddCommGroup E] {Λ : Submodule ℤ E} {n : ℕ}
    (u : Module.Basis (Fin n) ℤ Λ) (ξ : Fin n → ℤ) :
    basisVecMap u ξ = ∑ i : Fin n, ξ i • u i := by
  rfl

/-- Bijection `(Fin n → ℤ) ≃ Λ` induced by a `ℤ`-basis `u` of `Λ` (`main.tex:580-581`). -/
@[nolint defsWithUnderscore]
noncomputable def basisVecEquiv {E : Type*} [NormedAddCommGroup E] {Λ : Submodule ℤ E} {n : ℕ}
    (u : Module.Basis (Fin n) ℤ Λ) : (Fin n → ℤ) ≃ Λ where
  toFun := basisVecMap u
  invFun w := fun i ↦ u.repr w i
  left_inv ξ := by
    ext i
    simp [basisVecMap, map_sum, u.repr_self, Finsupp.single_apply]
  right_inv w := by
    simp [basisVecMap, u.sum_repr]

theorem coe_basisVecEquiv {E : Type*} [NormedAddCommGroup E] {Λ : Submodule ℤ E} {n : ℕ}
    (u : Module.Basis (Fin n) ℤ Λ) :
    (basisVecEquiv u : (Fin n → ℤ) → Λ) = basisVecMap u := by
  rfl

theorem map_basisVecMap_coordDiscreteGaussianPMF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (u : Module.Basis (Fin n) ℤ Λ) (v : E) :
    let B := Matrix.gram ℝ fun i : Fin n ↦ (u i : E)
    let η : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (⇑((u.ofZLatticeBasis ℝ Λ).repr v))
    (coordDiscreteGaussianPMF B η).map (basisVecMap u) = latticeDiscreteGaussianPMF Λ v := by
  intro B η
  have hB : B.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [B, Matrix.gram_apply, real_inner_comm], fun x hx ↦ ?_⟩
    rw [← star_trivial x, Matrix.star_dotProduct_gram_mulVec, real_inner_self_pos]
    intro hsum
    have hsum' : ∑ i : Fin n, x i • (u.ofZLatticeBasis ℝ Λ) i = 0 := by
      simpa [u.ofZLatticeBasis_apply ℝ Λ] using hsum
    exact hx (funext fun i ↦
      (linearIndependent_iff'.mp (u.ofZLatticeBasis ℝ Λ).linearIndependent)
        Finset.univ x hsum' i (Finset.mem_univ i))
  ext w
  rw [← ENNReal.toReal_eq_toReal_iff' ((PMF.map _ _).apply_ne_top w)
    ((latticeDiscreteGaussianPMF Λ v).apply_ne_top w)]
  have hmap_w : (coordDiscreteGaussianPMF B η).map (basisVecMap u) w =
      coordDiscreteGaussianPMF B η ((basisVecEquiv u).symm w) := by
    classical
    change (coordDiscreteGaussianPMF B η).map (basisVecEquiv u) w = _
    rw [PMF.map_apply, tsum_eq_single ((basisVecEquiv u).symm w)]
    · simp
    · intro ξ hξ
      have hne : w ≠ basisVecEquiv u ξ := fun heq ↦
        hξ ((basisVecEquiv u).injective (by simp [← heq]))
      simp [hne]
  rw [hmap_w, toReal_coordDiscreteGaussianPMF_apply hB, toReal_latticeDiscreteGaussianPMF_apply]
  have hθ : ZLattice.shiftedTheta Λ 1 v = B.posDefThetaShift η := by
    simpa [B, η, one_smul] using ZLattice.shiftedTheta_eq_posDefThetaShift_gram Λ u 1 v
  rw [hθ]
  congr 2
  have hw_sum : (w : E) - v =
      ∑ i : Fin n, (((basisVecEquiv u).symm w i : ℝ) - η i) • (u i : E) := by
    have hw1 : (w : E) = ∑ i : Fin n, ((basisVecEquiv u).symm w i : ℝ) • (u i : E) := by
      have hw0 : w = ∑ i : Fin n, u.repr w i • u i := (u.sum_repr w).symm
      have hc := congrArg (Subtype.val : Λ → E) hw0
      rw [Submodule.coe_sum] at hc
      exact hc.trans (Finset.sum_congr rfl fun i _ ↦ by
        rw [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]; rfl)
    have hv1 : v = ∑ i : Fin n, η i • (u i : E) := by
      conv_lhs => rw [← (u.ofZLatticeBasis ℝ Λ).sum_repr v]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [u.ofZLatticeBasis_apply ℝ Λ i]
    rw [hw1, hv1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  rw [← real_inner_self_eq_norm_sq, hw_sum, ← Matrix.star_dotProduct_gram_mulVec, star_trivial]

/-- Independent product distribution of a `Fin k`-indexed family of `PMF`s. -/
@[nolint defsWithUnderscore]
noncomputable def pmfPiFin {α : Type*} : ∀ {k : ℕ}, (Fin k → PMF α) → PMF (Fin k → α)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, F =>
    (pmfPiFin (fun i : Fin k ↦ F (Fin.castSucc i))).bind fun xs ↦
      (F (Fin.last k)).bind fun x_last ↦ PMF.pure (Fin.snoc xs x_last)

lemma mem_support_pmfPiFin {α : Type*} {k : ℕ} {F : Fin k → PMF α} {xs : Fin k → α}
    (hxs : xs ∈ (pmfPiFin F).support) :
    ∀ j : Fin k, xs j ∈ (F j).support := by
  induction k with
  | zero => intro j; exact Fin.elim0 j
  | succ k ih =>
    rw [pmfPiFin, PMF.mem_support_bind_iff] at hxs
    rcases hxs with ⟨ys, hys, hrest⟩
    rw [PMF.mem_support_bind_iff] at hrest
    rcases hrest with ⟨y_last, hlast, hpure⟩
    rw [PMF.mem_support_pure_iff] at hpure
    subst hpure
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa using hlast
    · simpa using ih hys i

lemma toOuterMeasure_pmfPiFin_bad_le {α : Type*} :
    ∀ {k : ℕ} (F : Fin k → PMF α) (Bad : Fin k → Set α) {δ : ℝ},
      0 ≤ δ →
      (∀ j : Fin k, (F j).toOuterMeasure (Bad j) ≤ ENNReal.ofReal δ) →
      (pmfPiFin F).toOuterMeasure {xs | ∃ j : Fin k, xs j ∈ Bad j} ≤
        ENNReal.ofReal ((k : ℝ) * δ)
  | 0, _, _, δ, _, _ => by simp
  | k + 1, F, Bad, δ, hδ, hBad => by
    classical
    let F' : Fin k → PMF α := fun i ↦ F (Fin.castSucc i)
    let Bad' : Fin k → Set α := fun i ↦ Bad (Fin.castSucc i)
    have ih := toOuterMeasure_pmfPiFin_bad_le F' Bad' hδ (fun i ↦ hBad (Fin.castSucc i))
    have hlast := hBad (Fin.last k)
    let S : Set (Fin (k + 1) → α) := {xs | ∃ j : Fin (k + 1), xs j ∈ Bad j}
    let S₁ : Set (Fin (k + 1) → α) := {xs | ∃ i : Fin k, xs (Fin.castSucc i) ∈ Bad (Fin.castSucc i)}
    let S₂ : Set (Fin (k + 1) → α) := {xs | xs (Fin.last k) ∈ Bad (Fin.last k)}
    have hS_sub : S ⊆ S₁ ∪ S₂ := by
      intro xs ⟨j, hj⟩
      revert hj
      refine Fin.lastCases (fun h ↦ Or.inr h) (fun i h ↦ Or.inl ⟨i, h⟩) j
    have hunion : (pmfPiFin F).toOuterMeasure S ≤
        (pmfPiFin F).toOuterMeasure S₁ + (pmfPiFin F).toOuterMeasure S₂ := by
      have hmono : (pmfPiFin F).toOuterMeasure S ≤ (pmfPiFin F).toOuterMeasure (S₁ ∪ S₂) :=
        (pmfPiFin F).toOuterMeasure.mono hS_sub
      exact hmono.trans (measure_union_le S₁ S₂)
    have hS₁ : (pmfPiFin F).toOuterMeasure S₁ =
        (pmfPiFin F').toOuterMeasure {ys | ∃ i : Fin k, ys i ∈ Bad' i} := by
      rw [pmfPiFin, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun ys ↦ ?_
      rw [PMF.toOuterMeasure_bind_apply]
      have hinner : (∑' y_last : α, F (Fin.last k) y_last *
          (PMF.pure (Fin.snoc ys y_last)).toOuterMeasure S₁) =
          if ∃ i : Fin k, ys i ∈ Bad' i then 1 else 0 := by
        have hterm : ∀ y_last : α,
            F (Fin.last k) y_last * (PMF.pure (Fin.snoc ys y_last)).toOuterMeasure S₁ =
            F (Fin.last k) y_last * if ∃ i : Fin k, ys i ∈ Bad' i then 1 else 0 := fun y_last ↦ by
          rw [PMF.toOuterMeasure_pure_apply]
          have hmem : (Fin.snoc ys y_last ∈ S₁) ↔ (∃ i : Fin k, ys i ∈ Bad' i) := by
            simp [S₁, Bad']
          congr 2
          exact propext hmem
        refine (tsum_congr hterm).trans ?_
        rw [ENNReal.tsum_mul_right, (F (Fin.last k)).tsum_coe, one_mul]
      rw [hinner]
      by_cases h : ∃ i : Fin k, ys i ∈ Bad' i <;> simp [h, F']
    have hS₂ : (pmfPiFin F).toOuterMeasure S₂ =
        (F (Fin.last k)).toOuterMeasure (Bad (Fin.last k)) := by
      rw [pmfPiFin, PMF.toOuterMeasure_bind_apply]
      have hpt : ∀ ys : Fin k → α,
          ((F (Fin.last k)).bind fun x_last ↦ PMF.pure (Fin.snoc ys x_last)).toOuterMeasure S₂ =
          (F (Fin.last k)).toOuterMeasure (Bad (Fin.last k)) := fun ys ↦ by
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun y_last ↦ ?_
        rw [PMF.toOuterMeasure_pure_apply]
        have hmem : (Fin.snoc ys y_last ∈ S₂) ↔ y_last ∈ Bad (Fin.last k) := by simp [S₂]
        by_cases hy : y_last ∈ Bad (Fin.last k)
        · have hs : Fin.snoc ys y_last ∈ S₂ := hmem.mpr hy
          simp [hs, hy]
        · have hs : Fin.snoc ys y_last ∉ S₂ := mt hmem.mp hy
          simp [hs, hy]
      refine (tsum_congr fun ys ↦ congrArg (pmfPiFin F' ys * ·) (hpt ys)).trans ?_
      rw [ENNReal.tsum_mul_right, (pmfPiFin F').tsum_coe, one_mul]
    calc (pmfPiFin F).toOuterMeasure S
        ≤ (pmfPiFin F).toOuterMeasure S₁ + (pmfPiFin F).toOuterMeasure S₂ := hunion
      _ = (pmfPiFin F').toOuterMeasure {ys | ∃ i : Fin k, ys i ∈ Bad' i} +
            (F (Fin.last k)).toOuterMeasure (Bad (Fin.last k)) := by rw [hS₁, hS₂]
      _ ≤ ENNReal.ofReal ((k : ℝ) * δ) + ENNReal.ofReal δ := add_le_add ih hlast
      _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * δ) := by
          rw [← ENNReal.ofReal_add (by positivity) hδ]
          congr 1; push_cast; ring

/-- Finite normalized probability mass function on `Fin k` proportional to `max 0 (w j)`, with
deterministic fallback `j₀` if all weights are nonpositive. -/
@[nolint defsWithUnderscore]
noncomputable def finiteNormalizedPMF {k : ℕ} (w : Fin k → ℝ) (j₀ : Fin k) : PMF (Fin k) :=
  let wPos : Fin k → ℝ := fun j ↦ max 0 (w j)
  let Z : ℝ := ∑ j : Fin k, wPos j
  if hZ : 0 < Z then
    PMF.ofFintype (fun j ↦ ENNReal.ofReal (wPos j / Z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (le_max_left 0 _) hZ.le,
        ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])
  else PMF.pure j₀

lemma toReal_finiteNormalizedPMF_of_pos {k : ℕ} {w : Fin k → ℝ} (j₀ : Fin k)
    (hw_nn : ∀ j, 0 ≤ w j) (hZ : 0 < ∑ j : Fin k, w j) (j : Fin k) :
    (finiteNormalizedPMF w j₀ j).toReal = w j / ∑ i : Fin k, w i := by
  have hwPos : ∀ i : Fin k, max 0 (w i) = w i := fun i ↦ max_eq_right (hw_nn i)
  have hsum : (∑ i : Fin k, max 0 (w i)) = ∑ i : Fin k, w i :=
    Finset.sum_congr rfl fun i _ ↦ hwPos i
  unfold finiteNormalizedPMF
  dsimp only
  simp_rw [hsum, hwPos]
  simp only [hZ, ↓reduceDIte, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (hw_nn j) hZ.le)

/-- Integer window candidate `α_j = ⌊η_last + 1/2⌋ - (l + 1) + j` at Step `k`. -/
@[nolint defsWithUnderscore]
noncomputable def windowInt (η_last : ℝ) (l : ℕ) (j : Fin (2 * l + 3)) : ℤ :=
  Int.floor (η_last + 1 / 2) - ((l : ℤ) + 1) + (j.1 : ℤ)

theorem windowInt_def (η_last : ℝ) (l : ℕ) (j : Fin (2 * l + 3)) :
    windowInt η_last l j = Int.floor (η_last + 1 / 2) - ((l : ℤ) + 1) + (j.1 : ℤ) := by
  rfl

lemma windowInt_injective (η_last : ℝ) (l : ℕ) :
    Function.Injective (windowInt η_last l) := by
  intro j₁ j₂ h
  rw [windowInt_def, windowInt_def] at h
  exact Fin.ext (by omega)

lemma exists_windowInt_of_abs_sub_le (η_last : ℝ) (l : ℕ) {α : ℤ}
    (hα : |(α : ℝ) - η_last| ≤ (l : ℝ)) :
    ∃ j : Fin (2 * l + 3), windowInt η_last l j = α := by
  let ν₀ : ℤ := Int.floor (η_last + 1 / 2)
  have hν₀ : |η_last - (ν₀ : ℝ)| ≤ 1 / 2 := abs_sub_roundInt_le_half η_last
  have hdiff : |(α : ℝ) - (ν₀ : ℝ)| ≤ (l : ℝ) + 1 / 2 :=
    (abs_sub_le (α : ℝ) η_last (ν₀ : ℝ)).trans (add_le_add hα hν₀)
  have hlo_r : -((l : ℝ) + 1 / 2) ≤ (α : ℝ) - (ν₀ : ℝ) := (abs_le.mp hdiff).1
  have hhi_r : (α : ℝ) - (ν₀ : ℝ) ≤ (l : ℝ) + 1 / 2 := (abs_le.mp hdiff).2
  have hlo_z : -((l : ℤ) + 1) ≤ α - ν₀ := by
    by_contra hlt; push Not at hlt
    have hr : (α : ℝ) - (ν₀ : ℝ) ≤ -((l : ℝ) + 2) := by
      have : α - ν₀ ≤ -((l : ℤ) + 2) := by omega
      have hcast : ((α - ν₀ : ℤ) : ℝ) ≤ ((-((l : ℤ) + 2) : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    linarith
  have hhi_z : α - ν₀ ≤ (l : ℤ) + 1 := by
    by_contra hgt; push Not at hgt
    have hr : (l : ℝ) + 2 ≤ (α : ℝ) - (ν₀ : ℝ) := by
      have : (l : ℤ) + 2 ≤ α - ν₀ := by omega
      have hcast : (((l : ℤ) + 2 : ℤ) : ℝ) ≤ ((α - ν₀ : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    linarith
  let idx : ℕ := (α - (ν₀ - ((l : ℤ) + 1))).toNat
  have hidx_lt : idx < 2 * l + 3 := by dsimp [idx]; omega
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  rw [windowInt_def]
  dsimp [idx, ν₀]
  omega

/-- Schur-complement projected coordinate shift `η'(α) ∈ ℝ^m` for Step `k` of Algorithm 7.3. -/
@[nolint defsWithUnderscore]
noncomputable def schurShift {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (η : EuclideanSpace ℝ (Fin (m + 1))) (α : ℤ) : EuclideanSpace ℝ (Fin m) :=
  let B' : Matrix (Fin m) (Fin m) ℝ := B.submatrix Fin.castSucc Fin.castSucc
  let b_col : Fin m → ℝ := fun i ↦ B (Fin.castSucc i) (Fin.last m)
  let d_vec : Fin m → ℝ := B'⁻¹ *ᵥ b_col
  WithLp.toLp 2 fun i ↦ η (Fin.castSucc i) + d_vec i * (η (Fin.last m) - (α : ℝ))

theorem schurShift_def {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (η : EuclideanSpace ℝ (Fin (m + 1))) (α : ℤ) :
    schurShift B η α =
      WithLp.toLp 2 fun i ↦
        η (Fin.castSucc i) +
          ((B.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
            fun j ↦ B (Fin.castSucc j) (Fin.last m)) i *
            (η (Fin.last m) - (α : ℝ)) := by
  rfl

/-- Schur-complement squared hyperplane distance `γ_last * (η_last - α)^2` for Step `k`. -/
@[nolint defsWithUnderscore]
noncomputable def schurDistSq {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (η : EuclideanSpace ℝ (Fin (m + 1))) (α : ℤ) : ℝ :=
  let B' : Matrix (Fin m) (Fin m) ℝ := B.submatrix Fin.castSucc Fin.castSucc
  let b_col : Fin m → ℝ := fun i ↦ B (Fin.castSucc i) (Fin.last m)
  (B (Fin.last m) (Fin.last m) - b_col ⬝ᵥ (B'⁻¹ *ᵥ b_col)) * (η (Fin.last m) - (α : ℝ)) ^ 2

theorem schurDistSq_def {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (η : EuclideanSpace ℝ (Fin (m + 1))) (α : ℤ) :
    schurDistSq B η α =
      (B (Fin.last m) (Fin.last m) -
        (fun i ↦ B (Fin.castSucc i) (Fin.last m)) ⬝ᵥ
          ((B.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
            fun i ↦ B (Fin.castSucc i) (Fin.last m))) *
        (η (Fin.last m) - (α : ℝ)) ^ 2 := by
  rfl

private lemma dotProduct_snoc_eq_schur_real {m : ℕ} {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hB : B.PosDef) (η : EuclideanSpace ℝ (Fin (m + 1))) (ξ' : Fin m → ℝ) (α : ℤ) :
    let ξ : Fin (m + 1) → ℝ := Fin.snoc ξ' (α : ℝ)
    let B' := B.submatrix Fin.castSucc Fin.castSucc
    ((fun i ↦ ξ i - η i) ⬝ᵥ (B *ᵥ fun i ↦ ξ i - η i)) =
      schurDistSq B η α +
        ((fun i ↦ ξ' i - (schurShift B η α) i) ⬝ᵥ
          (B' *ᵥ fun i ↦ ξ' i - (schurShift B η α) i)) := by
  intro ξ B'
  have hB' : B'.PosDef := hB.submatrix (Fin.castSucc_injective m)
  have hB'_unit : IsUnit B'.det := isUnit_iff_ne_zero.mpr hB'.det_pos.ne'
  let b_col : Fin m → ℝ := fun i ↦ B (Fin.castSucc i) (Fin.last m)
  let d_vec : Fin m → ℝ := B'⁻¹ *ᵥ b_col
  have hBd : B' *ᵥ d_vec = b_col := by
    dsimp [d_vec]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv B' hB'_unit, one_mulVec]
  have hsymm : ∀ i j, B i j = B j i := fun i j ↦ by
    have := congr_fun (congr_fun hB.isHermitian j) i
    simpa using this
  have hsymm' : ∀ i j, B' i j = B' j i := fun i j ↦ hsymm (Fin.castSucc i) (Fin.castSucc j)
  let x' : Fin m → ℝ := fun i ↦ ξ' i - η (Fin.castSucc i)
  let xm : ℝ := (α : ℝ) - η (Fin.last m)
  have hlhs : ((fun i ↦ ξ i - η i) ⬝ᵥ (B *ᵥ fun i ↦ ξ i - η i)) =
      x' ⬝ᵥ (B' *ᵥ x') + 2 * xm * (x' ⬝ᵥ b_col) + B (Fin.last m) (Fin.last m) * xm ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, ξ, Fin.snoc_castSucc, Fin.snoc_last]
    have hlast_row : ∑ j : Fin m, B (Fin.last m) (Fin.castSucc j) * x' j =
        ∑ i : Fin m, x' i * b_col i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsymm (Fin.last m) (Fin.castSucc i)]
      dsimp [b_col]; ring
    change (∑ i : Fin m, x' i * (∑ j : Fin m, B' i j * x' j + b_col i * xm)) +
        xm * (∑ j : Fin m, B (Fin.last m) (Fin.castSucc j) * x' j +
          B (Fin.last m) (Fin.last m) * xm) = _
    rw [hlast_row]
    simp only [mul_add, Finset.sum_add_distrib]
    have hpull : (∑ i : Fin m, x' i * (b_col i * xm)) = xm * ∑ i : Fin m, x' i * b_col i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpull]
    ring
  have hrhs_vec : (fun i : Fin m ↦ ξ' i - (schurShift B η α) i) = x' + xm • d_vec := by
    ext i
    simp only [schurShift_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x', xm, d_vec, b_col, B']
    change ξ' i - (η (Fin.castSucc i) + (B'⁻¹ *ᵥ b_col) i * (η (Fin.last m) - (α : ℝ))) = _
    ring
  have hdBx : (xm • d_vec) ⬝ᵥ (B' *ᵥ x') = xm * (x' ⬝ᵥ b_col) := by
    have hB'tr : B'ᵀ = B' := by ext i j; exact hsymm' j i
    have hdBx0 : d_vec ⬝ᵥ (B' *ᵥ x') = x' ⬝ᵥ b_col := by
      calc d_vec ⬝ᵥ (B' *ᵥ x')
          = (d_vec ᵥ* B') ⬝ᵥ x' := dotProduct_mulVec d_vec B' x'
        _ = (d_vec ᵥ* B'ᵀ) ⬝ᵥ x' := by rw [hB'tr]
        _ = (B' *ᵥ d_vec) ⬝ᵥ x' := by rw [vecMul_transpose]
        _ = x' ⬝ᵥ b_col := by rw [hBd, dotProduct_comm]
    rw [smul_dotProduct, hdBx0, smul_eq_mul]
  rw [hlhs, hrhs_vec, schurDistSq_def]
  change _ = (B (Fin.last m) (Fin.last m) - b_col ⬝ᵥ d_vec) * (η (Fin.last m) - (α : ℝ)) ^ 2 +
    (x' + xm • d_vec) ⬝ᵥ (B' *ᵥ (x' + xm • d_vec))
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, mulVec_smul, dotProduct_smul,
    dotProduct_smul, hBd, hdBx]
  simp only [smul_dotProduct, smul_eq_mul, dotProduct_comm d_vec b_col, xm]
  ring

private lemma dotProduct_snoc_eq_schur {m : ℕ} {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hB : B.PosDef) (η : EuclideanSpace ℝ (Fin (m + 1))) (ξ' : Fin m → ℤ) (α : ℤ) :
    let ξ : Fin (m + 1) → ℤ := Fin.snoc ξ' α
    let B' := B.submatrix Fin.castSucc Fin.castSucc
    ((fun i ↦ (ξ i : ℝ) - η i) ⬝ᵥ (B *ᵥ fun i ↦ (ξ i : ℝ) - η i)) =
      schurDistSq B η α +
        ((fun i ↦ (ξ' i : ℝ) - (schurShift B η α) i) ⬝ᵥ
          (B' *ᵥ fun i ↦ (ξ' i : ℝ) - (schurShift B η α) i)) := by
  intro ξ B'
  let v_snoc : Fin (m + 1) → ℝ := Fin.snoc (fun j : Fin m ↦ (ξ' j : ℝ)) (α : ℝ)
  have hcast : (fun i : Fin (m + 1) ↦ (ξ i : ℝ)) = v_snoc := by
    ext i
    refine Fin.lastCases (by simp [ξ, v_snoc]) (fun j ↦ by simp [ξ, v_snoc]) i
  have hv : (fun i : Fin (m + 1) ↦ (ξ i : ℝ) - η i) = fun i ↦ v_snoc i - η i := by
    ext i; rw [← hcast]
  rw [hv]
  exact dotProduct_snoc_eq_schur_real hB η (fun j ↦ (ξ' j : ℝ)) α

/-- Marginal distribution of the last coordinate `ξ_m` under `coordDiscreteGaussianPMF B η`. -/
@[nolint defsWithUnderscore]
noncomputable def coordMarginalPMF {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (η : EuclideanSpace ℝ (Fin (m + 1))) : PMF ℤ :=
  (coordDiscreteGaussianPMF B η).map fun ξ ↦ ξ (Fin.last m)

lemma coordDiscreteGaussianPMF_succ_eq_bind {m : ℕ}
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hB : B.PosDef)
    (η : EuclideanSpace ℝ (Fin (m + 1))) :
    let B' := B.submatrix Fin.castSucc Fin.castSucc
    (∀ α : ℤ, (coordMarginalPMF B η α).toReal =
      Real.exp (-schurDistSq B η α) * B'.posDefThetaShift (schurShift B η α) /
        B.posDefThetaShift η) ∧
    coordDiscreteGaussianPMF B η =
      (coordMarginalPMF B η).bind fun α ↦
        (coordDiscreteGaussianPMF B' (schurShift B η α)).map fun ξ' ↦ Fin.snoc ξ' α := by
  intro B'
  have hB' : B'.PosDef := hB.submatrix (Fin.castSucc_injective m)
  have hθ_pos := hB.posDefThetaShift_pos η
  let snocEquiv : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) :=
    { toFun := fun p ↦ Fin.snoc p.2 p.1
      invFun := fun ξ ↦ (ξ (Fin.last m), ξ ∘ Fin.castSucc)
      left_inv := fun ⟨α, ξ'⟩ ↦ by ext <;> simp
      right_inv := fun ξ ↦ by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i }
  have hmarg : ∀ α : ℤ, (coordMarginalPMF B η α).toReal =
      Real.exp (-schurDistSq B η α) * B'.posDefThetaShift (schurShift B η α) /
        B.posDefThetaShift η := fun α ↦ by
    classical
    rw [coordMarginalPMF, PMF.map_apply, ENNReal.tsum_toReal_eq (fun ξ ↦ by
      split_ifs
      · exact (coordDiscreteGaussianPMF B η).apply_ne_top ξ
      · simp)]
    let f : (Fin (m + 1) → ℤ) → ℝ := fun ξ ↦
      (if α = ξ (Fin.last m) then coordDiscreteGaussianPMF B η ξ else 0).toReal
    have hf_sum : Summable f :=
      Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
        (fun ξ ↦ by dsimp [f]; split_ifs <;> simp)
        (summable_pmf_toReal (coordDiscreteGaussianPMF B η))
    have hsum_prod : Summable (f ∘ snocEquiv) := snocEquiv.summable_iff.mpr hf_sum
    have hsum_fib : ∀ β : ℤ, Summable fun ξ' : Fin m → ℤ ↦ (f ∘ snocEquiv) (β, ξ') :=
      fun β ↦ hsum_prod.comp_injective (Prod.mk_right_injective β)
    rw [← snocEquiv.tsum_eq]
    refine (tsum_congr (g := f ∘ snocEquiv) fun c ↦ ?_).trans ?_
    · dsimp [f]
      congr 1
      split_ifs <;> rfl
    rw [hsum_prod.tsum_prod' hsum_fib, tsum_eq_single α]
    · simp only [Function.comp_apply, f, snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last, ↓reduceIte,
        toReal_coordDiscreteGaussianPMF_apply hB, div_eq_mul_inv]
      rw [tsum_mul_right]
      congr 1
      simp_rw [dotProduct_snoc_eq_schur hB η _ α, neg_add, Real.exp_add]
      rw [tsum_mul_left, Matrix.posDefThetaShift_def]
    · intro β hβ
      have h0 : ∀ ξ' : Fin m → ℤ, (f ∘ snocEquiv) (β, ξ') = 0 := fun ξ' ↦ by
        simp [f, snocEquiv, hβ.symm]
      simp_rw [h0]
      exact tsum_zero
  refine ⟨hmarg, ?_⟩
  ext ξ
  rw [← ENNReal.toReal_eq_toReal_iff' ((coordDiscreteGaussianPMF B η).apply_ne_top ξ)
    (PMF.apply_ne_top _ ξ)]
  let ξ' : Fin m → ℤ := ξ ∘ Fin.castSucc
  let α : ℤ := ξ (Fin.last m)
  have hξ_eq : ξ = Fin.snoc ξ' α := (snocEquiv.right_inv ξ).symm
  rw [toReal_bind_apply, tsum_eq_single α]
  · have hmap_apply : ((coordDiscreteGaussianPMF B' (schurShift B η α)).map
        (fun ζ ↦ Fin.snoc ζ α) ξ) = coordDiscreteGaussianPMF B' (schurShift B η α) ξ' := by
      classical
      rw [PMF.map_apply, tsum_eq_single ξ']
      · simp only [hξ_eq, ↓reduceIte]
      · intro ζ hζ
        have hne : ξ ≠ Fin.snoc ζ α := fun heq ↦ hζ (funext fun i ↦ by
          have hi := congr_fun heq (Fin.castSucc i)
          simpa [ξ'] using hi.symm)
        simp [hne]
    rw [hmarg α, hmap_apply, toReal_coordDiscreteGaussianPMF_apply hB',
      toReal_coordDiscreteGaussianPMF_apply hB]
    conv_lhs => rw [hξ_eq]
    rw [dotProduct_snoc_eq_schur hB η ξ' α, neg_add, Real.exp_add]
    have hθ'_pos := (hB'.posDefThetaShift_pos (schurShift B η α)).ne'
    dsimp [B'] at hθ'_pos ⊢
    field_simp [hθ_pos.ne', hθ'_pos]
  · intro β hβ
    have h0 :
        (coordDiscreteGaussianPMF B' (schurShift B η β)).map (fun ζ ↦ Fin.snoc ζ β) ξ = 0 := by
      classical
      rw [PMF.map_apply]
      refine (tsum_congr fun ζ ↦ ?_).trans tsum_zero
      have hne : ξ ≠ Fin.snoc ζ β := fun heq ↦ hβ (by
        have := congr_fun heq (Fin.last m); simpa [α] using this.symm)
      simp [hne]
    rw [h0]
    simp


-- Matrix Banaszczyk inequality via `exp(t) + exp(-t) ≥ 2` and nearest-integer shift
private lemma posDefTheta_le_exp_mul_posDefThetaShift {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.PosDef) {lamMax : ℝ} (hlam_nn : 0 ≤ lamMax)
    (hhi : loewnerLE B (lamMax • 1)) (η : EuclideanSpace ℝ (Fin m)) :
    B.posDefTheta ≤ Real.exp ((m : ℝ) * lamMax / 4) * B.posDefThetaShift η := by
  let ν : Fin m → ℤ := fun i ↦ Int.floor (η i + 1 / 2)
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ η i - (ν i : ℝ)
  have hshift_eq : B.posDefThetaShift η = B.posDefThetaShift y := by
    rw [Matrix.posDefThetaShift_def, Matrix.posDefThetaShift_def,
      ← (Equiv.addRight ν).tsum_eq]
    refine tsum_congr fun x ↦ congrArg Real.exp (congrArg Neg.neg ?_)
    have hv : (fun i ↦ (((Equiv.addRight ν x) i : ℝ) - η i)) =
        fun i ↦ (x i : ℝ) - y i := by
      ext i
      change ((x i + ν i : ℤ) : ℝ) - η i = (x i : ℝ) - (η i - (ν i : ℝ))
      push_cast
      ring
    rw [hv]
  have hsymm : Bᵀ = B := by
    ext i j
    have := congr_fun (congr_fun hB.isHermitian i) j
    simpa using this
  have hpair : ∀ x : Fin m → ℤ,
      Real.exp (-(y.ofLp ⬝ᵥ (B *ᵥ y.ofLp))) *
          Real.exp (-((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)))) ≤
        (1 / 2 : ℝ) *
          (Real.exp (-((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ) - y i))) +
            Real.exp (-((fun i ↦ ((-x) i : ℝ) - y i) ⬝ᵥ
              (B *ᵥ fun i ↦ ((-x) i : ℝ) - y i)))) := fun x ↦ by
    let xf : Fin m → ℝ := fun i ↦ (x i : ℝ)
    let yf : Fin m → ℝ := y.ofLp
    have hyBx : yf ⬝ᵥ (B *ᵥ xf) = xf ⬝ᵥ (B *ᵥ yf) := by
      calc yf ⬝ᵥ (B *ᵥ xf)
          = (yf ᵥ* B) ⬝ᵥ xf := dotProduct_mulVec yf B xf
        _ = (yf ᵥ* Bᵀ) ⬝ᵥ xf := by rw [hsymm]
        _ = (B *ᵥ yf) ⬝ᵥ xf := by rw [vecMul_transpose]
        _ = xf ⬝ᵥ (B *ᵥ yf) := dotProduct_comm _ _
    let t : ℝ := 2 * (xf ⬝ᵥ (B *ᵥ yf))
    have hq_pos : ((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ) - y i)) =
        xf ⬝ᵥ (B *ᵥ xf) + yf ⬝ᵥ (B *ᵥ yf) - t := by
      change (xf - yf) ⬝ᵥ (B *ᵥ (xf - yf)) = _
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hyBx]
      dsimp [t]; ring
    have hq_neg : ((fun i ↦ ((-x) i : ℝ) - y i) ⬝ᵥ (B *ᵥ fun i ↦ ((-x) i : ℝ) - y i)) =
        xf ⬝ᵥ (B *ᵥ xf) + yf ⬝ᵥ (B *ᵥ yf) + t := by
      have hneg : (fun i ↦ ((-x) i : ℝ) - y i) = -(xf + yf) := by
        ext i; dsimp [xf, yf]; push_cast; ring
      rw [hneg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, mulVec_add, add_dotProduct,
        dotProduct_add, dotProduct_add, hyBx]
      dsimp [t]; ring
    rw [hq_pos, hq_neg]
    have hexp_t : 2 ≤ Real.exp t + Real.exp (-t) := by
      linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
    have he1 : Real.exp (-(xf ⬝ᵥ (B *ᵥ xf) + yf ⬝ᵥ (B *ᵥ yf) - t)) =
        Real.exp (-(yf ⬝ᵥ (B *ᵥ yf)) - (xf ⬝ᵥ (B *ᵥ xf))) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(xf ⬝ᵥ (B *ᵥ xf) + yf ⬝ᵥ (B *ᵥ yf) + t)) =
        Real.exp (-(yf ⬝ᵥ (B *ᵥ yf)) - (xf ⬝ᵥ (B *ᵥ xf))) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have he0 : Real.exp (-(yf ⬝ᵥ (B *ᵥ yf))) * Real.exp (-(xf ⬝ᵥ (B *ᵥ xf))) =
        Real.exp (-(yf ⬝ᵥ (B *ᵥ yf)) - (xf ⬝ᵥ (B *ᵥ xf))) := by
      rw [← Real.exp_add]; rfl
    change Real.exp (-(yf ⬝ᵥ (B *ᵥ yf))) * Real.exp (-(xf ⬝ᵥ (B *ᵥ xf))) ≤ _
    rw [he0, he1, he2]
    have hpos : 0 ≤ Real.exp (-(yf ⬝ᵥ (B *ᵥ yf)) - (xf ⬝ᵥ (B *ᵥ xf))) := (Real.exp_pos _).le
    nlinarith
  have hsum_pos := hB.summable_posDefThetaShift y
  have hsum_neg : Summable fun x : Fin m → ℤ ↦
      Real.exp (-((fun i ↦ ((-x) i : ℝ) - y i) ⬝ᵥ (B *ᵥ fun i ↦ ((-x) i : ℝ) - y i))) :=
    (Equiv.neg (Fin m → ℤ)).summable_iff.mpr hsum_pos
  have htsum_neg : (∑' x : Fin m → ℤ,
      Real.exp (-((fun i ↦ ((-x) i : ℝ) - y i) ⬝ᵥ (B *ᵥ fun i ↦ ((-x) i : ℝ) - y i)))) =
      B.posDefThetaShift y := by
    rw [← (Equiv.neg (Fin m → ℤ)).tsum_eq, Matrix.posDefThetaShift_def]
    refine tsum_congr fun c ↦ ?_
    simp [Equiv.neg]
  have htsum_ineq : Real.exp (-(y.ofLp ⬝ᵥ (B *ᵥ y.ofLp))) * B.posDefTheta ≤
      B.posDefThetaShift y := by
    rw [Matrix.posDefTheta_def, ← tsum_mul_left]
    calc (∑' x : Fin m → ℤ, Real.exp (-(y.ofLp ⬝ᵥ (B *ᵥ y.ofLp))) *
            Real.exp (-((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)))))
        ≤ ∑' x : Fin m → ℤ, (1 / 2 : ℝ) *
            (Real.exp (-((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ) - y i))) +
              Real.exp (-((fun i ↦ ((-x) i : ℝ) - y i) ⬝ᵥ
                (B *ᵥ fun i ↦ ((-x) i : ℝ) - y i)))) :=
          (hB.summable_posDefTheta.mul_left _).tsum_le_tsum hpair
            ((hsum_pos.add hsum_neg).mul_left _)
      _ = (1 / 2 : ℝ) * (B.posDefThetaShift y + B.posDefThetaShift y) := by
          rw [tsum_mul_left, hsum_pos.tsum_add hsum_neg, ← Matrix.posDefThetaShift_def, htsum_neg]
      _ = B.posDefThetaShift y := by ring
  have hy_quad : y.ofLp ⬝ᵥ (B *ᵥ y.ofLp) ≤ (m : ℝ) * lamMax / 4 := by
    have hq := quadForm_le_of_loewnerLE hhi y
    rw [quadForm_eq_dotProduct, quadForm_smul, quadForm_one, EuclideanSpace.norm_sq_eq] at hq
    have hnorm : ∑ i : Fin m, ‖y i‖ ^ 2 ≤ (m : ℝ) / 4 := by
      calc ∑ i : Fin m, ‖y i‖ ^ 2
          ≤ ∑ _i : Fin m, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have habs := abs_sub_roundInt_le_half (η i)
            rw [Real.norm_eq_abs]
            change |η i - (ν i : ℝ)| ^ 2 ≤ 1 / 4
            nlinarith [abs_nonneg (η i - (ν i : ℝ))]
        _ = (m : ℝ) / 4 := by simp [div_eq_mul_inv]
    nlinarith
  rw [hshift_eq]
  have hmul := mul_le_mul_of_nonneg_left htsum_ineq (Real.exp_pos (y.ofLp ⬝ᵥ (B *ᵥ y.ofLp))).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy_quad)
    (hB.posDefThetaShift_pos y).le)

lemma coordMarginalPMF_le_exp {m : ℕ} {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hB : B.PosDef) {lamMin lamMax : ℝ} (hlam0 : 0 < lamMin) (hlam : lamMin ≤ lamMax)
    (hlo : loewnerLE (lamMin • 1) B) (hhi : loewnerLE B (lamMax • 1))
    (η : EuclideanSpace ℝ (Fin (m + 1))) (α : ℤ) :
    (coordMarginalPMF B η α).toReal ≤
      Real.exp (((m + 1 : ℕ) : ℝ) * lamMax / 4 - lamMin * (η (Fin.last m) - (α : ℝ)) ^ 2) := by
  let B' := B.submatrix Fin.castSucc Fin.castSucc
  have hB' : B'.PosDef := hB.submatrix (Fin.castSucc_injective m)
  rw [(coordDiscreteGaussianPMF_succ_eq_bind hB η).1 α]
  -- 1. Bound `schurDistSq B η α ≥ lamMin * (η_last - α)^2`
  have hdist_ge : lamMin * (η (Fin.last m) - (α : ℝ)) ^ 2 ≤ schurDistSq B η α := by
    let s_snoc : Fin (m + 1) → ℝ := Fin.snoc (schurShift B η α).ofLp (α : ℝ)
    let z : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i ↦ s_snoc i - η i
    have hquad_z : quadForm B z = schurDistSq B η α := by
      rw [quadForm_eq_dotProduct]
      change ((fun i ↦ s_snoc i - η i) ⬝ᵥ (B *ᵥ fun i ↦ s_snoc i - η i)) = _
      rw [dotProduct_snoc_eq_schur_real hB η (schurShift B η α).ofLp α]
      have hzero : (fun i : Fin m ↦ (schurShift B η α).ofLp i - (schurShift B η α) i) = 0 :=
        funext fun _ ↦ sub_self _
      change schurDistSq B η α +
        ((fun i : Fin m ↦ (schurShift B η α).ofLp i - (schurShift B η α) i) ⬝ᵥ
          (B' *ᵥ fun i : Fin m ↦ (schurShift B η α).ofLp i - (schurShift B η α) i)) = _
      rw [hzero, mulVec_zero, dotProduct_zero, add_zero]
    have hz_last : (η (Fin.last m) - (α : ℝ)) ^ 2 = ‖z (Fin.last m)‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      change _ = (s_snoc (Fin.last m) - η (Fin.last m)) ^ 2
      simp only [s_snoc, Fin.snoc_last]
      ring
    have hz_norm : (η (Fin.last m) - (α : ℝ)) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hz_last]
      exact Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ ‖z i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
    have hq := quadForm_le_of_loewnerLE hlo z
    rw [quadForm_smul, quadForm_one, hquad_z] at hq
    exact (mul_le_mul_of_nonneg_left hz_norm hlam0.le).trans hq
  -- 2. Bound `B'.posDefThetaShift ≤ B'.posDefTheta ≤ B.posDefTheta ≤ exp(...) * B.posDefThetaShift`
  have hθ1 : B'.posDefThetaShift (schurShift B η α) ≤ B'.posDefTheta :=
    hB'.posDefThetaShift_le_posDefTheta _
  have hθ2 : B'.posDefTheta ≤ B.posDefTheta := by
    let pad : (Fin m → ℤ) → (Fin (m + 1) → ℤ) := fun x' ↦ Fin.snoc x' 0
    have hinj : Function.Injective pad := fun a b h ↦ funext fun i ↦ by
      have hi := congr_fun h (Fin.castSucc i); simpa [pad] using hi
    rw [Matrix.posDefTheta_def, Matrix.posDefTheta_def]
    have hpt_le : ∀ x' : Fin m → ℤ,
        Real.exp (-((fun i ↦ (x' i : ℝ)) ⬝ᵥ (B' *ᵥ fun i ↦ (x' i : ℝ)))) ≤
          Real.exp (-((fun i ↦ (pad x' i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (pad x' i : ℝ)))) := fun x' ↦ by
      refine le_of_eq (congrArg Real.exp (congrArg Neg.neg ?_))
      simp [pad, dotProduct, mulVec, Fin.sum_univ_castSucc, B']
    exact hB'.summable_posDefTheta.tsum_le_tsum_of_inj pad hinj
      (fun _ _ ↦ (Real.exp_pos _).le) hpt_le hB.summable_posDefTheta
  have hθ3 := posDefTheta_le_exp_mul_posDefThetaShift hB (by linarith) hhi η
  have hchain : B'.posDefThetaShift (schurShift B η α) ≤
      Real.exp (((m + 1 : ℕ) : ℝ) * lamMax / 4) * B.posDefThetaShift η :=
    (hθ1.trans hθ2).trans hθ3
  rw [div_le_iff₀ (hB.posDefThetaShift_pos η)]
  calc Real.exp (-schurDistSq B η α) * B'.posDefThetaShift (schurShift B η α)
      ≤ Real.exp (-schurDistSq B η α) *
          (Real.exp (((m + 1 : ℕ) : ℝ) * lamMax / 4) * B.posDefThetaShift η) :=
        mul_le_mul_of_nonneg_left hchain (Real.exp_pos _).le
    _ = Real.exp (((m + 1 : ℕ) : ℝ) * lamMax / 4 - schurDistSq B η α) *
          B.posDefThetaShift η := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (((m + 1 : ℕ) : ℝ) * lamMax / 4 - lamMin * (η (Fin.last m) - (α : ℝ)) ^ 2) *
          B.posDefThetaShift η :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
          (hB.posDefThetaShift_pos η).le


end

end Papers.arxiv_2208_05405

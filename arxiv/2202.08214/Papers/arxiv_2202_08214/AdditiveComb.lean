module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, "Lower Bounds for Subset Sum in
   Resolution with Modular Counting", arXiv:2202.08214, https://arxiv.org/abs/2202.08214.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08214.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive combinatorics and 0-1 satisfiability of high-distance linear systems

This module formalizes Section 5.1.1 (`gacr.tex:679-744`) and Claim `\ref{imgLB}`
(`gacr.tex:1062-1079`) of Fedor Part, *Lower Bounds for Subset Sum in Resolution with Modular
Counting* (`arXiv:2202.08214`):

* Cauchy–Davenport image lower bound for linear forms over `{0, 1}^n` in `ZMod p`;
* Claim `\ref{blockClaim}` and Lemma `\ref{addComb}`: compiling counterexamples to the literal
  basis-sumset statements omitting `0`, together with the sharp repaired theorems for
  `∑ (A_i ∪ {0})` with the exact constants `C_E p * m` and `C_E p * m^2`;
* Theorem `\ref{eccSat}` (`gacr.tex:709-712`): every `m`-equation linear system `M x = a` with
  `d_M ≥ C_E p * m^3` is 0-1 satisfiable;
* Corollary `\ref{implClaim}` (`gacr.tex:721-726`): every `m`-equation linear system `M x = a`
  with `d_M ≥ C_I p * m^3` (`C_I p = 6 * C_E p`, `p ≥ 5`) satisfies `M x = a ⊨ (f = b)` over
  `{0, 1}^n` only if `(f = b)` lies in the linear span of `M x = a`;
* Claim `\ref{imgLB}` (`gacr.tex:1062-1065`): compiling counterexample for arbitrary
  `X ⊆ (ZMod p)^n` and sharp repaired theorem for Boolean subsets `X ⊆ {0, 1}^n`.
-/

public section

namespace Papers.arxiv_2202_08214

open Finset Matrix
open scoped Pointwise

/-! ### Constants `C_{E, p}` and `C_{I, p}` -/

/-- The additive-combinatorial constant `C_{E, p} = (log(p + 1) / log p - 1)⁻¹` (`gacr.tex:681`). -/
noncomputable def C_E (p : ℕ) : ℝ :=
  (Real.log ((p : ℝ) + 1) / Real.log (p : ℝ) - 1)⁻¹

/-- The semantic-implication constant `C_{I, p} = 6 * C_{E, p}` (`gacr.tex:681`). -/
noncomputable def C_I (p : ℕ) : ℝ :=
  6 * C_E p

theorem C_I_eq (p : ℕ) : C_I p = 6 * C_E p := by rfl

theorem C_E_eq_log_div {p : ℕ} (hp : 2 ≤ p) :
    C_E p = Real.log (p : ℝ) / Real.log (1 + 1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hlogp : Real.log (p : ℝ) ≠ 0 := by
    have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact ne_of_gt (Real.log_pos h1)
  have hdiv : (1 : ℝ) + 1 / (p : ℝ) = ((p : ℝ) + 1) / (p : ℝ) := by
    field_simp
  rw [C_E, hdiv, Real.log_div (ne_of_gt hp1_pos) (ne_of_gt hp_pos)]
  have heq : Real.log ((p : ℝ) + 1) / Real.log (p : ℝ) - 1 =
      (Real.log ((p : ℝ) + 1) - Real.log (p : ℝ)) / Real.log (p : ℝ) := by
    field_simp
  rw [heq, inv_div]

theorem C_E_pos {p : ℕ} (hp : 2 ≤ p) : 0 < C_E p := by
  rw [C_E_eq_log_div hp]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
  exact div_pos (Real.log_pos hp1) (Real.log_pos (by linarith))

theorem C_I_pos {p : ℕ} (hp : 2 ≤ p) : 0 < C_I p := by
  unfold C_I; linarith [C_E_pos hp]

theorem p_mul_log_le_C_E {p : ℕ} (hp : 2 ≤ p) : (p : ℝ) * Real.log (p : ℝ) ≤ C_E p := by
  rw [C_E_eq_log_div hp]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have h1p : (1 : ℝ) < 1 + 1 / (p : ℝ) := by linarith [div_pos one_pos hp_pos]
  have hlog_pos : 0 < Real.log (1 + 1 / (p : ℝ)) := Real.log_pos h1p
  have hlog_le : Real.log (1 + 1 / (p : ℝ)) ≤ 1 / (p : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1 / (p : ℝ))
    linarith
  rw [le_div_iff₀ hlog_pos]
  calc (p : ℝ) * Real.log (p : ℝ) * Real.log (1 + 1 / (p : ℝ))
      ≤ (p : ℝ) * Real.log (p : ℝ) * (1 / (p : ℝ)) := by
        gcongr
    _ = Real.log (p : ℝ) := by field_simp

theorem pow_le_one_add_inv_pow_of_C_E {p m : ℕ} (hp : 2 ≤ p) {t : ℝ}
    (ht : C_E p * (m : ℝ) ≤ t) :
    ((p : ℝ) ^ m) ≤ (1 + 1 / (p : ℝ)) ^ t := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have h1p : (1 : ℝ) < 1 + 1 / (p : ℝ) := by linarith [div_pos one_pos hp_pos]
  have hlog_pos : 0 < Real.log (1 + 1 / (p : ℝ)) := Real.log_pos h1p
  rw [C_E_eq_log_div hp] at ht
  have hmul : (m : ℝ) * Real.log (p : ℝ) ≤ t * Real.log (1 + 1 / (p : ℝ)) := by
    have h2 : Real.log (p : ℝ) * (m : ℝ) ≤ t * Real.log (1 + 1 / (p : ℝ)) := by
      have := mul_le_mul_of_nonneg_right ht (le_of_lt hlog_pos)
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt hlog_pos)] at this
      exact this
    linarith
  calc (p : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (p : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    _ ≤ Real.exp (t * Real.log (1 + 1 / (p : ℝ))) := Real.exp_le_exp.mpr hmul
    _ = (1 + 1 / (p : ℝ)) ^ t := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm]

theorem ratio_pow_ge_next_pow {p q : ℕ} (hp : 2 ≤ p) (hq : p ≤ q) :
    ((p + 1 : ℝ) / (p : ℝ)) ^ (q + 1) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hp2m1_pos : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    nlinarith
  have hratio : ((p : ℝ) / ((p : ℝ) - 1)) =
      (1 + 1 / ((p : ℝ) ^ 2 - 1)) * ((p + 1 : ℝ) / (p : ℝ)) := by
    field_simp
    ring
  rw [hratio, mul_pow, pow_succ']
  have hbern : (p + 1 : ℝ) / (p : ℝ) ≤ (1 + 1 / ((p : ℝ) ^ 2 - 1)) ^ q := by
    have h1 : 1 + (q : ℝ) * (1 / ((p : ℝ) ^ 2 - 1)) ≤ (1 + 1 / ((p : ℝ) ^ 2 - 1)) ^ q := by
      have hge2 : (-2 : ℝ) ≤ 1 / ((p : ℝ) ^ 2 - 1) := by linarith [div_pos one_pos hp2m1_pos]
      simpa using one_add_mul_le_pow hge2 q
    have h2 : (p + 1 : ℝ) / (p : ℝ) ≤ 1 + (q : ℝ) * (1 / ((p : ℝ) ^ 2 - 1)) := by
      have hqp : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h3 : (1 : ℝ) / (p : ℝ) ≤ (p : ℝ) / ((p : ℝ) ^ 2 - 1) := by
        rw [div_le_div_iff₀ hp_pos hp2m1_pos]
        nlinarith
      have h4 : (p : ℝ) / ((p : ℝ) ^ 2 - 1) ≤ (q : ℝ) * (1 / ((p : ℝ) ^ 2 - 1)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hqp (le_of_lt hp2m1_pos)
      have h5 : (p + 1 : ℝ) / (p : ℝ) = 1 + 1 / (p : ℝ) := by field_simp
      linarith
    exact h2.trans h1
  exact mul_le_mul_of_nonneg_right hbern (by positivity)

theorem p_le_C_E_of_three_le {p : ℕ} (hp : 3 ≤ p) : (p : ℝ) < C_E p := by
  have hlog : (1 : ℝ) < Real.log (p : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < p))]
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith [Real.exp_one_lt_d9]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hmul : (p : ℝ) * 1 < (p : ℝ) * Real.log (p : ℝ) :=
    mul_lt_mul_of_pos_left hlog hp_pos
  linarith [p_mul_log_le_C_E (by omega : 2 ≤ p)]

theorem three_halves_lt_log_of_five_le {p : ℕ} (hp : 5 ≤ p) : (3 / 2 : ℝ) < Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hexp3 : Real.exp (3 : ℝ) < 25 := by
    have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    nlinarith [sq_nonneg (Real.exp 1)]
  have hlog25 : (3 : ℝ) < Real.log ((p : ℝ) ^ 2) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    nlinarith
  rw [Real.log_pow] at hlog25
  push_cast at hlog25
  linarith

/-! ### Cauchy–Davenport image lower bound for linear forms over `{0, 1}^n` -/

/-- The Boolean image `{f(x) | x ∈ {0, 1}^n} ⊆ ZMod p` of a linear form `f` has cardinality at
least `min p (hammingNorm f + 1)`. -/
theorem min_le_card_boolImage {p n : ℕ} [Fact p.Prime] (f : Fin n → ZMod p) :
    min p (hammingNorm f + 1) ≤
      ((Finset.univ : Finset (Fin n → Bool)).image
        fun x ↦ ∑ i : Fin n, f i * boolVec p x i).card := by
  classical
  have hp : p.Prime := Fact.out
  -- Induct on subsets `S ⊆ Fin n`, tracking `∑ i ∈ S, f i * x i`.
  suffices h : ∀ S : Finset (Fin n),
      min p ((S.filter fun i ↦ f i ≠ 0).card + 1) ≤
        ((Finset.univ : Finset (Fin n → Bool)).image
          fun x ↦ ∑ i ∈ S, f i * boolVec p x i).card by
    simpa [hammingNorm] using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a s has ih =>
    let imgS : Finset (ZMod p) :=
      (Finset.univ : Finset (Fin n → Bool)).image fun x ↦ ∑ i ∈ s, f i * boolVec p x i
    let imgIns : Finset (ZMod p) :=
      (Finset.univ : Finset (Fin n → Bool)).image fun x ↦ ∑ i ∈ insert a s, f i * boolVec p x i
    have himg_eq : imgIns = ({0, f a} : Finset (ZMod p)) + imgS := by
      ext z
      simp only [imgIns, imgS, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_add,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        rw [Finset.sum_insert has]
        refine ⟨f a * boolVec p x a, ?_, ∑ i ∈ s, f i * boolVec p x i, ⟨x, rfl⟩, rfl⟩
        cases hx : x a <;> simp [boolVec_apply, hx]
      · rintro ⟨u, hu, v, ⟨x, rfl⟩, rfl⟩
        rcases hu with rfl | rfl
        · refine ⟨Function.update x a false, ?_⟩
          rw [Finset.sum_insert has]
          have hrest : ∑ i ∈ s, f i * boolVec p (Function.update x a false) i =
              ∑ i ∈ s, f i * boolVec p x i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hia : i ≠ a := fun h ↦ has (h ▸ hi)
            simp [boolVec_apply, hia]
          rw [hrest]
          simp [boolVec_apply]
        · refine ⟨Function.update x a true, ?_⟩
          rw [Finset.sum_insert has]
          have hrest : ∑ i ∈ s, f i * boolVec p (Function.update x a true) i =
              ∑ i ∈ s, f i * boolVec p x i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hia : i ≠ a := fun h ↦ has (h ▸ hi)
            simp [boolVec_apply, hia]
          rw [hrest]
          simp [boolVec_apply]
    by_cases hfa : f a = 0
    · have hfilt : ((insert a s).filter fun i ↦ f i ≠ 0) = s.filter fun i ↦ f i ≠ 0 := by
        ext i; by_cases hia : i = a <;> simp [hia, hfa]
      rw [hfilt]
      have hsub : imgS ⊆ imgIns := by
        rw [himg_eq]
        intro z hz
        exact Finset.mem_add.mpr ⟨0, by simp, z, hz, zero_add z⟩
      exact ih.trans (Finset.card_le_card hsub)
    · have hfilt : ((insert a s).filter fun i ↦ f i ≠ 0).card =
          (s.filter fun i ↦ f i ≠ 0).card + 1 := by
        have hnotmem : a ∉ s.filter fun i ↦ f i ≠ 0 := by simp [has]
        rw [Finset.filter_insert]
        simp [hfa, hnotmem]
      rw [hfilt]
      have hcd := ZMod.cauchy_davenport hp
        (s := ({0, f a} : Finset (ZMod p))) (t := imgS)
        ⟨0, by simp⟩
        ⟨0, Finset.mem_image.mpr ⟨fun _ ↦ false, Finset.mem_univ _, by simp [boolVec_apply]⟩⟩
      have hpair : ({0, f a} : Finset (ZMod p)).card = 2 :=
        Finset.card_pair (Ne.symm hfa)
      rw [hpair, ← himg_eq] at hcd
      have hih : min p ((s.filter fun i ↦ f i ≠ 0).card + 1) ≤ imgS.card := ih
      have hbound :
          min p ((s.filter fun i ↦ f i ≠ 0).card + 1 + 1) ≤ min p (2 + imgS.card - 1) := by
        omega
      exact hbound.trans hcd

/-- If `hammingNorm f ≥ p - 1`, then `f` assumes every value in `ZMod p` on `{0, 1}^n`. -/
theorem exists_boolVec_eval_eq_of_weight_ge {p n : ℕ} [Fact p.Prime]
    {f : Fin n → ZMod p} (hf : p - 1 ≤ hammingNorm f) (c : ZMod p) :
    ∃ x : Fin n → Bool, (∑ i : Fin n, f i * boolVec p x i) = c := by
  classical
  have hcard := min_le_card_boolImage f
  have hmin : min p (hammingNorm f + 1) = p := by omega
  rw [hmin] at hcard
  have heq : ((Finset.univ : Finset (Fin n → Bool)).image
      fun x ↦ ∑ i : Fin n, f i * boolVec p x i) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ
      ((Finset.univ : Finset (Fin n → Bool)).image fun x ↦ ∑ i : Fin n, f i * boolVec p x i)
    rw [ZMod.card p] at hle ⊢
    omega
  have hmem : c ∈ ((Finset.univ : Finset (Fin n → Bool)).image
      fun x ↦ ∑ i : Fin n, f i * boolVec p x i) := by
    rw [heq]; exact Finset.mem_univ c
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
  exact ⟨x, hx⟩

/-! ### Sumsets of bases: counterexamples to literal statements without `0` and sharp repairs -/

/-- Iterated Minkowski sum of a list of finsets `A_0 + A_1 + ⋯ + A_{t-1}` (with empty sum `{0}`). -/
def finsetSum {α : Type*} [AddCommMonoid α] [DecidableEq α] : List (Finset α) → Finset α
  | [] => {0}
  | A :: As => A + finsetSum As

@[simp]
theorem finsetSum_nil {α : Type*} [AddCommMonoid α] [DecidableEq α] :
    finsetSum ([] : List (Finset α)) = {0} := by rfl

@[simp]
theorem finsetSum_cons {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A : Finset α) (As : List (Finset α)) :
    finsetSum (A :: As) = A + finsetSum As := by rfl

theorem zero_mem_finsetSum {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {As : List (Finset α)} (h0 : ∀ A ∈ As, (0 : α) ∈ A) :
    (0 : α) ∈ finsetSum As := by
  induction As with
  | nil => simp [finsetSum]
  | cons A As ih =>
    simp only [finsetSum]
    simpa using Finset.add_mem_add (h0 A (List.mem_cons_self ..))
      (ih fun B hB ↦ h0 B (List.mem_cons_of_mem A hB))

theorem finsetSum_append {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (As Bs : List (Finset α)) :
    finsetSum (As ++ Bs) = finsetSum As + finsetSum Bs := by
  induction As with
  | nil => simp [finsetSum, Finset.singleton_add]
  | cons A As ih =>
    simp only [List.cons_append, finsetSum, ih, add_assoc]

theorem finsetSum_take_subset {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {As : List (Finset α)} (h0 : ∀ A ∈ As, (0 : α) ∈ A) (k : ℕ) :
    finsetSum (As.take k) ⊆ finsetSum As := by
  have hsplit : As = As.take k ++ As.drop k := (List.take_append_drop k As).symm
  conv_rhs => rw [hsplit, finsetSum_append]
  intro x hx
  have h0d : (0 : α) ∈ finsetSum (As.drop k) :=
    zero_mem_finsetSum fun B hB ↦ h0 B (List.mem_of_mem_drop hB)
  simpa using Finset.add_mem_add hx h0d

/-- **Counterexample to literal Lemma `\ref{addComb}` (`gacr.tex:683-685`) without `0` in each
basis**: taking every `A_i` to be the standard basis `{e_0, …, e_{m-1}}` of `(ZMod p)^m`, every
vector in the Minkowski sum `A_1 + ⋯ + A_t` has coordinate sum `t` in `ZMod p`, so the sumset is
never all of `(ZMod p)^m` for any `m ≥ 1`, prime `p`, and `t : ℕ`. -/
theorem addComb_literal_counterexample {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (t : ℕ) :
    ∃ As : List (Finset (Fin m → ZMod p)),
      As.length = t ∧
      (∀ A ∈ As, A.card = m ∧ Submodule.span (ZMod p) (A : Set (Fin m → ZMod p)) = ⊤) ∧
      finsetSum As ≠ Finset.univ := by
  classical
  let stdBasisSet : Finset (Fin m → ZMod p) :=
    Finset.univ.image fun i : Fin m ↦ Pi.single i (1 : ZMod p)
  have hcard : stdBasisSet.card = m := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin m
    · intro i j hij
      have hi := congrFun hij i
      by_contra hne
      simp [hne] at hi
  have hspan : Submodule.span (ZMod p) (stdBasisSet : Set (Fin m → ZMod p)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ZMod p) := by
      funext j; simp [Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp [stdBasisSet]
  have hsum_coord : ∀ k : ℕ, ∀ v ∈ finsetSum (List.replicate k stdBasisSet),
      (∑ j : Fin m, v j) = (k : ZMod p) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      simp only [List.replicate_zero, finsetSum, Finset.mem_singleton] at hv
      subst hv; simp
    | succ k ih =>
      intro v hv
      simp only [List.replicate_succ, finsetSum, Finset.mem_add] at hv
      obtain ⟨a, ha, b, hb, rfl⟩ := hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, ih b hb, Nat.cast_succ]
      ring
  refine ⟨List.replicate t stdBasisSet, List.length_replicate, fun A hA ↦ ?_, fun huniv ↦ ?_⟩
  · rw [List.mem_replicate] at hA
    exact hA.2 ▸ ⟨hcard, hspan⟩
  · let w : Fin m → ZMod p := Pi.single ⟨0, hm⟩ ((t : ZMod p) + 1)
    have hw := hsum_coord t w (huniv ▸ Finset.mem_univ w)
    have hw' : (∑ j : Fin m, w j) = (t : ZMod p) + 1 := by
      simp [w, Pi.single_apply]
    rw [hw'] at hw
    have : (1 : ZMod p) = 0 := by linear_combination hw
    exact one_ne_zero this

/-- **Counterexample to literal Claim `\ref{blockClaim}` (`gacr.tex:688-691`) without `0` in each
basis**: with `A_1 = ⋯ = A_t` equal to the standard basis and `S = {e_0 - e_j | j ≠ 0}`
(`|S| = m - 1 < m`), every vector in `A_1 + ⋯ + A_t` has coordinate sum `t`, whereas any full
line `{a + α • v | α ∈ ZMod p}` with `v ∉ ⟨S⟩` has `∑ j, v j ≠ 0` and thus hits every coordinate
sum in `ZMod p`. -/
theorem blockClaim_literal_counterexample {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (t : ℕ) :
    ∃ (S : Finset (Fin m → ZMod p)) (As : List (Finset (Fin m → ZMod p))),
      S.card < m ∧
      As.length = t ∧
      (∀ A ∈ As, A.card = m ∧ Submodule.span (ZMod p) (A : Set (Fin m → ZMod p)) = ⊤) ∧
      ¬ ∃ v : Fin m → ZMod p, v ∉ Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)) ∧
        ∃ a : Fin m → ZMod p, ∀ α : ZMod p, a + α • v ∈ finsetSum As := by
  classical
  let e0 : Fin m := ⟨0, hm⟩
  let S : Finset (Fin m → ZMod p) :=
    (Finset.univ.erase e0).image fun j ↦ Pi.single e0 (1 : ZMod p) - Pi.single j (1 : ZMod p)
  have hScard : S.card < m := by
    calc S.card ≤ (Finset.univ.erase e0).card := Finset.card_image_le
      _ = m - 1 := by simp [Finset.card_erase_of_mem]
      _ < m := by omega
  let stdBasisSet : Finset (Fin m → ZMod p) :=
    Finset.univ.image fun i : Fin m ↦ Pi.single i (1 : ZMod p)
  have hcard : stdBasisSet.card = m := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin m
    · intro i j hij
      have hi := congrFun hij i
      by_contra hne
      simp [hne] at hi
  have hspan : Submodule.span (ZMod p) (stdBasisSet : Set (Fin m → ZMod p)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ZMod p) := by
      funext j; simp [Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp [stdBasisSet]
  have hsum_coord : ∀ k : ℕ, ∀ v ∈ finsetSum (List.replicate k stdBasisSet),
      (∑ j : Fin m, v j) = (k : ZMod p) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      simp only [List.replicate_zero, finsetSum, Finset.mem_singleton] at hv
      subst hv; simp
    | succ k ih =>
      intro v hv
      simp only [List.replicate_succ, finsetSum, Finset.mem_add] at hv
      obtain ⟨a, ha, b, hb, rfl⟩ := hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, ih b hb, Nat.cast_succ]
      ring
  refine ⟨S, List.replicate t stdBasisSet, hScard, List.length_replicate, fun A hA ↦ ?_, ?_⟩
  · rw [List.mem_replicate] at hA
    exact hA.2 ▸ ⟨hcard, hspan⟩
  · rintro ⟨v, hv, a, ha⟩
    have hvsum : (∑ j : Fin m, v j) ≠ 0 := by
      intro h0
      apply hv
      have hdecomp : v = ∑ j ∈ Finset.univ.erase e0,
          (-v j) • (Pi.single e0 (1 : ZMod p) - Pi.single j (1 : ZMod p)) := by
        funext i
        by_cases hi : i = e0
        · subst hi
          have hsum_erase : ∑ j ∈ Finset.univ.erase e0, v j = -v e0 := by
            have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ v j) (Finset.mem_univ e0)
            rw [h0] at hadd
            exact eq_neg_of_add_eq_zero_right hadd
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
            ↓reduceIte, smul_eq_mul]
          have hterms :
              ∑ j ∈ Finset.univ.erase e0, -v j * (1 - if e0 = j then (1 : ZMod p) else 0) =
              -(∑ j ∈ Finset.univ.erase e0, v j) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : e0 ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp [hne]
          rw [hterms, hsum_erase, neg_neg]
        · simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
            hi, ↓reduceIte, zero_sub, mul_neg, neg_mul, neg_neg, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hmem
      rw [hdecomp]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
    have h0 := hsum_coord t (a + (0 : ZMod p) • v) (ha 0)
    have h1 := hsum_coord t (a + (1 : ZMod p) • v) (ha 1)
    simp only [zero_smul, one_smul, Pi.add_apply, Pi.zero_apply, Finset.sum_add_distrib,
      add_zero] at h0 h1
    exact hvsum (by linear_combination h1 - h0)

/-- Boundary expansion lemma (core of Claim `\ref{blockClaim}`): if `B ⊆ (ZMod p)^m` contains no
full line parallel to a nonzero vector `v`, then adding `{0, v}` multiplies `|B|` by at least
`p / (p - 1)`. -/
private theorem card_add_zero_v_ge {p m : ℕ} [Fact p.Prime] {B : Finset (Fin m → ZMod p)}
    {v : Fin m → ZMod p} (_hv : v ≠ 0)
    (hno : ¬ ∃ a : Fin m → ZMod p, ∀ α : ZMod p, a + α • v ∈ B) :
    ((p : ℝ) / ((p : ℝ) - 1)) * (B.card : ℝ) ≤
      ((B + ({0, v} : Finset (Fin m → ZMod p))).card : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  let border : Finset (Fin m → ZMod p) := B.filter fun b ↦ b + v ∉ B
  -- Every `b ∈ B` shifts by some `k < p - 1` steps of `v` into `border`.
  have hshift : ∀ b ∈ B, ∃ k : ℕ, k < p - 1 ∧ b + (k : ZMod p) • v ∈ border := by
    intro b hb
    have hex : ∃ k : ℕ, k < p ∧ b + (k : ZMod p) • v ∉ B := by
      by_contra hall
      push Not at hall
      refine hno ⟨b, fun α ↦ ?_⟩
      simpa [ZMod.natCast_zmod_val] using hall α.val (ZMod.val_lt α)
    let k₀ := Nat.find hex
    have hk₀_spec := Nat.find_spec hex
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      have : b + ((0 : ℕ) : ZMod p) • v ∉ B := hk0 ▸ hk₀_spec.2
      simp [hb] at this
    refine ⟨k₀ - 1, by omega, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · by_contra hnot
      have := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
      exact this ⟨by omega, hnot⟩
    · have heq : b + ((k₀ - 1 : ℕ) : ZMod p) • v + v = b + (k₀ : ZMod p) • v := by
        have hcast : ((k₀ - 1 : ℕ) : ZMod p) + 1 = (k₀ : ZMod p) := by
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk₀_pos]
        rw [add_assoc, ← hcast, add_smul, one_smul]
      rw [heq]
      exact hk₀_spec.2
  -- Therefore `B ⊆ border ×ˢ Fin (p - 1)` via `(w, k) ↦ w - k • v`, so `|B| ≤ (p - 1) * |border|`.
  have hcard_le : B.card ≤ (p - 1) * border.card := by
    let f : (Fin m → ZMod p) × Fin (p - 1) → (Fin m → ZMod p) :=
      fun q ↦ q.1 - (q.2.1 : ZMod p) • v
    have hsub : B ⊆ (border ×ˢ (Finset.univ : Finset (Fin (p - 1)))).image f := by
      intro b hb
      obtain ⟨k, hk, hmem⟩ := hshift b hb
      refine Finset.mem_image.mpr ⟨(b + (k : ZMod p) • v, ⟨k, hk⟩),
        Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, ?_⟩
      simp [f]
    calc B.card ≤ ((border ×ˢ (Finset.univ : Finset (Fin (p - 1)))).image f).card :=
          Finset.card_le_card hsub
      _ ≤ (border ×ˢ (Finset.univ : Finset (Fin (p - 1)))).card := Finset.card_image_le
      _ = border.card * (p - 1) := by simp
      _ = (p - 1) * border.card := mul_comm _ _
  -- Disjoint union `B ∪ (border + {v}) ⊆ B + {0, v}`.
  have hdisj : Disjoint B (border.image (· + v)) := by
    rw [Finset.disjoint_left]
    intro x hxB hxI
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxI
    exact (Finset.mem_filter.mp hb).2 hxB
  have hunion : B ∪ border.image (· + v) ⊆ B + ({0, v} : Finset (Fin m → ZMod p)) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxB | hxI
    · exact Finset.mem_add.mpr ⟨x, hxB, 0, by simp, add_zero x⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxI
      exact Finset.mem_add.mpr ⟨b, (Finset.mem_filter.mp hb).1, v, by simp, rfl⟩
  have hcard_img : (border.image (· + v)).card = border.card :=
    Finset.card_image_of_injective _ (add_left_injective v)
  have hnat : B.card + border.card ≤ (B + ({0, v} : Finset (Fin m → ZMod p))).card := by
    rw [← hcard_img, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion
  have hreal_border : (B.card : ℝ) / ((p : ℝ) - 1) ≤ (border.card : ℝ) := by
    rw [div_le_iff₀ hpm1_pos]
    have hcast : (B.card : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (border.card : ℝ) := by exact_mod_cast hcard_le
    have hsub_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
    rw [hsub_cast] at hcast
    linarith
  have hnatR : (B.card : ℝ) + (border.card : ℝ) ≤
      ((B + ({0, v} : Finset (Fin m → ZMod p))).card : ℝ) := by exact_mod_cast hnat
  have hratio : (p : ℝ) / ((p : ℝ) - 1) * (B.card : ℝ) =
      (B.card : ℝ) + (B.card : ℝ) / ((p : ℝ) - 1) := by
    field_simp
    ring
  linarith

/-- Core growth bound for `(A_1 ∪ {0}) + ⋯ + (A_t ∪ {0})`: if `(p / (p - 1))^t ≥ p^m` and each
`A_i` spans `(ZMod p)^m`, then for any `S` with `|S| < m`, there exist `v ∉ ⟨S⟩` and `a` whose
full line `a + ZMod p • v` lies in `∑ (A_i ∪ {0})`. -/
theorem exists_line_outside_span_of_ratio_pow {p m : ℕ} [Fact p.Prime]
    {S : Finset (Fin m → ZMod p)} (hS : S.card < m)
    {As : List (Finset (Fin m → ZMod p))}
    (hspan : ∀ A ∈ As, Submodule.span (ZMod p) (A : Set (Fin m → ZMod p)) = ⊤)
    (ht : (p : ℝ) ^ m ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ As.length) :
    ∃ v : Fin m → ZMod p, v ∉ Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)) ∧
      ∃ a : Fin m → ZMod p, ∀ α : ZMod p,
        a + α • v ∈ finsetSum (As.map fun A ↦ insert 0 A) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  by_contra hno
  let Bs : List (Finset (Fin m → ZMod p)) := As.map fun A ↦ insert 0 A
  have h0Bs : ∀ B ∈ Bs, (0 : Fin m → ZMod p) ∈ B := by
    intro B hB
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hB
    exact Finset.mem_insert_self 0 A
  have hdimS :
      Module.finrank (ZMod p) (Submodule.span (ZMod p) (S : Set (Fin m → ZMod p))) < m := by
    calc Module.finrank (ZMod p) (Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)))
        ≤ S.card := by
          simpa using finrank_span_le_card (R := ZMod p) (s := (S : Set (Fin m → ZMod p)))
      _ < m := hS
  have hS_ne_top : Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdimS
    omega
  -- Prove by induction on `k ≤ As.length` that `|finsetSum (Bs.take k)| ≥ (p / (p - 1))^k`.
  have hgrow : ∀ k ≤ As.length,
      ((p : ℝ) / ((p : ℝ) - 1)) ^ k ≤ ((finsetSum (Bs.take k)).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk_lt : k < As.length := by omega
      have htake : Bs.take (k + 1) = Bs.take k ++ [insert 0 (As[k]'hk_lt)] := by
        simp [Bs, List.take_succ_eq_append_getElem (show k < Bs.length by simpa [Bs])]
      rw [htake, finsetSum_append, show finsetSum [insert 0 (As[k]'hk_lt)] =
        insert 0 (As[k]'hk_lt) from by simp [finsetSum, Finset.add_singleton]]
      -- Pick `v ∈ As[k]` outside `⟨S⟩`.
      have hv_ex : ∃ v ∈ As[k]'hk_lt,
          v ∉ Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)) := by
        by_contra hall
        push Not at hall
        have hle : Submodule.span (ZMod p) ((As[k]'hk_lt : Finset _) : Set (Fin m → ZMod p)) ≤
            Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)) :=
          Submodule.span_le.mpr hall
        rw [hspan _ (List.getElem_mem hk_lt)] at hle
        exact hS_ne_top (top_unique hle)
      obtain ⟨v, hvA, hvS⟩ := hv_ex
      have hv0 : v ≠ 0 := fun h0 ↦ hvS (h0 ▸ Submodule.zero_mem _)
      have hno_k : ¬ ∃ a : Fin m → ZMod p, ∀ α : ZMod p, a + α • v ∈ finsetSum (Bs.take k) := by
        rintro ⟨a, ha⟩
        refine hno ⟨v, hvS, a, fun α ↦ finsetSum_take_subset h0Bs k (ha α)⟩
      have hstep := card_add_zero_v_ge hv0 hno_k
      have hsub : finsetSum (Bs.take k) + ({0, v} : Finset (Fin m → ZMod p)) ⊆
          finsetSum (Bs.take k) + insert 0 (As[k]'hk_lt) := by
        intro x hx
        obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp hx
        refine Finset.mem_add.mpr ⟨u, hu, w, ?_, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hvA
      have hcard_mono : ((finsetSum (Bs.take k) + ({0, v} : Finset _)).card : ℝ) ≤
          ((finsetSum (Bs.take k) + insert 0 (As[k]'hk_lt)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hih := ih (by omega)
      calc ((p : ℝ) / ((p : ℝ) - 1)) ^ (k + 1)
          = ((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) / ((p : ℝ) - 1)) ^ k := pow_succ' _ k
        _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ((finsetSum (Bs.take k)).card : ℝ) := by
            gcongr
        _ ≤ _ := hstep.trans hcard_mono
  -- At `k = As.length`, `|finsetSum Bs| ≥ p^m`, so `finsetSum Bs = univ`, giving a full line.
  have hfull := hgrow As.length le_rfl
  rw [show Bs.take As.length = Bs from List.take_of_length_le (by simp [Bs])] at hfull
  have hcard_ge : p ^ m ≤ (finsetSum Bs).card := by
    have h1 : ((p ^ m : ℕ) : ℝ) ≤ ((finsetSum Bs).card : ℝ) := by
      simpa using ht.trans hfull
    exact_mod_cast h1
  have huniv : finsetSum Bs = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ (finsetSum Bs)
    rw [Fintype.card_pi, Finset.prod_const, ZMod.card p, Finset.card_fin] at hle ⊢
    omega
  -- Pick any vector `v ∉ ⟨S⟩`; its full line lies in `univ = finsetSum Bs`.
  have hv_ex : ∃ v : Fin m → ZMod p,
      v ∉ Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)) := by
    by_contra hall
    push Not at hall
    exact hS_ne_top (eq_top_iff.mpr fun v _ ↦ hall v)
  obtain ⟨v, hv⟩ := hv_ex
  exact hno ⟨v, hv, 0, fun α ↦ by rw [huniv]; exact Finset.mem_univ _⟩

/-- **Repaired Claim `\ref{blockClaim}` (`gacr.tex:688-691`)**: if `|S| < m` and `A_1, …, A_t` are
`t ≥ C_{E, p} * m` spanning sets (in particular bases) of `(ZMod p)^m`, then
`(A_1 ∪ {0}) + ⋯ + (A_t ∪ {0})` contains a full line `a + ZMod p • v` with `v ∉ ⟨S⟩`. -/
theorem exists_line_outside_span_of_bases_insert_zero {p m : ℕ} [Fact p.Prime]
    {S : Finset (Fin m → ZMod p)} (hS : S.card < m)
    {As : List (Finset (Fin m → ZMod p))}
    (hspan : ∀ A ∈ As, Submodule.span (ZMod p) (A : Set (Fin m → ZMod p)) = ⊤)
    (ht : C_E p * (m : ℝ) ≤ (As.length : ℝ)) :
    ∃ v : Fin m → ZMod p, v ∉ Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)) ∧
      ∃ a : Fin m → ZMod p, ∀ α : ZMod p,
        a + α • v ∈ finsetSum (As.map fun A ↦ insert 0 A) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 := pow_le_one_add_inv_pow_of_C_E hp2 ht
  have h2 : (1 + 1 / (p : ℝ)) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    have h1p : (1 : ℝ) + 1 / (p : ℝ) = ((p : ℝ) + 1) / (p : ℝ) := by field_simp
    rw [h1p, div_le_div_iff₀ hp_pos hpm1_pos]
    nlinarith
  have hpow : (p : ℝ) ^ m ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ As.length := by
    calc (p : ℝ) ^ m ≤ (1 + 1 / (p : ℝ)) ^ (As.length : ℝ) := h1
      _ = (1 + 1 / (p : ℝ)) ^ As.length := Real.rpow_natCast _ _
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ As.length := by gcongr
  exact exists_line_outside_span_of_ratio_pow hS hspan hpow

/-- **Repaired Lemma `\ref{addComb}` (`gacr.tex:683-685`, `361-363`)**: if `A_1, …, A_t` are
`t ≥ C_{E, p} * m^2` spanning sets (in particular bases) of `(ZMod p)^m`, then
`(A_1 ∪ {0}) + ⋯ + (A_t ∪ {0}) = (ZMod p)^m`. -/
theorem sum_bases_insert_zero_eq_univ {p m : ℕ} [Fact p.Prime]
    {As : List (Finset (Fin m → ZMod p))}
    (hspan : ∀ A ∈ As, Submodule.span (ZMod p) (A : Set (Fin m → ZMod p)) = ⊤)
    (ht : C_E p * (m : ℝ) ^ 2 ≤ (As.length : ℝ)) :
    finsetSum (As.map fun A ↦ insert 0 A) = Finset.univ := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · apply Finset.eq_univ_of_card
    have h0 : (0 : Fin 0 → ZMod p) ∈ finsetSum (As.map fun A ↦ insert 0 A) :=
      zero_mem_finsetSum fun B hB ↦ by
        obtain ⟨A, _, rfl⟩ := List.mem_map.mp hB
        exact Finset.mem_insert_self 0 A
    have hpos : 1 ≤ (finsetSum (As.map fun A ↦ insert 0 A)).card :=
      Finset.card_pos.mpr ⟨0, h0⟩
    have hle := Finset.card_le_univ (finsetSum (As.map fun A ↦ insert 0 A))
    have hcard0 : Fintype.card (Fin 0 → ZMod p) = 1 := by simp
    omega
  -- Split `As` into `m` disjoint blocks of size `q = As.length / m`.
  let q := As.length / m
  have hqm : m * q ≤ As.length := Nat.mul_div_le As.length m
  have hq_ratio : (p : ℝ) ^ m ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ q := by
    have hq_succ : C_E p * (m : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      have hlt : As.length < (q + 1) * m := by
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add (a := As.length) hm_pos
      have hltR : (As.length : ℝ) < ((q + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hlt
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      nlinarith
    have hq_ge_p : p ≤ q := by
      by_cases hp3 : 3 ≤ p
      · have hCE : (p : ℝ) < C_E p := p_le_C_E_of_three_le hp3
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have hpm : (p : ℝ) * (m : ℝ) ≤ (As.length : ℝ) := by nlinarith
        have hpmN : p * m ≤ As.length := by exact_mod_cast hpm
        exact (Nat.le_div_iff_mul_le hm_pos).mpr hpmN
      · have hp_eq : p = 2 := by omega
        subst hp_eq
        have hCE2 : (3 / 2 : ℝ) < C_E 2 := by
          rw [C_E_eq_log_div (by omega)]
          have hlog32_pos : 0 < Real.log (1 + 1 / (2 : ℝ)) :=
            Real.log_pos (by norm_num)
          push_cast
          rw [lt_div_iff₀ hlog32_pos]
          have hpow : ((1 + 1 / (2 : ℝ)) ^ 3) < (2 : ℝ) ^ 2 := by norm_num
          have hlog := Real.log_lt_log (by positivity) hpow
          rw [Real.log_pow, Real.log_pow] at hlog
          push_cast at hlog
          linarith
        by_cases hm2 : 2 ≤ m
        · have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          have h2m : (2 : ℝ) * (m : ℝ) ≤ (As.length : ℝ) := by nlinarith
          have h2mN : 2 * m ≤ As.length := by exact_mod_cast h2m
          exact (Nat.le_div_iff_mul_le hm_pos).mpr h2mN
        · have hm1 : m = 1 := by omega
          subst hm1
          have hlen : (3 / 2 : ℝ) < (As.length : ℝ) := by
            simp only [Nat.cast_one, one_pow, mul_one] at ht
            linarith
          have hlen2 : 2 ≤ As.length := by
            by_contra hlt
            have : As.length ≤ 1 := by omega
            have : (As.length : ℝ) ≤ 1 := by exact_mod_cast this
            linarith
          simpa [q] using hlen2
    have h1 := pow_le_one_add_inv_pow_of_C_E hp2 hq_succ
    have h1' : (p : ℝ) ^ m ≤ ((p + 1 : ℝ) / (p : ℝ)) ^ (q + 1) := by
      have heq : (1 : ℝ) + 1 / (p : ℝ) = ((p + 1 : ℝ) / (p : ℝ)) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        field_simp
      rw [heq, Real.rpow_natCast] at h1
      exact h1
    exact h1'.trans (ratio_pow_ge_next_pow hp2 hq_ge_p)
  -- Build inductively `k` linearly independent lines inside the first `k` blocks of size `q`.
  let Bs : List (Finset (Fin m → ZMod p)) := As.map fun A ↦ insert 0 A
  have h0Bs : ∀ B ∈ Bs, (0 : Fin m → ZMod p) ∈ B := by
    intro B hB
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hB
    exact Finset.mem_insert_self 0 A
  have hind : ∀ k ≤ m,
      ∃ (S : Finset (Fin m → ZMod p)) (a : Fin m → ZMod p),
        S.card = k ∧
        Module.finrank (ZMod p) (Submodule.span (ZMod p) (S : Set (Fin m → ZMod p))) = k ∧
        ∀ u ∈ Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)),
          a + u ∈ finsetSum (Bs.take (k * q)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, 0, by simp, by simp, fun u hu ↦ ?_⟩
      simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hu
      subst hu
      simp
    | succ k ih =>
      intro hk
      obtain ⟨S, a, hScard, hSdim, hSmem⟩ := ih (by omega)
      -- Take the `(k)`-th block of length `q`: `As_k := (As.drop (k * q)).take q`.
      let As_k := (As.drop (k * q)).take q
      have hlen_k : As_k.length = q := by
        rw [List.length_take, List.length_drop]
        have h1 : (k + 1) * q ≤ As.length :=
          (Nat.mul_le_mul_right q hk).trans hqm
        have h2 : k * q + q = (k + 1) * q := by ring
        omega
      have hspan_k : ∀ A ∈ As_k, Submodule.span (ZMod p) (A : Set (Fin m → ZMod p)) = ⊤ :=
        fun A hA ↦ hspan A (List.mem_of_mem_drop (List.mem_of_mem_take hA))
      obtain ⟨v, hvS, a', ha'⟩ := exists_line_outside_span_of_ratio_pow
        (show S.card < m by omega) hspan_k (hlen_k ▸ hq_ratio)
      refine ⟨insert v S, a + a', ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem]
        · omega
        · intro hmem; exact hvS (Submodule.subset_span hmem)
      · rw [Finset.coe_insert, Submodule.span_insert]
        have hdisj : Disjoint (Submodule.span (ZMod p) ({v} : Set (Fin m → ZMod p)))
            (Submodule.span (ZMod p) (S : Set (Fin m → ZMod p))) := by
          rw [Submodule.disjoint_def]
          intro x hx1 hx2
          rw [Submodule.mem_span_singleton] at hx1
          obtain ⟨c, rfl⟩ := hx1
          by_cases hc : c = 0
          · simp [hc]
          · exfalso
            have hvmem : v ∈ Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)) := by
              have := Submodule.smul_mem _ c⁻¹ hx2
              simpa [smul_smul, inv_mul_cancel₀ hc] using this
            exact hvS hvmem
        have hv0 : v ≠ 0 := fun h0 ↦ hvS (h0 ▸ Submodule.zero_mem _)
        have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span (ZMod p) ({v} : Set (Fin m → ZMod p)))
          (Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)))
        rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0, hSdim] at hdim_add
        omega
      · intro u hu
        rw [Finset.coe_insert, Submodule.mem_span_insert] at hu
        obtain ⟨α, w, hw, rfl⟩ := hu
        have htake_eq : Bs.take ((k + 1) * q) = Bs.take (k * q) ++ As_k.map (insert 0) := by
          have h1 : (k + 1) * q = k * q + q := by ring
          rw [h1, List.take_add]
          congr 1
          simp [As_k, Bs, List.map_take, List.map_drop]
        rw [htake_eq, finsetSum_append]
        have hrew : a + a' + (α • v + w) = (a + w) + (a' + α • v) := by abel
        rw [hrew]
        exact Finset.add_mem_add (hSmem w hw) (ha' α)
  obtain ⟨S, a, _, hSdim, hSmem⟩ := hind m le_rfl
  have htop : Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [hSdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  ext x
  simp only [Finset.mem_univ, iff_true]
  have hx : x - a ∈ Submodule.span (ZMod p) (S : Set (Fin m → ZMod p)) := by
    rw [htop]; trivial
  have hmem := finsetSum_take_subset h0Bs (m * q) (hSmem (x - a) hx)
  simpa [add_sub_cancel] using hmem

/-! ### Disjoint column-basis extraction and Theorem `\ref{eccSat}` -/

/-- Extract `t` pairwise disjoint `m`-element sets of linearly independent columns from an
`m × n` matrix `M` over `ZMod p` whenever `(t - 1) * m < d_M` (or `t = 0`). -/
theorem exists_disjoint_col_bases {p m n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin m) (Fin n) (ZMod p)} {d : ℕ} (hM : HasMatrixMinDist M d) :
    ∀ t : ℕ, (t = 0 ∨ (t - 1) * m < d) →
      ∃ cols : Fin t → Finset (Fin n),
        (∀ i j, i ≠ j → Disjoint (cols i) (cols j)) ∧
        (∀ i, (cols i).card = m ∧
          Submodule.span (ZMod p) (((cols i).image fun j ↦ M.col j : Finset _) :
            Set (Fin m → ZMod p)) = ⊤) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ t ih =>
    intro ht
    have htm : t * m < d := by
      rcases ht with h0 | hlt
      · omega
      · simpa using hlt
    have iht : t = 0 ∨ (t - 1) * m < d := by
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · exact Or.inl rfl
      · have hle : (t - 1) * m ≤ t * m := Nat.mul_le_mul_right m (Nat.sub_le t 1)
        exact Or.inr (lt_of_le_of_lt hle htm)
    obtain ⟨cols, hdisj, hbasis⟩ := ih iht
    let used : Finset (Fin n) := Finset.univ.biUnion cols
    have hused_card : used.card ≤ t * m := by
      calc used.card ≤ ∑ i : Fin t, (cols i).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin t, m := Finset.sum_congr rfl fun i _ ↦ (hbasis i).1
        _ = t * m := by simp
    let avail : Finset (Fin n) := Finset.univ \ used
    -- The columns in `avail` span `(ZMod p)^m`, because `y ᵥ* M` has weight `≥ d > |used|`.
    have hspan_avail :
        Submodule.span (ZMod p) ((avail.image fun j ↦ M.col j : Finset _) :
          Set (Fin m → ZMod p)) = ⊤ := by
      by_contra hne
      -- There exists a nonzero linear functional `y` vanishing on all columns in `avail`.
      let W := Submodule.span (ZMod p)
        ((avail.image fun j ↦ M.col j : Finset _) : Set (Fin m → ZMod p))
      have hv_ex : ∃ v : Fin m → ZMod p, v ∉ W := by
        by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun v _ ↦ hall v)
      obtain ⟨v, hv⟩ := hv_ex
      obtain ⟨φ, hφW, hφv⟩ := (0 : W →ₗ[ZMod p] ZMod p).exists_extend_of_notMem hv (1 : ZMod p)
      let y : Fin m → ZMod p := fun i ↦ φ (Pi.single i 1)
      have hφ_eq : ∀ u : Fin m → ZMod p, φ u = y ⬝ᵥ u := by
        intro u
        have hu : u = ∑ i : Fin m, u i • Pi.single i (1 : ZMod p) := by
          funext j; simp [Pi.single_apply]
        conv_lhs => rw [hu, map_sum]
        simp [y, dotProduct, map_smul, mul_comm]
      have hy0 : y ≠ 0 := by
        intro h0
        have := hφ_eq v
        rw [hφv, h0, zero_dotProduct] at this
        exact one_ne_zero this
      have hy_avail : ∀ j ∈ avail, (y ᵥ* M) j = 0 := by
        intro j hj
        have hmem : M.col j ∈ W := Submodule.subset_span (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        have h0 := LinearMap.congr_fun hφW ⟨M.col j, hmem⟩
        simpa [hφ_eq, Matrix.vecMul, dotProduct, Matrix.col_apply] using h0
      have hwt : hammingNorm (y ᵥ* M) ≤ used.card := by
        simp only [hammingNorm]
        refine Finset.card_le_card fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_contra hnot
        exact hj (hy_avail j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩))
      have hge := hM.le_hammingNorm hy0
      omega
    -- Extract a minimal spanning subset `C ⊆ avail` of size `m` (a basis of `(ZMod p)^m`).
    have hbasis_ex : ∃ C ⊆ avail, C.card = m ∧
        Submodule.span (ZMod p) ((C.image fun j ↦ M.col j : Finset _) :
          Set (Fin m → ZMod p)) = ⊤ := by
      have htop_range : Submodule.span (ZMod p) (Set.range fun j : avail ↦ M.col j.1) = ⊤ := by
        rw [← hspan_avail]
        congr 1
        ext u
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
        exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
      obtain ⟨I, hIsub, hspI, hli⟩ :=
        exists_linearIndependent (ZMod p) (Set.range fun j : avail ↦ M.col j.1)
      have hsp_top : Submodule.span (ZMod p) I = ⊤ := by
        rw [hspI, htop_range]
      let B := Module.Basis.mk hli (by
        rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
        exact le_of_eq hsp_top.symm)
      have hIcard : Fintype.card I = m := by
        have hfin := Module.finrank_eq_card_basis B
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
        exact hfin.symm
      have hpick : ∀ u : I, ∃ j ∈ avail, M.col j = u.1 := fun u ↦ by
        obtain ⟨⟨j, hj⟩, hju⟩ := hIsub u.2
        exact ⟨j, hj, hju⟩
      choose f hf_avail hf_col using hpick
      have hfinj : Function.Injective f := by
        intro u₁ u₂ hfeq
        ext1
        rw [← hf_col u₁, ← hf_col u₂, hfeq]
      let C : Finset (Fin n) := Finset.univ.image f
      refine ⟨C, ?_, ?_, ?_⟩
      · intro j hj
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
        exact hf_avail u
      · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, hIcard]
      · have himg : ((C.image fun j ↦ M.col j : Finset _) : Set (Fin m → ZMod p)) = I := by
          ext v
          simp only [C, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, ⟨u, rfl⟩, rfl⟩
            rw [hf_col u]
            exact u.2
          · intro hv
            exact ⟨f ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hf_col ⟨v, hv⟩⟩
        rw [himg, hsp_top]
    obtain ⟨C, hCavail, hCcard, hCspan⟩ := hbasis_ex
    have hdisj_used_avail : Disjoint used avail := Finset.disjoint_sdiff
    refine ⟨Fin.snoc cols C, ?_, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro hij; exact absurd rfl hij
      · intro _
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hdisj_used_avail.mono_left (Finset.subset_biUnion_of_mem cols
          (Finset.mem_univ j'))).mono_right hCavail |>.symm
      · intro _
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact (hdisj_used_avail.mono_left (Finset.subset_biUnion_of_mem cols
          (Finset.mem_univ i'))).mono_right hCavail
      · intro hij
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hdisj i' j' fun h ↦ hij (congrArg Fin.castSucc h)
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · rw [Fin.snoc_last]; exact ⟨hCcard, hCspan⟩
      · rw [Fin.snoc_castSucc]; exact hbasis i'

/-- Recover a Boolean vector `x : Fin n → Bool` with `M *ᵥ boolVec p x = v` from membership of `v`
in the Minkowski sum of `insert 0 (image M.col (cols i))` over pairwise disjoint column sets. -/
theorem exists_boolVec_of_mem_finsetSum_cols {p m n t : ℕ}
    {M : Matrix (Fin m) (Fin n) (ZMod p)} {cols : Fin t → Finset (Fin n)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (cols i) (cols j))
    (L : List (Fin t)) (hnodup : L.Nodup) {v : Fin m → ZMod p}
    (hv : v ∈ finsetSum (L.map fun i ↦
      insert (0 : Fin m → ZMod p) ((cols i).image fun j ↦ M.col j))) :
    ∃ x : Fin n → Bool,
      (∀ j, x j = true → ∃ i ∈ L, j ∈ cols i) ∧
      M *ᵥ boolVec p x = v := by
  classical
  induction L generalizing v with
  | nil =>
    simp only [List.map_nil, finsetSum, Finset.mem_singleton] at hv
    subst hv
    refine ⟨fun _ ↦ false, fun j hj ↦ by simp at hj, ?_⟩
    ext k; simp [Matrix.mulVec, dotProduct, boolVec_apply]
  | cons i₀ L' ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, finsetSum, Finset.mem_add] at hv
    obtain ⟨u, hu, w, hw, rfl⟩ := hv
    obtain ⟨x', hx'_supp, hx'_eq⟩ := ih hnodup.2 hw
    simp only [Finset.mem_insert, Finset.mem_image] at hu
    rcases hu with rfl | ⟨j₀, hj₀, rfl⟩
    · refine ⟨x', fun j hj ↦ ?_, by simpa using hx'_eq⟩
      obtain ⟨i, hi, hji⟩ := hx'_supp j hj
      exact ⟨i, List.mem_cons_of_mem i₀ hi, hji⟩
    · have hj₀_false : x' j₀ = false := by
        by_contra hne
        have htrue : x' j₀ = true := Bool.eq_true_of_not_eq_false hne
        obtain ⟨i, hi, hji⟩ := hx'_supp j₀ htrue
        have hne_i : i₀ ≠ i := fun heq ↦ hnodup.1 (heq ▸ hi)
        exact Finset.disjoint_left.mp (hdisj i₀ i hne_i) hj₀ hji
      refine ⟨Function.update x' j₀ true, fun j hj ↦ ?_, ?_⟩
      · by_cases hjj : j = j₀
        · subst hjj; exact ⟨i₀, List.mem_cons_self .., hj₀⟩
        · obtain ⟨i, hi, hji⟩ := hx'_supp j (by simpa [hjj] using hj)
          exact ⟨i, List.mem_cons_of_mem i₀ hi, hji⟩
      · ext k
        have hmul : (M *ᵥ boolVec p (Function.update x' j₀ true)) k =
            M k j₀ + (M *ᵥ boolVec p x') k := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have hrest : ∑ j ∈ Finset.univ.erase j₀,
              M k j * boolVec p (Function.update x' j₀ true) j =
              ∑ j ∈ Finset.univ.erase j₀, M k j * boolVec p x' j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            simp [boolVec_apply, hne]
          rw [hrest]
          simp [boolVec_apply, hj₀_false]
        rw [hmul, hx'_eq]
        rfl

/-- **Theorem `\ref{eccSat}` (`gacr.tex:709-712`)**: every `m`-equation linear system `M x = a`
over `ZMod p` with minimum code distance `d_M ≥ C_{E, p} * m^3` is 0-1 satisfiable. -/
theorem eccSat {p m n : ℕ} [Fact p.Prime] {M : Matrix (Fin m) (Fin n) (ZMod p)}
    {d : ℕ} (hM : HasMatrixMinDist M d) (hd : C_E p * (m : ℝ) ^ 3 ≤ (d : ℝ))
    (a : Fin m → ZMod p) :
    ∃ x : Fin n → Bool, M *ᵥ boolVec p x = a := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨fun _ ↦ false, funext fun i ↦ i.elim0⟩
  let t : ℕ := Nat.ceil (C_E p * (m : ℝ) ^ 2)
  have ht_ge : C_E p * (m : ℝ) ^ 2 ≤ (t : ℝ) := Nat.le_ceil _
  have ht_pos : 0 < t := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpos : 0 < C_E p * (m : ℝ) ^ 2 := mul_pos (C_E_pos hp2) (by positivity)
    exact Nat.ceil_pos.mpr hpos
  have htm_lt : (t - 1) * m < d := by
    have hlt : ((t - 1 : ℕ) : ℝ) < C_E p * (m : ℝ) ^ 2 := by
      rw [Nat.cast_sub ht_pos, Nat.cast_one]
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ C_E p * (m : ℝ) ^ 2 by
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        exact mul_nonneg (le_of_lt (C_E_pos hp2)) (sq_nonneg _))
      linarith
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hmul : ((t - 1 : ℕ) : ℝ) * (m : ℝ) < (d : ℝ) := by
      calc ((t - 1 : ℕ) : ℝ) * (m : ℝ)
          < C_E p * (m : ℝ) ^ 2 * (m : ℝ) := mul_lt_mul_of_pos_right hlt hmR
        _ = C_E p * (m : ℝ) ^ 3 := by ring
        _ ≤ (d : ℝ) := hd
    exact_mod_cast hmul
  obtain ⟨cols, hdisj, hbasis⟩ := exists_disjoint_col_bases hM t (Or.inr htm_lt)
  let As : List (Finset (Fin m → ZMod p)) :=
    (List.finRange t).map fun i ↦ (cols i).image fun j ↦ M.col j
  have hlen : As.length = t := by simp [As]
  have hspan : ∀ A ∈ As, Submodule.span (ZMod p) (A : Set (Fin m → ZMod p)) = ⊤ := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    exact (hbasis i).2
  have huniv := sum_bases_insert_zero_eq_univ hspan (hlen ▸ ht_ge)
  have hsum_mem : a ∈ finsetSum ((List.finRange t).map fun i ↦
      insert (0 : Fin m → ZMod p) ((cols i).image fun j ↦ M.col j)) := by
    have heq : As.map (insert 0) = (List.finRange t).map fun i ↦
        insert (0 : Fin m → ZMod p) ((cols i).image fun j ↦ M.col j) := by
      simp [As, List.map_map, Function.comp_def]
    rw [← heq, huniv]
    exact Finset.mem_univ a
  obtain ⟨x, _, hx⟩ :=
    exists_boolVec_of_mem_finsetSum_cols hdisj (List.finRange t) (List.nodup_finRange t) hsum_mem
  exact ⟨x, hx⟩

/-! ### Claim `\ref{imgLB}`: counterexample for `X ⊆ (ZMod p)^n` and repaired Boolean bound -/

/-- **Counterexample to literal Claim `\ref{imgLB}` (`gacr.tex:1062-1065`) over `X ⊆ (ZMod p)^n`**:
for every prime `p ≥ 5`, taking `k = 1`, `n = 2`, `M = (1, 0)` (rank `1`), `ε = 1 / 2`, and
`X = {(0, y) | y ∈ ZMod p} ⊆ (ZMod p)^2`, we have `|X| = p ≥ 2^{(1 - ε) n} = 2`, yet
`|M(X)| = 1 < 2^{r - ε n} = 1` — and taking `k = 2, n = 4, r = 2, ε = 1/4`,
`X = {0}^2 × (ZMod p)^2` gives `|X| = p^2 ≥ 25 ≥ 8 = 2^{(1 - 1/4) * 4}` while
`|M(X)| = 1 < 2 = 2^{2 - 1}`. -/
theorem imgLB_literal_counterexample {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ (M : Matrix (Fin 2) (Fin 4) (ZMod p)) (X : Finset (Fin 4 → ZMod p)),
      M.rank = 2 ∧
      (2 : ℝ) ^ ((1 - (1 / 4 : ℝ)) * (4 : ℝ)) ≤ (X.card : ℝ) ∧
      ((X.image fun v ↦ M *ᵥ v).card : ℝ) <
        (2 : ℝ) ^ ((M.rank : ℝ) - (1 / 4 : ℝ) * (4 : ℝ)) := by
  classical
  let M : Matrix (Fin 2) (Fin 4) (ZMod p) :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let X : Finset (Fin 4 → ZMod p) :=
    Finset.univ.filter fun v ↦ v 0 = 0 ∧ v 1 = 0
  have hrank : M.rank = 2 := by
    have hsurj : Function.Surjective M.mulVecLin := fun y ↦ by
      refine ⟨fun j ↦ if hj : j.1 < 2 then y ⟨j.1, hj⟩ else 0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hXcard : X.card = p ^ 2 := by
    let e : (Fin 2 → ZMod p) → (Fin 4 → ZMod p) :=
      fun w j ↦ if h : j.1 < 2 then 0 else w ⟨j.1 - 2, by omega⟩
    have he_inj : Function.Injective e := by
      intro w₁ w₂ h
      funext i
      fin_cases i
      · simpa [e] using congrFun h 2
      · simpa [e] using congrFun h 3
    have hXeq : X = Finset.univ.image e := by
      ext v
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨fun i ↦ v ⟨i.1 + 2, by omega⟩, funext fun j ↦ ?_⟩
        fin_cases j <;> simp [e, h0, h1]
      · rintro ⟨w, rfl⟩
        simp [e]
    rw [hXeq, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, ZMod.card p, Finset.card_fin]
  have himg_card : (X.image fun v ↦ M *ᵥ v).card = 1 := by
    have himg_eq : (X.image fun v ↦ M *ᵥ v) = {0} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hv).2
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h1]
      · rintro rfl
        exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
    rw [himg_eq, Finset.card_singleton]
  refine ⟨M, X, hrank, ?_, ?_⟩
  · rw [hXcard]
    have h1 : ((1 - (1 / 4 : ℝ)) * (4 : ℝ)) = (3 : ℕ) := by norm_num
    rw [h1, Real.rpow_natCast]
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    push_cast
    nlinarith
  · rw [himg_card, hrank]
    push_cast
    have h1 : ((2 : ℝ) - (1 / 4 : ℝ) * (4 : ℝ)) = (1 : ℕ) := by norm_num
    rw [h1, Real.rpow_natCast]
    norm_num

/-- **Repaired Claim `\ref{imgLB}` (`gacr.tex:1062-1065`)**: for any `k × n` matrix `M` over
`ZMod p` of rank `r` and any subset `X ⊆ {0, 1}^n` of the Boolean cube with
`|X| ≥ 2^{(1 - ε) n}`, the image `{M *ᵥ boolVec p x | x ∈ X}` has size at least
`2^{r - ε n}`. -/
theorem card_image_matrix_bool_ge {p k n : ℕ} [Fact p.Prime]
    (M : Matrix (Fin k) (Fin n) (ZMod p)) (X : Finset (Fin n → Bool)) (ε : ℝ)
    (hX : (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) ≤ (X.card : ℝ)) :
    (2 : ℝ) ^ ((M.rank : ℝ) - ε * (n : ℝ)) ≤
      ((X.image fun x ↦ M *ᵥ boolVec p x).card : ℝ) := by
  classical
  -- Choose `r = M.rank` linearly independent columns `J ⊆ Fin n`.
  obtain ⟨I, hIsub, hspI, hli⟩ :=
    exists_linearIndependent (ZMod p) (Set.range fun j : Fin n ↦ M.col j)
  have hrange : LinearMap.range M.mulVecLin =
      Submodule.span (ZMod p) (Set.range fun j : Fin n ↦ M.col j) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : M *ᵥ v = ∑ j : Fin n, v j • M.col j := by
        funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [Matrix.mulVecLin_apply, hv]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsp_eq : Submodule.span (ZMod p) I = LinearMap.range M.mulVecLin := by
    rw [hspI, hrange]
  have hIcard : Fintype.card I = M.rank := by
    have hfin := finrank_span_eq_card hli
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsp_eq] at hfin
    rw [Matrix.rank, hfin]
  have hpick : ∀ u : I, ∃ j : Fin n, M.col j = u.1 := fun u ↦ hIsub u.2
  choose f hf using hpick
  have hfinj : Function.Injective f := by
    intro u₁ u₂ h; ext1; rw [← hf u₁, ← hf u₂, h]
  let J : Finset (Fin n) := Finset.univ.image f
  have hJcard : J.card = M.rank := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, hIcard]
  have hJ_li : LinearIndependent (ZMod p) (fun j : J ↦ M.col j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hcomb : ∑ u : I, c ⟨f u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩ • u.1 = 0 := by
      have hbij : ∑ u : I, c ⟨f u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩ • u.1 =
          ∑ j' : J, c j' • M.col j'.1 := by
        let e : I ≃ J := Equiv.ofBijective
          (fun u : I ↦ (⟨f u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩ : J))
          ⟨fun u₁ u₂ h ↦ hfinj (congrArg Subtype.val h), fun ⟨j', hj'⟩ ↦ by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj'
            exact ⟨u, rfl⟩⟩
        refine Fintype.sum_equiv e _ _ fun u ↦ ?_
        have he : e u = ⟨f u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩ := rfl
        rw [he, hf u]
      rw [hbij, hc]
    have hzero := Fintype.linearIndependent_iff.mp hli
      (fun u : I ↦ c ⟨f u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩) hcomb
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp j.2
    have hj_eq : j = ⟨f u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩ := Subtype.ext hu.symm
    rw [hj_eq]
    exact hzero u
  -- Project `X` onto coordinates outside `J`; pigeonhole gives a large fiber `X₀`.
  let K : Finset (Fin n) := Finset.univ \ J
  have hKcard : K.card = n - M.rank := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hJcard]
  let proj : (Fin n → Bool) → (K → Bool) := fun x i ↦ x i.1
  have hfib_sum : ∑ b : K → Bool, (X.filter fun x ↦ proj x = b).card = X.card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := proj) (s := X) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) |>.symm
  have hK_univ : (Finset.univ : Finset (K → Bool)).card = 2 ^ (n - M.rank) := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
      Finset.card_univ, Fintype.card_coe, hKcard]
  have hfib_ex : ∃ b₀ : K → Bool,
      X.card ≤ 2 ^ (n - M.rank) * (X.filter fun x ↦ proj x = b₀).card := by
    by_contra hall
    push Not at hall
    have hsum_lt : (∑ b : K → Bool, (X.filter fun x ↦ proj x = b).card) * 2 ^ (n - M.rank) <
        (Finset.univ : Finset (K → Bool)).card * X.card := by
      have h1 : ∑ b : K → Bool, 2 ^ (n - M.rank) * (X.filter fun x ↦ proj x = b).card <
          ∑ _b : K → Bool, X.card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ hall b
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm] at h1
      exact h1
    rw [hfib_sum, hK_univ, mul_comm] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨b₀, hb₀⟩ := hfib_ex
  let X₀ := X.filter fun x ↦ proj x = b₀
  -- `x ↦ M *ᵥ boolVec p x` is injective on `X₀`.
  have hinj : Set.InjOn (fun x ↦ M *ᵥ boolVec p x) (X₀ : Set (Fin n → Bool)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hp₁ : proj x₁ = b₀ := (Finset.mem_filter.mp hx₁).2
    have hp₂ : proj x₂ = b₀ := (Finset.mem_filter.mp hx₂).2
    have hout : ∀ j ∉ J, x₁ j = x₂ j := by
      intro j hj
      have hjK : j ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      have h1 := congrFun hp₁ ⟨j, hjK⟩
      have h2 := congrFun hp₂ ⟨j, hjK⟩
      exact h1.trans h2.symm
    have hcomb : ∑ j : J, (boolVec p x₁ j.1 - boolVec p x₂ j.1) • M.col j.1 = 0 := by
      funext i
      have hdiff : (M *ᵥ boolVec p x₁) i - (M *ᵥ boolVec p x₂) i = 0 :=
        sub_eq_zero.mpr (congrFun heq i)
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub] at hdiff
      have hsplit : ∑ j : Fin n, M i j * (boolVec p x₁ j - boolVec p x₂ j) =
          ∑ j ∈ J, M i j * (boolVec p x₁ j - boolVec p x₂ j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_
        simp [boolVec_apply, hout j hj]
      rw [hsplit] at hdiff
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply]
      rw [Finset.sum_coe_sort J (fun j ↦ (boolVec p x₁ j - boolVec p x₂ j) * M i j)]
      simpa [mul_comm] using hdiff
    have hzero := Fintype.linearIndependent_iff.mp hJ_li
      (fun j : J ↦ boolVec p x₁ j.1 - boolVec p x₂ j.1) hcomb
    funext j
    by_cases hj : j ∈ J
    · have hsub0 : boolVec p x₁ j = boolVec p x₂ j := sub_eq_zero.mp (hzero ⟨j, hj⟩)
      exact boolVec_injective (show boolVec p (fun _ : Fin 1 ↦ x₁ j) =
        boolVec p (fun _ : Fin 1 ↦ x₂ j) from funext fun _ ↦ hsub0) |> fun h ↦ congrFun h 0
    · exact hout j hj
  have hcard_img : X₀.card ≤ (X.image fun x ↦ M *ᵥ boolVec p x).card := by
    calc X₀.card = (X₀.image fun x ↦ M *ᵥ boolVec p x).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (X.image fun x ↦ M *ᵥ boolVec p x).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hr_le_n : M.rank ≤ n := by
    calc M.rank = J.card := hJcard.symm
      _ ≤ Finset.univ.card := Finset.card_le_univ J
      _ = n := Fintype.card_fin n
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - M.rank) := by positivity
  have hb₀R : (X.card : ℝ) ≤ (2 : ℝ) ^ (n - M.rank) * (X₀.card : ℝ) := by exact_mod_cast hb₀
  have hX₀_ge : (2 : ℝ) ^ ((M.rank : ℝ) - ε * (n : ℝ)) ≤ (X₀.card : ℝ) := by
    rw [← mul_le_mul_iff_right₀ h2pow_pos]
    have hsub_cast : ((n - M.rank : ℕ) : ℝ) = (n : ℝ) - (M.rank : ℝ) := Nat.cast_sub hr_le_n
    have hexp : (2 : ℝ) ^ ((M.rank : ℝ) - ε * (n : ℝ)) * (2 : ℝ) ^ (n - M.rank) =
        (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (n - M.rank), hsub_cast, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [mul_comm ((2 : ℝ) ^ (n - M.rank)), hexp]
    exact hX.trans hb₀R
  have hcardR : (X₀.card : ℝ) ≤ ((X.image fun x ↦ M *ᵥ boolVec p x).card : ℝ) := by
    exact_mod_cast hcard_img
  exact hX₀_ge.trans hcardR

end Papers.arxiv_2202_08214


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, Benjamin Morine, "MWS and FWS
   Codes for Coordinate-Wise Weight Functions", arXiv:2207.08031 (v3),
   https://arxiv.org/abs/2207.08031. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08031.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Source Counterexamples for Alderson–Morine (`arXiv:2207.08031v3`)

This module formalizes, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), the remaining statement and proof discrepancies in
`CoordinatewiseRevisedSept23Arxiv.tex` (`arXiv:2207.08031v3`), while preserving all standing and
local hypotheses other than the specific omitted condition being diagnosed (note that `lem: more
bounds on length in general case`, line 242, was repaired in `v3` by adding `0 ∈ C`):

1. `prop1_real_weight_counterexample`: `prop: Maximum Weight Spectrum and Full Weight Spectrum
   Codes` part 1 (line 199) fails under the paper's $\mathbb{R}^+$-valued definition of
   component-wise weight function (line 156).
2. `cor_fws_mws_without_Icc_counterexample`: `cor: FWS and MWS` (lines 461–463) fails for
   $k = 2$ when the hypothesis $w_\mu(\mathbb{F}_q) = \{1, 2, \dots, m\}$ is omitted.
3. `cor_fws_mws_dim_one_counterexample`: `cor: FWS and MWS` (lines 461–463) also fails at
   $k = 1$ even when $w_\mu(\mathbb{F}_q) = \{1, 2, \dots, m\}$.
4. `lee_mws_defn_binary_counterexample`: `thm: defn for MWS Lee` (lines 537–539) fails for
   binary codes ($q = 2$).
5. `lee_mws_bound_binary_counterexample`, `lee_mws_bound_dim_one_counterexample`, and
   `lee_mws_bound_binary_and_dim_one_counterexamples`: `thm: Lee MWS bound determined`
   (lines 650–652; and $L_{\mathcal{L}}(n, 1, q) = (q - 1)/2$ at lines 578, 587) fails at $q = 2$
   (for $L_{\mathcal{L}}(k, q)$) and at $k = 1$ (for the upper bound on $M(\mathcal{L}, k, q)$).
6. `lee_mws_paper_matrix_k3_q5_counterexample`: The proof matrix $G_{k,q}$ in lines 655–665 fails
   to generate a Lee-MWS code already for $k = 3, q = 5$ (because partial-sum blocks miss cases
   where $u_1 + u_2 = 0$, giving $u G_{3,5} \neq \pm v G_{3,5}$ of equal Lee weight $94$).
7. `table1_lee_dim_two_three_counterexample`: Table 4 (`table: optimap bounds for Lee Metric`,
   line 589) lists $L_{\mathcal{L}}(2, 3) = 6$, whereas $L_{\mathcal{L}}(2, 3) = 4$.
8. `lee_fws_omitted_dim_and_binary_counterexamples`: `lem: LFWS necessary and sufficient`
   (lines 714–717) omits $k \le n$ and gives the wrong bound at $q = 2$.
9. `lee_mws_and_fws_dim_one_counterexample`: The unlabelled Corollary (lines 724–726) claiming
   existence of codes that are both $\mathcal{L}$-MWS and $\mathcal{L}$-FWS iff $q = 2$ fails at
   $k = 1$ for $q = 3$ and $q = 5$.

## Source correspondence

* `CoordinatewiseRevisedSept23Arxiv.tex`: lines 156, 199, 461–463, 537–539, 578, 587–589,
  650–665, 714–717, 724–726.
-/

public section

open Finset Function Matrix Set TauCeti InformationTheory.Coding

namespace Papers.arxiv_2207_08031

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### Helper lemmas -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> [left; (right; left); (right; right)] <;> rfl

private lemma card_fiber_ge_two_of_neg {α : Type*} [Neg α] (S : Finset α) (f : α → ℕ)
    (hneg_mem : ∀ x ∈ S, -x ∈ S) (hneg_ne : ∀ x ∈ S, -x ≠ x) (hf_neg : ∀ x ∈ S, f (-x) = f x)
    {y : ℕ} (hy : y ∈ S.image f) : 2 ≤ (S.filter fun z ↦ f z = y).card := by
  classical
  obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
  have hpair : ({x, -x} : Finset α) ⊆ S.filter fun z ↦ f z = f x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_filter.mpr ⟨hxS, rfl⟩
    · rw [Finset.mem_singleton.mp hz']
      exact Finset.mem_filter.mpr ⟨hneg_mem x hxS, hf_neg x hxS⟩
  exact (Finset.card_pair (hneg_ne x hxS).symm).symm.trans_le (Finset.card_le_card hpair)

private lemma two_mul_image_card_le_of_neg {α : Type*} [Neg α] (S : Finset α) (f : α → ℕ)
    (hneg_mem : ∀ x ∈ S, -x ∈ S) (hneg_ne : ∀ x ∈ S, -x ≠ x) (hf_neg : ∀ x ∈ S, f (-x) = f x) :
    2 * (S.image f).card ≤ S.card := by
  classical
  calc
    2 * (S.image f).card = ∑ _y ∈ S.image f, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ S.image f, (S.filter fun z ↦ f z = y).card :=
          Finset.sum_le_sum fun y hy ↦ card_fiber_ge_two_of_neg S f hneg_mem hneg_ne hf_neg hy
    _ = S.card := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)]
          exact fun z hz ↦ Finset.mem_image_of_mem f hz

private lemma ncard_weightSet_leeWeight_le_half_pow {q n : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (C : LinearCode (ZMod q) (Fin n)) :
    (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard ≤
      (q ^ Module.finrank (ZMod q) C - 1) / 2 := by
  classical
  have hq_prime : q.Prime := Fact.out
  have h2ne : (2 : ZMod q) ≠ 0 := fun h0 ↦
    hq2 (le_antisymm (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h0))
      hq_prime.two_le)
  have hcardC : Fintype.card C = q ^ Module.finrank (ZMod q) C := by
    have h := Module.card_eq_pow_finrank (K := ZMod q) (V := C); rwa [ZMod.card] at h
  let S : Finset (Fin n → ZMod q) := (Finset.univ.filter fun x ↦ x ∈ C).erase 0
  have hfilt : (Finset.univ.filter fun x ↦ x ∈ C).card = q ^ Module.finrank (ZMod q) C := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }).trans hcardC
  have hScard : S.card = q ^ Module.finrank (ZMod q) C - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.zero_mem⟩), hfilt]
  let f : (Fin n → ZMod q) → ℕ := coordWeight ZMod.leeWeight
  have hsum : 2 * (S.image f).card ≤ S.card := by
    refine two_mul_image_card_le_of_neg S f
      (fun x hxS ↦ Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hxS).1,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, C.neg_mem (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxS)).2⟩⟩)
      (fun x hxS heq ↦ by
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxS).1
        have h2x : (2 : ZMod q) • x = 0 := by
          rw [two_smul]
          exact add_eq_zero_iff_eq_neg.mpr heq.symm
        exact (smul_eq_zero.mp h2x).elim h2ne hx0)
      (fun x _ ↦ by simp only [f, coordWeight_leeWeight, leeNorm_neg])
  have himg : weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q)) = (S.image f : Set ℕ) := by
    ext d; simp only [mem_weightSet, SetLike.mem_coe, Finset.mem_image, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, S, f]; tauto
  rw [himg, Set.ncard_coe_finset, hScard] at *; omega

private lemma lineMaxWeightCard_leeWeight_le {q : ℕ} [Fact q.Prime] (k : ℕ) :
    lineMaxWeightCard (ZMod q) ZMod.leeWeight k ≤ q / 2 := by
  rw [lineMaxWeightCard_def]
  refine csSup_le ⟨0, k, le_rfl, 0, ?_⟩ ?_
  · rw [Submodule.span_eq_bot.mpr (by simp), weightSet_bot, Set.ncard_empty]
  · rintro d ⟨n, -, u, rfl⟩
    by_cases hq2 : q = 2
    · subst hq2; simpa [ZMod.card] using ncard_weightSet_span_singleton_le ZMod.leeWeight u
    · have hle := ncard_weightSet_leeWeight_le_half_pow hq2 (Submodule.span (ZMod q) {u})
      have hdim : Module.finrank (ZMod q) (Submodule.span (ZMod q) {u}) ≤ 1 := by
        by_cases hu : u = 0
        · subst hu; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton hu]
      have hpow : (q ^ Module.finrank (ZMod q) (Submodule.span (ZMod q) {u}) - 1) / 2 ≤ q / 2 := by
        have hp : q ^ Module.finrank (ZMod q) (Submodule.span (ZMod q) {u}) ≤ q := by
          simpa using Nat.pow_le_pow_right (Fact.out : q.Prime).pos hdim
        omega
      exact hle.trans hpow

private lemma elemWeightSet_leeWeight_le_three {q : ℕ} (hq : q = 2 ∨ q = 3) :
    elemWeightSet (ZMod.leeWeight (q := q)) = {1} := by
  have : NeZero q := ⟨by rcases hq with rfl | rfl <;> decide⟩
  ext d; simp only [mem_elemWeightSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ by
      rw [ZMod.leeWeight_eq_ite_of_le_three hq a, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ha],
    by rintro rfl; exact ⟨1, by rcases hq with rfl | rfl <;> decide,
      ZMod.leeWeight_one (by rcases hq with rfl | rfl <;> decide)⟩⟩

private lemma elemWeightSet_leeWeight_five :
    elemWeightSet (ZMod.leeWeight (q := 5)) = Set.Icc 1 2 := by
  ext d; simp only [mem_elemWeightSet, Set.mem_Icc]
  constructor
  · rintro ⟨a, ha, rfl⟩; fin_cases a <;> first | exact False.elim (ha rfl) | decide
  · rintro ⟨h1, h2⟩; interval_cases d <;> [exact ⟨1, by decide, by decide⟩;
      exact ⟨2, by decide, by decide⟩]

private lemma ncard_Icc_one_two : (Set.Icc (1 : ℕ) 2).ncard = 2 := by
  have h : (Set.Icc (1 : ℕ) 2) = {1, 2} := by
    ext d; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  rw [h, Set.ncard_pair (by decide)]

private lemma lineMaxWeightCard_leeWeight_two (k : ℕ) :
    lineMaxWeightCard (ZMod 2) ZMod.leeWeight k = 1 :=
  le_antisymm ((lineMaxWeightCard_leeWeight_le k).trans (by decide)) <| by
    simpa [elemWeightSet_leeWeight_le_three (Or.inl rfl)] using
      ncard_elemWeightSet_le_lineMaxWeightCard (F := ZMod 2) ZMod.leeWeight_zero k

private lemma lineMaxWeightCard_leeWeight_three (k : ℕ) :
    lineMaxWeightCard (ZMod 3) ZMod.leeWeight k = 1 :=
  le_antisymm ((lineMaxWeightCard_leeWeight_le k).trans (by decide)) <| by
    simpa [elemWeightSet_leeWeight_le_three (Or.inr rfl)] using
      ncard_elemWeightSet_le_lineMaxWeightCard (F := ZMod 3) ZMod.leeWeight_zero k

private lemma lineMaxWeightCard_leeWeight_five (k : ℕ) :
    lineMaxWeightCard (ZMod 5) ZMod.leeWeight k = 2 :=
  le_antisymm ((lineMaxWeightCard_leeWeight_le k).trans (by decide)) <| by
    have h := ncard_elemWeightSet_le_lineMaxWeightCard (F := ZMod 5)
      (w := ZMod.leeWeight) ZMod.leeWeight_zero k
    rwa [elemWeightSet_leeWeight_five, ncard_Icc_one_two] at h

private lemma finrank_top_fin_one (F : Type*) [Field F] :
    Module.finrank F (⊤ : LinearCode F (Fin 1)) = 1 := by
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma binaryCode32_props :
    let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 0], ![0, 1, 1]]
    let C : LinearCode (ZMod 2) (Fin 3) := G.generatedBy
    C.IsFullLength ∧ Module.finrank (ZMod 2) C = 2 ∧
      (∀ w : ZMod 2 → ℕ, IsCoordWeight w →
        weightSet w (C : Set (Fin 3 → ZMod 2)) = {w 1, w 1 + w 1, w 1 + w 1 + w 1}) ∧
      (∀ w : ZMod 2 → ℕ, IsCoordWeight w → IsFWS w (C : Set (Fin 3 → ZMod 2))) := by
  intro G C
  have hvec : ∀ u : Fin 2 → ZMod 2,
      (u ᵥ* G) 0 = u 0 ∧ (u ᵥ* G) 1 = u 1 ∧ (u ᵥ* G) 2 = u 1 := fun u ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [G, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hfull : C.IsFullLength := by
    rw [LinearCode.isFullLength_iff]
    intro i; fin_cases i
    · exact ⟨G.row 0, Matrix.row_mem_generatedBy G 0, by decide⟩
    · exact ⟨G.row 1, Matrix.row_mem_generatedBy G 1, by decide⟩
    · exact ⟨G.row 1, Matrix.row_mem_generatedBy G 1, by decide⟩
  have hdim : Module.finrank (ZMod 2) C = 2 := by
    rw [show C = LinearMap.range G.vecMulLinear from Matrix.generatedBy_def G]
    have hker : LinearMap.ker G.vecMulLinear = ⊥ := by
      rw [LinearMap.ker_eq_bot']; intro u hu
      have hu0 : u 0 = 0 := by simpa [(hvec u).1] using congrFun hu 0
      have hu1 : u 1 = 0 := by simpa [(hvec u).2.1] using congrFun hu 1
      ext i; fin_cases i <;> simp [hu0, hu1]
    have h := G.vecMulLinear.finrank_range_add_finrank_ker
    rwa [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hcw : ∀ (w : ZMod 2 → ℕ) (u : Fin 2 → ZMod 2),
      coordWeight w (u ᵥ* G) = w (u 0) + w (u 1) + w (u 1) := fun w u ↦ by
    rw [coordWeight_apply, Fin.sum_univ_three, (hvec u).1, (hvec u).2.1, (hvec u).2.2]
  have hws : ∀ w : ZMod 2 → ℕ, IsCoordWeight w →
      weightSet w (C : Set (Fin 3 → ZMod 2)) = {w 1, w 1 + w 1, w 1 + w 1 + w 1} := by
    intro w hw; dsimp only [C]; ext d
    simp only [mem_weightSet, SetLike.mem_coe, Matrix.mem_generatedBy_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, hc0, rfl⟩; rw [hcw]
      rcases zmod2_cases (u 0) with h0 | h0 <;> rcases zmod2_cases (u 1) with h1 | h1
      · exfalso; apply hc0
        ext i; fin_cases i <;> simp [(hvec u).1, (hvec u).2.1, (hvec u).2.2, h0, h1]
      · right; left; simp [h0, h1, hw.map_zero]
      · left; simp [h0, h1, hw.map_zero]
      · right; right; simp [h0, h1]
    · rintro (rfl | rfl | rfl)
      · exact ⟨![1, 0] ᵥ* G, ⟨![1, 0], rfl⟩,
          fun h0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa [(hvec _).1] using congrFun h0 0),
          by simp [hcw, hw.map_zero]⟩
      · exact ⟨![0, 1] ᵥ* G, ⟨![0, 1], rfl⟩,
          fun h0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa [(hvec _).2.1] using congrFun h0 1),
          by simp [hcw, hw.map_zero]⟩
      · exact ⟨![1, 1] ᵥ* G, ⟨![1, 1], rfl⟩,
          fun h0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa [(hvec _).1] using congrFun h0 0),
          by simp [hcw]⟩
  have hfws : ∀ w : ZMod 2 → ℕ, IsCoordWeight w → IsFWS w (C : Set (Fin 3 → ZMod 2)) := by
    intro w hw; rw [isFWS_iff, hws w hw]; ext d
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_weightSet, Set.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨![1, 0, 0], fun h0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrFun h0 0),
          by simp [coordWeight_apply, Fin.sum_univ_three, hw.map_zero]⟩
      · exact ⟨![0, 1, 1], fun h0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrFun h0 1),
          by simp [coordWeight_apply, Fin.sum_univ_three, hw.map_zero]⟩
      · exact ⟨![1, 1, 1], fun h0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrFun h0 0),
          by simp [coordWeight_apply, Fin.sum_univ_three, add_assoc]⟩
    · rintro ⟨x, hx0, rfl⟩
      have hmul : coordWeight w x = hammingNorm x * w 1 := by
        rw [coordWeight_apply, hammingNorm, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases zmod2_cases (x i) with h | h <;> simp [h, hw.map_zero]
      have hpos : 1 ≤ hammingNorm x := hammingNorm_pos_iff.mpr hx0
      have hle : hammingNorm x ≤ 3 := by simpa using hammingNorm_le_card_fintype (x := x)
      rw [hmul]
      have hcases : hammingNorm x = 1 ∨ hammingNorm x = 2 ∨ hammingNorm x = 3 := by omega
      rcases hcases with h | h | h <;> simp [h] <;> omega
  exact ⟨hfull, hdim, hws, hfws⟩

/-! ### 1. Proposition 1(1) fails for ℝ⁺-valued weights -/

/-- Counterexample showing that the word-weight cardinality upper bound fails for `ℝ⁺`-valued
component-wise weight functions: taking `w : ZMod 2 → ℝ` with `w 0 = 0` and `w 1 = 1 / 2` gives
`m = 1 / 2`, while the nonzero weight set on `Fin 2 → ZMod 2` has cardinality `2 > 2 * (1 / 2)`. -/
theorem prop1_real_weight_counterexample :
    ∃ w : ZMod 2 → ℝ,
      (∀ a : ZMod 2, 0 ≤ w a) ∧
      (∀ a : ZMod 2, w a = 0 ↔ a = 0) ∧
      (∀ x : Fin 2 → ZMod 2, 0 ≤ ∑ i : Fin 2, w (x i)) ∧
      (∀ x : Fin 2 → ZMod 2, (∑ i : Fin 2, w (x i) = 0) ↔ x = 0) ∧
      let m : ℝ := sSup (w '' {a : ZMod 2 | a ≠ 0})
      m = 1 / 2 ∧
      ((fun x : Fin 2 → ZMod 2 ↦ ∑ i : Fin 2, w (x i)) ''
        (Set.univ \ {0})).ncard = 2 ∧
      (2 : ℝ) * m <
        (((fun x : Fin 2 → ZMod 2 ↦ ∑ i : Fin 2, w (x i)) ''
          (Set.univ \ {0})).ncard : ℝ) := by
  let w : ZMod 2 → ℝ := fun a ↦ if a = 0 then 0 else 1 / 2
  have hw0 : w 0 = 0 := by simp [w]
  have hw1 : w 1 = 1 / 2 := by simp [w]
  have hnonneg : ∀ a : ZMod 2, 0 ≤ w a := fun a ↦ by
    rcases zmod2_cases a with rfl | rfl <;> norm_num [hw0, hw1]
  refine ⟨w, hnonneg, fun a ↦ by rcases zmod2_cases a with rfl | rfl <;> norm_num [hw0, hw1],
    fun x ↦ Finset.sum_nonneg fun i _ ↦ hnonneg (x i), ?_, ?_⟩
  · intro x
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnonneg (x i))]
    simp only [Finset.mem_univ, forall_true_left, funext_iff]
    refine forall_congr' fun i ↦ ?_
    rcases zmod2_cases (x i) with h | h <;> simp [h, hw0, hw1]
  · have himg_elem : w '' {a : ZMod 2 | a ≠ 0} = {(1 / 2 : ℝ)} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (zmod2_cases a).elim (fun h0 ↦ absurd h0 ha) (· ▸ hw1),
        by rintro rfl; exact ⟨1, by decide, hw1⟩⟩
    have hm : sSup (w '' {a : ZMod 2 | a ≠ 0}) = 1 / 2 := by rw [himg_elem, csSup_singleton]
    have himg_word :
        (fun x : Fin 2 → ZMod 2 ↦ ∑ i : Fin 2, w (x i)) '' (Set.univ \ {0}) =
          {(1 / 2 : ℝ), 1} := by
      ext y; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and, Set.mem_insert_iff]
      constructor
      · rintro ⟨x, hx0, rfl⟩; rw [Fin.sum_univ_two]
        rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1
        · exfalso; apply hx0; ext i; fin_cases i <;> simp [h0, h1]
        · left; simp [h0, h1, hw0, hw1]
        · left; simp [h0, h1, hw0, hw1]
        · right; simp [h0, h1, hw1]; norm_num
      · rintro (rfl | rfl)
        · exact ⟨![1, 0], fun h0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrFun h0 0),
            by rw [Fin.sum_univ_two]; simp [hw0, hw1]⟩
        · exact ⟨![1, 1], fun h0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrFun h0 0),
            by rw [Fin.sum_univ_two]; simp [hw1]; norm_num⟩
    have hcard :
        ((fun x : Fin 2 → ZMod 2 ↦ ∑ i : Fin 2, w (x i)) '' (Set.univ \ {0})).ncard = 2 := by
      rw [himg_word, Set.ncard_pair (by norm_num)]
    refine ⟨hm, hcard, ?_⟩
    rw [hm, hcard]; norm_num

/-! ### 2–3. Counterexamples to `cor: FWS and MWS` -/

/-- Counterexample showing that the `FWS ∧ MWS → Δ = m = q - 1` implication fails when the
hypothesis `elemWeightSet w = Set.Icc 1 m` is omitted: `w a = if a = 0 then 0 else 2` over `ZMod 2`
gives a `[3, 2]_2` code that is both `w`-FWS and `w`-MWS, yet
`maxElemWeight w = 2 ≠ 1 = Fintype.card (ZMod 2) - 1` and
`maxElemWeight w ≠ lineMaxWeightCard (ZMod 2) w 2`. -/
theorem cor_fws_mws_without_Icc_counterexample :
    let w : ZMod 2 → ℕ := fun a ↦ if a = 0 then 0 else 2
    let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 0], ![0, 1, 1]]
    let C : LinearCode (ZMod 2) (Fin 3) := G.generatedBy
    IsCoordWeight w ∧ C.IsFullLength ∧ Module.finrank (ZMod 2) C = 2 ∧
      IsFWS w (C : Set (Fin 3 → ZMod 2)) ∧ IsMWS w C ∧ maxElemWeight w = 2 ∧
      lineMaxWeightCard (ZMod 2) w 2 = 1 ∧
      maxElemWeight w ≠ Fintype.card (ZMod 2) - 1 ∧
      maxElemWeight w ≠ lineMaxWeightCard (ZMod 2) w 2 := by
  intro w G C
  have hw : IsCoordWeight w := by
    rw [isCoordWeight_iff]; intro a; rcases zmod2_cases a with rfl | rfl <;> simp [w]
  obtain ⟨hfull, hdim, hwsC, hfwsC⟩ := binaryCode32_props
  have hws_eq : weightSet w (C : Set (Fin 3 → ZMod 2)) = {2, 4, 6} := by
    rw [hwsC w hw]; have hw1 : w 1 = 2 := by decide
    simp [hw1]
  have hcard_code : (weightSet w (C : Set (Fin 3 → ZMod 2))).ncard = 3 := by
    rw [hws_eq, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  have helem : elemWeightSet w = {2} := by
    ext d; simp only [mem_elemWeightSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (zmod2_cases a).elim (fun h0 ↦ absurd h0 ha) (· ▸ by decide),
      by rintro rfl; exact ⟨1, by decide, by decide⟩⟩
  have hΔ : lineMaxWeightCard (ZMod 2) w 2 = 1 := le_antisymm
    (by simpa [ZMod.card] using lineMaxWeightCard_le_card_sub_one (ZMod 2) w 2)
    (by simpa [helem] using ncard_elemWeightSet_le_lineMaxWeightCard (F := ZMod 2) hw.map_zero 2)
  have hmws : IsMWS w C := by rw [isMWS_iff, hcard_code, hdim, hΔ, ZMod.card]; norm_num
  have hm : maxElemWeight w = 2 := by rw [maxElemWeight_def, helem, csSup_singleton]
  refine ⟨hw, hfull, hdim, hfwsC w hw, hmws, hm, hΔ,
    by rw [hm, ZMod.card]; decide, by rw [hm, hΔ]; decide⟩

/-- Counterexample showing that `FWS ∧ MWS → m = q - 1` also fails at `k = 1` even when
`elemWeightSet w = Set.Icc 1 m`: `⊤ : LinearCode (ZMod 5) (Fin 1)` is full-length, has
dimension `1`, and is both Lee-FWS and Lee-MWS, yet
`maxElemWeight ZMod.leeWeight = 2 ≠ 4 = Fintype.card (ZMod 5) - 1`. -/
theorem cor_fws_mws_dim_one_counterexample :
    let w : ZMod 5 → ℕ := ZMod.leeWeight
    let C : LinearCode (ZMod 5) (Fin 1) := ⊤
    IsCoordWeight w ∧ elemWeightSet w = Set.Icc 1 (maxElemWeight w) ∧ maxElemWeight w = 2 ∧
      C.IsFullLength ∧ Module.finrank (ZMod 5) C = 1 ∧
      IsFWS w (C : Set (Fin 1 → ZMod 5)) ∧ IsMWS w C ∧
      maxElemWeight w ≠ Fintype.card (ZMod 5) - 1 := by
  intro w C
  have hm : maxElemWeight w = 2 := by
    simpa [w] using maxElemWeight_eq_of_elemWeightSet_eq_Icc (w := w) (by decide)
      (by simpa [w] using elemWeightSet_leeWeight_five)
  have hdim : Module.finrank (ZMod 5) C = 1 := finrank_top_fin_one (ZMod 5)
  have hws_card : (weightSet w (C : Set (Fin 1 → ZMod 5))).ncard = 2 := by
    have hcoe : (C : Set (Fin 1 → ZMod 5)) = Set.univ := rfl
    rw [hcoe, weightSet_univ_fin_one, elemWeightSet_leeWeight_five, ncard_Icc_one_two]
  have hmws : IsMWS w C := by
    rw [isMWS_iff, hws_card, hdim, lineMaxWeightCard_leeWeight_five, ZMod.card]; norm_num
  refine ⟨isCoordWeight_leeWeight, hm ▸ elemWeightSet_leeWeight_five, hm,
    LinearCode.isFullLength_top, hdim, isFWS_iff.mpr rfl, hmws, by rw [hm, ZMod.card]; decide⟩

/-! ### 4–5. Binary and dimension-1 Lee-MWS counterexamples -/

/-- Counterexample showing that the odd-prime Lee-MWS spectrum formula fails at `q = 2`:
`⊤ : LinearCode (ZMod 2) (Fin 1)` is Lee-MWS, yet
`|(weightSet ZMod.leeWeight C)| = 1 ≠ (2 ^ 1 - 1) / 2`. -/
theorem lee_mws_defn_binary_counterexample :
    let C : LinearCode (ZMod 2) (Fin 1) := ⊤
    C.IsFullLength ∧ Module.finrank (ZMod 2) C = 1 ∧ IsMWS ZMod.leeWeight C ∧
      ((weightSet ZMod.leeWeight (C : Set (Fin 1 → ZMod 2))).ncard : ℚ) = 1 ∧
      ((weightSet ZMod.leeWeight (C : Set (Fin 1 → ZMod 2))).ncard : ℚ) ≠
        ((2 : ℚ) ^ 1 - 1) / 2 := by
  intro C
  have hdim : Module.finrank (ZMod 2) C = 1 := finrank_top_fin_one (ZMod 2)
  have hws_card : (weightSet ZMod.leeWeight (C : Set (Fin 1 → ZMod 2))).ncard = 1 := by
    have hcoe : (C : Set (Fin 1 → ZMod 2)) = Set.univ := rfl
    rw [hcoe, weightSet_univ_fin_one, elemWeightSet_leeWeight_le_three (Or.inl rfl),
      Set.ncard_singleton]
  have hmws : IsMWS ZMod.leeWeight C := by
    rw [isMWS_iff, hws_card, hdim, lineMaxWeightCard_leeWeight_two, ZMod.card]; norm_num
  refine ⟨LinearCode.isFullLength_top, hdim, hmws, by simp [hws_card],
    by rw [hws_card]; norm_num⟩

/-- Counterexample showing that `L_L(k, q) = (q ^ k - 1) / 2` (and `L_L(n, 1, q) = (q - 1) / 2`
in Table 4 row 1) fails at `q = 2, k = 1`:
`maxWeightSetCard (ZMod 2) ZMod.leeWeight 1 = 1 ≠ (2 ^ 1 - 1) / 2`. -/
theorem lee_mws_bound_binary_counterexample :
    maxWeightSetCard (ZMod 2) ZMod.leeWeight 1 = 1 ∧
      (maxWeightSetCard (ZMod 2) ZMod.leeWeight 1 : ℚ) ≠ ((2 : ℚ) ^ 1 - 1) / 2 := by
  have hwit : (⊤ : LinearCode (ZMod 2) (Fin 1)).IsFullLength ∧
      Module.finrank (ZMod 2) (⊤ : LinearCode (ZMod 2) (Fin 1)) = 1 ∧
      (weightSet ZMod.leeWeight ((⊤ : LinearCode (ZMod 2) (Fin 1)) : Set (Fin 1 → ZMod 2))).ncard =
        1 := by
    refine ⟨LinearCode.isFullLength_top, finrank_top_fin_one (ZMod 2), ?_⟩
    have hcoe : ((⊤ : LinearCode (ZMod 2) (Fin 1)) : Set (Fin 1 → ZMod 2)) = Set.univ := rfl
    rw [hcoe, weightSet_univ_fin_one, elemWeightSet_leeWeight_le_three (Or.inl rfl),
      Set.ncard_singleton]
  have hub : ∀ (n : ℕ) (D : LinearCode (ZMod 2) (Fin n)),
      D.IsFullLength → Module.finrank (ZMod 2) D = 1 →
      (weightSet ZMod.leeWeight (D : Set (Fin n → ZMod 2))).ncard ≤ 1 := by
    intro n D _ hdimD
    classical
    have hfinD : (D : Set (Fin n → ZMod 2)).Finite := Set.toFinite _
    have hcardD : (D : Set (Fin n → ZMod 2)).ncard = 2 := by
      have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := D)
      rw [ZMod.card, hdimD, pow_one, ← Nat.card_eq_fintype_card] at h
      exact (Nat.card_coe_set_eq (D : Set (Fin n → ZMod 2))).symm.trans h
    rw [weightSet_def]
    calc
      (coordWeight ZMod.leeWeight '' ((D : Set (Fin n → ZMod 2)) \ {0})).ncard
        ≤ ((D : Set (Fin n → ZMod 2)) \ {0}).ncard := Set.ncard_image_le hfinD.sdiff
      _ = (D : Set (Fin n → ZMod 2)).ncard - 1 := Set.ncard_sdiff_singleton_of_mem D.zero_mem
      _ = 1 := by rw [hcardD]
  have hmax : maxWeightSetCard (ZMod 2) ZMod.leeWeight 1 = 1 := by
    rw [maxWeightSetCard_def]
    exact le_antisymm
      (csSup_le ⟨1, 1, ⊤, hwit⟩ fun _ ⟨n, D, hf, hd, h⟩ ↦ h ▸ hub n D hf hd)
      (le_csSup ⟨1, fun _ ⟨n, D, hf, hd, h⟩ ↦ h ▸ hub n D hf hd⟩ ⟨1, ⊤, hwit⟩)
  exact ⟨hmax, by rw [hmax]; norm_num⟩

/-- Counterexample showing that the claimed `M(L, k, q)` upper bound fails at `q = 3, k = 1`:
`minMWSLength (ZMod 3) ZMod.leeWeight 1 = 1`, whereas the stated bound evaluates to `0 < 1`. -/
theorem lee_mws_bound_dim_one_counterexample :
    minMWSLength (ZMod 3) ZMod.leeWeight 1 = 1 ∧
      ((((3 + 1 : ℚ) / 2) ^ ((2 : ℤ) * 1 ^ 2 - 3 * 1 + 1) - 1) /
        ((3 + 1 : ℚ) / 2 - 1) : ℚ) = 0 ∧
      ((((3 + 1 : ℚ) / 2) ^ ((2 : ℤ) * 1 ^ 2 - 3 * 1 + 1) - 1) /
        ((3 + 1 : ℚ) / 2 - 1) : ℚ) <
        (minMWSLength (ZMod 3) ZMod.leeWeight 1 : ℚ) := by
  have hmws : IsMWS ZMod.leeWeight (⊤ : LinearCode (ZMod 3) (Fin 1)) := by
    have hcoe : ((⊤ : LinearCode (ZMod 3) (Fin 1)) : Set (Fin 1 → ZMod 3)) = Set.univ := rfl
    rw [isMWS_iff, hcoe, weightSet_univ_fin_one, elemWeightSet_leeWeight_le_three (Or.inr rfl),
      Set.ncard_singleton, finrank_top_fin_one, lineMaxWeightCard_leeWeight_three, ZMod.card]
    norm_num
  have hle : minMWSLength (ZMod 3) ZMod.leeWeight 1 ≤ 1 :=
    minMWSLength_le LinearCode.isFullLength_top (finrank_top_fin_one (ZMod 3)) hmws
  have hge : 1 ≤ minMWSLength (ZMod 3) ZMod.leeWeight 1 := by
    refine le_minMWSLength
      ⟨1, ⊤, LinearCode.isFullLength_top, finrank_top_fin_one (ZMod 3), hmws⟩ ?_
    intro n C _ hdim _; by_contra hn
    have hn0 : n = 0 := by omega
    subst hn0
    have hsub : Module.finrank (ZMod 3) C = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hmin : minMWSLength (ZMod 3) ZMod.leeWeight 1 = 1 := le_antisymm hle hge
  exact ⟨hmin, by norm_num, by rw [hmin]; norm_num⟩

/-- Combined binary and dimension-1 counterexamples to the Lee-MWS extremal-parameter claims. -/
theorem lee_mws_bound_binary_and_dim_one_counterexamples :
    (maxWeightSetCard (ZMod 2) ZMod.leeWeight 1 = 1 ∧
      (maxWeightSetCard (ZMod 2) ZMod.leeWeight 1 : ℚ) ≠ ((2 : ℚ) ^ 1 - 1) / 2) ∧
    (minMWSLength (ZMod 3) ZMod.leeWeight 1 = 1 ∧
      ((((3 + 1 : ℚ) / 2) ^ ((2 : ℤ) * 1 ^ 2 - 3 * 1 + 1) - 1) /
        ((3 + 1 : ℚ) / 2 - 1) : ℚ) <
        (minMWSLength (ZMod 3) ZMod.leeWeight 1 : ℚ)) :=
  ⟨lee_mws_bound_binary_counterexample,
    ⟨lee_mws_bound_dim_one_counterexample.1, lee_mws_bound_dim_one_counterexample.2.2⟩⟩

/-! ### 6. Proof matrix `G_{3,5}` fails at `k = 3, q = 5` -/

/-- Counterexample showing that the partial-sum generator matrix construction
`G_{3,5} = [e_0 | e_1^3 | e_2^9 | (e_0+e_1)^27 | (e_0+e_1+e_2)^81]` fails at `k = 3, q = 5`:
it generates a full-length `[121, 3]_5` code in which `u = ![1, 4, 1]` and `v = ![1, 4, 4]` yield
codewords `u ᵥ* G ≠ ±(v ᵥ* G)` both of Lee weight `94`, so `C` is not Lee-MWS. -/
theorem lee_mws_paper_matrix_k3_q5_counterexample :
    let cols : Fin 5 → Fin 3 → ZMod 5 :=
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 1, 1]]
    let mult : Fin 5 → ℕ := ![1, 3, 9, 27, 81]
    let G := repeatColMatrix cols mult
    let C := repeatColCode cols mult
    let u : Fin 3 → ZMod 5 := ![1, 4, 1]
    let v : Fin 3 → ZMod 5 := ![1, 4, 4]
    C.IsFullLength ∧ Module.finrank (ZMod 5) C = 3 ∧
      u ᵥ* G ≠ v ᵥ* G ∧ u ᵥ* G ≠ -(v ᵥ* G) ∧
      coordWeight ZMod.leeWeight (u ᵥ* G) = 94 ∧
      coordWeight ZMod.leeWeight (v ᵥ* G) = 94 ∧
      ¬ IsMWS ZMod.leeWeight C := by
  intro cols mult G C u v
  have hfull : C.IsFullLength :=
    isFullLength_repeatColCode (F := ZMod 5) fun j _ ↦ by fin_cases j <;> decide
  have hinj : ∀ x : Fin 3 → ZMod 5, (∀ j : Fin 5, mult j ≠ 0 → dotProduct x (cols j) = 0) →
      x = 0 := fun x hx ↦ by
    ext i; fin_cases i
    · simpa [cols, dotProduct, Fin.sum_univ_three] using hx 0 (by decide)
    · simpa [cols, dotProduct, Fin.sum_univ_three] using hx 1 (by decide)
    · simpa [cols, dotProduct, Fin.sum_univ_three] using hx 2 (by decide)
  have hdim : Module.finrank (ZMod 5) C = 3 := finrank_repeatColCode_of_inj hinj
  have huv_ne : u ᵥ* G ≠ v ᵥ* G := fun heq ↦ by
    have h2 := congrFun heq ⟨2, ⟨0, by decide⟩⟩
    simp only [G, vecMul_repeatColMatrix, cols, u, v, dotProduct, Fin.sum_univ_three] at h2
    revert h2; decide
  have hunegv_ne : u ᵥ* G ≠ -(v ᵥ* G) := fun heq ↦ by
    have h0 := congrFun heq ⟨0, ⟨0, by decide⟩⟩
    simp only [G, Pi.neg_apply, vecMul_repeatColMatrix, cols, u, v, dotProduct,
      Fin.sum_univ_three] at h0
    revert h0; decide
  have hu_wt : coordWeight ZMod.leeWeight (u ᵥ* G) = 94 := by
    rw [coordWeight_vecMul_repeatColMatrix]
    simp only [Fin.sum_univ_five, mult, cols, u, dotProduct, Fin.sum_univ_three]; decide
  have hv_wt : coordWeight ZMod.leeWeight (v ᵥ* G) = 94 := by
    rw [coordWeight_vecMul_repeatColMatrix]
    simp only [Fin.sum_univ_five, mult, cols, v, dotProduct, Fin.sum_univ_three]; decide
  have hnot_mws : ¬ IsMWS ZMod.leeWeight C := by
    classical
    intro hmws
    rw [isMWS_iff, hdim, lineMaxWeightCard_leeWeight_five 3, ZMod.card] at hmws
    have hnorm : ((5 ^ 3 - 1) / (5 - 1)) * 2 = 62 := by decide
    rw [hnorm] at hmws
    let S : Finset (Fin 3 → ZMod 5) := Finset.univ.erase 0
    let f : (Fin 3 → ZMod 5) → ℕ :=
      fun x ↦ ∑ j : Fin 5, mult j * ZMod.leeWeight (dotProduct x (cols j))
    have hws_eq : weightSet ZMod.leeWeight (C : Set (Fin (∑ j : Fin 5, mult j) → ZMod 5)) =
        (S.image f : Set ℕ) := by
      rw [weightSet_repeatColCode_eq_of_inj ZMod.leeWeight hinj]
      ext d; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true, S, f]
    have hScard : S.card = 124 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]; decide
    have hf_neg : ∀ x : Fin 3 → ZMod 5, f (-x) = f x := fun x ↦ by
      simp only [f, neg_dotProduct, ZMod.leeWeight_neg]
    have hneg_mem : ∀ x ∈ S, -x ∈ S := fun x hxS ↦
      Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hxS).1, Finset.mem_univ _⟩
    have hneg_ne : ∀ x ∈ S, -x ≠ x := fun x hxS heq ↦
      (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq.symm)).elim
        (by decide : (2 : ZMod 5) ≠ 0) (Finset.mem_erase.mp hxS).1
    have hu_mem : u ∈ S := Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
    have hv_mem : v ∈ S := Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
    have hfu : f u = 94 := by simpa [f, G, coordWeight_vecMul_repeatColMatrix] using hu_wt
    have hfv : f v = 94 := by simpa [f, G, coordWeight_vecMul_repeatColMatrix] using hv_wt
    have h94_mem : 94 ∈ S.image f := Finset.mem_image.mpr ⟨u, hu_mem, hfu⟩
    have h94_card : 4 ≤ (S.filter fun z ↦ f z = 94).card := by
      have hquad : ({u, -u, v, -v} : Finset (Fin 3 → ZMod 5)) ⊆ S.filter fun z ↦ f z = 94 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hu_mem, hfu⟩
        · exact Finset.mem_filter.mpr ⟨hneg_mem u hu_mem, (hf_neg u).trans hfu⟩
        · exact Finset.mem_filter.mpr ⟨hv_mem, hfv⟩
        · exact Finset.mem_filter.mpr ⟨hneg_mem v hv_mem, (hf_neg v).trans hfv⟩
      have hcard4 : ({u, -u, v, -v} : Finset (Fin 3 → ZMod 5)).card = 4 := by
        rw [Finset.card_insert_of_notMem (fun h ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h
              · exact (by decide : u 0 ≠ (-u) 0) (congrFun h 0)
              · exact (by decide : u 2 ≠ v 2) (congrFun h 2)
              · exact (by decide : u 0 ≠ (-v) 0) (congrFun h 0)),
          Finset.card_insert_of_notMem (fun h ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h
              · exact (by decide : (-u) 0 ≠ v 0) (congrFun h 0)
              · exact (by decide : (-u) 2 ≠ (-v) 2) (congrFun h 2)),
          Finset.card_pair (fun h ↦ (by decide : v 0 ≠ (-v) 0) (congrFun h 0))]
      exact hcard4.symm.trans_le (Finset.card_le_card hquad)
    have hsum : 2 * (S.image f).card + 2 ≤ S.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
        (fun z hz ↦ Finset.mem_image_of_mem f hz), ← Finset.add_sum_erase _ _ h94_mem]
      have hrest : 2 * ((S.image f).erase 94).card ≤
          ∑ y ∈ (S.image f).erase 94, (S.filter fun z ↦ f z = y).card := by
        calc
          2 * ((S.image f).erase 94).card = ∑ _y ∈ (S.image f).erase 94, 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ y ∈ (S.image f).erase 94, (S.filter fun z ↦ f z = y).card :=
                Finset.sum_le_sum fun y hy ↦ card_fiber_ge_two_of_neg S f hneg_mem hneg_ne
                  (fun x _ ↦ hf_neg x) (Finset.mem_of_mem_erase hy)
      have hce : ((S.image f).erase 94).card = (S.image f).card - 1 :=
        Finset.card_erase_of_mem h94_mem
      have hpos : 1 ≤ (S.image f).card := Finset.card_pos.mpr ⟨94, h94_mem⟩
      omega
    rw [hws_eq, Set.ncard_coe_finset] at hmws; omega
  exact ⟨hfull, hdim, huv_ne, hunegv_ne, hu_wt, hv_wt, hnot_mws⟩

/-! ### 7. Table 4 entry `L_L(2, 3) = 6` -/

/-- Counterexample refuting `L_L(2, 3) = 6`: every 2-dimensional linear code over `ZMod 3` has
at most `4` distinct nonzero Lee weights, and `[15, 2]_3` achieves `4`, so
`maxWeightSetCard (ZMod 3) ZMod.leeWeight 2 = 4 ≠ 6`. -/
theorem table1_lee_dim_two_three_counterexample :
    maxWeightSetCard (ZMod 3) ZMod.leeWeight 2 = 4 ∧
      maxWeightSetCard (ZMod 3) ZMod.leeWeight 2 ≠ 6 := by
  have hub : ∀ (n : ℕ) (C : LinearCode (ZMod 3) (Fin n)),
      C.IsFullLength → Module.finrank (ZMod 3) C = 2 →
      (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod 3))).ncard ≤ 4 := by
    intro n C _ hdim
    have hle := ncard_weightSet_leeWeight_le_half_pow (by decide : (3 : ℕ) ≠ 2) C
    rwa [hdim] at hle
  let cols : Fin 4 → Fin 2 → ZMod 3 := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]
  let mult : Fin 4 → ℕ := ![1, 2, 4, 8]
  let C : LinearCode (ZMod 3) (Fin (∑ j : Fin 4, mult j)) := repeatColCode cols mult
  have hfull : C.IsFullLength :=
    isFullLength_repeatColCode (F := ZMod 3) fun j _ ↦ by fin_cases j <;> decide
  have hinj : ∀ x : Fin 2 → ZMod 3, (∀ j : Fin 4, mult j ≠ 0 → dotProduct x (cols j) = 0) →
      x = 0 := fun x hx ↦ by
    ext i; fin_cases i
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hx 0 (by decide)
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hx 1 (by decide)
  have hdim : Module.finrank (ZMod 3) C = 2 := finrank_repeatColCode_of_inj hinj
  have hws : weightSet ZMod.leeWeight (C : Set (Fin (∑ j : Fin 4, mult j) → ZMod 3)) =
      {7, 11, 13, 14} := by
    rw [weightSet_repeatColCode_eq_of_inj ZMod.leeWeight hinj]
    have heval : ∀ x : Fin 2 → ZMod 3,
        ∑ j : Fin 4, mult j * ZMod.leeWeight (dotProduct x (cols j)) =
          1 * ZMod.leeWeight (x 0) + 2 * ZMod.leeWeight (x 1) +
            4 * ZMod.leeWeight (x 0 + x 1) + 8 * ZMod.leeWeight (x 0 + 2 * x 1) := fun x ↦ by
      simp [Fin.sum_univ_four, mult, cols, dotProduct, Fin.sum_univ_two, mul_comm]
    ext d; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx0, rfl⟩; rw [heval]
      rcases zmod3_cases (x 0) with h0 | h0 | h0 <;>
        rcases zmod3_cases (x 1) with h1 | h1 | h1 <;>
        simp only [h0, h1]
      · exfalso; apply hx0; ext i; fin_cases i <;> simp [h0, h1]
      all_goals decide
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨![1, 1], by decide, by rw [heval]; decide⟩
      · exact ⟨![1, 2], by decide, by rw [heval]; decide⟩
      · exact ⟨![1, 0], by decide, by rw [heval]; decide⟩
      · exact ⟨![0, 1], by decide, by rw [heval]; decide⟩
  have hcard_wit :
      (weightSet ZMod.leeWeight (C : Set (Fin (∑ j : Fin 4, mult j) → ZMod 3))).ncard = 4 := by
    rw [hws, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_pair (by decide)]
  have hmax : maxWeightSetCard (ZMod 3) ZMod.leeWeight 2 = 4 := by
    rw [maxWeightSetCard_def]
    exact le_antisymm
      (csSup_le ⟨4, ∑ j : Fin 4, mult j, C, hfull, hdim, hcard_wit⟩
        fun _ ⟨n, D, hf, hd, h⟩ ↦ h ▸ hub n D hf hd)
      (le_csSup ⟨4, fun _ ⟨n, D, hf, hd, h⟩ ↦ h ▸ hub n D hf hd⟩
        ⟨∑ j : Fin 4, mult j, C, hfull, hdim, hcard_wit⟩)
  exact ⟨hmax, by rw [hmax]; decide⟩

/-! ### 8–9. Lee-FWS and combined Lee-MWS/FWS counterexamples -/

/-- Counterexamples showing that the Lee-FWS length characterization omits `k ≤ n` and fails
at `q = 2`:
1. For `n = 1, k = 2, q = 3`, the upper bound evaluates to `3 ≥ 1`, yet no `2`-dimensional
   linear code exists inside `Fin 1 → ZMod 3`.
2. For `q = 2, k = 2, n = 3`, the `[3, 2]_2` code generated by `![1, 0, 0]` and `![0, 1, 1]` is
   full-length and Lee-FWS, yet `3 > 1 + (2 + 1) / 2 = 5 / 2`. -/
theorem lee_fws_omitted_dim_and_binary_counterexamples :
    (((1 : ℚ) ≤ ∑ i ∈ Finset.range 2, ((3 + 1 : ℚ) / 2) ^ i ∧
      (1 : ℚ) ≤ (((3 + 1 : ℚ) / 2) ^ 2 - 1) / ((3 + 1 : ℚ) / 2 - 1)) ∧
      ¬ ∃ C : LinearCode (ZMod 3) (Fin 1), Module.finrank (ZMod 3) C = 2) ∧
    (∃ C : LinearCode (ZMod 2) (Fin 3),
      C.IsFullLength ∧ Module.finrank (ZMod 2) C = 2 ∧
      IsFWS ZMod.leeWeight (C : Set (Fin 3 → ZMod 2)) ∧
      ∑ i ∈ Finset.range 2, ((2 + 1 : ℚ) / 2) ^ i < (3 : ℚ) ∧
      (((2 + 1 : ℚ) / 2) ^ 2 - 1) / ((2 + 1 : ℚ) / 2 - 1) < (3 : ℚ)) := by
  refine ⟨⟨⟨by norm_num [Finset.sum_range_succ], by norm_num⟩, ?_⟩, ?_⟩
  · rintro ⟨C, hdim⟩
    have hle := Submodule.finrank_le C
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega
  · obtain ⟨hfull, hdim, -, hfwsC⟩ := binaryCode32_props
    let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 0], ![0, 1, 1]]
    exact ⟨G.generatedBy, hfull, hdim, hfwsC ZMod.leeWeight isCoordWeight_leeWeight,
      by norm_num [Finset.sum_range_succ], by norm_num⟩

/-- Counterexample to the unlabelled Corollary claiming that codes being both Lee-MWS and Lee-FWS
exist iff `q = 2`: for both `q = 3` and `q = 5`, `⊤ : LinearCode (ZMod q) (Fin 1)` is full-length,
has dimension `1`, and is both Lee-MWS and Lee-FWS. -/
theorem lee_mws_and_fws_dim_one_counterexample :
    (let C : LinearCode (ZMod 3) (Fin 1) := ⊤
     C.IsFullLength ∧ Module.finrank (ZMod 3) C = 1 ∧
       IsMWS ZMod.leeWeight C ∧ IsFWS ZMod.leeWeight (C : Set (Fin 1 → ZMod 3))) ∧
    (let C : LinearCode (ZMod 5) (Fin 1) := ⊤
     C.IsFullLength ∧ Module.finrank (ZMod 5) C = 1 ∧
       IsMWS ZMod.leeWeight C ∧ IsFWS ZMod.leeWeight (C : Set (Fin 1 → ZMod 5))) := by
  refine ⟨⟨LinearCode.isFullLength_top, finrank_top_fin_one (ZMod 3), ?_, isFWS_iff.mpr rfl⟩,
    ⟨LinearCode.isFullLength_top, finrank_top_fin_one (ZMod 5), ?_, isFWS_iff.mpr rfl⟩⟩
  · have hcoe : ((⊤ : LinearCode (ZMod 3) (Fin 1)) : Set (Fin 1 → ZMod 3)) = Set.univ := rfl
    rw [isMWS_iff, hcoe, weightSet_univ_fin_one, elemWeightSet_leeWeight_le_three (Or.inr rfl),
      Set.ncard_singleton, finrank_top_fin_one, lineMaxWeightCard_leeWeight_three, ZMod.card]
    norm_num
  · have hcoe : ((⊤ : LinearCode (ZMod 5) (Fin 1)) : Set (Fin 1 → ZMod 5)) = Set.univ := rfl
    rw [isMWS_iff, hcoe, weightSet_univ_fin_one, elemWeightSet_leeWeight_five, ncard_Icc_one_two,
      finrank_top_fin_one, lineMaxWeightCard_leeWeight_five, ZMod.card]
    norm_num

end Papers.arxiv_2207_08031

end

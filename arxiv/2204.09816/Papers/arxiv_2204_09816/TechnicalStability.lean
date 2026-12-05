module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bollobas, Imre Leader, Marius Tiba, "A
   strengthening of Freiman's 3k-4 theorem", arXiv:2204.09816, https://arxiv.org/abs/2204.09816.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.IntProgression
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2204_09816.Prerequisites

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Technical Stability for Bollobás–Leader–Tiba (`arXiv:2204.09816v1`)

This module formalizes Claim A (`main.tex:494-528`), Claim B (`main.tex:546-571`), and Theorem 9
(, `main.tex:341-592`) from Bollobás, Leader, and Tiba, *A Strengthening
of Freiman's `3k - 4` Theorem* (`arXiv:2204.09816v1`), on canonical `Finset ℤ` carriers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2204_09816.technicalStability_claimA`: Case 1 density expectation lower bound
  (`main.tex:494-528`).
- `Papers.arxiv_2204_09816.technicalStability_claimB`: Case 2 tail density expectation lower
  bound (`main.tex:546-571`).
- `Papers.arxiv_2204_09816.stab_technical`: Theorem 9 (,
  `main.tex:341-592`).
-/

public section

namespace Papers.arxiv_2204_09816

open scoped Pointwise Finset

/-! ### 1. General averaging and subset helpers -/

private lemma exists_mem_ge_of_inv_mul_sum_ge {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (f : α → ℝ) {c : ℝ} (havg : c ≤ (#S : ℝ)⁻¹ * ∑ x ∈ S, f x) : ∃ x ∈ S, c ≤ f x := by
  by_contra hlt; push Not at hlt
  have hpos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS.card_pos
  have hmul := mul_le_mul_of_nonneg_left havg hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  have := (Finset.sum_lt_sum_of_nonempty hS hlt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  linarith

private lemma exists_eq_of_step_le_one {f : ℕ → ℕ} {N r : ℕ}
    (hf0 : f 0 ≤ r) (hfN : r ≤ f N) (hstep : ∀ n, f (n + 1) ≤ f n + 1) : ∃ n ≤ N, f n = r := by
  induction N with
  | zero => exact ⟨0, le_rfl, le_antisymm hf0 hfN⟩
  | succ N ih =>
    by_cases hle : r ≤ f N
    · obtain ⟨n, hn, hfn⟩ := ih hle; exact ⟨n, Nat.le_succ_of_le hn, hfn⟩
    · have := hstep N; exact ⟨N + 1, le_rfl, by omega⟩

private lemma exists_upper_subset_card_eq (L : Finset ℤ) {r : ℕ} (hr : r ≤ #L) :
    ∃ S ⊆ L, #S = r ∧ ∀ x ∈ S, ∀ y ∈ L, x ≤ y → y ∈ S := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨∅, Finset.empty_subset L, Finset.card_empty, fun _ hx ↦ by simp at hx⟩
  · have hL : L.Nonempty := Finset.card_pos.mp (by omega)
    set a₀ : ℤ := L.min' hL; set a₁ : ℤ := L.max' hL + 1
    set N : ℕ := (a₁ - a₀).toNat
    have haN : a₁ - (N : ℤ) = a₀ := by
      have := Finset.min'_le L _ (Finset.max'_mem L hL)
      have := Int.toNat_of_nonneg (by omega : 0 ≤ a₁ - a₀); omega
    let f : ℕ → ℕ := fun n ↦ #(L.filter fun z : ℤ ↦ a₁ - (n : ℤ) ≤ z)
    have hf0 : f 0 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z hz ↦ by
      have := Finset.le_max' L z hz; simp only [Nat.cast_zero, sub_zero]; omega)
    have hfN : f N = #L := by
      dsimp only [f]; rw [haN, Finset.filter_eq_self.mpr fun z hz ↦ Finset.min'_le L z hz]
    have hstep : ∀ n : ℕ, f (n + 1) ≤ f n + 1 := fun n ↦ (Finset.card_le_card fun z hz ↦ by
      obtain ⟨hzL, hzle⟩ := Finset.mem_filter.mp hz
      by_cases heq : z = a₁ - ((n + 1 : ℕ) : ℤ)
      exacts [Finset.mem_insert.mpr (Or.inl heq), Finset.mem_insert.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hzL, by push_cast at hzle heq ⊢; omega⟩))]).trans
      (Finset.card_insert_le (a₁ - ((n + 1 : ℕ) : ℤ)) _)
    obtain ⟨n, _, hfn⟩ := exists_eq_of_step_le_one (hf0 ▸ Nat.zero_le r) (hfN ▸ hr) hstep
    exact ⟨L.filter fun z : ℤ ↦ a₁ - (n : ℤ) ≤ z, Finset.filter_subset _ _, hfn,
      fun x hx y hyL hxy ↦ Finset.mem_filter.mpr ⟨hyL, (Finset.mem_filter.mp hx).2.trans hxy⟩⟩

private lemma injOn_zmod_Ico (a : ℤ) (m : ℕ) :
    Set.InjOn (↑· : ℤ → ZMod m) (Finset.Ico a (a + (m : ℤ))) := fun x hx y hy hxy ↦ by
  obtain ⟨_, _⟩ := Finset.mem_Ico.mp (Finset.mem_coe.mp hx)
  obtain ⟨_, _⟩ := Finset.mem_Ico.mp (Finset.mem_coe.mp hy)
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y m).mp hxy
  have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  rw [hq0, mul_zero] at hq; omega

private lemma min_max_of_Icc {B : Finset ℤ} {m : ℕ} (hB_sub : B ⊆ Finset.Icc 0 (m : ℤ))
    (h0 : (0 : ℤ) ∈ B) (hm : (m : ℤ) ∈ B) :
    let hne : B.Nonempty := ⟨0, h0⟩
    B.min' hne = 0 ∧ B.max' hne = (m : ℤ) :=
  ⟨le_antisymm (Finset.min'_le _ 0 h0)
    (Finset.le_min' _ _ 0 fun _ hb ↦ (Finset.mem_Icc.mp (hB_sub hb)).1),
   le_antisymm (Finset.max'_le _ _ (m : ℤ) fun _ hb ↦ (Finset.mem_Icc.mp (hB_sub hb)).2)
    (Finset.le_max' _ (m : ℤ) hm)⟩

private lemma card_filter_split (S : Finset ℤ) (P Q R : ℤ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h1 : ∀ x ∈ S, P x ↔ Q x ∨ R x) (h2 : ∀ x ∈ S, ¬ (Q x ∧ R x)) :
    #(S.filter P) = #(S.filter Q) + #(S.filter R) := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hq hr ↦
    h2 x (Finset.mem_filter.mp hq).1
      ⟨(Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hr).2⟩)]
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union]
  exact ⟨fun ⟨hx, hp⟩ ↦ ((h1 x hx).mp hp).elim (Or.inl ⟨hx, ·⟩) (Or.inr ⟨hx, ·⟩),
    fun h ↦ h.elim (fun ⟨hx, hq⟩ ↦ ⟨hx, (h1 x hx).mpr (Or.inl hq)⟩)
      (fun ⟨hx, hr⟩ ↦ ⟨hx, (h1 x hx).mpr (Or.inr hr)⟩)⟩

/-! ### 2. Claim A (`main.tex:494-528`) and Claim B (`main.tex:546-571`) -/

/-- Claim A (`main.tex:494-528`): inside Case 1 of Theorem 9, when `[0, 4k) ∩ B₁` misses at most
`k / 4` points of `[0, 4k)`, `Z ⊆ [-m, 0)` has size at least `k / 2`, and every `(x - 4k, x]`
(`x ∈ [-m, 0)`) misses at most `7k / 2` points of `A₁`, the expected intersection
`|(A₁ + b₃) ∩ Z|` for `b₃ ∈ [0, 4k) ∩ B₁` is at least `k / 32`. -/
theorem technicalStability_claimA {m k : ℕ} (hk : 2 ^ 9 ≤ k) {A₁ B₁ Z : Finset ℤ}
    (hB₁_dense : (#((Finset.Ico 0 (4 * (k : ℤ))) \ B₁) : ℝ) ≤ (k : ℝ) / 4)
    (hZ_sub : Z ⊆ Finset.Ico (-(m : ℤ)) 0) (hZ_card : (k : ℝ) / 2 ≤ (#Z : ℝ))
    (hA₁_dense : ∀ x ∈ Finset.Ico (-(m : ℤ)) 0,
      (#((Finset.Ioc (x - 4 * (k : ℤ)) x) \ A₁) : ℝ) ≤ 7 * (k : ℝ) / 2) :
    let B₁' := B₁.filter fun b ↦ 0 ≤ b ∧ b < 4 * (k : ℤ)
    (#B₁' : ℝ)⁻¹ * ∑ b₃ ∈ B₁', (#((b₃ +ᵥ A₁) ∩ Z) : ℝ) ≥ (k : ℝ) / 32 ∧
      ∃ b₃ ∈ B₁, (#((b₃ +ᵥ A₁) ∩ Z) : ℝ) ≥ (k : ℝ) / 32 := by
  intro B₁'; set U : Finset ℤ := Finset.Ico 0 (4 * (k : ℤ))
  have hU_card : #U = 4 * k := by dsimp only [U]; rw [Int.card_Ico]; omega
  have hB₁'_sub : B₁' ⊆ U := fun _ hb ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hb).2
  have hB₁'_eq : B₁' = U ∩ B₁ := by
    ext b; simp only [B₁', U, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]; tauto
  have hB₁'_ne : B₁'.Nonempty := Finset.card_pos.mp (by
    have : 4 * #(U \ B₁) ≤ k := by exact_mod_cast (by linarith : (4 : ℝ) * #(U \ B₁) ≤ k)
    have := Finset.card_sdiff_add_card_inter U B₁; rw [← hB₁'_eq, hU_card] at this; omega)
  have hB₁'_pos : (0 : ℝ) < (#B₁' : ℝ) := by exact_mod_cast hB₁'_ne.card_pos
  have hpt : ∀ z ∈ Z, (k : ℝ) / 4 ≤ (#(B₁'.filter fun b₃ ↦ z ∈ b₃ +ᵥ A₁) : ℝ) := fun z hz ↦ by
    set hits : Finset ℤ := B₁'.filter fun b₃ ↦ z ∈ b₃ +ᵥ A₁
    set W : Finset ℤ := Finset.Ioc (z - 4 * (k : ℤ)) z \ A₁
    have hsub : U \ hits ⊆ (U \ B₁) ∪ W.image (fun x : ℤ ↦ z - x) := fun b₃ hb₃ ↦ by
      obtain ⟨hb₃U, hb₃_nh⟩ := Finset.mem_sdiff.mp hb₃
      by_cases hb₃B₁ : b₃ ∈ B₁
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z - b₃, ?_, by ring⟩)
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hb₃U
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, fun ha ↦ hb₃_nh
          (Finset.mem_filter.mpr ⟨hB₁'_eq ▸ Finset.mem_inter.mpr ⟨hb₃U, hb₃B₁⟩,
            Finset.mem_vadd_finset.mpr ⟨z - b₃, ha, by simp⟩⟩)⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb₃U, hb₃B₁⟩)
    have hhits : #(U \ hits) + #hits = #U :=
      Finset.card_sdiff_add_card_eq_card ((Finset.filter_subset _ B₁').trans hB₁'_sub)
    have hsub_c := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))
    have : (4 * k : ℝ) ≤ (#hits : ℝ) + #(U \ B₁) + #W := by
      exact_mod_cast (by omega : 4 * k ≤ #hits + #(U \ B₁) + #W)
    change (k : ℝ) / 4 ≤ (#hits : ℝ); linarith [hA₁_dense z (hZ_sub hz)]
  have hdouble :
      ∑ b₃ ∈ B₁', #((b₃ +ᵥ A₁) ∩ Z) = ∑ z ∈ Z, #(B₁'.filter fun b₃ ↦ z ∈ b₃ +ᵥ A₁) := by
    have hL (b₃ : ℤ) : #((b₃ +ᵥ A₁) ∩ Z) = ∑ z ∈ Z, if z ∈ b₃ +ᵥ A₁ then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext z
      simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    simp_rw [hL, Finset.card_filter]; exact Finset.sum_comm
  have hsum_ge : ((k : ℝ) / 2) * ((k : ℝ) / 4) ≤ ∑ b₃ ∈ B₁', (#((b₃ +ᵥ A₁) ∩ Z) : ℝ) := by
    have h1 := (Finset.sum_le_sum hpt).trans_eq' (by rw [Finset.sum_const, nsmul_eq_mul])
    have : (∑ b₃ ∈ B₁', (#((b₃ +ᵥ A₁) ∩ Z) : ℝ)) =
        ∑ z ∈ Z, (#(B₁'.filter fun b₃ ↦ z ∈ b₃ +ᵥ A₁) : ℝ) := by exact_mod_cast hdouble
    have := mul_le_mul_of_nonneg_right hZ_card (by positivity : 0 ≤ (k : ℝ) / 4); linarith
  have hB₁'_le : (#B₁' : ℝ) ≤ 4 * k := by
    exact_mod_cast (Finset.card_le_card hB₁'_sub).trans_eq hU_card
  have havg : (k : ℝ) / 32 ≤ (#B₁' : ℝ)⁻¹ * ∑ b₃ ∈ B₁', (#((b₃ +ᵥ A₁) ∩ Z) : ℝ) := by
    rw [inv_mul_eq_div, le_div_iff₀ hB₁'_pos]; nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  obtain ⟨b₃, hb₃', hb₃_ge⟩ := exists_mem_ge_of_inv_mul_sum_ge hB₁'_ne _ havg
  exact ⟨havg, b₃, (Finset.mem_filter.mp hb₃').1, hb₃_ge⟩

private lemma claimB_nat_arith {k : ℕ} (hk : 8 ≤ k) :
    k * k ≤ 32 * ((k / 4) * (k - (k / 4 + k / 2) - k / 8)) := by
  by_cases h12 : k < 12
  · interval_cases k <;> decide
  · have hdiv : (k ≤ 4 * (k / 4) ∧ k ≤ 8 * (k - (k / 4 + k / 2) - k / 8)) ∨
        (k ≤ 4 * (k / 4) + 3 ∧ k + 4 ≤ 8 * (k - (k / 4 + k / 2) - k / 8)) := by omega
    rcases hdiv with ⟨h4, h8⟩ | ⟨h4, h8⟩ <;> nlinarith

/-- Claim B (`main.tex:546-571`): inside Case 2 of Theorem 9, when `|[-m - k, -m) ∩ A₁| ≤ k / 2`,
`|(-∞, -m - k) ∩ A₁| ≥ k / 4`, and `[0, k) ∩ B₁` misses at most `k / 8` points of `[0, k)`,
the expected intersection `|(A₁ + b₃) ∩ ((-∞, -m) \ A₁)|` over `b₃ ∈ [0, k) ∩ B₁` is at least
`k / 32`. -/
theorem technicalStability_claimB {m k : ℕ} (hk : 2 ^ 9 ≤ k) {A₁ B₁ : Finset ℤ}
    (hA₁_mid : (#(A₁.filter fun x ↦ -(m : ℤ) - (k : ℤ) ≤ x ∧ x < -(m : ℤ)) : ℝ) ≤
      (k : ℝ) / 2)
    (hA₁_left : (k : ℝ) / 4 ≤ (#(A₁.filter fun x ↦ x < -(m : ℤ) - (k : ℤ)) : ℝ))
    (hB₁_dense : (#((Finset.Ico 0 (k : ℤ)) \ B₁) : ℝ) ≤ (k : ℝ) / 8) :
    let B₁'' := B₁.filter fun b ↦ 0 ≤ b ∧ b < (k : ℤ)
    (#B₁'' : ℝ)⁻¹ * ∑ b₃ ∈ B₁'',
        (#((b₃ +ᵥ A₁).filter fun y ↦ y < -(m : ℤ) ∧ y ∉ A₁) : ℝ) ≥ (k : ℝ) / 32 ∧
      ∃ b₃ ∈ B₁,
        (#((b₃ +ᵥ A₁).filter fun y ↦ y < -(m : ℤ) ∧ y ∉ A₁) : ℝ) ≥ (k : ℝ) / 32 := by
  intro B₁''; set U : Finset ℤ := Finset.Ico 0 (k : ℤ)
  have hU_card : #U = k := by dsimp only [U]; rw [Int.card_Ico]; omega
  have hB₁''_sub : B₁'' ⊆ U := fun _ hb ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hb).2
  have hB₁''_eq : B₁'' = U ∩ B₁ := by
    ext b; simp only [B₁'', U, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]; tauto
  have hmiss : #(U \ B₁) ≤ k / 8 := by
    have : 8 * #(U \ B₁) ≤ k := by exact_mod_cast (by linarith : (8 : ℝ) * #(U \ B₁) ≤ k)
    omega
  have hB₁''_ne : B₁''.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_inter U B₁; rw [← hB₁''_eq, hU_card] at this; omega)
  have hB₁''_le : #B₁'' ≤ k := (Finset.card_le_card hB₁''_sub).trans_eq hU_card
  have hB₁''_pos : (0 : ℝ) < (#B₁'' : ℝ) := by exact_mod_cast hB₁''_ne.card_pos
  set L : Finset ℤ := A₁.filter fun x ↦ x < -(m : ℤ) - (k : ℤ)
  set M : Finset ℤ := A₁.filter fun x ↦ -(m : ℤ) - (k : ℤ) ≤ x ∧ x < -(m : ℤ)
  have hM_le : #M ≤ k / 2 := by
    have : 2 * #M ≤ k := by exact_mod_cast (by linarith : (2 : ℝ) * #M ≤ k)
    omega
  have hL_ge : k / 4 ≤ #L := by
    have : ((k / 4 : ℕ) : ℝ) * 4 ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k 4
    exact_mod_cast (by linarith : ((k / 4 : ℕ) : ℝ) ≤ (k : ℝ) / 4).trans hA₁_left
  obtain ⟨S, hSL, hS_card, hS_up⟩ := exists_upper_subset_card_eq L hL_ge
  have hpt : ∀ x ∈ S, k - (k / 4 + k / 2) - k / 8 ≤
      #(B₁''.filter fun b₃ ↦ x + b₃ < -(m : ℤ) ∧ x + b₃ ∉ A₁) := fun x hxS ↦ by
    have hx_lt := (Finset.mem_filter.mp (hSL hxS)).2
    set I : Finset ℤ := Finset.Ico x (x + (k : ℤ))
    have hI_card : #I = k := by dsimp only [I]; rw [Int.card_Ico]; omega
    have hIA₁_sub : I ∩ A₁ ⊆ S ∪ M := fun y hy ↦ by
      obtain ⟨hyI, hyA₁⟩ := Finset.mem_inter.mp hy; obtain ⟨hxy, _⟩ := Finset.mem_Ico.mp hyI
      by_cases hyl : y < -(m : ℤ) - (k : ℤ)
      exacts [Finset.mem_union_left _ (hS_up x hxS y (Finset.mem_filter.mpr ⟨hyA₁, hyl⟩) hxy),
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyA₁, by omega, by omega⟩)]
    have hIA₁_le : #(I ∩ A₁) ≤ k / 4 + k / 2 :=
      (Finset.card_le_card hIA₁_sub).trans ((Finset.card_union_le S M).trans (by omega))
    set hits : Finset ℤ := B₁''.filter fun b₃ ↦ x + b₃ < -(m : ℤ) ∧ x + b₃ ∉ A₁
    have hI_sdiff_sub : I \ A₁ ⊆ (U \ B₁).image (x + ·) ∪ hits.image (x + ·) := fun y hy ↦ by
      obtain ⟨hyI, hyA₁⟩ := Finset.mem_sdiff.mp hy; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hyI
      have hbU : y - x ∈ U := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      by_cases hbB₁ : y - x ∈ B₁
      exacts [Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y - x, Finset.mem_filter.mpr
          ⟨hB₁''_eq ▸ Finset.mem_inter.mpr ⟨hbU, hbB₁⟩, by omega, by simpa using hyA₁⟩, by ring⟩),
        Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨y - x, Finset.mem_sdiff.mpr ⟨hbU, hbB₁⟩, by ring⟩)]
    have := Finset.card_sdiff_add_card_inter I A₁
    have := (Finset.card_le_card hI_sdiff_sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    omega
  have hdouble : ∑ b₃ ∈ B₁'', #((b₃ +ᵥ S).filter fun y ↦ y < -(m : ℤ) ∧ y ∉ A₁) =
      ∑ x ∈ S, #(B₁''.filter fun b₃ ↦ x + b₃ < -(m : ℤ) ∧ x + b₃ ∉ A₁) := by
    have hL_eq (b₃ : ℤ) : #((b₃ +ᵥ S).filter fun y ↦ y < -(m : ℤ) ∧ y ∉ A₁) =
        ∑ x ∈ S, if x + b₃ < -(m : ℤ) ∧ x + b₃ ∉ A₁ then 1 else 0 := by
      rw [← Finset.card_filter, show (b₃ +ᵥ S).filter (fun y ↦ y < -(m : ℤ) ∧ y ∉ A₁) =
        (S.filter fun x ↦ x + b₃ < -(m : ℤ) ∧ x + b₃ ∉ A₁).image (b₃ +ᵥ ·) from by
          rw [Finset.vadd_finset_def, Finset.filter_image]; congr 2; ext x
          simp only [vadd_eq_add, add_comm b₃ x],
        Finset.card_image_of_injective _ (fun _ _ h ↦ vadd_left_cancel b₃ h)]
    simp_rw [hL_eq, Finset.card_filter]; exact Finset.sum_comm
  have hsum_nat : (k / 4) * (k - (k / 4 + k / 2) - k / 8) ≤
      ∑ b₃ ∈ B₁'', #((b₃ +ᵥ A₁).filter fun y ↦ y < -(m : ℤ) ∧ y ∉ A₁) := by
    have := Finset.sum_le_sum fun b₃ (_ : b₃ ∈ B₁'') ↦ Finset.card_le_card
      (Finset.filter_subset_filter (fun y ↦ y < -(m : ℤ) ∧ y ∉ A₁)
        (Finset.vadd_finset_subset_vadd_finset (a := b₃)
          (hSL.trans (Finset.filter_subset (fun x ↦ x < -(m : ℤ) - (k : ℤ)) A₁))))
    have := (Finset.sum_le_sum hpt).trans_eq' (by rw [Finset.sum_const, smul_eq_mul, hS_card])
    omega
  have havg : (k : ℝ) / 32 ≤ (#B₁'' : ℝ)⁻¹ *
      ∑ b₃ ∈ B₁'', (#((b₃ +ᵥ A₁).filter fun y ↦ y < -(m : ℤ) ∧ y ∉ A₁) : ℝ) := by
    have hreal : (k : ℝ) * (#B₁'' : ℝ) ≤
        32 * ∑ b₃ ∈ B₁'', (#((b₃ +ᵥ A₁).filter fun y ↦ y < -(m : ℤ) ∧ y ∉ A₁) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left k hB₁''_le).trans
        ((claimB_nat_arith (by omega)).trans (Nat.mul_le_mul_left 32 hsum_nat))
    rw [inv_mul_eq_div, le_div_iff₀ hB₁''_pos]; linarith
  obtain ⟨b₃, hb₃'', hb₃_ge⟩ := exists_mem_ge_of_inv_mul_sum_ge hB₁''_ne _ havg
  exact ⟨havg, b₃, (Finset.mem_filter.mp hb₃'').1, hb₃_ge⟩

/-! ### 3. Exact equality case and rescaling helpers -/

private lemma stab_technical_exact {α β ε : ℝ} (hα0 : 0 < α) (hα1 : α < (2 : ℝ) ^ (-21 : ℤ))
    (hβ0 : 0 < β) (hβ1 : β < (2 : ℝ) ^ (-21 : ℤ)) (hε0 : 0 < ε)
    {A B P Q : Finset ℤ} {d : ℤ} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B)
    (hP : P.IsIntArithProgWith d) (hQ : Q.IsIntArithProgWith d)
    (hQ_card : #Q = Nat.floor ((1 + β) * #A)) (hBQ : B ⊆ Q)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A)
    (hlt : ε * (#A : ℝ) < 1) :
    let ν := (ε + ε ^ 2 * (1 - α)⁻¹) * (1 - 4 * α - β)⁻¹
    let μ := (2 : ℝ) ^ 15 * (ε + β)
    ∃ P' Q' : Finset ℤ, P'.IsIntArithProgWith d ∧ Q'.IsIntArithProgWith d ∧
      #P' = Nat.floor ((1 + μ) * #A) ∧ #Q' = Nat.floor ((1 + ν) * #A) ∧
      (#(A \ P') : ℝ) ≤ μ * #A ∧ B ⊆ Q' := by
  intro ν μ
  have hν : 0 ≤ ν := by
    dsimp only [ν]; norm_num at hα1 hβ1
    have : 0 ≤ 1 - α := by linarith
    exact mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith))
  have hAP_le : #A ≤ Nat.floor ((1 + μ) * #A) := Nat.le_floor
    (by dsimp only [μ]; nlinarith [show (0 : ℝ) ≤ #A from Nat.cast_nonneg _, hβ0.le, hε0.le])
  have hBQ_le : #B ≤ Nat.floor ((1 + ν) * #A) := by
    rw [← hAB]; exact Nat.le_floor (by nlinarith [show (0 : ℝ) ≤ #A from Nat.cast_nonneg _])
  have hAB_prog : A.IsIntArithProgWith d ∧ B.IsIntArithProgWith d := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hA.card_pos) with hA1 | hA2
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA1.symm
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (hAB.symm.trans hA1.symm); subst ha hb
      exact ⟨Finset.isIntArithProgWith_singleton hP.ne_zero a,
        Finset.isIntArithProgWith_singleton hQ.ne_zero b⟩
    · have h3 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, #(A + ({b₁, b₂, b₃} : Finset ℤ)) ≤ #A + #B - 1 := by
        intro b₁ hb₁ b₂ hb₂ b₃ hb₃
        have hle := h4 b₁ hb₁ b₂ hb₂ b₃ hb₃ b₃ hb₃
        rw [show ({b₁, b₂, b₃, b₃} : Finset ℤ) = {b₁, b₂, b₃} by ext x; simp] at hle
        have : #(A + ({b₁, b₂, b₃} : Finset ℤ)) < 2 * #A := by
          exact_mod_cast (by linarith : (#(A + ({b₁, b₂, b₃} : Finset ℤ)) : ℝ) < 2 * #A)
        omega
      obtain ⟨d', _, hAd', hBd'⟩ := equality_four_translates hA hB hAB h3
      have hQ_lt : #Q < 2 * #B - 1 := by
        have hQ_le : (#Q : ℝ) ≤ (1 + β) * #A := hQ_card ▸ Nat.floor_le (by positivity)
        have : (2 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA2
        norm_num at hβ1
        have : #Q + 1 < 2 * #A := by
          exact_mod_cast (by push_cast; nlinarith : ((#Q + 1 : ℕ) : ℝ) < ((2 * #A : ℕ) : ℝ))
        omega
      rcases hBd'.eq_or_neg_of_subset hBQ (by omega) hQ hQ_lt with rfl | rfl
      exacts [⟨hAd', hBd'⟩, ⟨(Finset.isIntArithProgWith_neg_step_iff d A).mp hAd',
        (Finset.isIntArithProgWith_neg_step_iff d B).mp hBd'⟩]
  obtain ⟨P', hAP', hP'_card, hP'_prog⟩ := hAB_prog.1.exists_superset_card_eq hAP_le
  obtain ⟨Q', hBQ', hQ'_card, hQ'_prog⟩ := hAB_prog.2.exists_superset_card_eq hBQ_le
  refine ⟨P', Q', hP'_prog, hQ'_prog, hP'_card, hQ'_card, ?_, hBQ'⟩
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hAP', Finset.card_empty, Nat.cast_zero]; positivity

private lemma vadd_sdiff_vadd (t : ℤ) (A S : Finset ℤ) : (t +ᵥ A) \ (t +ᵥ S) = t +ᵥ (A \ S) :=
  (Finset.vadd_finset_sdiff).symm
private lemma vadd_add_finset (t : ℤ) (A S : Finset ℤ) : (t +ᵥ A) + S = t +ᵥ (A + S) := by
  rw [← Finset.singleton_add, ← Finset.singleton_add, add_assoc]
private lemma image_mul_add (d : ℤ) (S T : Finset ℤ) :
    S.image (d * ·) + T.image (d * ·) = (S + T).image (d * ·) :=
  (Finset.image_add (AddMonoidHom.mulLeft d)).symm

private lemma image_div_mul_cancel (d : ℤ) {S : Finset ℤ} (hdvd : ∀ x ∈ S, d ∣ x) :
    (S.image (· / d)).image (d * ·) = S := by
  ext x; simp only [Finset.mem_image]; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [Int.mul_ediv_cancel' (hdvd y hy)]
  · exact fun hx ↦ ⟨x / d, ⟨x, hx, rfl⟩, Int.mul_ediv_cancel' (hdvd x hx)⟩

private lemma mem_image_div_iff {d : ℤ} (hd : d ≠ 0) {S : Finset ℤ} (hdvd : ∀ x ∈ S, d ∣ x)
    {y : ℤ} : y ∈ S.image (· / d) ↔ d * y ∈ S := by
  simp only [Finset.mem_image]; constructor
  · rintro ⟨x, hx, rfl⟩; rwa [Int.mul_ediv_cancel' (hdvd x hx)]
  · exact fun hdy ↦ ⟨d * y, hdy, Int.mul_ediv_cancel_left y hd⟩

private lemma card_image_div_of_dvd {d : ℤ} (hd : d ≠ 0) {S : Finset ℤ} (hdvd : ∀ x ∈ S, d ∣ x) :
    #(S.image (· / d)) = #S := by
  have h1 := Finset.card_image_of_injective (S.image (· / d)) (mul_right_injective₀ hd)
  rw [image_div_mul_cancel d hdvd] at h1; exact h1.symm

private lemma image_mul_Ico_zero (d : ℤ) (L : ℕ) :
    (Finset.Ico 0 (L : ℤ)).image (d * ·) = Finset.intArithProg 0 d L := by
  ext x; simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_intArithProg_iff, zero_add]
  constructor
  · rintro ⟨y, ⟨hy0, hyL⟩, rfl⟩
    exact ⟨y.toNat, by omega, by rw [Int.toNat_of_nonneg hy0, mul_comm]⟩
  · rintro ⟨i, hiL, rfl⟩
    exact ⟨(i : ℤ), ⟨Nat.cast_nonneg i, by exact_mod_cast hiL⟩, mul_comm d _⟩

private lemma card_add_image_mul {d : ℤ} (hd : d ≠ 0) (S T : Finset ℤ) :
    #(S.image (d * ·) + T.image (d * ·)) = #(S + T) := by
  rw [image_mul_add, Finset.card_image_of_injective _ (mul_right_injective₀ hd)]

private lemma card_sdiff_image_mul {d : ℤ} (hd : d ≠ 0) (A_sh S : Finset ℤ) :
    #(A_sh \ S.image (d * ·)) =
      #(((A_sh.filter fun x ↦ d ∣ x).image (· / d)) \ S) + #(A_sh.filter fun x ↦ ¬ d ∣ x) := by
  set A₁_un := A_sh.filter fun x ↦ d ∣ x
  have hdvd : ∀ x ∈ A₁_un, d ∣ x := fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have hdisj : Disjoint (A₁_un \ S.image (d * ·)) (A_sh.filter fun x ↦ ¬ d ∣ x) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (hdvd x (Finset.mem_sdiff.mp h1).1)
  have hunion : A_sh \ S.image (d * ·) =
      (A₁_un \ S.image (d * ·)) ∪ (A_sh.filter fun x ↦ ¬ d ∣ x) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, A₁_un, Finset.mem_filter]; constructor
    · rintro ⟨hx, hxS⟩
      exact by_cases (fun h : d ∣ x ↦ Or.inl ⟨⟨hx, h⟩, hxS⟩) (fun h ↦ Or.inr ⟨hx, h⟩)
    · rintro (⟨⟨hx, _⟩, hxS⟩ | ⟨hx, hdx⟩)
      exacts [⟨hx, hxS⟩,
        ⟨hx, fun hm ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hm; exact hdx ⟨y, rfl⟩⟩]
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    show A₁_un \ S.image (d * ·) = ((A₁_un.image (· / d)) \ S).image (d * ·) by
      rw [Finset.image_sdiff _ _ (mul_right_injective₀ hd), image_div_mul_cancel d hdvd],
    Finset.card_image_of_injective _ (mul_right_injective₀ hd)]

/-! ### 4. Aligned partition, sumset bounds, and construction bound for `Q'` -/

private lemma aligned_partition_sets {α β ε : ℝ} (hα1 : α < (2 : ℝ) ^ (-21 : ℤ))
    (hβ0 : 0 < β) (hε1 : ε < (2 : ℝ) ^ (-21 : ℤ))
    {A B P Q : Finset ℤ} {d : ℤ} (hd : 0 < d) (hB : B.Nonempty) (hAB : #A = #B)
    (hP : P.IsIntArithProgWith d) (hQ : Q.IsIntArithProgWith d)
    (hQ_card : #Q = Nat.floor ((1 + β) * #A)) (hAP : (#(A \ P) : ℝ) ≤ α * #A) (hBQ : B ⊆ Q)
    (hge1 : 1 ≤ ε * (#A : ℝ)) :
    ∃ (aP b_min : ℤ) (m n₁ n₂ : ℕ) (A₁ A₂ B₁ B_sc : Finset ℤ),
      A₁ = ((((-aP) +ᵥ A).filter fun x ↦ d ∣ x).image (· / d)) ∧
      A₂ = (((-aP) +ᵥ A).filter fun x ↦ ¬ d ∣ x) ∧ ((-b_min) +ᵥ B) = B_sc.image (d * ·) ∧
      n₁ = #A₁ ∧ n₂ = #A₂ ∧ n₁ + n₂ = #A ∧ #B₁ = n₁ ∧ B₁ ⊆ B_sc ∧
      B_sc ⊆ Finset.Icc 0 (m : ℤ) ∧ #B_sc = #A ∧ 0 ∈ B₁ ∧ (m : ℤ) ∈ B₁ ∧
      1 ≤ m ∧ #A - 1 ≤ m ∧ (m : ℝ) + 1 ≤ (1 + β) * #A ∧ 2 ^ 20 ≤ n₁ ∧ (1 - α) * #A ≤ n₁ ∧
      9 * n₂ ≤ n₁ ∧ (#(A₁ \ Finset.Ico 0 (#P : ℤ)) : ℝ) + (n₂ : ℝ) ≤ α * #A ∧
      (#((Finset.Ico 0 (m : ℤ)) \ B₁) : ℝ) ≤ β * #A + n₂ := by
  obtain ⟨_, aP, haP⟩ := hP; obtain ⟨_, aQ, haQ⟩ := hQ
  set A_sh : Finset ℤ := (-aP) +ᵥ A; set P₀ : Finset ℤ := (-aP) +ᵥ P
  have hP₀_eq : P₀ = (Finset.Ico 0 (#P : ℤ)).image (d * ·) :=
    (show P₀ = Finset.intArithProg 0 d #P by
      dsimp only [P₀]; conv_lhs => rw [haP, Finset.vadd_intArithProg]; simp).trans
      (image_mul_Ico_zero d #P).symm
  set A₁_un : Finset ℤ := A_sh.filter fun x ↦ d ∣ x
  set A₂ : Finset ℤ := A_sh.filter fun x ↦ ¬ d ∣ x; set A₁ : Finset ℤ := A₁_un.image (· / d)
  set n₁ : ℕ := #A₁; set n₂ : ℕ := #A₂
  have hpart_A : n₁ + n₂ = #A := by
    rw [show n₁ = #A₁_un from card_image_div_of_dvd hd.ne' fun _ hx ↦ (Finset.mem_filter.mp hx).2,
      ← Finset.card_vadd_finset (-aP) A]
    exact Finset.card_filter_add_card_filter_not (fun x ↦ d ∣ x)
  have hn_huge : (2 : ℝ) ^ 21 ≤ (#A : ℝ) := by
    have : (2 : ℝ) ^ (-21 : ℤ) * 2 ^ (21 : ℤ) = 1 := by norm_num
    nlinarith [show (0 : ℝ) ≤ (#A : ℝ) from Nat.cast_nonneg _]
  have hsdiff_real : (#(A₁ \ Finset.Ico 0 (#P : ℤ)) : ℝ) + (n₂ : ℝ) ≤ α * (#A : ℝ) := by
    have h1 : (#(A₁ \ Finset.Ico 0 (#P : ℤ)) : ℝ) + (n₂ : ℝ) = (#(A \ P) : ℝ) := by
      exact_mod_cast ((card_sdiff_image_mul hd.ne' A_sh _).symm.trans (by
        rw [← hP₀_eq]; dsimp only [A_sh, P₀]; rw [vadd_sdiff_vadd, Finset.card_vadd_finset]))
    linarith
  have hn₂_le_α : (n₂ : ℝ) ≤ α * (#A : ℝ) := by
    have : (0 : ℝ) ≤ (#(A₁ \ Finset.Ico 0 (#P : ℤ)) : ℝ) := Nat.cast_nonneg _; linarith
  have hn₁_ge_α : (1 - α) * (#A : ℝ) ≤ (n₁ : ℝ) := by
    have : (n₁ : ℝ) + (n₂ : ℝ) = (#A : ℝ) := by exact_mod_cast hpart_A
    linarith
  have hn₁_nat : 2 ^ 20 ≤ n₁ := by
    norm_num at hα1; exact_mod_cast (by nlinarith : (2 : ℝ) ^ 20 ≤ n₁)
  have h9n₂_le_n₁ : 9 * n₂ ≤ n₁ := by
    norm_num at hα1; exact_mod_cast (by
      nlinarith [show (0 : ℝ) ≤ #A from Nat.cast_nonneg _] : 9 * (n₂ : ℝ) ≤ n₁)
  set b_min : ℤ := B.min' hB; set b_max : ℤ := B.max' hB; set B_sh : Finset ℤ := (-b_min) +ᵥ B
  have hb_min_mem := Finset.min'_mem B hB; have hb_max_mem := Finset.max'_mem B hB
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_intArithProg_iff.mp (haQ ▸ hBQ hb_min_mem)
  obtain ⟨i₁, hi₁, hi₁_eq⟩ := Finset.mem_intArithProg_iff.mp (haQ ▸ hBQ hb_max_mem)
  have hi₀_le_i₁ : i₀ ≤ i₁ := by
    have := Finset.min'_le B b_max hb_max_mem
    exact_mod_cast le_of_mul_le_mul_right (by linarith : (i₀ : ℤ) * d ≤ (i₁ : ℤ) * d) hd
  set m : ℕ := i₁ - i₀
  have hm_cast : (m : ℤ) * d = b_max - b_min := by
    rw [show (m : ℤ) = (i₁ : ℤ) - (i₀ : ℤ) by omega]; linarith
  have hm_real : (m : ℝ) + 1 ≤ (1 + β) * (#A : ℝ) :=
    (by exact_mod_cast (by omega : m + 1 ≤ #Q) : (m : ℝ) + 1 ≤ #Q).trans
      (hQ_card ▸ Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
  have hB_sh_dvd : ∀ x ∈ B_sh, d ∣ x := fun x hx ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
    obtain ⟨i, _, hi_eq⟩ := Finset.mem_intArithProg_iff.mp (haQ ▸ hBQ hb)
    exact ⟨(i : ℤ) - (i₀ : ℤ), by simp only [vadd_eq_add]; linarith⟩
  set B_sc : Finset ℤ := B_sh.image (· / d)
  have hB_sc_card : #B_sc = #A := by
    rw [card_image_div_of_dvd hd.ne' hB_sh_dvd, Finset.card_vadd_finset, hAB]
  have hB_sc_sub : B_sc ⊆ Finset.Icc 0 (m : ℤ) := fun y hy ↦ by
    rw [mem_image_div_iff hd.ne' hB_sh_dvd] at hy
    obtain ⟨b, hb, hby⟩ := Finset.mem_vadd_finset.mp hy
    have := Finset.min'_le B b hb; have := Finset.le_max' B b hb; simp only [vadd_eq_add] at hby
    exact Finset.mem_Icc.mpr ⟨nonneg_of_mul_nonneg_right (by linarith) hd,
      le_of_mul_le_mul_right (by linarith) hd⟩
  have hm_ge_sub : #A - 1 ≤ m := by
    have := (Finset.card_le_card hB_sc_sub).trans_eq (Int.card_Icc 0 (m : ℤ)); omega
  have h0_mem_B_sc : (0 : ℤ) ∈ B_sc := by
    rw [mem_image_div_iff hd.ne' hB_sh_dvd, mul_zero]
    exact Finset.mem_vadd_finset.mpr ⟨b_min, hb_min_mem, by simp⟩
  have hm_mem_B_sc : (m : ℤ) ∈ B_sc := by
    rw [mem_image_div_iff hd.ne' hB_sh_dvd, mul_comm]
    exact Finset.mem_vadd_finset.mpr ⟨b_max, hb_max_mem, by simp only [vadd_eq_add]; linarith⟩
  have hm_ne_0 : (m : ℤ) ≠ 0 := by omega
  set B_mid_pool : Finset ℤ := (B_sc.erase 0).erase (m : ℤ)
  have hpool_card : #B_mid_pool = #A - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm_ne_0, hm_mem_B_sc⟩),
      Finset.card_erase_of_mem h0_mem_B_sc, hB_sc_card]; omega
  obtain ⟨B_mid, hB_mid_sub, hB_mid_card⟩ :=
    Finset.exists_subset_card_eq (by omega : n₁ - 2 ≤ #B_mid_pool)
  set B₁ : Finset ℤ := insert 0 (insert (m : ℤ) B_mid)
  have hB₁_card : #B₁ = n₁ := by
    have hm_nm : (m : ℤ) ∉ B_mid := fun h ↦ (Finset.mem_erase.mp (hB_mid_sub h)).1 rfl
    have h0_nm : (0 : ℤ) ∉ insert (m : ℤ) B_mid := fun h ↦ (Finset.mem_insert.mp h).elim
      (hm_ne_0 ·.symm) fun h' ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp
        (hB_mid_sub h')).2).1 rfl
    rw [Finset.card_insert_of_notMem h0_nm, Finset.card_insert_of_notMem hm_nm, hB_mid_card]
    omega
  have hB₁_sub : B₁ ⊆ B_sc := fun b hb ↦ by
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact h0_mem_B_sc
    · exact (Finset.mem_insert.mp hb').elim (· ▸ hm_mem_B_sc)
        fun hb'' ↦ Finset.erase_subset _ _ (Finset.erase_subset _ _ (hB_mid_sub hb''))
  have hB₁_miss : (#((Finset.Ico 0 (m : ℤ)) \ B₁) : ℝ) ≤ β * (#A : ℝ) + (n₂ : ℝ) := by
    set I : Finset ℤ := Finset.Ico 0 (m : ℤ)
    have hsub : I \ B₁ ⊆ (I \ B_sc) ∪ (B_sc \ B₁) := fun b hb ↦ by
      obtain ⟨hbI, hbB₁⟩ := Finset.mem_sdiff.mp hb
      by_cases h : b ∈ B_sc
      exacts [Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hbB₁⟩),
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbI, h⟩)]
    have heq : I \ B_sc = I \ B_sc.erase (m : ℤ) := by
      ext b; simp only [Finset.mem_sdiff, Finset.mem_erase, I, Finset.mem_Ico]
      exact ⟨fun ⟨h, hs⟩ ↦ ⟨h, fun hm ↦ hs hm.2⟩, fun ⟨h, hs⟩ ↦ ⟨h, fun hs' ↦ hs ⟨h.2.ne, hs'⟩⟩⟩
    have := Finset.card_sdiff_add_card_eq_card (fun b hb ↦ by
      obtain ⟨hbm, hbsc⟩ := Finset.mem_erase.mp hb; have hcc := Finset.mem_Icc.mp (hB_sc_sub hbsc)
      exact Finset.mem_Ico.mpr ⟨hcc.1, lt_of_le_of_ne hcc.2 hbm⟩ : B_sc.erase (m : ℤ) ⊆ I)
    have : #I = m := by dsimp only [I]; rw [Int.card_Ico]; omega
    have : #(B_sc.erase (m : ℤ)) = #A - 1 :=
      by rw [Finset.card_erase_of_mem hm_mem_B_sc, hB_sc_card]
    have := Finset.card_sdiff_add_card_eq_card hB₁_sub; rw [hB₁_card, hB_sc_card] at this
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have : (#(I \ B₁) : ℝ) + (#A : ℝ) ≤ (m : ℝ) + 1 + (n₂ : ℝ) := by
      rw [heq] at *; exact_mod_cast (by omega : #(I \ B₁) + #A ≤ m + 1 + n₂)
    linarith
  exact ⟨aP, b_min, m, n₁, n₂, A₁, A₂, B₁, B_sc, rfl, rfl,
    (image_div_mul_cancel d hB_sh_dvd).symm, rfl, rfl, hpart_A, hB₁_card, hB₁_sub, hB_sc_sub,
    hB_sc_card, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
    by omega, hm_ge_sub, hm_real, hn₁_nat, hn₁_ge_α, h9n₂_le_n₁, hsdiff_real, hB₁_miss⟩

private lemma aligned_sumset_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (2 : ℝ) ^ (-21 : ℤ))
    {A B A₁ A₂ B₁ B_sc : Finset ℤ} {aP b_min d : ℤ} {m n₁ n₂ : ℕ} (hd : 0 < d)
    (hA₁_eq : A₁ = ((((-aP) +ᵥ A).filter fun x ↦ d ∣ x).image (· / d)))
    (hA₂_eq : A₂ = (((-aP) +ᵥ A).filter fun x ↦ ¬ d ∣ x))
    (hB_eq : ((-b_min) +ᵥ B) = B_sc.image (d * ·))
    (hn₁ : n₁ = #A₁) (hn₂ : n₂ = #A₂) (hpart : n₁ + n₂ = #A)
    (hB₁_card : #B₁ = n₁) (hB₁_sub : B₁ ⊆ B_sc) (hB₁_Icc : B₁ ⊆ Finset.Icc 0 (m : ℤ))
    (h0_mem : (0 : ℤ) ∈ B₁) (hm_mem : (m : ℤ) ∈ B₁) (hn₁_nat : 2 ^ 20 ≤ n₁) (h9n₂ : 9 * n₂ ≤ n₁)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A) :
    (n₂ : ℝ) ≤ 2 * ε * #A ∧ (1 - 2 * ε) * #A ≤ n₁ ∧
    (#(B₁.erase (m : ℤ)) : ℝ)⁻¹ *
      ∑ b₂ ∈ B₁.erase (m : ℤ), (#(A₁ + ({0, b₂, (m : ℤ)} : Finset ℤ)) : ℝ) ≤
      2 * (n₁ : ℝ) - 1 + ε * (n₁ : ℝ) ∧
    (∀ b₂ ∈ B₁, ∀ b₃ ∈ B₁,
      (#(A₁ + ({0, b₂, b₃, (m : ℤ)} : Finset ℤ)) : ℝ) ≤ 2 * (n₁ : ℝ) - 1 + 8 * ε * (n₁ : ℝ)) := by
  set A_sh : Finset ℤ := (-aP) +ᵥ A; set B_sh : Finset ℤ := (-b_min) +ᵥ B
  set A₁_un : Finset ℤ := A_sh.filter fun x ↦ d ∣ x
  have hA₁_dvd : ∀ x ∈ A₁_un, d ∣ x := fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have hA₁_un_eq : A₁_un = A₁.image (d * ·) := by rw [hA₁_eq, image_div_mul_cancel d hA₁_dvd]
  have hn₁_un : #A₁_un = n₁ := by
    rw [hA₁_un_eq, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), ← hn₁]
  set M₀ : ℕ := m * d.toNat
  have hM₀_cast : (M₀ : ℤ) = (m : ℤ) * d := by
    dsimp only [M₀]; rw [Nat.cast_mul, Int.toNat_of_nonneg hd.le]
  set B₁_un : Finset ℤ := B₁.image (d * ·)
  have hB₁_un_card : #B₁_un = n₁ :=
    (Finset.card_image_of_injective B₁ (mul_right_injective₀ hd.ne')).trans hB₁_card
  have hB₁_un_Icc : B₁_un ⊆ Finset.Icc 0 (M₀ : ℤ) := fun _ hx ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx; have := Finset.mem_Icc.mp (hB₁_Icc hb)
    exact Finset.mem_Icc.mpr ⟨mul_nonneg hd.le this.1,
      by have := mul_le_mul_of_nonneg_left this.2 hd.le; linarith⟩
  have h0_un : (0 : ℤ) ∈ B₁_un := Finset.mem_image.mpr ⟨0, h0_mem, mul_zero d⟩
  have hM₀_un : (M₀ : ℤ) ∈ B₁_un := Finset.mem_image.mpr ⟨(m : ℤ), hm_mem, by linarith⟩
  obtain ⟨hB₁_un_min, hB₁_un_max⟩ := min_max_of_Icc hB₁_un_Icc h0_un hM₀_un
  have hB₁_un_ne : B₁_un.Nonempty := ⟨0, h0_un⟩
  have hB₁_un_sub : B₁_un ⊆ B_sh := by rw [hB_eq]; exact Finset.image_subset_image hB₁_sub
  have hB_sh_dvd : ∀ x ∈ B_sh, d ∣ x := fun _ hx ↦ by
    rw [hB_eq, Finset.mem_image] at hx; obtain ⟨b, _, rfl⟩ := hx; exact ⟨b, rfl⟩
  have h4_A_sh : ∀ x₁ ∈ B_sh, ∀ x₂ ∈ B_sh, ∀ x₃ ∈ B_sh, ∀ x₄ ∈ B_sh,
      (#(A_sh + ({x₁, x₂, x₃, x₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A := by
    rintro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_vadd_finset.mp hx₁
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_vadd_finset.mp hx₂
    obtain ⟨b₃, hb₃, rfl⟩ := Finset.mem_vadd_finset.mp hx₃
    obtain ⟨b₄, hb₄, rfl⟩ := Finset.mem_vadd_finset.mp hx₄
    have hs : ({(-b_min) +ᵥ b₁, (-b_min) +ᵥ b₂, (-b_min) +ᵥ b₃,
        (-b_min) +ᵥ b₄} : Finset ℤ) = (-b_min) +ᵥ ({b₁, b₂, b₃, b₄} : Finset ℤ) := by
      simp only [Finset.vadd_finset_def, Finset.image_insert, Finset.image_singleton]
    rw [hs, vadd_add_finset, add_comm A _, vadd_add_finset, add_comm _ A,
      Finset.card_vadd_finset, Finset.card_vadd_finset]; exact h4 b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄
  have h0_mem_B_sh : (0 : ℤ) ∈ B_sh := hB₁_un_sub h0_un
  have hM₀_mem_B_sh : (M₀ : ℤ) ∈ B_sh := hB₁_un_sub hM₀_un
  have hpt_sum : ∀ b₂ ∈ B₁_un.erase (M₀ : ℤ), ∀ b₃ ∈ B₁_un.erase (M₀ : ℤ),
      (#(A₁_un + ({0, b₂, (M₀ : ℤ)} : Finset ℤ)) : ℝ) +
        (#(A₂ + ({0, b₂, b₃} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A := fun b₂ hb₂ b₃ hb₃ ↦ by
    have hb₂_sh := hB₁_un_sub (Finset.erase_subset _ _ hb₂)
    have hb₃_sh := hB₁_un_sub (Finset.erase_subset _ _ hb₃)
    have hs_dvd : ∀ s ∈ ({0, b₂, b₃, (M₀ : ℤ)} : Finset ℤ), d ∣ s := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      exacts [dvd_zero d, hB_sh_dvd _ hb₂_sh, hB_sh_dvd _ hb₃_sh, hB_sh_dvd _ hM₀_mem_B_sh]
    have hsub1 : ({0, b₂, (M₀ : ℤ)} : Finset ℤ) ⊆ {0, b₂, b₃, (M₀ : ℤ)} := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto
    have hsub2 : ({0, b₂, b₃} : Finset ℤ) ⊆ {0, b₂, b₃, (M₀ : ℤ)} := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto
    have hdisj : Disjoint (A₁_un + ({0, b₂, (M₀ : ℤ)} : Finset ℤ))
        (A₂ + ({0, b₂, b₃} : Finset ℤ)) := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      obtain ⟨a₁, ha₁, s₁, hs₁, rfl⟩ := Finset.mem_add.mp hz₁
      obtain ⟨a₂, ha₂, s₂, hs₂, heq⟩ := Finset.mem_add.mp hz₂; rw [hA₂_eq] at ha₂
      exact (Finset.mem_filter.mp ha₂).2 ((by omega : a₂ = (a₁ + s₁) - s₂) ▸
        dvd_sub (dvd_add (hA₁_dvd a₁ ha₁) (hs_dvd s₁ (hsub1 hs₁))) (hs_dvd s₂ (hsub2 hs₂)))
    have hnat : #(A₁_un + ({0, b₂, (M₀ : ℤ)} : Finset ℤ)) + #(A₂ + ({0, b₂, b₃} : Finset ℤ)) ≤
        #(A_sh + ({0, b₂, b₃, (M₀ : ℤ)} : Finset ℤ)) := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset
        (Finset.add_subset_add (Finset.filter_subset _ _) hsub1)
        (Finset.add_subset_add (hA₂_eq ▸ Finset.filter_subset _ _) hsub2))
    exact (by exact_mod_cast hnat : (#(A₁_un + ({0, b₂, (M₀ : ℤ)} : Finset ℤ)) : ℝ) +
      (#(A₂ + ({0, b₂, b₃} : Finset ℤ)) : ℝ) ≤ _).trans
      (h4_A_sh 0 h0_mem_B_sh b₂ hb₂_sh b₃ hb₃_sh (M₀ : ℤ) hM₀_mem_B_sh)
  set E_un : Finset ℤ := B₁_un.erase (M₀ : ℤ)
  have hE_card : #E_un = n₁ - 1 := by
    rw [Finset.card_erase_of_mem (hB₁_un_max ▸ Finset.max'_mem B₁_un hB₁_un_ne), hB₁_un_card]
  have hE_pos : (0 : ℝ) < (#E_un : ℝ) := by rw [hE_card]; exact_mod_cast (by omega : 1 ≤ n₁ - 1)
  set avg₁_un : ℝ := (#E_un : ℝ)⁻¹ * ∑ b₂ ∈ E_un, (#(A₁_un + ({0, b₂, (M₀ : ℤ)} : Finset ℤ)) : ℝ)
  set avg₂_un : ℝ :=
    ((#E_un : ℝ) ^ 2)⁻¹ * ∑ b₂ ∈ E_un, ∑ b₃ ∈ E_un, (#(A₂ + ({0, b₂, b₃} : Finset ℤ)) : ℝ)
  have havg_sum : avg₁_un + avg₂_un ≤ 2 * (#A : ℝ) - 1 + ε * (#A : ℝ) := by
    have hpt_avg (b₂) (hb₂ : b₂ ∈ E_un) : (#(A₁_un + ({0, b₂, (M₀ : ℤ)} : Finset ℤ)) : ℝ) +
        (#E_un : ℝ)⁻¹ * ∑ b₃ ∈ E_un, (#(A₂ + ({0, b₂, b₃} : Finset ℤ)) : ℝ) ≤
        2 * (#A : ℝ) - 1 + ε * (#A : ℝ) := by
      have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b₃ ↦ hpt_sum b₂ hb₂ b₃)
        (inv_nonneg.mpr hE_pos.le)
      rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
        mul_add, inv_mul_cancel_left₀ hE_pos.ne', inv_mul_cancel_left₀ hE_pos.ne'] at hsum
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_avg) (inv_nonneg.mpr hE_pos.le)
    rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      mul_add, ← mul_assoc, ← mul_inv, ← sq, inv_mul_cancel_left₀ hE_pos.ne'] at hsum
  have havg₁_ge : 2 * (n₁ : ℝ) - 1 ≤ avg₁_un := by
    have := intro_three_translates_Z_expectation (A := A₁_un) hB₁_un_ne
      (by rw [hB₁_un_card]; omega) (by rw [hB₁_un_card, hn₁_un]) hB₁_un_min hB₁_un_max
    rw [hn₁_un, hB₁_un_card] at this; linarith
  have havg₂_ge : (2.5 : ℝ) * (n₂ : ℝ) ≤ avg₂_un := by
    rcases A₂.eq_empty_or_nonempty with hA₂_empty | hA₂_ne
    · rw [hn₂, hA₂_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    · have hcardB : #B₁_un - 1 = #(projZMod M₀ B₁_un) :=
        (card_projZMod_eq_card_sub_one (by rw [hB₁_un_card]; omega) hB₁_un_min hB₁_un_max).symm
      have h8 : 8 * #(projZMod M₀ A₂) ≤ #(projZMod M₀ B₁_un) := by
        have := hn₂ ▸ card_projZMod_le M₀ A₂; rw [← hcardB, hB₁_un_card]; omega
      exact (hn₂ ▸ ge_iff_le.mp (residue_vs2 hA₂_ne hB₁_un_ne hB₁_un_min hB₁_un_max hcardB h8))
  have hA_cast : (#A : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast hpart.symm
  have hn₂_le_2ε : (n₂ : ℝ) ≤ 2 * ε * (#A : ℝ) := by linarith
  have hn₁_ge_2ε : (1 - 2 * ε) * (#A : ℝ) ≤ (n₁ : ℝ) :=
    by linarith [show (1 - 2 * ε) * (#A : ℝ) = (#A : ℝ) - 2 * ε * (#A : ℝ) by ring]
  have havg₁_le : avg₁_un ≤ 2 * (n₁ : ℝ) - 1 + ε * (n₁ : ℝ) := by
    norm_num at hε1
    have : ε * (n₂ : ℝ) ≤ (0.5 : ℝ) * (n₂ : ℝ) :=
      by nlinarith [show (0 : ℝ) ≤ (n₂ : ℝ) from Nat.cast_nonneg _]
    linarith [show ε * (#A : ℝ) = ε * (n₁ : ℝ) + ε * (n₂ : ℝ) by rw [hA_cast]; ring]
  have havg₁_eq : (#(B₁.erase (m : ℤ)) : ℝ)⁻¹ *
      ∑ b₂ ∈ B₁.erase (m : ℤ), (#(A₁ + ({0, b₂, (m : ℤ)} : Finset ℤ)) : ℝ) = avg₁_un := by
    have hE_img : E_un = (B₁.erase (m : ℤ)).image (d * ·) := by
      dsimp only [E_un, B₁_un]
      rw [hM₀_cast, mul_comm (m : ℤ) d, Finset.image_erase (mul_right_injective₀ hd.ne')]
    dsimp only [avg₁_un]
    rw [hE_img, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'),
      Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hd.ne' h)]
    congr 2; ext b₂; congr 1
    rw [hA₁_un_eq, show ({0, d * b₂, (M₀ : ℤ)} : Finset ℤ) =
        ({0, b₂, (m : ℤ)} : Finset ℤ).image (d * ·) by
      simp [Finset.image_insert, Finset.image_singleton, mul_zero, hM₀_cast, mul_comm],
      card_add_image_mul hd.ne']
  have h4_A₁ : ∀ b₂ ∈ B₁, ∀ b₃ ∈ B₁,
      (#(A₁ + ({0, b₂, b₃, (m : ℤ)} : Finset ℤ)) : ℝ) ≤ 2 * (n₁ : ℝ) - 1 + 8 * ε * (n₁ : ℝ) := by
    intro b₂ hb₂ b₃ hb₃
    have hcard_eq : #(A₁ + ({0, b₂, b₃, (m : ℤ)} : Finset ℤ)) =
        #(A₁_un + ({0, d * b₂, d * b₃, (M₀ : ℤ)} : Finset ℤ)) := by
      rw [hA₁_un_eq, show ({0, d * b₂, d * b₃, (M₀ : ℤ)} : Finset ℤ) =
          ({0, b₂, b₃, (m : ℤ)} : Finset ℤ).image (d * ·) by
        simp [Finset.image_insert, Finset.image_singleton, mul_zero, hM₀_cast, mul_comm],
        card_add_image_mul hd.ne']
    have hc := (by exact_mod_cast hcard_eq ▸ Finset.card_le_card (Finset.add_subset_add
        (Finset.filter_subset (fun x ↦ d ∣ x) A_sh) Finset.Subset.rfl) :
        (#(A₁ + ({0, b₂, b₃, (m : ℤ)} : Finset ℤ)) : ℝ) ≤ _).trans
      (h4_A_sh 0 h0_mem_B_sh (d * b₂) (hB₁_un_sub (Finset.mem_image_of_mem _ hb₂))
        (d * b₃) (hB₁_un_sub (Finset.mem_image_of_mem _ hb₃)) (M₀ : ℤ) hM₀_mem_B_sh)
    have h58 : 5 * (#A : ℝ) ≤ 8 * (n₁ : ℝ) := by
      norm_num at hε1; nlinarith [show (0 : ℝ) ≤ (#A : ℝ) from Nat.cast_nonneg _]
    have := mul_le_mul_of_nonneg_left h58 hε0.le; exact hc.trans (by linarith)
  exact ⟨hn₂_le_2ε, hn₁_ge_2ε, havg₁_eq ▸ havg₁_le, h4_A₁⟩

private lemma build_Q_bound {α β ε : ℝ} (hα0 : 0 < α) (hα1 : α < (2 : ℝ) ^ (-21 : ℤ))
    (hβ1 : β < (2 : ℝ) ^ (-21 : ℤ)) {m n₁ n₂ n : ℕ} {P A₁ B₁ : Finset ℤ}
    (hA_pos : 0 < n) (hge1 : 1 ≤ ε * (n : ℝ)) (hP_card : #P = Nat.floor ((1 + α) * n))
    (hn₁ : n₁ = #A₁) (hB₁_card : #B₁ = n₁) (hB₁_sub : B₁ ⊆ Finset.Icc 0 (m : ℤ))
    (h0_mem : (0 : ℤ) ∈ B₁) (hm_mem : (m : ℤ) ∈ B₁)
    (hn_sub_le : n - 1 ≤ m) (hm_real : (m : ℝ) + 1 ≤ (1 + β) * n)
    (hn₁_ge_α : (1 - α) * n ≤ n₁) (hn₁_le_n : n₁ ≤ n) (hn₁_nat : 2 ^ 20 ≤ n₁)
    (hsdiff : (#(A₁ \ Finset.Ico 0 (#P : ℤ)) : ℝ) + (n₂ : ℝ) ≤ α * n) (hpart : n₁ + n₂ = n)
    (havg₁ : (#(B₁.erase (m : ℤ)) : ℝ)⁻¹ *
      ∑ b₂ ∈ B₁.erase (m : ℤ), (#(A₁ + ({0, b₂, (m : ℤ)} : Finset ℤ)) : ℝ) ≤
      2 * (n₁ : ℝ) - 1 + ε * (n₁ : ℝ)) :
    (m : ℝ) + 1 ≤ (1 + (ε + ε ^ 2 * (1 - α)⁻¹) * (1 - 4 * α - β)⁻¹) * n := by
  have h1α : 0 < 1 - α := by norm_num at hα1; linarith
  have hden : 0 < 1 - 4 * α - β := by norm_num at hα1 hβ1; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hA_pos
  have hε0 : 0 ≤ ε := by by_contra hlt; push Not at hlt; nlinarith only [hge1, hn_pos, hlt]
  rcases eq_or_lt_of_le hn_sub_le with hm_eq | hn_le_m
  · have hm1 : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : m + 1 = n)
    have hnu : 0 ≤ (ε + ε ^ 2 * (1 - α)⁻¹) * (1 - 4 * α - β)⁻¹ := by positivity
    nlinarith
  · have hm_ge_n : n ≤ m := by omega
    obtain ⟨hB₁_min, hB₁_max⟩ := min_max_of_Icc hB₁_sub h0_mem hm_mem
    have hB₁_ne : B₁.Nonempty := ⟨0, h0_mem⟩
    have hproj_ge : (1 - 2 * α) * n ≤ (#(projZMod m A₁) : ℝ) := by
      set I_P : Finset ℤ := Finset.Ico 0 (#P : ℤ)
      set S₁ : Finset ℤ := (A₁ ∩ I_P).filter fun x ↦ x < (m : ℤ)
      have hS₁_sub : (S₁ : Set ℤ) ⊆ Finset.Ico 0 (0 + (m : ℤ)) := fun _ hx ↦ by
        rw [zero_add, Finset.mem_coe]
        exact Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2).1,
            (Finset.mem_filter.mp hx).2⟩
      have hproj_S₁ : (#S₁ : ℝ) ≤ (#(projZMod m A₁) : ℝ) := by
        rw [projZMod_def]
        exact_mod_cast (Finset.card_image_of_injOn
          ((injOn_zmod_Ico 0 m).mono hS₁_sub)).symm.trans_le
          (Finset.card_le_card (Finset.image_subset_image
            ((Finset.filter_subset _ _).trans Finset.inter_subset_left)))
      have htail_le : (#((A₁ ∩ I_P) \ S₁) : ℝ) ≤ α * n := by
        have hsub : (A₁ ∩ I_P) \ S₁ ⊆ Finset.Ico (m : ℤ) (#P : ℤ) := fun x hx ↦ by
          obtain ⟨hx_i, hxn⟩ := Finset.mem_sdiff.mp hx
          have hxI := (Finset.mem_Ico.mp (Finset.mem_inter.mp hx_i).2).2
          exact Finset.mem_Ico.mpr
            ⟨by by_contra hlt; exact hxn (Finset.mem_filter.mpr ⟨hx_i, by omega⟩), hxI⟩
        have := (Finset.card_le_card hsub).trans_eq (Int.card_Ico (m : ℤ) (#P : ℤ))
        by_cases hmP : m ≤ #P
        · have h1 : (#((A₁ ∩ I_P) \ S₁) : ℝ) + (m : ℝ) ≤ (#P : ℝ) := by
            exact_mod_cast (by omega : #((A₁ ∩ I_P) \ S₁) + m ≤ #P)
          have hP_le : (#P : ℝ) ≤ (1 + α) * n := hP_card ▸ Nat.floor_le (by positivity)
          have hm_ge : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_n
          linarith only [h1, hP_le, hm_ge]
        · rw [show #((A₁ ∩ I_P) \ S₁) = 0 by omega, Nat.cast_zero]; positivity
      have hcast : (#(A₁ \ I_P) : ℝ) + (#(A₁ ∩ I_P) : ℝ) = (n₁ : ℝ) := by
        rw [hn₁]; exact_mod_cast Finset.card_sdiff_add_card_inter A₁ I_P
      have hpart_r : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hpart
      have hS₁_eq : (#S₁ : ℝ) + (#((A₁ ∩ I_P) \ S₁) : ℝ) = (#(A₁ ∩ I_P) : ℝ) := by
        have hs := Finset.card_sdiff_add_card_eq_card
          (Finset.filter_subset (· < (m : ℤ)) (A₁ ∩ I_P))
        rw [add_comm] at hs; exact_mod_cast hs
      linarith only [hproj_S₁, htail_le, hcast, hpart_r, hsdiff, hS₁_eq]
    have h2proj_sub_m : (1 - 4 * α - β) * n₁ ≤ 2 * (#(projZMod m A₁) : ℝ) - m :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hn₁_le_n : (n₁ : ℝ) ≤ n) hden.le).trans
        (by linarith only [hproj_ge, hm_real])
    have hstr := strengthening_of_three_translates hB₁_ne (hn₁.symm.trans hB₁_card.symm)
      (by omega) hB₁_min hB₁_max
    rw [← hn₁, hB₁_card, ← two_mul] at hstr
    have hfrac_le : ((2 * (#(projZMod m A₁) : ℝ) - m) * ((m : ℝ) - (n₁ - 1)) - 1) /
        ((n₁ : ℝ) - 1) ≤ ε * (n₁ : ℝ) := (add_le_add_iff_left (2 * (n₁ : ℝ) - 1)).mp
      ((add_le_add le_rfl (le_max_right 0 _)).trans ((ge_iff_le.mp hstr).trans havg₁))
    have hn₁_sub1_pos : (0 : ℝ) < (n₁ : ℝ) - 1 :=
      by linarith only [show (2 : ℝ) ≤ n₁ by exact_mod_cast (by omega : 2 ≤ n₁)]
    have hmul1 : (2 * (#(projZMod m A₁) : ℝ) - m) * ((m : ℝ) + 1 - n₁) - 1 ≤ ε * n₁ * (n₁ - 1) :=
      by have := (div_le_iff₀ hn₁_sub1_pos).mp hfrac_le; linarith only [this]
    have hm1_sub_n₁ : (0 : ℝ) ≤ (m : ℝ) + 1 - n₁ :=
      by linarith only [show (n₁ : ℝ) ≤ (m : ℝ) + 1 by exact_mod_cast (by omega : n₁ ≤ m + 1)]
    have hmul2 : (1 - 4 * α - β) * n₁ * ((m : ℝ) + 1 - n₁) - 1 ≤ ε * n₁ * (n₁ - 1) := by
      have := mul_le_mul_of_nonneg_right h2proj_sub_m hm1_sub_n₁; linarith only [this, hmul1]
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 0 < n₁)
    have hinv_n₁ : (n₁ : ℝ)⁻¹ ≤ ε ^ 2 * (1 - α)⁻¹ * (n : ℝ) := by
      have h1n : (n : ℝ)⁻¹ ≤ ε ^ 2 * (n : ℝ) := by
        rw [inv_le_iff_one_le_mul₀ hn_pos]; nlinarith only [hge1]
      calc (n₁ : ℝ)⁻¹ ≤ ((1 - α) * n)⁻¹ := (inv_le_inv₀ hn₁_pos (mul_pos h1α hn_pos)).mpr hn₁_ge_α
        _ = (1 - α)⁻¹ * (n : ℝ)⁻¹ := by rw [mul_inv, mul_comm]
        _ ≤ ε ^ 2 * (1 - α)⁻¹ * n := by
          linarith [mul_le_mul_of_nonneg_left h1n (inv_nonneg.mpr h1α.le),
            show (1 - α)⁻¹ * (ε ^ 2 * n) = ε ^ 2 * (1 - α)⁻¹ * n by ring]
    have hdiv_step : (m : ℝ) + 1 - n₁ ≤ (1 - 4 * α - β)⁻¹ * (ε * (n₁ - 1) + (n₁ : ℝ)⁻¹) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hden, ← mul_le_mul_iff_right₀ hn₁_pos]
      have h1 : (ε * ((n₁ : ℝ) - 1) + (n₁ : ℝ)⁻¹) * n₁ = ε * n₁ * (n₁ - 1) + 1 := by
        field_simp [hn₁_pos.ne']
      linarith only [hmul2, h1, show ((m : ℝ) + 1 - n₁) * (1 - 4 * α - β) * n₁ =
        (1 - 4 * α - β) * n₁ * ((m : ℝ) + 1 - n₁) by ring]
    have hn₁_real : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁_le_n
    have hstep3 := mul_le_mul_of_nonneg_left (add_le_add
      (by nlinarith only [hn₁_real, hε0] : ε * ((n₁ : ℝ) - 1) ≤ ε * n) hinv_n₁)
      (inv_nonneg.mpr hden.le)
    have hrhs : (n : ℝ) + (1 - 4 * α - β)⁻¹ * (ε * n + ε ^ 2 * (1 - α)⁻¹ * n) =
        (1 + (ε + ε ^ 2 * (1 - α)⁻¹) * (1 - 4 * α - β)⁻¹) * n := by ring
    linarith [hdiv_step, hstep3, hn₁_real, hrhs]

/-! ### 5. Balanced tail bound, reflection symmetry, and Theorem 9 -/

private def reflA (m : ℕ) (x : ℤ) : ℤ := -(m : ℤ) - 1 - x
private def reflB (m : ℕ) (b : ℤ) : ℤ := (m : ℤ) - b
private def reflZ (z : ℤ) : ℤ := -1 - z

private lemma reflA_inj (m : ℕ) : Function.Injective (reflA m) :=
  fun _ _ h ↦ by dsimp [reflA] at h; omega
private lemma reflB_inj (m : ℕ) : Function.Injective (reflB m) :=
  fun _ _ h ↦ by dsimp [reflB] at h; omega
private lemma reflZ_inj : Function.Injective reflZ :=
  fun _ _ h ↦ by dsimp [reflZ] at h; omega

private lemma image_reflA_add_image_reflB (m : ℕ) (A S : Finset ℤ) :
    A.image (reflA m) + S.image (reflB m) = (A + S).image reflZ := by
  ext z; simp only [Finset.mem_add, Finset.mem_image, reflA, reflB, reflZ]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨a + s, ⟨a, ha, s, hs, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, s, hs, rfl⟩, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨s, hs, rfl⟩, by ring⟩

private lemma image_reflB_triple (m : ℕ) (b₂ : ℤ) :
    ({0, b₂, (m : ℤ)} : Finset ℤ).image (reflB m) = {0, reflB m b₂, (m : ℤ)} := by
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton, reflB]; omega

private lemma image_reflB_quad (m : ℕ) (b₂ b₃ : ℤ) :
    ({0, b₂, b₃, (m : ℤ)} : Finset ℤ).image (reflB m) =
      {0, reflB m b₂, reflB m b₃, (m : ℤ)} := by
  rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton, reflB]; omega

private lemma filter_image_eq {f : ℤ → ℤ} (A : Finset ℤ)
    (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ x, P (f x) ↔ Q x) :
    (A.image f).filter P = (A.filter Q).image f := by
  rw [Finset.filter_image]; congr 2; ext x; exact h x

private lemma k_le_alpha_n_plus_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < (2 : ℝ) ^ (-21 : ℤ))
    {m n₁ n k τ : ℕ} {A₁ P : Finset ℤ} {t : ℤ}
    (hn_nat : 2 ^ 21 ≤ n) (hn₁_card : n₁ = #A₁) (hn₁_ge_α : (1 - α) * n ≤ n₁)
    (hn_sub_le : n - 1 ≤ m) (hP_card : #P = Nat.floor ((1 + α) * n))
    (hsdiff : (#(A₁ \ Finset.Ico 0 (#P : ℤ)) : ℝ) ≤ α * n)
    (hτ : τ ≤ 1) (hτk : τ ≤ k)
    (hAr : #((t +ᵥ A₁).filter (0 ≤ ·)) = k) (hAl : #((t +ᵥ A₁).filter (· < -(m : ℤ))) = k - τ) :
    (k : ℝ) ≤ α * n + 1 ∧ (k : ℝ) ≤ (2 : ℝ) ^ (-10 : ℤ) * n₁ ∧ 2 * k - τ ≤ n₁ := by
  set I_P : Finset ℤ := Finset.Ico 0 (#P : ℤ); set A₁' : Finset ℤ := t +ᵥ A₁
  have hdisj : Disjoint (A₁'.filter (0 ≤ ·)) (A₁'.filter (· < -(m : ℤ))) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have h2k_le_n₁ : 2 * k - τ ≤ n₁ := by
    have hu := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset (0 ≤ ·) A₁') (Finset.filter_subset (· < -(m : ℤ)) A₁'))
    rw [Finset.card_union_of_disjoint hdisj, hAr, hAl, Finset.card_vadd_finset, ← hn₁_card] at hu
    omega
  have hk_bd : (k : ℝ) ≤ α * n + 1 := by
    have hτ_r : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ
    by_cases ht_ge : -(m : ℤ) ≤ t
    · have hsub : A₁'.filter (· < -(m : ℤ)) ⊆ t +ᵥ (A₁ \ I_P) := fun y hy ↦ by
        obtain ⟨hyA, hy_lt⟩ := Finset.mem_filter.mp hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hyA
        exact Finset.mem_vadd_finset.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, fun haI ↦ by
          have := (Finset.mem_Ico.mp haI).1; simp only [vadd_eq_add] at hy_lt; omega⟩, rfl⟩
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_vadd_finset _ _)
      have : (k : ℝ) ≤ (#(A₁ \ I_P) : ℝ) + τ :=
        by exact_mod_cast (by omega : k ≤ #(A₁ \ I_P) + τ)
      linarith
    · by_cases htP : t + (#P : ℤ) ≤ 0
      · have hsub : A₁'.filter (0 ≤ ·) ⊆ t +ᵥ (A₁ \ I_P) := fun y hy ↦ by
          obtain ⟨hyA, hy0⟩ := Finset.mem_filter.mp hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hyA
          exact Finset.mem_vadd_finset.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, fun haI ↦ by
            have := (Finset.mem_Ico.mp haI).2; simp only [vadd_eq_add] at hy0; omega⟩, rfl⟩
        have := (Finset.card_le_card hsub).trans_eq (Finset.card_vadd_finset _ _)
        have : (k : ℝ) ≤ (#(A₁ \ I_P) : ℝ) := by exact_mod_cast (by omega : k ≤ #(A₁ \ I_P))
        linarith
      · have hIco_sub : Finset.Ico (-(m : ℤ)) 0 ⊆ t +ᵥ I_P := fun x hx ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Ico.mp hx
          exact Finset.mem_vadd_finset.mpr
            ⟨x - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
        have hs := Finset.card_sdiff_add_card_eq_card hIco_sub
        rw [Finset.card_vadd_finset, Int.card_Ico, Int.card_Ico] at hs
        have hsub : (A₁'.filter (0 ≤ ·)) ∪ (A₁'.filter (· < -(m : ℤ))) ⊆
            (t +ᵥ (A₁ \ I_P)) ∪ ((t +ᵥ I_P) \ Finset.Ico (-(m : ℤ)) 0) := fun y hy ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp ((Finset.mem_union.mp hy).elim
            (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1))
          by_cases haI : a ∈ I_P
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_vadd_finset.mpr ⟨a, haI, rfl⟩, fun hmem ↦ ?_⟩)
            obtain ⟨_, _⟩ := Finset.mem_Ico.mp hmem
            rcases Finset.mem_union.mp hy with h1 | h2
            · have := (Finset.mem_filter.mp h1).2; omega
            · have := (Finset.mem_filter.mp h2).2; omega
          · exact Finset.mem_union_left _
              (Finset.mem_vadd_finset.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, haI⟩, rfl⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_union_of_disjoint hdisj, hAr, hAl, Finset.card_vadd_finset] at hc
        have : 2 * (k : ℝ) + m ≤ #(A₁ \ I_P) + #P + τ :=
          by exact_mod_cast (by omega : 2 * k + m ≤ #(A₁ \ I_P) + #P + τ)
        have : (#P : ℝ) ≤ (1 + α) * n := hP_card ▸ Nat.floor_le (by positivity)
        have : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ m + 1)
        linarith
  have hk_n₁ : (k : ℝ) ≤ (2 : ℝ) ^ (-10 : ℤ) * n₁ := by
    have hn_r : (2 : ℝ) ^ 21 ≤ (n : ℝ) := by exact_mod_cast hn_nat
    norm_num at hα1 ⊢
    have h1 : α * (n : ℝ) + 1 ≤ (1 / 2 ^ 20 : ℝ) * n := by nlinarith
    have hhalf : (1 / 2 : ℝ) * n ≤ n₁ := by nlinarith
    linarith
  exact ⟨hk_bd, hk_n₁, h2k_le_n₁⟩

private lemma choose_Yc_of_balanced {m n₁ k τ : ℕ} (hk : 2 ^ 9 ≤ k) (hτ : τ ≤ 1)
    (hn₁_nat : 2 ^ 20 ≤ n₁) (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (-10 : ℤ) * (n₁ : ℝ))
    (hn₁_sub : n₁ ≤ m + 1) {A₁' B₁' : Finset ℤ} (hB₁'_card : #B₁' = n₁)
    (hB₁'_sub : B₁' ⊆ Finset.Icc 0 (m : ℤ)) (h0 : (0 : ℤ) ∈ B₁') (hm : (m : ℤ) ∈ B₁')
    (hAc_card : #(A₁'.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) = n₁ - (2 * k - τ)) :
    ∃ b₂ ∈ B₁', ∃ Yc : Finset ℤ,
      Yc ⊆ (A₁'.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) + ({0, b₂, (m : ℤ)} : Finset ℤ) ∧
      Yc ⊆ Finset.Ico (-(m : ℤ)) (m : ℤ) ∧
      2 * (n₁ : ℝ) - 1 - (2 * (k : ℝ) - (τ : ℝ)) -
        ((2 * k - τ - 1 : ℕ) : ℝ) ^ 2 / ((n₁ : ℝ) - 1) ≤ (#Yc : ℝ) ∧
      2 * k - τ - 1 ≤ #(Finset.Ico (-(m : ℤ)) (m : ℤ) \ Yc) := by
  set A_c : Finset ℤ := A₁'.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0
  have h2k_le : 2 * k ≤ n₁ := by
    norm_num at hk_le; exact_mod_cast (by linarith : (2 * k : ℝ) ≤ n₁)
  obtain ⟨hmin, hmax⟩ := min_max_of_Icc hB₁'_sub h0 hm
  have hB₁'_ne : B₁'.Nonempty := ⟨0, h0⟩; have hm_pos : 0 < m := by omega
  have hproj_Ac : #(projZMod m A_c) = #A_c := by
    rw [projZMod_def]
    refine Finset.card_image_of_injOn ((injOn_zmod_Ico (-(m : ℤ)) m).mono fun _ hx ↦ ?_)
    rw [neg_add_cancel, Finset.mem_coe, Finset.mem_Ico]
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have htech := technical_three_translates_Z A_c hB₁'_ne (by omega : 2 ≤ #B₁') hmin hmax
  rw [hproj_Ac, hB₁'_card] at htech
  have hn₁_sub1_pos : (0 : ℝ) < (n₁ : ℝ) - 1 :=
    by linarith [show (2 : ℝ) ≤ n₁ by exact_mod_cast (by omega : 2 ≤ n₁)]
  have h2kt_sum : ((2 * k - τ - 1 : ℕ) : ℝ) + (τ : ℝ) + 1 = 2 * (k : ℝ) :=
    by exact_mod_cast (by omega : (2 * k - τ - 1) + τ + 1 = 2 * k)
  have hAc_sum : (#A_c : ℝ) + 2 * (k : ℝ) = (n₁ : ℝ) + (τ : ℝ) :=
    by exact_mod_cast (by omega : #A_c + 2 * k = n₁ + τ)
  have hdiff_cast : (n₁ : ℝ) - 1 - (#A_c : ℝ) = ((2 * k - τ - 1 : ℕ) : ℝ) := by linarith
  rw [max_eq_right (hdiff_cast ▸ div_nonneg (Nat.cast_nonneg _) hn₁_sub1_pos.le)] at htech
  set M : ℝ := (#A_c : ℝ) + (#A_c : ℝ) + (#A_c : ℝ) * (((2 * k - τ - 1 : ℕ) : ℝ) / ((n₁ : ℝ) - 1))
  have hE_ne : (B₁'.erase (m : ℤ)).Nonempty := ⟨0, Finset.mem_erase.mpr ⟨by omega, h0⟩⟩
  have havg : M ≤ (#(B₁'.erase (m : ℤ)) : ℝ)⁻¹ *
      ∑ b ∈ B₁'.erase (m : ℤ), (#(A_c + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) :=
    by dsimp only [M]; rw [← hdiff_cast]; exact htech.le
  obtain ⟨b₂, hb₂E, hb₂_ge⟩ := exists_mem_ge_of_inv_mul_sum_ge hE_ne _ havg
  obtain ⟨Yc, hYc_sub, hYc_card⟩ := Finset.exists_subset_card_eq
    (s := A_c + ({0, b₂, (m : ℤ)} : Finset ℤ)) (Nat.ceil_le.mpr hb₂_ge)
  have hsum_sub_Ico : A_c + ({0, b₂, (m : ℤ)} : Finset ℤ) ⊆ Finset.Ico (-(m : ℤ)) (m : ℤ) := by
    intro z hz; obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_add.mp hz
    have ha_c := (Finset.mem_filter.mp ha).2
    have hb₂_Icc := Finset.mem_Icc.mp (hB₁'_sub (Finset.erase_subset _ _ hb₂E))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hM_id : M = 2 * (n₁ : ℝ) - 1 - (2 * (k : ℝ) - (τ : ℝ)) -
      ((2 * k - τ - 1 : ℕ) : ℝ) ^ 2 / ((n₁ : ℝ) - 1) := by
    dsimp only [M]
    rw [show (#A_c : ℝ) = (n₁ : ℝ) - (2 * (k : ℝ) - (τ : ℝ)) by linarith,
      show ((2 * k - τ - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - (τ : ℝ) - 1 by linarith]
    field_simp [hn₁_sub1_pos.ne']; ring
  have hY_card : 2 * k - τ - 1 ≤ #(Finset.Ico (-(m : ℤ)) (m : ℤ) \ Yc) := by
    have hs := Finset.card_sdiff_add_card_eq_card (hYc_sub.trans hsum_sub_Ico)
    have hceil_le : Nat.ceil M ≤ 2 * m - (2 * k - τ - 1) := Nat.ceil_le.mpr (by
      have : ((2 * m - (2 * k - τ - 1) : ℕ) : ℝ) + 2 * k = 2 * m + τ + 1 :=
        by exact_mod_cast (by omega : (2 * m - (2 * k - τ - 1)) + 2 * k = 2 * m + τ + 1)
      have : (n₁ : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hn₁_sub
      rw [hM_id]; linarith [div_nonneg (sq_nonneg ((2 * k - τ - 1 : ℕ) : ℝ)) hn₁_sub1_pos.le])
    rw [Int.card_Ico] at hs; omega
  exact ⟨b₂, Finset.erase_subset _ _ hb₂E, Yc, hYc_sub, hYc_sub.trans hsum_sub_Ico,
    (by rw [← hM_id, hYc_card]; exact Nat.le_ceil M), hY_card⟩

private lemma k_le_of_oriented_case {β ε : ℝ} {m n₁ k τ k_l k_r : ℕ}
    (hk : 2 ^ 9 ≤ k) (hτk : τ ≤ k) (hn₁_nat : 2 ^ 20 ≤ n₁)
    (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (-10 : ℤ) * (n₁ : ℝ))
    (hk_ge : (2 : ℝ) ^ 10 * (β + ε) * (n₁ : ℝ) ≤ (k : ℝ)) (h4k_le_m : 4 * k ≤ m)
    (hm_sub_n₁ : (m : ℝ) - (n₁ : ℝ) ≤ 4 * (β + ε) * (n₁ : ℝ))
    {A₁' B₁' Yc' : Finset ℤ} {b₂' : ℤ}
    (hB₁'_miss : (#((Finset.Ico 0 (m : ℤ)) \ B₁') : ℝ) ≤ 4 * (β + ε) * (n₁ : ℝ))
    (hAl_card : #(A₁'.filter (· < -(m : ℤ))) = k_l) (hAr_card : #(A₁'.filter (0 ≤ ·)) = k_r)
    (hAc_card : #(A₁'.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) = n₁ - (2 * k - τ))
    (hkl_kr : k_l + k_r = 2 * k - τ)
    (h4_A₁' : ∀ b₂ ∈ B₁', ∀ b₃ ∈ B₁',
      (#(A₁' + ({0, b₂, b₃, (m : ℤ)} : Finset ℤ)) : ℝ) ≤ 2 * (n₁ : ℝ) - 1 + 8 * ε * (n₁ : ℝ))
    (hb₂' : b₂' ∈ B₁')
    (hYc'_sub_sum : Yc' ⊆ (A₁'.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) +
      ({0, b₂', (m : ℤ)} : Finset ℤ))
    (hYc'_sub_Ico : Yc' ⊆ Finset.Ico (-(m : ℤ)) (m : ℤ))
    (hYc'_ge : 2 * (n₁ : ℝ) - 1 - (2 * (k : ℝ) - (τ : ℝ)) -
      ((2 * k - τ - 1 : ℕ) : ℝ) ^ 2 / ((n₁ : ℝ) - 1) ≤ (#Yc' : ℝ))
    (hcase : (((#(Finset.Ico (-(m : ℤ)) 0 \ Yc') : ℝ) ≥ (k : ℝ) - 1 ∧
        (#(A₁'.filter fun x ↦ -(m : ℤ) - (k : ℤ) ≤ x ∧ x < -(m : ℤ)) : ℝ) ≥ (k : ℝ) / 2)) ∨
      ((#(A₁'.filter fun x ↦ -(m : ℤ) - (k : ℤ) ≤ x ∧ x < -(m : ℤ)) : ℝ) ≤ (k : ℝ) / 2 ∧
        (#(A₁'.filter fun x ↦ x < -(m : ℤ) - (k : ℤ)) : ℝ) ≥ (k : ℝ) / 4)) :
    (k : ℝ) ≤ 2 ^ 9 * ε * (n₁ : ℝ) := by
  have hmiss_bd : 4 * (β + ε) * (n₁ : ℝ) ≤ (k : ℝ) / 256 := by linarith
  have hk_real : (2 : ℝ) ^ 9 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : 2 * k ≤ n₁ := by
    norm_num at hk_le; exact_mod_cast (by linarith : (2 * k : ℝ) ≤ n₁)
  set A_l' : Finset ℤ := A₁'.filter (· < -(m : ℤ))
  set A_r' : Finset ℤ := A₁'.filter (0 ≤ ·); set mA_r' : Finset ℤ := (m : ℤ) +ᵥ A_r'
  have hhit : ∃ b₃ ∈ B₁', ∃ Z_hit : Finset ℤ, Z_hit ⊆ b₃ +ᵥ A₁' ∧
      (k : ℝ) / 32 ≤ (#Z_hit : ℝ) ∧
      Disjoint Z_hit A_l' ∧ Disjoint Z_hit mA_r' ∧ Disjoint Z_hit Yc' := by
    rcases hcase with ⟨hZ_card, hmid_ge⟩ | ⟨hmid_le, hleft_ge⟩
    · set Z : Finset ℤ := Finset.Ico (-(m : ℤ)) 0 \ Yc'
      have hB₁'_4k : (#((Finset.Ico 0 (4 * (k : ℤ))) \ B₁') : ℝ) ≤ (k : ℝ) / 4 := by
        have hsub : #((Finset.Ico 0 (4 * (k : ℤ))) \ B₁') ≤ #((Finset.Ico 0 (m : ℤ)) \ B₁') :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff
            (Finset.Ico_subset_Ico_right (by omega)) Finset.Subset.rfl)
        exact (Nat.cast_le.mpr hsub).trans (by linarith)
      have hA₁'_dense : ∀ x ∈ Finset.Ico (-(m : ℤ)) 0,
          (#((Finset.Ioc (x - 4 * (k : ℤ)) x) \ A₁') : ℝ) ≤ 7 * (k : ℝ) / 2 := fun x hx ↦ by
        obtain ⟨hxm, hx0⟩ := Finset.mem_Ico.mp hx
        by_cases hx3k : -(m : ℤ) + 3 * (k : ℤ) ≤ x
        · have hsub : Finset.Ioc (x - 4 * (k : ℤ)) x \ A₁' ⊆
              Finset.Ioc (x - 4 * (k : ℤ)) (x - 3 * (k : ℤ)) ∪
                (Finset.Ico (-(m : ℤ)) 0 \ A₁') := fun y hy ↦ by
            obtain ⟨hyI, hyA⟩ := Finset.mem_sdiff.mp hy; obtain ⟨hyl, _⟩ := Finset.mem_Ioc.mp hyI
            by_cases h : y ≤ x - 3 * (k : ℤ)
            exacts [Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hyl, h⟩),
              Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hyA⟩)]
          have : #(Finset.Ioc (x - 4 * (k : ℤ)) (x - 3 * (k : ℤ))) = k :=
            by rw [Int.card_Ioc]; omega
          have hs := Finset.card_sdiff_add_card_inter (Finset.Ico (-(m : ℤ)) 0) A₁'
          have hI2 : Finset.Ico (-(m : ℤ)) 0 ∩ A₁' =
              A₁'.filter fun y ↦ -(m : ℤ) ≤ y ∧ y < 0 := by
            ext y; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_Ico]; tauto
          rw [Int.card_Ico, hI2, hAc_card] at hs
          have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have : (#(Finset.Ioc (x - 4 * (k : ℤ)) x \ A₁') : ℝ) + n₁ ≤ m + 3 * k := by
            exact_mod_cast (by omega : #(Finset.Ioc (x - 4 * (k : ℤ)) x \ A₁') + n₁ ≤ m + 3 * k)
          linarith
        · set W : Finset ℤ := A₁'.filter fun y ↦ -(m : ℤ) - (k : ℤ) ≤ y ∧ y < -(m : ℤ)
          have := Finset.card_le_card (fun y hy ↦ by
            have := (Finset.mem_filter.mp hy).2
            exact Finset.mem_inter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
              (Finset.mem_filter.mp hy).1⟩ : W ⊆ Finset.Ioc (x - 4 * (k : ℤ)) x ∩ A₁')
          have := Finset.card_sdiff_add_card_inter (Finset.Ioc (x - 4 * (k : ℤ)) x) A₁'
          rw [Int.card_Ioc] at this
          have : (#(Finset.Ioc (x - 4 * (k : ℤ)) x \ A₁') : ℝ) + #W ≤ 4 * k := by
            exact_mod_cast (by omega : #(Finset.Ioc (x - 4 * (k : ℤ)) x \ A₁') + #W ≤ 4 * k)
          linarith
      obtain ⟨_, ⟨b₃, hb₃, hb₃_ge⟩⟩ := technicalStability_claimA hk hB₁'_4k
        Finset.sdiff_subset (by linarith : (k : ℝ) / 2 ≤ #Z) hA₁'_dense
      refine ⟨b₃, hb₃, (b₃ +ᵥ A₁') ∩ Z, Finset.inter_subset_left, hb₃_ge,
        Finset.disjoint_left.mpr fun y hZ hAl ↦ by
          have := Finset.mem_Ico.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hZ).2).1
          have := (Finset.mem_filter.mp hAl).2; omega,
        Finset.disjoint_left.mpr fun y hZ hAr ↦ by
          have hy1 := Finset.mem_Ico.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hZ).2).1
          obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hAr
          have := (Finset.mem_filter.mp ha).2; simp only [vadd_eq_add] at hy1; omega,
        Finset.disjoint_left.mpr fun y hZ hYc ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hZ).2).2 hYc⟩
    · have hB₁'_k : (#((Finset.Ico 0 (k : ℤ)) \ B₁') : ℝ) ≤ (k : ℝ) / 8 := by
        have hsub : #((Finset.Ico 0 (k : ℤ)) \ B₁') ≤ #((Finset.Ico 0 (m : ℤ)) \ B₁') :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff
            (Finset.Ico_subset_Ico_right (by omega)) Finset.Subset.rfl)
        exact (Nat.cast_le.mpr hsub).trans (by linarith)
      obtain ⟨_, ⟨b₃, hb₃, hb₃_ge⟩⟩ := technicalStability_claimB hk hmid_le hleft_ge hB₁'_k
      refine ⟨b₃, hb₃, (b₃ +ᵥ A₁').filter fun y ↦ y < -(m : ℤ) ∧ y ∉ A₁',
        Finset.filter_subset _ _, hb₃_ge,
        Finset.disjoint_left.mpr fun y hZ hAl ↦
          (Finset.mem_filter.mp hZ).2.2 (Finset.mem_filter.mp hAl).1,
        Finset.disjoint_left.mpr fun y hZ hAr ↦ by
          have hy1 := (Finset.mem_filter.mp hZ).2.1
          obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hAr
          have := (Finset.mem_filter.mp ha).2; simp only [vadd_eq_add] at hy1; omega,
        Finset.disjoint_left.mpr fun y hZ hYc ↦ by
          have := (Finset.mem_filter.mp hZ).2.1
          have := (Finset.mem_Ico.mp (hYc'_sub_Ico hYc)).1; omega⟩
  obtain ⟨b₃, hb₃, Z_hit, hZ_sub, hZ_ge, hdisj_Z_Al, hdisj_Z_Ar, hdisj_Z_Yc⟩ := hhit
  have hsum_sub : A_l' ∪ mA_r' ∪ Yc' ∪ Z_hit ⊆ A₁' + ({0, b₂', b₃, (m : ℤ)} : Finset ℤ) := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
    · exact fun a ha ↦ Finset.mem_add.mpr
        ⟨a, (Finset.mem_filter.mp ha).1, 0, Finset.mem_insert_self _ _, by ring⟩
    · intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hx
      exact Finset.mem_add.mpr ⟨a, (Finset.mem_filter.mp ha).1, (m : ℤ),
        by simp, by simp [vadd_eq_add, add_comm]⟩
    · exact hYc'_sub_sum.trans (Finset.add_subset_add (Finset.filter_subset _ _) fun _ hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)
    · intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp (hZ_sub hx)
      exact Finset.mem_add.mpr ⟨a, ha, b₃, by simp, by simp [vadd_eq_add, add_comm]⟩
  have hdisj_Al_Ar : Disjoint A_l' mA_r' := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp h2
    have := (Finset.mem_filter.mp ha).2; simp only [vadd_eq_add] at *; omega
  have hdisj_Al_Yc : Disjoint A_l' Yc' := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_Ico.mp (hYc'_sub_Ico h2)).1; omega
  have hdisj_Ar_Yc : Disjoint mA_r' Yc' := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp h1; have := (Finset.mem_filter.mp ha).2
    have h2' := (Finset.mem_Ico.mp (hYc'_sub_Ico h2)).2; simp only [vadd_eq_add] at h2'; omega
  have hcard_union : #A_l' + #mA_r' + #Yc' + #Z_hit ≤
      #(A₁' + ({0, b₂', b₃, (m : ℤ)} : Finset ℤ)) := by
    have h1 := Finset.disjoint_union_left.mpr ⟨hdisj_Al_Yc, hdisj_Ar_Yc⟩
    have h2 := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj_Z_Al.symm, hdisj_Z_Ar.symm⟩, hdisj_Z_Yc.symm⟩
    simpa only [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
      Finset.card_union_of_disjoint hdisj_Al_Ar] using Finset.card_le_card hsum_sub
  have htail_real : (#A_l' : ℝ) + (#mA_r' : ℝ) = 2 * (k : ℝ) - (τ : ℝ) := by
    rw [hAl_card, Finset.card_vadd_finset, hAr_card]
    have : (k_l : ℝ) + k_r + τ = 2 * k := by exact_mod_cast (by omega : k_l + k_r + τ = 2 * k)
    linarith
  have herr_le : ((2 * k - τ - 1 : ℕ) : ℝ) ^ 2 / ((n₁ : ℝ) - 1) ≤ (k : ℝ) / 64 := by
    have hn₁s : (0 : ℝ) < (n₁ : ℝ) - 1 :=
      by linarith [show (2 : ℝ) ≤ n₁ by exact_mod_cast (by omega : 2 ≤ n₁)]
    rw [div_le_iff₀ hn₁s]
    have h2kt : ((2 * k - τ - 1 : ℕ) : ℝ) ≤ 2 * k :=
      by exact_mod_cast (by omega : 2 * k - τ - 1 ≤ 2 * k)
    have hsq : ((2 * k - τ - 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
    norm_num at hk_le; nlinarith
  have h4bd := h4_A₁' b₂' hb₂' b₃ hb₃
  have hreal_union : (#A_l' : ℝ) + (#mA_r' : ℝ) + (#Yc' : ℝ) + (#Z_hit : ℝ) ≤
      (#(A₁' + ({0, b₂', b₃, (m : ℤ)} : Finset ℤ)) : ℝ) := by exact_mod_cast hcard_union
  linarith

private lemma refl_k_le_of_oriented_case {β ε : ℝ} {m n₁ k τ : ℕ}
    (hk : 2 ^ 9 ≤ k) (hτk : τ ≤ k) (hn₁_nat : 2 ^ 20 ≤ n₁)
    (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (-10 : ℤ) * (n₁ : ℝ))
    (hk_ge : (2 : ℝ) ^ 10 * (β + ε) * (n₁ : ℝ) ≤ (k : ℝ)) (h4k_le_m : 4 * k ≤ m)
    (hm_sub_n₁ : (m : ℝ) - (n₁ : ℝ) ≤ 4 * (β + ε) * (n₁ : ℝ))
    {A₁' B₁ Yc : Finset ℤ} {b₂ : ℤ} (h0_mem : (0 : ℤ) ∈ B₁) (hm_mem : (m : ℤ) ∈ B₁)
    (hB₁_miss : (#((Finset.Ico 0 (m : ℤ)) \ B₁) : ℝ) ≤ 4 * (β + ε) * (n₁ : ℝ))
    (hAl : #(A₁'.filter (· < -(m : ℤ))) = k - τ) (hAr : #(A₁'.filter (0 ≤ ·)) = k)
    (hAc : #(A₁'.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) = n₁ - (2 * k - τ))
    (h4_A₁' : ∀ u ∈ B₁, ∀ v ∈ B₁,
      (#(A₁' + ({0, u, v, (m : ℤ)} : Finset ℤ)) : ℝ) ≤ 2 * (n₁ : ℝ) - 1 + 8 * ε * (n₁ : ℝ))
    (hb₂ : b₂ ∈ B₁)
    (hYc_sum : Yc ⊆ (A₁'.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) + ({0, b₂, (m : ℤ)} : Finset ℤ))
    (hYc_Ico : Yc ⊆ Finset.Ico (-(m : ℤ)) (m : ℤ))
    (hYc_ge : 2 * (n₁ : ℝ) - 1 - (2 * (k : ℝ) - (τ : ℝ)) -
      ((2 * k - τ - 1 : ℕ) : ℝ) ^ 2 / ((n₁ : ℝ) - 1) ≤ (#Yc : ℝ))
    (hcase_ref : (((#(Finset.Ico 0 (m : ℤ) \ Yc) : ℝ) ≥ (k : ℝ) - 1 ∧
        (#(A₁'.filter fun x ↦ 0 ≤ x ∧ x < (k : ℤ)) : ℝ) ≥ (k : ℝ) / 2)) ∨
      ((#(A₁'.filter fun x ↦ 0 ≤ x ∧ x < (k : ℤ)) : ℝ) ≤ (k : ℝ) / 2)) :
    (k : ℝ) ≤ 2 ^ 9 * ε * (n₁ : ℝ) := by
  set A₁'_ref := A₁'.image (reflA m); set B₁_ref := B₁.image (reflB m)
  set Yc_ref := Yc.image reflZ; set b₂_ref := reflB m b₂
  have hAl_ref : #(A₁'_ref.filter (· < -(m : ℤ))) = k := by
    rw [filter_image_eq A₁' _ (fun x : ℤ ↦ 0 ≤ x) (fun x ↦ by dsimp [reflA]; omega),
      Finset.card_image_of_injective _ (reflA_inj m), hAr]
  have hAr_ref : #(A₁'_ref.filter (0 ≤ ·)) = k - τ := by
    rw [filter_image_eq A₁' _ (· < -(m : ℤ)) (fun x ↦ by dsimp [reflA]; omega),
      Finset.card_image_of_injective _ (reflA_inj m), hAl]
  have hAc_ref_eq : A₁'_ref.filter (fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) =
      (A₁'.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0).image (reflA m) :=
    filter_image_eq A₁' _ _ fun x ↦ by dsimp [reflA]; omega
  have hAc_ref : #(A₁'_ref.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) = n₁ - (2 * k - τ) := by
    rw [hAc_ref_eq, Finset.card_image_of_injective _ (reflA_inj m), hAc]
  have hB₁_miss_ref : (#((Finset.Ico 0 (m : ℤ)) \ B₁_ref) : ℝ) ≤ 4 * (β + ε) * (n₁ : ℝ) := by
    have heq : Finset.Ico 0 (m : ℤ) \ B₁_ref = (Finset.Ico 0 (m : ℤ) \ B₁).image (reflB m) := by
      ext y; simp only [B₁_ref, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_image, reflB]
      constructor
      · rintro ⟨⟨hy0, hym⟩, hyB⟩
        have : y ≠ 0 := by rintro rfl; exact hyB ⟨(m : ℤ), hm_mem, by omega⟩
        exact ⟨(m : ℤ) - y, ⟨⟨by omega, by omega⟩, fun hxB ↦ hyB ⟨_, hxB, by omega⟩⟩, by omega⟩
      · rintro ⟨x, ⟨⟨hx0, hxm⟩, hxB⟩, rfl⟩
        have : x ≠ 0 := by rintro rfl; exact hxB h0_mem
        exact ⟨⟨by omega, by omega⟩, fun ⟨b, hb, hbx⟩ ↦ hxB (by convert hb using 1; omega)⟩
    rwa [heq, Finset.card_image_of_injective _ (reflB_inj m)]
  have h4_ref : ∀ u ∈ B₁_ref, ∀ v ∈ B₁_ref,
      (#(A₁'_ref + ({0, u, v, (m : ℤ)} : Finset ℤ)) : ℝ) ≤
        2 * (n₁ : ℝ) - 1 + 8 * ε * (n₁ : ℝ) := by
    intro u hu v hv; obtain ⟨bu, hbu, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨bv, hbv, rfl⟩ := Finset.mem_image.mp hv
    rw [← image_reflB_quad, image_reflA_add_image_reflB,
      Finset.card_image_of_injective _ reflZ_inj]; exact h4_A₁' bu hbu bv hbv
  have hYc_ref_sum : Yc_ref ⊆
      (A₁'_ref.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) + ({0, b₂_ref, (m : ℤ)} : Finset ℤ) := by
    rw [hAc_ref_eq, ← image_reflB_triple, image_reflA_add_image_reflB]
    exact Finset.image_subset_image hYc_sum
  have hYc_ref_Ico : Yc_ref ⊆ Finset.Ico (-(m : ℤ)) (m : ℤ) := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; have := Finset.mem_Ico.mp (hYc_Ico hy)
    dsimp [reflZ]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hYc_card' : (#Yc_ref : ℝ) = (#Yc : ℝ) :=
    by exact_mod_cast Finset.card_image_of_injective _ reflZ_inj
  have hmid_eq : A₁'_ref.filter (fun x ↦ -(m : ℤ) - (k : ℤ) ≤ x ∧ x < -(m : ℤ)) =
      (A₁'.filter fun x ↦ 0 ≤ x ∧ x < (k : ℤ)).image (reflA m) :=
    filter_image_eq A₁' _ _ fun x ↦ by dsimp [reflA]; omega
  have hcase : (((#(Finset.Ico (-(m : ℤ)) 0 \ Yc_ref) : ℝ) ≥ (k : ℝ) - 1 ∧
        (#(A₁'_ref.filter fun x ↦ -(m : ℤ) - (k : ℤ) ≤ x ∧ x < -(m : ℤ)) : ℝ) ≥ (k : ℝ) / 2)) ∨
      ((#(A₁'_ref.filter fun x ↦ -(m : ℤ) - (k : ℤ) ≤ x ∧ x < -(m : ℤ)) : ℝ) ≤ (k : ℝ) / 2 ∧
        (#(A₁'_ref.filter fun x ↦ x < -(m : ℤ) - (k : ℤ)) : ℝ) ≥ (k : ℝ) / 4) := by
    rcases hcase_ref with ⟨hrightY, hMr_ge⟩ | hMr_le
    · refine Or.inl ⟨?_, by rwa [hmid_eq, Finset.card_image_of_injective _ (reflA_inj m)]⟩
      have heq : Finset.Ico (-(m : ℤ)) 0 \ Yc_ref =
          (Finset.Ico 0 (m : ℤ) \ Yc).image reflZ := by
        ext z; simp only [Yc_ref, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_image, reflZ]
        constructor
        · rintro ⟨⟨hzm, hz0⟩, hzY⟩
          exact ⟨-1 - z, ⟨⟨by omega, by omega⟩, fun hy ↦ hzY ⟨-1 - z, hy, by omega⟩⟩, by omega⟩
        · rintro ⟨y, ⟨⟨hy0, hym⟩, hyY⟩, rfl⟩
          exact ⟨⟨by omega, by omega⟩, fun ⟨w, hw, hwy⟩ ↦ hyY (by convert hw using 1; omega)⟩
      rwa [heq, Finset.card_image_of_injective _ reflZ_inj]
    · refine Or.inr ⟨by rwa [hmid_eq, Finset.card_image_of_injective _ (reflA_inj m)], ?_⟩
      have hsplit := card_filter_split A₁' (0 ≤ ·) (fun x ↦ 0 ≤ x ∧ x < (k : ℤ))
        (fun x ↦ (k : ℤ) ≤ x) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
      rw [hAr] at hsplit
      have hc : (k : ℝ) = (#(A₁'.filter fun x ↦ 0 ≤ x ∧ x < (k : ℤ)) : ℝ) +
          (#(A₁'.filter fun x ↦ (k : ℤ) ≤ x) : ℝ) := by exact_mod_cast hsplit
      rw [filter_image_eq A₁' (· < -(m : ℤ) - (k : ℤ)) (fun x : ℤ ↦ (k : ℤ) ≤ x)
          (fun x ↦ by dsimp [reflA]; omega), Finset.card_image_of_injective _ (reflA_inj m)]
      linarith
  exact k_le_of_oriented_case hk hτk hn₁_nat hk_le hk_ge h4k_le_m hm_sub_n₁ hB₁_miss_ref
    hAl_ref hAr_ref hAc_ref (by omega) h4_ref (Finset.mem_image_of_mem _ hb₂) hYc_ref_sum
    hYc_ref_Ico (hYc_card' ▸ hYc_ge) hcase

private lemma build_P_sdiff_bound {α β ε : ℝ} (hα0 : 0 < α) (hα1 : α < (2 : ℝ) ^ (-21 : ℤ))
    (hβ0 : 0 < β) (hε0 : 0 < ε) (hε1 : ε < (2 : ℝ) ^ (-21 : ℤ))
    {m n₁ n₂ n : ℕ} {P A₁ B₁ : Finset ℤ}
    (hn_nat : 2 ^ 21 ≤ n) (hge1 : 1 ≤ ε * (n : ℝ)) (hP_card : #P = Nat.floor ((1 + α) * n))
    (hn_sub_le : n - 1 ≤ m) (hm_real : (m : ℝ) + 1 ≤ (1 + β) * n)
    (hn₁_nat : 2 ^ 20 ≤ n₁) (hn₁_card : n₁ = #A₁)
    (hn₁_ge_α : (1 - α) * n ≤ n₁) (hn₁_ge_2ε : (1 - 2 * ε) * n ≤ n₁) (hn₁_le_n : n₁ ≤ n)
    (hsdiff : (#(A₁ \ Finset.Ico 0 (#P : ℤ)) : ℝ) + (n₂ : ℝ) ≤ α * n) (hpart : n₁ + n₂ = n)
    (hB₁_card : #B₁ = n₁) (hB₁_sub : B₁ ⊆ Finset.Icc 0 (m : ℤ))
    (h0_mem : (0 : ℤ) ∈ B₁) (hm_mem : (m : ℤ) ∈ B₁)
    (hB₁_miss : (#((Finset.Ico 0 (m : ℤ)) \ B₁) : ℝ) ≤ β * n + n₂)
    (hn₂_le_2ε : (n₂ : ℝ) ≤ 2 * ε * n)
    (h4_A₁ : ∀ b₂ ∈ B₁, ∀ b₃ ∈ B₁,
      (#(A₁ + ({0, b₂, b₃, (m : ℤ)} : Finset ℤ)) : ℝ) ≤ 2 * (n₁ : ℝ) - 1 + 8 * ε * (n₁ : ℝ)) :
    ∃ t : ℤ, (#(A₁ \ ((-t) +ᵥ Finset.Ico (-(m : ℤ)) 0)) : ℝ) + (n₂ : ℝ) ≤
      (2 : ℝ) ^ 15 * (ε + β) * n := by
  obtain ⟨t, k, τ, hτ, hτk, hAr, hAl, hAc⟩ := Finset.exists_vadd_card_tails_balanced A₁ m
  rw [← hn₁_card] at hAc; set A₁' : Finset ℤ := t +ᵥ A₁
  have hsdiff_A₁ : (#(A₁ \ Finset.Ico 0 (#P : ℤ)) : ℝ) ≤ α * n :=
    by linarith [show (0 : ℝ) ≤ n₂ from Nat.cast_nonneg _]
  obtain ⟨_, hk_le_n₁, _⟩ := k_le_alpha_n_plus_one hα0 hα1 hn_nat hn₁_card hn₁_ge_α hn_sub_le
    hP_card hsdiff_A₁ hτ hτk hAr hAl
  have hA₁'_sdiff : #(A₁ \ ((-t) +ᵥ Finset.Ico (-(m : ℤ)) 0)) = k + (k - τ) := by
    have heq : A₁' \ Finset.Ico (-(m : ℤ)) 0 = A₁'.filter fun x ↦ 0 ≤ x ∨ x < -(m : ℤ) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter]
      by_cases hx : x ∈ A₁' <;> simp [hx]; omega
    rw [← Finset.card_vadd_finset t, ← vadd_sdiff_vadd, vadd_neg_vadd, heq,
      card_filter_split A₁' _ (0 ≤ ·) (· < -(m : ℤ)) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ by omega),
      hAr, hAl]
  have hk_bound_fin : (k : ℝ) ≤ (2 : ℝ) ^ 10 * (β + ε) * (n₁ : ℝ) ∨
      (k : ℝ) ≤ 2 ^ 9 * ε * (n₁ : ℝ) := by
    by_cases hk_small : (k : ℝ) < (2 : ℝ) ^ 10 * (β + ε) * (n₁ : ℝ)
    · exact Or.inl hk_small.le
    · right
      have hk_ge : (2 : ℝ) ^ 10 * (β + ε) * (n₁ : ℝ) ≤ (k : ℝ) := le_of_not_gt hk_small
      have h_n_le_2n₁ : (n : ℝ) ≤ 2 * (n₁ : ℝ) := by
        norm_num at hε1; nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      have hk_2_9 : 2 ^ 9 ≤ k := by
        have : 1 ≤ 2 * ε * (n₁ : ℝ) := by nlinarith
        exact_mod_cast (by nlinarith : (2 : ℝ) ^ 9 ≤ (k : ℝ))
      have hn₁_real : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁_le_n
      have h4k_le_m : 4 * k ≤ m := by
        have h1 : 4 * (k : ℝ) ≤ 4 * (2 : ℝ) ^ (-10 : ℤ) * (n₁ : ℝ) := by linarith only [hk_le_n₁]
        have h3 : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ m + 1)
        have h4 : (2 : ℝ) ^ 20 ≤ (n₁ : ℝ) := by exact_mod_cast hn₁_nat
        exact_mod_cast (by norm_num at h1; linarith only [h1, hn₁_real, h3, h4] : 4 * (k : ℝ) ≤ m)
      have hβn : β * (n : ℝ) ≤ β * (2 * (n₁ : ℝ)) := mul_le_mul_of_nonneg_left h_n_le_2n₁ hβ0.le
      have hpart_r : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hpart
      have hm_sub_n₁ : (m : ℝ) - (n₁ : ℝ) ≤ 4 * (β + ε) * (n₁ : ℝ) := by nlinarith
      have hB₁_miss_n₁ : (#((Finset.Ico 0 (m : ℤ)) \ B₁) : ℝ) ≤ 4 * (β + ε) * (n₁ : ℝ) :=
        by nlinarith
      have h4_A₁' : ∀ u ∈ B₁, ∀ v ∈ B₁,
          (#(A₁' + ({0, u, v, (m : ℤ)} : Finset ℤ)) : ℝ) ≤ 2 * (n₁ : ℝ) - 1 + 8 * ε * (n₁ : ℝ) :=
        fun u hu v hv ↦ by rw [vadd_add_finset, Finset.card_vadd_finset]; exact h4_A₁ u hu v hv
      obtain ⟨b₂, hb₂, Yc, hYc_sum, hYc_Ico, hYc_ge, hY_card⟩ := choose_Yc_of_balanced hk_2_9 hτ
        hn₁_nat hk_le_n₁ (by omega : n₁ ≤ m + 1) hB₁_card hB₁_sub h0_mem hm_mem hAc
      set M_l : Finset ℤ := A₁'.filter fun x ↦ -(m : ℤ) - (k : ℤ) ≤ x ∧ x < -(m : ℤ)
      set M_r : Finset ℤ := A₁'.filter fun x ↦ 0 ≤ x ∧ x < (k : ℤ)
      by_cases hC1 : (k : ℝ) / 2 ≤ (#M_l : ℝ) ∧ (k : ℝ) / 2 ≤ (#M_r : ℝ)
      · have hsplit_Y : Finset.Ico (-(m : ℤ)) (m : ℤ) \ Yc ⊆
            (Finset.Ico (-(m : ℤ)) 0 \ Yc) ∪ (Finset.Ico 0 (m : ℤ) \ Yc) := fun x hx ↦ by
          obtain ⟨hxI, hxY⟩ := Finset.mem_sdiff.mp hx; obtain ⟨hxm, hxM⟩ := Finset.mem_Ico.mp hxI
          by_cases h : x < 0
          · exact Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hxm, h⟩, hxY⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hxM⟩, hxY⟩)
        have hY_sum :
            2 * k - 2 ≤ #(Finset.Ico (-(m : ℤ)) 0 \ Yc) + #(Finset.Ico 0 (m : ℤ) \ Yc) :=
          (by omega : 2 * k - 2 ≤ 2 * k - τ - 1).trans
            (hY_card.trans ((Finset.card_le_card hsplit_Y).trans (Finset.card_union_le _ _)))
        by_cases hleftY : k - 1 ≤ #(Finset.Ico (-(m : ℤ)) 0 \ Yc)
        · exact k_le_of_oriented_case hk_2_9 hτk hn₁_nat hk_le_n₁ hk_ge h4k_le_m hm_sub_n₁
            hB₁_miss_n₁ hAl hAr hAc (by omega) h4_A₁' hb₂ hYc_sum hYc_Ico hYc_ge
            (Or.inl ⟨by have : ((k - 1 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hleftY
                        rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this, hC1.1⟩)
        · have hrightY_nat : k - 1 ≤ #(Finset.Ico 0 (m : ℤ) \ Yc) := by omega
          have hrightY : (k : ℝ) - 1 ≤ (#(Finset.Ico 0 (m : ℤ) \ Yc) : ℝ) := by
            have := Nat.cast_le (α := ℝ).mpr hrightY_nat
            rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
          exact refl_k_le_of_oriented_case hk_2_9 hτk hn₁_nat hk_le_n₁ hk_ge h4k_le_m hm_sub_n₁
            h0_mem hm_mem hB₁_miss_n₁ hAl hAr hAc h4_A₁' hb₂ hYc_sum hYc_Ico hYc_ge
            (Or.inl ⟨hrightY, hC1.2⟩)
      · have hC2 : (#M_l : ℝ) < (k : ℝ) / 2 ∨ (#M_r : ℝ) < (k : ℝ) / 2 :=
          by by_contra hnot; push Not at hnot; exact hC1 hnot
        rcases hC2 with hMl_lt | hMr_lt
        · have hleft_ge : (k : ℝ) / 4 ≤ (#(A₁'.filter fun x ↦ x < -(m : ℤ) - (k : ℤ)) : ℝ) := by
            have hsplit := card_filter_split A₁' (· < -(m : ℤ))
              (fun x ↦ -(m : ℤ) - (k : ℤ) ≤ x ∧ x < -(m : ℤ)) (fun x ↦ x < -(m : ℤ) - (k : ℤ))
              (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
            rw [hAl] at hsplit
            have hcast :
                (#M_l : ℝ) + (#(A₁'.filter fun x ↦ x < -(m : ℤ) - (k : ℤ)) : ℝ) + τ = k := by
              dsimp only [M_l]; exact_mod_cast (by
                omega : #(A₁'.filter fun x ↦ -(m : ℤ) - (k : ℤ) ≤ x ∧ x < -(m : ℤ)) +
                  #(A₁'.filter fun x ↦ x < -(m : ℤ) - (k : ℤ)) + τ = k)
            have hτ_r : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ
            have hk_r : (2 : ℝ) ^ 9 ≤ (k : ℝ) := by exact_mod_cast hk_2_9
            linarith only [hcast, hMl_lt, hτ_r, hk_r]
          exact k_le_of_oriented_case hk_2_9 hτk hn₁_nat hk_le_n₁ hk_ge h4k_le_m hm_sub_n₁
            hB₁_miss_n₁ hAl hAr hAc (by omega) h4_A₁' hb₂ hYc_sum hYc_Ico hYc_ge
            (Or.inr ⟨hMl_lt.le, hleft_ge⟩)
        · exact refl_k_le_of_oriented_case hk_2_9 hτk hn₁_nat hk_le_n₁ hk_ge h4k_le_m hm_sub_n₁
            h0_mem hm_mem hB₁_miss_n₁ hAl hAr hAc h4_A₁' hb₂ hYc_sum hYc_Ico hYc_ge
            (Or.inr hMr_lt.le)
  refine ⟨t, ?_⟩
  have hn₁_real : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁_le_n
  have hcast : (#(A₁ \ ((-t) +ᵥ Finset.Ico (-(m : ℤ)) 0)) : ℝ) + (τ : ℝ) = 2 * (k : ℝ) :=
    by exact_mod_cast (by omega : #(A₁ \ ((-t) +ᵥ Finset.Ico (-(m : ℤ)) 0)) + τ = 2 * k)
  have hτ_nn : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg _
  have hεn_nn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε0.le (Nat.cast_nonneg n)
  have hβn_nn : 0 ≤ β * (n : ℝ) := mul_nonneg hβ0.le (Nat.cast_nonneg n)
  have hkn : (k : ℝ) ≤ (2 : ℝ) ^ 10 * (β + ε) * n := by
    rcases hk_bound_fin with h1 | h2
    · exact h1.trans (mul_le_mul_of_nonneg_left hn₁_real (by positivity))
    · exact (h2.trans (mul_le_mul_of_nonneg_left hn₁_real (by positivity))).trans (by linarith)
  linarith only [hcast, hkn, hn₂_le_2ε, hτ_nn, hεn_nn, hβn_nn]

private lemma stab_technical_pos_step {α β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < (2 : ℝ) ^ (-21 : ℤ))
    (hβ0 : 0 < β) (hβ1 : β < (2 : ℝ) ^ (-21 : ℤ))
    (hε0 : 0 < ε) (hε1 : ε < (2 : ℝ) ^ (-21 : ℤ))
    {A B P Q : Finset ℤ} {d : ℤ} (hd : 0 < d)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B)
    (hP : P.IsIntArithProgWith d) (hQ : Q.IsIntArithProgWith d)
    (hP_card : #P = Nat.floor ((1 + α) * #A)) (hQ_card : #Q = Nat.floor ((1 + β) * #A))
    (hAP : (#(A \ P) : ℝ) ≤ α * #A) (hBQ : B ⊆ Q)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A)
    (hge1 : 1 ≤ ε * (#A : ℝ)) :
    let ν := (ε + ε ^ 2 * (1 - α)⁻¹) * (1 - 4 * α - β)⁻¹
    let μ := (2 : ℝ) ^ 15 * (ε + β)
    ∃ P' Q' : Finset ℤ, P'.IsIntArithProgWith d ∧ Q'.IsIntArithProgWith d ∧
      #P' = Nat.floor ((1 + μ) * #A) ∧ #Q' = Nat.floor ((1 + ν) * #A) ∧
      (#(A \ P') : ℝ) ≤ μ * #A ∧ B ⊆ Q' := by
  intro ν μ
  obtain ⟨aP, b_min, m, n₁, n₂, A₁, A₂, B₁, B_sc, hA₁_eq, hA₂_eq, hB_eq, hn₁, hn₂, hpart,
    hB₁_card, hB₁_sub, hB_sc_sub, _, h0_mem, hm_mem, _, hn_sub_le, hm_real, hn₁_nat,
    hn₁_ge_α, h9n₂, hsdiff, hB₁_miss⟩ := aligned_partition_sets hα1 hβ0 hε1 hd hB hAB
    hP hQ hQ_card hAP hBQ hge1
  have hB₁_Icc : B₁ ⊆ Finset.Icc 0 (m : ℤ) := hB₁_sub.trans hB_sc_sub
  obtain ⟨hn₂_le_2ε, hn₁_ge_2ε, havg₁, h4_A₁⟩ := aligned_sumset_bounds hε0 hε1 hd hA₁_eq hA₂_eq
    hB_eq hn₁ hn₂ hpart hB₁_card hB₁_sub hB₁_Icc h0_mem hm_mem hn₁_nat h9n₂ h4
  have hQ_bd := build_Q_bound hα0 hα1 hβ1 hA.card_pos hge1 hP_card hn₁ hB₁_card hB₁_Icc
    h0_mem hm_mem hn_sub_le hm_real hn₁_ge_α (by omega) hn₁_nat hsdiff hpart havg₁
  have hn_nat : 2 ^ 21 ≤ #A := by
    norm_num at hε1; exact_mod_cast (by
      nlinarith [show (0 : ℝ) < #A from by exact_mod_cast hA.card_pos] : (2 : ℝ) ^ 21 ≤ #A)
  obtain ⟨t, ht_bd⟩ := build_P_sdiff_bound hα0 hα1 hβ0 hε0 hε1 hn_nat hge1 hP_card hn_sub_le
    hm_real hn₁_nat hn₁ hn₁_ge_α hn₁_ge_2ε (by omega) hsdiff hpart hB₁_card hB₁_Icc
    h0_mem hm_mem hB₁_miss hn₂_le_2ε h4_A₁
  set Q_sc : Finset ℤ := Finset.Icc 0 (m : ℤ)
  have hQ_sc_prog : Q_sc.IsIntArithProgWith 1 := by
    rw [show Q_sc = Finset.intArithProg 0 1 (m + 1) from by
      rw [Finset.intArithProg_one_step_eq_Ico]
      ext x; simp only [Q_sc, Finset.mem_Icc, Finset.mem_Ico]; omega]
    exact Finset.isIntArithProgWith_intArithProg one_ne_zero 0 (m + 1)
  set Q_pre : Finset ℤ := b_min +ᵥ (Q_sc.image (d * ·))
  have hQ_pre_prog : Q_pre.IsIntArithProgWith d :=
    (Finset.isIntArithProgWith_vadd_iff b_min d _).mpr
      (by simpa [mul_one] using hQ_sc_prog.image_mul hd.ne')
  have hQ_pre_card : #Q_pre = m + 1 := by
    rw [Finset.card_vadd_finset, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'),
      Int.card_Icc]; omega
  have hB_sub_Q_pre : B ⊆ Q_pre := fun b hb ↦ by
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (hB_eq ▸ Finset.mem_vadd_finset.mpr ⟨b, hb, rfl⟩)
    refine Finset.mem_vadd_finset.mpr ⟨d * y, Finset.mem_image.mpr ⟨y, hB_sc_sub hy, rfl⟩, ?_⟩
    simp only [vadd_eq_add] at hy_eq ⊢; omega
  obtain ⟨Q', hQ_pre_sub, hQ'_card, hQ'_prog⟩ := hQ_pre_prog.exists_superset_card_eq
    (by rw [hQ_pre_card]; exact Nat.le_floor (by push_cast; exact hQ_bd) :
      #Q_pre ≤ Nat.floor ((1 + ν) * #A))
  set P_sc : Finset ℤ := (-t) +ᵥ Finset.Ico (-(m : ℤ)) 0
  have hP_sc_prog : P_sc.IsIntArithProgWith 1 :=
    (show P_sc = Finset.intArithProg (-t - (m : ℤ)) 1 m by
      rw [Finset.intArithProg_one_step_eq_Ico]
      ext x; simp only [P_sc, Finset.mem_vadd_finset, Finset.mem_Ico, vadd_eq_add]
      exact ⟨by rintro ⟨y, hy, rfl⟩; omega, fun hx ↦ ⟨x + t, by omega, by omega⟩⟩) ▸
      Finset.isIntArithProgWith_intArithProg one_ne_zero _ m
  set P_pre : Finset ℤ := aP +ᵥ (P_sc.image (d * ·))
  have hP_pre_prog : P_pre.IsIntArithProgWith d :=
    (Finset.isIntArithProgWith_vadd_iff aP d _).mpr
      (by simpa [mul_one] using hP_sc_prog.image_mul hd.ne')
  have hP_pre_card : #P_pre = m := by
    rw [Finset.card_vadd_finset, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'),
      Finset.card_vadd_finset, Int.card_Ico]; omega
  have hP_pre_le : #P_pre ≤ Nat.floor ((1 + μ) * #A) := by
    rw [hP_pre_card]; exact Nat.le_floor
      (by dsimp only [μ]; nlinarith [hε0.le, hβ0.le, show (0 : ℝ) ≤ #A from Nat.cast_nonneg _])
  obtain ⟨P', hP_pre_sub, hP'_card, hP'_prog⟩ := hP_pre_prog.exists_superset_card_eq hP_pre_le
  have hAP'_bd : (#(A \ P') : ℝ) ≤ μ * (#A : ℝ) := by
    have hs1 : #(A \ P_pre) = #(((-aP) +ᵥ A) \ P_sc.image (d * ·)) := by
      rw [← Finset.card_vadd_finset (-aP) (A \ P_pre), ← vadd_sdiff_vadd]
      dsimp only [P_pre]; rw [neg_vadd_vadd]
    have hs2 := card_sdiff_image_mul hd.ne' ((-aP) +ᵥ A) P_sc
    rw [← hA₁_eq, ← hA₂_eq, ← hn₂] at hs2
    exact (by exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl
      hP_pre_sub)).trans (hs1.trans hs2).le : (#(A \ P') : ℝ) ≤ #(A₁ \ P_sc) + n₂).trans ht_bd
  exact ⟨P', Q', hP'_prog, hQ'_prog, hP'_card, hQ'_card, hAP'_bd, hB_sub_Q_pre.trans hQ_pre_sub⟩

/-- Theorem 9 (, `main.tex:341-592`): quantitative four-translate
stability for finite subsets `A, B ⊆ ℤ` of equal size when `A` is mostly inside `P`
(`#(A \ P) ≤ α * #A`) and `B ⊆ Q`, where `P` and `Q` have common difference `d` and sizes
`⌊(1 + α) * #A⌋` and `⌊(1 + β) * #A⌋`. -/
theorem stab_technical :
    ∃ α₀ > (0 : ℝ), ∃ β₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ α β ε : ℝ, 0 < α → α < α₀ → 0 < β → β < β₀ → 0 < ε → ε < ε₀ →
      ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → #A = #B →
      ∀ P Q : Finset ℤ, ∀ d : ℤ,
        P.IsIntArithProgWith d → Q.IsIntArithProgWith d →
        #P = Nat.floor ((1 + α) * #A) → #Q = Nat.floor ((1 + β) * #A) →
        (#(A \ P) : ℝ) ≤ α * #A → B ⊆ Q →
        (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
          (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A) →
        let ν := (ε + ε ^ 2 * (1 - α)⁻¹) * (1 - 4 * α - β)⁻¹
        let μ := (2 : ℝ) ^ 15 * (ε + β)
        ∃ P' Q' : Finset ℤ,
          P'.IsIntArithProgWith d ∧ Q'.IsIntArithProgWith d ∧
          #P' = Nat.floor ((1 + μ) * #A) ∧ #Q' = Nat.floor ((1 + ν) * #A) ∧
          (#(A \ P') : ℝ) ≤ μ * #A ∧ B ⊆ Q' := by
  refine ⟨(2 : ℝ) ^ (-21 : ℤ), by positivity, (2 : ℝ) ^ (-21 : ℤ), by positivity,
    (2 : ℝ) ^ (-21 : ℤ), by positivity, ?_⟩
  intro α β ε hα0 hα1 hβ0 hβ1 hε0 hε1 A B hA hB hAB P Q d hP hQ hP_card hQ_card hAP hBQ h4
  by_cases hlt : ε * (#A : ℝ) < 1
  · exact stab_technical_exact hα0 hα1 hβ0 hβ1 hε0 hA hB hAB hP hQ hQ_card hBQ h4 hlt
  · have hge1 : 1 ≤ ε * (#A : ℝ) := le_of_not_gt hlt
    rcases lt_or_gt_of_ne hP.ne_zero with hd_neg | hd_pos
    · obtain ⟨P', Q', hP', hQ', hcP, hcQ, hAP', hBQ'⟩ := stab_technical_pos_step hα0 hα1 hβ0 hβ1
        hε0 hε1 (neg_pos.mpr hd_neg) hA hB hAB
        ((Finset.isIntArithProgWith_neg_step_iff d P).mpr hP)
        ((Finset.isIntArithProgWith_neg_step_iff d Q).mpr hQ) hP_card hQ_card hAP hBQ h4 hge1
      exact ⟨P', Q', (Finset.isIntArithProgWith_neg_step_iff d P').mp hP',
        (Finset.isIntArithProgWith_neg_step_iff d Q').mp hQ', hcP, hcQ, hAP', hBQ'⟩
    · exact stab_technical_pos_step hα0 hα1 hβ0 hβ1 hε0 hε1 hd_pos hA hB hAB hP hQ
        hP_card hQ_card hAP hBQ h4 hge1

end Papers.arxiv_2204_09816

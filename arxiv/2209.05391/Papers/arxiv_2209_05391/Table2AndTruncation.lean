module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v3,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.Performance
public import Papers.arxiv_2209_05391.LightCones
import all Papers.arxiv_2209_05391.NoiseExpansion

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Table 2 Leading-Order Error Polynomials and Truncated Box Error Bound

Formalizes the polynomial truncation method of Appendix C (`app:assessing`) and verifies all
twelve rows of Table 2 (`table:first-order`, plus the bare single-qubit circuit) under standard
Lean axioms:

1. **Truncated basis expansion and box error bound (`purification.tex:1102–1104`)**:
   defines `pOutTruncated`, proves the exact column-sum formula `sum_basisDistCoeff_eq` for
   `basisDistCoeff`, and establishes the binomial-tail box error bound
   `pOut_truncated_box_error_bound`.
2. **Table 2 verification (`purification.tex:674–690`)**: proves bitmask equivalence for
   `perfectCoeff`, `singleIdleErrorSum`, `singleCNOTErrorSum`, `singleToffoliErrorSum`, and
   `doubleIdleErrorSum`, and derives all exact leading-order `basisOutCoeff` values, vanishing
   lower-order coefficients, gate counts, and parallel depths for the bare circuit and all
   12 circuits in Table 2 (including `circuit741Scheduled` matching `yquant/7-4-1`).

## Main declarations

- `Papers.«arxiv-2209.05391».pOutTruncated`, `Papers.«arxiv-2209.05391».pOutTruncated_def`,
  `Papers.«arxiv-2209.05391».sum_basisDistCoeff_eq`,
  `Papers.«arxiv-2209.05391».pOut_truncated_box_error_bound`
- `Papers.«arxiv-2209.05391».table_first_order_bare`,
  `Papers.«arxiv-2209.05391».table_first_order_311`,
  `Papers.«arxiv-2209.05391».table_first_order_511`,
  `Papers.«arxiv-2209.05391».table_first_order_712`,
  `Papers.«arxiv-2209.05391».table_first_order_913`,
  `Papers.«arxiv-2209.05391».table_first_order_512a`,
  `Papers.«arxiv-2209.05391».table_first_order_512b`,
  `Papers.«arxiv-2209.05391».table_first_order_822`,
  `Papers.«arxiv-2209.05391».table_first_order_741`,
  `Papers.«arxiv-2209.05391».table_first_order_smallCycleCone`,
  `Papers.«arxiv-2209.05391».table_first_order_largeCycleCone`,
  `Papers.«arxiv-2209.05391».table_first_order_smallTolerantCone`,
  `Papers.«arxiv-2209.05391».table_first_order_largeTolerantCone`

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 4 (`sec:performance`, `table:first-order`, lines 674–690): Table 2 rows.
  - Appendix C (`app:assessing`, lines 1102–1104): box truncation and error bound.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Appendix C: Truncated basis expansion and box error bound -/

/-- Truncated fault-count basis expansion of `pOut K ops` retaining only terms with
`f.1 ≤ B₀`, `f.2.1 ≤ B₁`, `f.2.2.1 ≤ B₂`, and `f.2.2.2 ≤ B₃` (`purification.tex:1102–1104`). -/
noncomputable def pOutTruncated {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (B₀ B₁ B₂ B₃ : ℕ) (p₀ pI pC pT : ℝ) : ℝ :=
  ∑ f ∈ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops) with
      f.1 ≤ B₀ ∧ f.2.1 ≤ B₁ ∧ f.2.2.1 ≤ B₂ ∧ f.2.2.2 ≤ B₃,
    basisOutCoeff K ops f *
      errorBasisTerm (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops)
        f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT

theorem pOutTruncated_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (B₀ B₁ B₂ B₃ : ℕ) (p₀ pI pC pT : ℝ) :
    pOutTruncated K ops B₀ B₁ B₂ B₃ p₀ pI pC pT =
      ∑ f ∈ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops)
          (countToffoli ops) with
          f.1 ≤ B₀ ∧ f.2.1 ≤ B₁ ∧ f.2.2.1 ≤ B₂ ∧ f.2.2.2 ≤ B₃,
        basisOutCoeff K ops f *
          errorBasisTerm (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops)
            f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT := by rfl

private lemma evalBasisCoeff_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) {g₁ g₂ g₃ : ℕ} {c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ}
    (hc : ∀ f ∉ errorIndexSet (Fintype.card ι) g₁ g₂ g₃, ∀ x, c f x = 0)
    {f : ℕ × ℕ × ℕ × ℕ}
    (hf : f ∉ errorIndexSet (Fintype.card ι)
      (g₁ + countIdle ops) (g₂ + countCNOT ops) (g₃ + countToffoli ops))
    (x : ι → ZMod 2) : evalBasisCoeff ops c f x = 0 := by
  induction ops generalizing g₁ g₂ g₃ c with
  | nil =>
    rw [countIdle_nil, countCNOT_nil, countToffoli_nil, add_zero, add_zero, add_zero] at hf
    exact hc f hf x
  | cons op ops ih =>
    rw [evalBasisCoeff_cons]
    refine ih (basisStepCoeff_support op hc) ?_
    simpa only [countIdle_cons, countCNOT_cons, countToffoli_cons,
      add_left_comm, add_assoc, add_comm] using hf

private lemma basisDistCoeff_eq_zero_of_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) {f : ℕ × ℕ × ℕ × ℕ}
    (hf : f ∉ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops))
    (x : ι → ZMod 2) : basisDistCoeff ops f x = 0 := by
  rw [basisDistCoeff_def]
  refine evalBasisCoeff_support ops (g₁ := 0) (g₂ := 0) (g₃ := 0) (fun g hg y ↦ ?_) (f := f) ?_ x
  · rw [initBasisCoeff_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ mem_errorIndexSet_iff.mpr
      ⟨hammingNorm_le_card_fintype, le_rfl, le_rfl, le_rfl⟩) hg
  · simpa only [zero_add] using hf

private lemma sum_pascal_succ {sumOps : ℕ → ℝ} {n k : ℕ} {B c : ℝ}
    (hk : k + 1 ≤ n + 1)
    (hih : ∀ j ≤ n, sumOps j = B * (n.choose j : ℝ) * c ^ j)
    (hzero : ∀ j, n < j → sumOps j = 0) :
    sumOps (k + 1) + c * sumOps k = B * ((n + 1).choose (k + 1) : ℝ) * c ^ (k + 1) := by
  have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
  have h1 : sumOps (k + 1) = B * (n.choose (k + 1) : ℝ) * c ^ (k + 1) := by
    by_cases hle : k + 1 ≤ n
    · exact hih (k + 1) hle
    · rw [hzero (k + 1) (Nat.lt_of_not_ge hle), Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)]
      simp
  rw [h1, hih k hk', Nat.choose_succ_succ', Nat.cast_add, pow_succ']; ring

/-- Exact sum of `basisDistCoeff ops f x` over all output basis states `x`. -/
theorem sum_basisDistCoeff_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) {f : ℕ × ℕ × ℕ × ℕ}
    (hf : f ∈ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops)) :
    ∑ x : ι → ZMod 2, basisDistCoeff ops f x =
      ((Fintype.card ι).choose f.1 : ℝ) * ((countIdle ops).choose f.2.1 : ℝ) * 2 ^ f.2.1 *
        ((countCNOT ops).choose f.2.2.1 : ℝ) * 4 ^ f.2.2.1 *
        ((countToffoli ops).choose f.2.2.2 : ℝ) * 8 ^ f.2.2.2 := by
  induction ops using List.reverseRecOn generalizing f with
  | nil =>
    rw [mem_errorIndexSet_iff] at hf
    rcases f with ⟨a, b, e, d⟩
    simp only [countIdle_nil, countCNOT_nil, countToffoli_nil, Nat.le_zero] at hf ⊢
    obtain ⟨_, rfl, rfl, rfl⟩ := hf
    simp_rw [basisDistCoeff_nil]
    have hite : (∑ x : ι → ZMod 2,
        if (a, 0, 0, 0) = (hammingNorm x, 0, 0, 0) then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun x : ι → ZMod 2 ↦ hammingNorm x = a)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [eq_comm]
    rw [hite, card_filter_hammingNorm]; simp
  | append_singleton ops op ih =>
    rcases f with ⟨a, b, e, d⟩
    simp only [mem_errorIndexSet_iff] at hf
    have hshift : ∀ (v : ι → ZMod 2) b' e' d',
        ∑ x : ι → ZMod 2, basisDistCoeff ops (a, b', e', d') (x + v) =
          ∑ x : ι → ZMod 2, basisDistCoeff ops (a, b', e', d') x := fun v _ _ _ ↦
      Equiv.sum_comp (Equiv.addRight v) _
    have hperm : ∀ (σ : Equiv.Perm (ι → ZMod 2)) b' e' d',
        ∑ x : ι → ZMod 2, basisDistCoeff ops (a, b', e', d') (σ x) =
          ∑ x : ι → ZMod 2, basisDistCoeff ops (a, b', e', d') x := fun σ _ _ _ ↦
      Equiv.sum_comp σ _
    have hzero : ∀ b' e' d',
        (a, b', e', d') ∉ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops)
          (countToffoli ops) →
        ∑ x : ι → ZMod 2, basisDistCoeff ops (a, b', e', d') x = 0 := fun _ _ _ hnot ↦
      Finset.sum_eq_zero fun x _ ↦ basisDistCoeff_eq_zero_of_not_mem ops hnot x
    cases op with
    | idle q =>
      have hc : countIdle (ops ++ [.idle q]) = countIdle ops + 1 ∧
          countCNOT (ops ++ [.idle q]) = countCNOT ops ∧
          countToffoli (ops ++ [.idle q]) = countToffoli ops :=
        ⟨by simp [countIdle_cons], by simp [countCNOT_cons], by simp [countToffoli_cons]⟩
      rw [hc.1, hc.2.1, hc.2.2] at hf ⊢
      simp_rw [basisDistCoeff_append_singleton_idle]
      cases b with
      | zero =>
        simpa [Nat.choose_zero_right] using ih (f := (a, 0, e, d))
          (mem_errorIndexSet_iff.mpr ⟨hf.1, Nat.zero_le _, hf.2.2.1, hf.2.2.2⟩)
      | succ b' =>
        simp_rw [Finset.sum_add_distrib, hshift]
        have hres := sum_pascal_succ hf.2.1 (c := 2)
          (B := ((Fintype.card ι).choose a : ℝ) * ((countCNOT ops).choose e : ℝ) * 4 ^ e *
            ((countToffoli ops).choose d : ℝ) * 8 ^ d)
          (fun j hj ↦ by
            rw [ih (f := (a, j, e, d)) (mem_errorIndexSet_iff.mpr ⟨hf.1, hj, hf.2.2.1, hf.2.2.2⟩)]
            ring)
          (fun j hj ↦ hzero j e d (by simp only [mem_errorIndexSet_iff]; omega))
        linarith
    | gate g => cases g with
      | cnot c t h =>
        have hc : countIdle (ops ++ [.gate (.cnot c t h)]) = countIdle ops ∧
            countCNOT (ops ++ [.gate (.cnot c t h)]) = countCNOT ops + 1 ∧
            countToffoli (ops ++ [.gate (.cnot c t h)]) = countToffoli ops :=
          ⟨by simp [countIdle_cons], by simp [countCNOT_cons], by simp [countToffoli_cons]⟩
        rw [hc.1, hc.2.1, hc.2.2] at hf ⊢
        simp_rw [basisDistCoeff_append_singleton_cnot]
        cases e with
        | zero =>
          simp only [add_zero, hperm (gatePerm (.cnot c t h)).symm]
          simpa [Nat.choose_zero_right] using ih (f := (a, b, 0, d))
            (mem_errorIndexSet_iff.mpr ⟨hf.1, hf.2.1, Nat.zero_le _, hf.2.2.2⟩)
        | succ e' =>
          simp_rw [Finset.sum_add_distrib, hperm (gatePerm (.cnot c t h)).symm, hshift]
          have hres := sum_pascal_succ hf.2.2.1 (c := 4)
            (B := ((Fintype.card ι).choose a : ℝ) * ((countIdle ops).choose b : ℝ) * 2 ^ b *
              ((countToffoli ops).choose d : ℝ) * 8 ^ d)
            (fun j hj ↦ by
              rw [ih (f := (a, b, j, d)) (mem_errorIndexSet_iff.mpr ⟨hf.1, hf.2.1, hj, hf.2.2.2⟩)]
              ring)
            (fun j hj ↦ hzero b j d (by simp only [mem_errorIndexSet_iff]; omega))
          linarith
      | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
        have hc : countIdle (ops ++ [.gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂)]) = countIdle ops ∧
            countCNOT (ops ++ [.gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂)]) = countCNOT ops ∧
            countToffoli (ops ++ [.gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂)]) = countToffoli ops + 1 :=
          ⟨by simp [countIdle_cons], by simp [countCNOT_cons], by simp [countToffoli_cons]⟩
        rw [hc.1, hc.2.1, hc.2.2] at hf ⊢
        simp_rw [basisDistCoeff_append_singleton_toffoli]
        cases d with
        | zero =>
          simp only [add_zero, hperm (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂)).symm]
          simpa [Nat.choose_zero_right] using ih (f := (a, b, e, 0))
            (mem_errorIndexSet_iff.mpr ⟨hf.1, hf.2.1, hf.2.2.1, Nat.zero_le _⟩)
        | succ d' =>
          simp_rw [Finset.sum_add_distrib,
            hperm (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂)).symm, hshift]
          have hres := sum_pascal_succ hf.2.2.2 (c := 8)
            (B := ((Fintype.card ι).choose a : ℝ) * ((countIdle ops).choose b : ℝ) * 2 ^ b *
              ((countCNOT ops).choose e : ℝ) * 4 ^ e)
            (fun j hj ↦ by
              rw [ih (f := (a, b, e, j)) (mem_errorIndexSet_iff.mpr ⟨hf.1, hf.2.1, hf.2.2.1, hj⟩)])
            (fun j hj ↦ hzero b e j (by simp only [mem_errorIndexSet_iff]; omega))
          linarith

private def binomTerm (m i : ℕ) (p : ℝ) : ℝ :=
  (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)

private lemma binomTerm_nonneg {m i : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ binomTerm m i p :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)

private lemma sum_range_binomTerm (m : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (m + 1), binomTerm m i p = 1 := by
  have h1 : (p + (1 - p)) ^ m = 1 := by rw [add_sub_cancel, one_pow]
  rw [← h1, add_pow]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp [binomTerm]; ring

private lemma errorBasisTerm_nonneg {n g₁ g₂ g₃ f₀ f₁ f₂ f₃ : ℕ} {p₀ pI pC pT : ℝ}
    (hp₀ : p₀ ∈ Set.Icc 0 1) (hpI : pI ∈ Set.Icc 0 1)
    (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) :
    0 ≤ errorBasisTerm n g₁ g₂ g₃ f₀ f₁ f₂ f₃ p₀ pI pC pT := by
  rw [errorBasisTerm_def]
  have hp0' : 0 ≤ 1 - p₀ := sub_nonneg.mpr hp₀.2
  have hpI' : 0 ≤ 1 - pI := sub_nonneg.mpr hpI.2
  have hpC' : 0 ≤ 1 - pC := sub_nonneg.mpr hpC.2
  have hpT' : 0 ≤ 1 - pT := sub_nonneg.mpr hpT.2
  positivity [hp₀.1, hpI.1, hpC.1, hpT.1]

private lemma basisOutCoeff_le_sum_basisDistCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (f : ℕ × ℕ × ℕ × ℕ) :
    basisOutCoeff K ops f ≤ ∑ x : ι → ZMod 2, basisDistCoeff ops f x := by
  rw [basisOutCoeff_def]
  by_cases hK : K.card = 0
  · simp only [hK, Nat.cast_zero, div_zero]
    exact Finset.sum_nonneg fun x _ ↦ basisDistCoeff_nonneg ops f x
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))]
    calc ∑ x : ι → ZMod 2, basisDistCoeff ops f x * (outputErrorWeight K x : ℝ)
        ≤ ∑ x : ι → ZMod 2, basisDistCoeff ops f x * (K.card : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast outputErrorWeight_le_card K x) (basisDistCoeff_nonneg ops f x)
      _ = (∑ x : ι → ZMod 2, basisDistCoeff ops f x) * (K.card : ℝ) :=
          (Finset.sum_mul _ _ _).symm

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    {g : α → ℝ} (hg : ∀ a ∈ s ∪ t, 0 ≤ g a) :
    ∑ a ∈ s ∪ t, g a ≤ ∑ a ∈ s, g a + ∑ a ∈ t, g a := by
  have hle : ∑ a ∈ s ∪ t, g a + ∑ a ∈ s ∩ t, g a = ∑ a ∈ s, g a + ∑ a ∈ t, g a :=
    Finset.sum_union_inter
  have hinter : 0 ≤ ∑ a ∈ s ∩ t, g a :=
    Finset.sum_nonneg fun a ha ↦ hg a (Finset.mem_union_left t (Finset.mem_inter.mp ha).1)
  linarith

private lemma sum_product4 {A₀ A₁ A₂ A₃ : Finset ℕ} (F₀ F₁ F₂ F₃ : ℕ → ℝ) :
    ∑ f ∈ A₀ ×ˢ A₁ ×ˢ A₂ ×ˢ A₃, F₀ f.1 * F₁ f.2.1 * F₂ f.2.2.1 * F₃ f.2.2.2 =
      (∑ i ∈ A₀, F₀ i) * (∑ j ∈ A₁, F₁ j) * (∑ k ∈ A₂, F₂ k) * (∑ l ∈ A₃, F₃ l) := by
  simp only [Finset.sum_product]
  have h1 : ∀ i j,
      (∑ k ∈ A₂, ∑ l ∈ A₃, F₀ i * F₁ j * F₂ k * F₃ l) =
        (F₀ i * F₁ j) * ((∑ k ∈ A₂, F₂ k) * (∑ l ∈ A₃, F₃ l)) := fun i j ↦ by
    calc ∑ k ∈ A₂, ∑ l ∈ A₃, F₀ i * F₁ j * F₂ k * F₃ l
        = ∑ k ∈ A₂, (F₀ i * F₁ j * F₂ k) * (∑ l ∈ A₃, F₃ l) :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum A₃ _ _).symm
      _ = (∑ k ∈ A₂, F₀ i * F₁ j * F₂ k) * (∑ l ∈ A₃, F₃ l) := (Finset.sum_mul _ _ _).symm
      _ = (F₀ i * F₁ j) * ((∑ k ∈ A₂, F₂ k) * (∑ l ∈ A₃, F₃ l)) := by
          rw [← Finset.mul_sum, mul_assoc]
  calc ∑ i ∈ A₀, ∑ j ∈ A₁, ∑ k ∈ A₂, ∑ l ∈ A₃, F₀ i * F₁ j * F₂ k * F₃ l
      = ∑ i ∈ A₀, ∑ j ∈ A₁, (F₀ i * F₁ j) * ((∑ k ∈ A₂, F₂ k) * (∑ l ∈ A₃, F₃ l)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j
    _ = ∑ i ∈ A₀, (F₀ i * (∑ j ∈ A₁, F₁ j)) * ((∑ k ∈ A₂, F₂ k) * (∑ l ∈ A₃, F₃ l)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ i ∈ A₀, F₀ i) * (∑ j ∈ A₁, F₁ j) * (∑ k ∈ A₂, F₂ k) * (∑ l ∈ A₃, F₃ l) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

/-- Tail error bound for truncating `pOut` to the fault-count box
`{(f₀, f₁, f₂, f₃) | f₀ ≤ B₀ ∧ f₁ ≤ B₁ ∧ f₂ ≤ B₂ ∧ f₃ ≤ B₃}` (`purification.tex:1102–1104`). -/
theorem pOut_truncated_box_error_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (B₀ B₁ B₂ B₃ : ℕ)
    {p₀ pI pC pT : ℝ} (hp₀ : p₀ ∈ Set.Icc 0 1) (hpI : pI ∈ Set.Icc 0 1)
    (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) :
    0 ≤ pOut K ops p₀ pI pC pT - pOutTruncated K ops B₀ B₁ B₂ B₃ p₀ pI pC pT ∧
      pOut K ops p₀ pI pC pT - pOutTruncated K ops B₀ B₁ B₂ B₃ p₀ pI pC pT ≤
        (∑ i ∈ Finset.Ioc B₀ (Fintype.card ι),
          ((Fintype.card ι).choose i : ℝ) * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i)) +
        (∑ i ∈ Finset.Ioc B₁ (countIdle ops),
          ((countIdle ops).choose i : ℝ) * pI ^ i * (1 - pI) ^ (countIdle ops - i)) +
        (∑ i ∈ Finset.Ioc B₂ (countCNOT ops),
          ((countCNOT ops).choose i : ℝ) * pC ^ i * (1 - pC) ^ (countCNOT ops - i)) +
        (∑ i ∈ Finset.Ioc B₃ (countToffoli ops),
          ((countToffoli ops).choose i : ℝ) * pT ^ i * (1 - pT) ^ (countToffoli ops - i)) := by
  let n := Fintype.card ι; let g₁ := countIdle ops
  let g₂ := countCNOT ops; let g₃ := countToffoli ops
  let S := errorIndexSet n g₁ g₂ g₃
  let P : ℕ × ℕ × ℕ × ℕ → Prop := fun f ↦ f.1 ≤ B₀ ∧ f.2.1 ≤ B₁ ∧ f.2.2.1 ≤ B₂ ∧ f.2.2.2 ≤ B₃
  let term : ℕ × ℕ × ℕ × ℕ → ℝ := fun f ↦
    basisOutCoeff K ops f * errorBasisTerm n g₁ g₂ g₃ f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT
  have hdiff : pOut K ops p₀ pI pC pT - pOutTruncated K ops B₀ B₁ B₂ B₃ p₀ pI pC pT =
      ∑ f ∈ S.filter (fun f ↦ ¬ P f), term f := by
    rw [pOut_basis_expansion, pOutTruncated_def]
    have hsplit := Finset.sum_filter_add_sum_filter_not S P term; linarith
  rw [hdiff]
  refine ⟨Finset.sum_nonneg fun f _ ↦ mul_nonneg (basisOutCoeff_nonneg K ops f)
    (errorBasisTerm_nonneg hp₀ hpI hpC hpT), ?_⟩
  let prodTerm : ℕ × ℕ × ℕ × ℕ → ℝ := fun f ↦
    binomTerm n f.1 p₀ * binomTerm g₁ f.2.1 pI * binomTerm g₂ f.2.2.1 pC *
      binomTerm g₃ f.2.2.2 pT
  have hterm_le : ∀ f ∈ S, term f ≤ prodTerm f := fun f hf ↦ by
    have hcoeff := (basisOutCoeff_le_sum_basisDistCoeff K ops f).trans_eq
      (sum_basisDistCoeff_eq ops hf)
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (errorBasisTerm_nonneg (n := n) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃)
        (f₀ := f.1) (f₁ := f.2.1) (f₂ := f.2.2.1) (f₃ := f.2.2.2) hp₀ hpI hpC hpT)
    refine hmul.trans_eq ?_
    have h2 : (2 : ℝ) ^ f.2.1 * (pI / 2) ^ f.2.1 = pI ^ f.2.1 := by
      rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)]
    have h4 : (4 : ℝ) ^ f.2.2.1 * (pC / 4) ^ f.2.2.1 = pC ^ f.2.2.1 := by
      rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)]
    have h8 : (8 : ℝ) ^ f.2.2.2 * (pT / 8) ^ f.2.2.2 = pT ^ f.2.2.2 := by
      rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)]
    dsimp [term, prodTerm, binomTerm]; rw [errorBasisTerm_def]
    calc _ = ((n.choose f.1 : ℝ) * p₀ ^ f.1 * (1 - p₀) ^ (n - f.1)) *
          ((g₁.choose f.2.1 : ℝ) * (2 ^ f.2.1 * (pI / 2) ^ f.2.1) * (1 - pI) ^ (g₁ - f.2.1)) *
          ((g₂.choose f.2.2.1 : ℝ) * (4 ^ f.2.2.1 * (pC / 4) ^ f.2.2.1) *
            (1 - pC) ^ (g₂ - f.2.2.1)) *
          ((g₃.choose f.2.2.2 : ℝ) * (8 ^ f.2.2.2 * (pT / 8) ^ f.2.2.2) *
            (1 - pT) ^ (g₃ - f.2.2.2)) := by ring
      _ = _ := by rw [h2, h4, h8]
  have hle1 := Finset.sum_le_sum fun f (hf : f ∈ S.filter fun f ↦ ¬ P f) ↦
    hterm_le f (Finset.mem_filter.mp hf).1
  let S₀ := Finset.Ioc B₀ n ×ˢ Finset.range (g₁ + 1) ×ˢ
    Finset.range (g₂ + 1) ×ˢ Finset.range (g₃ + 1)
  let S₁ := Finset.range (n + 1) ×ˢ Finset.Ioc B₁ g₁ ×ˢ
    Finset.range (g₂ + 1) ×ˢ Finset.range (g₃ + 1)
  let S₂ := Finset.range (n + 1) ×ˢ Finset.range (g₁ + 1) ×ˢ
    Finset.Ioc B₂ g₂ ×ˢ Finset.range (g₃ + 1)
  let S₃ := Finset.range (n + 1) ×ˢ Finset.range (g₁ + 1) ×ˢ
    Finset.range (g₂ + 1) ×ˢ Finset.Ioc B₃ g₃
  have hsub : S.filter (fun f ↦ ¬ P f) ⊆ S₀ ∪ S₁ ∪ S₂ ∪ S₃ := by
    intro f hf
    obtain ⟨hfS, hnot⟩ := Finset.mem_filter.mp hf
    rw [mem_errorIndexSet_iff] at hfS
    simp only [S₀, S₁, S₂, S₃, Finset.mem_union, Finset.mem_product, Finset.mem_Ioc,
      Finset.mem_range, P] at hnot ⊢
    omega
  have hprod_nonneg : ∀ f, 0 ≤ prodTerm f := fun f ↦
    mul_nonneg (mul_nonneg (mul_nonneg (binomTerm_nonneg hp₀) (binomTerm_nonneg hpI))
      (binomTerm_nonneg hpC)) (binomTerm_nonneg hpT)
  have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦ hprod_nonneg f
  have hu1 := sum_union_le_of_nonneg (S₀ ∪ S₁ ∪ S₂) S₃ fun f _ ↦ hprod_nonneg f
  have hu2 := sum_union_le_of_nonneg (S₀ ∪ S₁) S₂ fun f _ ↦ hprod_nonneg f
  have hu3 := sum_union_le_of_nonneg S₀ S₁ fun f _ ↦ hprod_nonneg f
  have hbox : ∀ A₀ A₁ A₂ A₃, ∑ f ∈ A₀ ×ˢ A₁ ×ˢ A₂ ×ˢ A₃, prodTerm f =
      (∑ i ∈ A₀, binomTerm n i p₀) * (∑ j ∈ A₁, binomTerm g₁ j pI) *
        (∑ k ∈ A₂, binomTerm g₂ k pC) * (∑ l ∈ A₃, binomTerm g₃ l pT) := fun A₀ A₁ A₂ A₃ ↦
    sum_product4 (binomTerm n · p₀) (binomTerm g₁ · pI) (binomTerm g₂ · pC) (binomTerm g₃ · pT)
  have hs0 : ∑ f ∈ S₀, prodTerm f = ∑ i ∈ Finset.Ioc B₀ n, binomTerm n i p₀ := by
    rw [hbox, sum_range_binomTerm, sum_range_binomTerm, sum_range_binomTerm]; ring
  have hs1 : ∑ f ∈ S₁, prodTerm f = ∑ i ∈ Finset.Ioc B₁ g₁, binomTerm g₁ i pI := by
    rw [hbox, sum_range_binomTerm, sum_range_binomTerm, sum_range_binomTerm]; ring
  have hs2 : ∑ f ∈ S₂, prodTerm f = ∑ i ∈ Finset.Ioc B₂ g₂, binomTerm g₂ i pC := by
    rw [hbox, sum_range_binomTerm, sum_range_binomTerm, sum_range_binomTerm]; ring
  have hs3 : ∑ f ∈ S₃, prodTerm f = ∑ i ∈ Finset.Ioc B₃ g₃, binomTerm g₃ i pT := by
    rw [hbox, sum_range_binomTerm, sum_range_binomTerm, sum_range_binomTerm]; ring
  calc ∑ f ∈ S with ¬P f, term f
      ≤ ∑ f ∈ S with ¬P f, prodTerm f := hle1
    _ ≤ ∑ f ∈ S₀ ∪ S₁ ∪ S₂ ∪ S₃, prodTerm f := hle2
    _ ≤ ∑ f ∈ S₀ ∪ S₁ ∪ S₂, prodTerm f + ∑ f ∈ S₃, prodTerm f := hu1
    _ ≤ (∑ f ∈ S₀ ∪ S₁, prodTerm f + ∑ f ∈ S₂, prodTerm f) + ∑ f ∈ S₃, prodTerm f := by linarith
    _ ≤ ((∑ f ∈ S₀, prodTerm f + ∑ f ∈ S₁, prodTerm f) + ∑ f ∈ S₂, prodTerm f) +
          ∑ f ∈ S₃, prodTerm f := by linarith
    _ = _ := by rw [hs0, hs1, hs2, hs3]; rfl

/-! ### Bitmask evaluators for `basisOutCoeff` on `Fin n` -/

private def maskToVec (n m : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if m.testBit i.1 then 1 else 0

private lemma maskToVec_zero (n : ℕ) : maskToVec n 0 = 0 := by
  ext i; simp [maskToVec]

private lemma testBit_one_shiftLeft (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma maskToVec_xor_shift (n m t : ℕ) :
    maskToVec n (m ^^^ (1 <<< t)) =
      fun i ↦ if i.1 = t then maskToVec n m i + 1 else maskToVec n m i := by
  ext i
  by_cases hi : i.1 = t
  · simp only [maskToVec, Nat.testBit_xor, testBit_one_shiftLeft, hi, decide_true, ↓reduceIte]
    cases m.testBit t <;> decide
  · have hne : t ≠ i.1 := fun h ↦ hi h.symm
    simp only [maskToVec, Nat.testBit_xor, testBit_one_shiftLeft, hi, ↓reduceIte, hne,
      decide_false]
    cases m.testBit i.1 <;> decide

private lemma maskToVec_xor_one_shift {n : ℕ} (m : ℕ) (q : Fin n) :
    maskToVec n (m ^^^ (1 <<< q.1)) = maskToVec n m + Pi.single q (1 : ZMod 2) := by
  rw [maskToVec_xor_shift]
  ext i
  by_cases hi : i = q
  · subst hi; simp
  · have hne : i.1 ≠ q.1 := Fin.val_ne_of_ne hi
    simp [hne, hi]

private def maskStepGate {n : ℕ} (m : ℕ) : Gate (Fin n) → ℕ
  | .cnot c t _ => if m.testBit c.1 then m ^^^ (1 <<< t.1) else m
  | .toffoli c₁ c₂ t _ _ _ =>
      if m.testBit c₁.1 && m.testBit c₂.1 then m ^^^ (1 <<< t.1) else m

private def maskRunGates {n : ℕ} (circ : List (Gate (Fin n))) (m : ℕ) : ℕ :=
  circ.foldl maskStepGate m

private def maskStepOp {n : ℕ} (m : ℕ) : NoisyOp (Fin n) → ℕ
  | .idle _ => m
  | .gate g => maskStepGate m g

private def maskRunOps {n : ℕ} (ops : List (NoisyOp (Fin n))) (m : ℕ) : ℕ :=
  ops.foldl maskStepOp m

private lemma maskToVec_maskStepGate {n : ℕ} (m : ℕ) (g : Gate (Fin n)) :
    maskToVec n (maskStepGate m g) = gatePerm g (maskToVec n m) := by
  cases g with
  | cnot c t hct =>
    ext i; simp only [maskStepGate]
    by_cases hc : m.testBit c.1 = true
    · simp only [hc, ↓reduceIte, maskToVec_xor_shift]
      by_cases hi : i = t
      · subst hi; simp [maskToVec, hc]
      · simp [Fin.val_ne_of_ne hi, Function.update_of_ne hi]
    · have hcf : m.testBit c.1 = false := Bool.eq_false_iff.mpr hc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      by_cases hi : i = t
      · subst hi; simp [maskToVec, hcf]
      · rw [gatePerm_cnot_apply, Function.update_of_ne hi]
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    ext i; simp only [maskStepGate]
    by_cases hc : (m.testBit c₁.1 && m.testBit c₂.1) = true
    · obtain ⟨hc₁, hc₂⟩ := Bool.and_eq_true_iff.mp hc
      simp only [hc, ↓reduceIte, maskToVec_xor_shift]
      by_cases hi : i = t
      · subst hi; simp [maskToVec, hc₁, hc₂]
      · simp [Fin.val_ne_of_ne hi, Function.update_of_ne hi]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      by_cases hi : i = t
      · subst hi; simp only [gatePerm_toffoli_apply_target, maskToVec]
        cases h1 : m.testBit c₁.1 <;> cases h2 : m.testBit c₂.1 <;> simp_all
      · rw [gatePerm_toffoli_apply, Function.update_of_ne hi]

private lemma maskToVec_maskRunGates {n : ℕ} (circ : List (Gate (Fin n))) (m : ℕ) :
    maskToVec n (maskRunGates circ m) = circuitPerm circ (maskToVec n m) := by
  induction circ generalizing m with
  | nil => rfl
  | cons g gs ih =>
    simp only [maskRunGates, List.foldl_cons, circuitPerm_cons_apply]
    rw [← maskRunGates, ih, maskToVec_maskStepGate]

private lemma maskToVec_maskStepOp {n : ℕ} (m : ℕ) (op : NoisyOp (Fin n)) :
    maskToVec n (maskStepOp m op) = op.perm (maskToVec n m) := by
  cases op with
  | idle _ => rfl
  | gate g => exact maskToVec_maskStepGate m g

private lemma maskToVec_maskRunOps {n : ℕ} (ops : List (NoisyOp (Fin n))) (m : ℕ) :
    maskToVec n (maskRunOps ops m) = opsPerm ops (maskToVec n m) := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    simp only [maskRunOps, List.foldl_cons, opsPerm_cons, Equiv.Perm.mul_apply]
    rw [← maskRunOps, ih, maskToVec_maskStepOp]

private def maskOutWeight : List ℕ → ℕ → ℕ
  | [], _ => 0
  | k :: ks, m => (if m.testBit k then 1 else 0) + maskOutWeight ks m

private lemma outputErrorWeight_maskToVec {n : ℕ} {K : Finset (Fin n)} {ks : List ℕ}
    (hnd : ks.Nodup) (hlt : ∀ k ∈ ks, k < n) (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks)
    (m : ℕ) :
    outputErrorWeight K (maskToVec n m) = maskOutWeight ks m := by
  have hsum : (K.filter fun q ↦ maskToVec n m q ≠ 0).card =
      ∑ q ∈ K, if maskToVec n m q ≠ 0 then 1 else 0 := by simp [Finset.card_filter]
  rw [outputErrorWeight_def, hsum]
  clear hsum
  induction ks generalizing K with
  | nil =>
    have hK0 : K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      simpa using (hK q).mp hq
    subst hK0; rfl
  | cons k ks ih =>
    have hklt : k < n := hlt k List.mem_cons_self
    let k' : Fin n := ⟨k, hklt⟩
    rw [List.nodup_cons] at hnd
    have hkK : k' ∈ K := (hK k').mpr List.mem_cons_self
    let K' := K.erase k'
    have hK' : ∀ q : Fin n, q ∈ K' ↔ q.1 ∈ ks := fun q ↦ by
      simp only [K', Finset.mem_erase, ne_eq, Fin.ext_iff, k']
      constructor
      · rintro ⟨hne, hq⟩
        rcases List.mem_cons.mp ((hK q).mp hq) with hqk | hqks
        · exact absurd hqk hne
        · exact hqks
      · intro hqks
        refine ⟨fun hqk ↦ hnd.1 (hqk ▸ hqks), (hK q).mpr (List.mem_cons_of_mem _ hqks)⟩
    have ihK := ih hnd.2 (fun a ha ↦ hlt a (List.mem_cons_of_mem _ ha)) hK'
    rw [← Finset.add_sum_erase K _ hkK, ihK, maskOutWeight]
    congr 1; dsimp [maskToVec, k']
    by_cases h : m.testBit k = true <;> simp [h]

private def pairAdd : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: xs => (x + y) :: pairAdd xs

private lemma pairAdd_sum (l : List ℕ) : (pairAdd l).sum = l.sum := by
  match l with
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs =>
    simp only [pairAdd, List.sum_cons, pairAdd_sum xs]
    omega

private def halfLen : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | _ :: _ :: xs => halfLen xs + 1

private def treeSumAux : ℕ → List ℕ → ℕ
  | 0, l => l.sum
  | _ + 1, [] => 0
  | _ + 1, [x] => x
  | k + 1, l => treeSumAux k (pairAdd l)

private lemma treeSumAux_eq_sum (k : ℕ) (l : List ℕ) : treeSumAux k l = l.sum := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    match l with
    | [] => rfl
    | [x] => rfl
    | x :: y :: xs => simp only [treeSumAux, ih, pairAdd_sum]

private def treeSum (l : List ℕ) : ℕ := treeSumAux (halfLen l) l

private lemma treeSum_eq_sum (l : List ℕ) : treeSum l = l.sum := treeSumAux_eq_sum _ l

private def opsGates {n : ℕ} : List (NoisyOp (Fin n)) → List (Gate (Fin n))
  | [] => []
  | .idle _ :: ops => opsGates ops
  | .gate g :: ops => g :: opsGates ops

private lemma maskRunOps_eq_maskRunGates {n : ℕ} (ops : List (NoisyOp (Fin n))) (m : ℕ) :
    maskRunOps ops m = maskRunGates (opsGates ops) m := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | idle _ => exact ih m
    | gate g => exact ih (maskStepGate m g)

private def maskSingleIdleAux {n : ℕ} (ks : List ℕ) (m : ℕ) (gts : List (Gate (Fin n))) :
    List (NoisyOp (Fin n)) → List ℕ
  | [] => []
  | .idle q :: ops =>
      (maskOutWeight ks (maskRunGates gts m) +
        maskOutWeight ks (maskRunGates gts (m ^^^ (1 <<< q.1)))) ::
        maskSingleIdleAux ks m gts ops
  | .gate g :: ops =>
      match gts with
      | [] => []
      | _ :: gts' => maskSingleIdleAux ks (maskStepGate m g) gts' ops

private lemma maskStepGate_zero {n : ℕ} (g : Gate (Fin n)) : maskStepGate 0 g = 0 := by
  cases g <;> simp [maskStepGate]

private lemma maskRunGates_zero {n : ℕ} (circ : List (Gate (Fin n))) :
    maskRunGates circ 0 = 0 := by
  induction circ with
  | nil => rfl
  | cons g gs ih => simp only [maskRunGates, List.foldl_cons, maskStepGate_zero]; exact ih

private lemma maskOutWeight_zero (ks : List ℕ) : maskOutWeight ks 0 = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [maskOutWeight, ih]

private def maskSingleIdleZeroAux {n : ℕ} (ks : List ℕ) (gts : List (Gate (Fin n))) :
    List (NoisyOp (Fin n)) → List ℕ
  | [] => []
  | .idle q :: ops =>
      maskOutWeight ks (maskRunGates gts (1 <<< q.1)) :: maskSingleIdleZeroAux ks gts ops
  | .gate _ :: ops =>
      match gts with
      | [] => []
      | _ :: gts' => maskSingleIdleZeroAux ks gts' ops

private def maskSingleCNOTAux {n : ℕ} (ks : List ℕ) (m : ℕ) (gts : List (Gate (Fin n))) :
    List (NoisyOp (Fin n)) → List ℕ
  | [] => []
  | .idle _ :: ops => maskSingleCNOTAux ks m gts ops
  | .gate (.cnot c t h) :: ops =>
      match gts with
      | [] => []
      | _ :: gts' =>
          (maskOutWeight ks (maskRunGates gts' m) +
            maskOutWeight ks (maskRunGates gts' (m ^^^ (1 <<< c.1))) +
            maskOutWeight ks (maskRunGates gts' (m ^^^ (1 <<< t.1))) +
            maskOutWeight ks (maskRunGates gts' (m ^^^ (1 <<< c.1) ^^^ (1 <<< t.1)))) ::
            maskSingleCNOTAux ks (maskStepGate m (.cnot c t h)) gts' ops
  | .gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂) :: ops =>
      match gts with
      | [] => []
      | _ :: gts' =>
          maskSingleCNOTAux ks (maskStepGate m (.toffoli c₁ c₂ t h₁₂ h₁ h₂)) gts' ops

private def maskSingleToffoliAux {n : ℕ} (ks : List ℕ) (m : ℕ) (gts : List (Gate (Fin n))) :
    List (NoisyOp (Fin n)) → List ℕ
  | [] => []
  | .idle _ :: ops => maskSingleToffoliAux ks m gts ops
  | .gate (.cnot c t h) :: ops =>
      match gts with
      | [] => []
      | _ :: gts' => maskSingleToffoliAux ks (maskStepGate m (.cnot c t h)) gts' ops
  | .gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂) :: ops =>
      match gts with
      | [] => []
      | _ :: gts' =>
          (maskOutWeight ks (maskRunGates gts' m) +
            maskOutWeight ks (maskRunGates gts' (m ^^^ (1 <<< c₁.1))) +
            maskOutWeight ks (maskRunGates gts' (m ^^^ (1 <<< c₂.1))) +
            maskOutWeight ks (maskRunGates gts' (m ^^^ (1 <<< c₁.1) ^^^ (1 <<< c₂.1))) +
            maskOutWeight ks (maskRunGates gts' (m ^^^ (1 <<< t.1))) +
            maskOutWeight ks (maskRunGates gts' (m ^^^ (1 <<< c₁.1) ^^^ (1 <<< t.1))) +
            maskOutWeight ks (maskRunGates gts' (m ^^^ (1 <<< c₂.1) ^^^ (1 <<< t.1))) +
            maskOutWeight ks
              (maskRunGates gts' (m ^^^ (1 <<< c₁.1) ^^^ (1 <<< c₂.1) ^^^ (1 <<< t.1)))) ::
            maskSingleToffoliAux ks (maskStepGate m (.toffoli c₁ c₂ t h₁₂ h₁ h₂)) gts' ops

private def maskDoubleIdleAux {n : ℕ} (ks : List ℕ) (m : ℕ) (gts : List (Gate (Fin n))) :
    List (NoisyOp (Fin n)) → List ℕ
  | [] => []
  | .idle q :: ops =>
      (treeSum (maskSingleIdleAux ks m gts ops) +
        treeSum (maskSingleIdleAux ks (m ^^^ (1 <<< q.1)) gts ops)) ::
        maskDoubleIdleAux ks m gts ops
  | .gate g :: ops =>
      match gts with
      | [] => []
      | _ :: gts' => maskDoubleIdleAux ks (maskStepGate m g) gts' ops

private lemma singleIdleErrorSum_idle {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (x₀ : ι → ZMod 2) (q : ι) (ops : List (NoisyOp ι)) :
    singleIdleErrorSum K x₀ (.idle q :: ops) =
      singleIdleErrorSum K x₀ ops + outputErrorWeight K (opsPerm ops x₀) +
        outputErrorWeight K (opsPerm ops (x₀ + Pi.single q 1)) := rfl

private lemma singleIdleErrorSum_gate {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (x₀ : ι → ZMod 2) (g : Gate ι) (ops : List (NoisyOp ι)) :
    singleIdleErrorSum K x₀ (.gate g :: ops) = singleIdleErrorSum K (gatePerm g x₀) ops := rfl

private lemma singleCNOTErrorSum_idle {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (x₀ : ι → ZMod 2) (q : ι) (ops : List (NoisyOp ι)) :
    singleCNOTErrorSum K x₀ (.idle q :: ops) = singleCNOTErrorSum K x₀ ops := rfl

private lemma singleCNOTErrorSum_cnot {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (x₀ : ι → ZMod 2) (c t : ι) (h : c ≠ t) (ops : List (NoisyOp ι)) :
    singleCNOTErrorSum K x₀ (.gate (.cnot c t h) :: ops) =
      singleCNOTErrorSum K (gatePerm (.cnot c t h) x₀) ops +
        (outputErrorWeight K (opsPerm ops x₀) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single t 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c 1 + Pi.single t 1))) := rfl

private lemma singleCNOTErrorSum_toffoli {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (x₀ : ι → ZMod 2) (c₁ c₂ t : ι) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (ops : List (NoisyOp ι)) :
    singleCNOTErrorSum K x₀ (.gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂) :: ops) =
      singleCNOTErrorSum K (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) x₀) ops := rfl

private lemma singleToffoliErrorSum_idle {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (x₀ : ι → ZMod 2) (q : ι) (ops : List (NoisyOp ι)) :
    singleToffoliErrorSum K x₀ (.idle q :: ops) = singleToffoliErrorSum K x₀ ops := rfl

private lemma singleToffoliErrorSum_cnot {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (x₀ : ι → ZMod 2) (c t : ι) (h : c ≠ t) (ops : List (NoisyOp ι)) :
    singleToffoliErrorSum K x₀ (.gate (.cnot c t h) :: ops) =
      singleToffoliErrorSum K (gatePerm (.cnot c t h) x₀) ops := rfl

private lemma singleToffoliErrorSum_toffoli {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (x₀ : ι → ZMod 2) (c₁ c₂ t : ι) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (ops : List (NoisyOp ι)) :
    singleToffoliErrorSum K x₀ (.gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂) :: ops) =
      singleToffoliErrorSum K (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) x₀) ops +
        (outputErrorWeight K (opsPerm ops x₀) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₁ 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₂ 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₁ 1 + Pi.single c₂ 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single t 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₁ 1 + Pi.single t 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₂ 1 + Pi.single t 1)) +
         outputErrorWeight K
           (opsPerm ops (x₀ + Pi.single c₁ 1 + Pi.single c₂ 1 + Pi.single t 1))) := rfl

private lemma doubleIdleErrorSum_idle {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (x₀ : ι → ZMod 2) (q : ι) (ops : List (NoisyOp ι)) :
    doubleIdleErrorSum K x₀ (.idle q :: ops) =
      doubleIdleErrorSum K x₀ ops +
        singleIdleErrorSum K x₀ ops +
        singleIdleErrorSum K (x₀ + Pi.single q 1) ops := rfl

private lemma doubleIdleErrorSum_gate {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (x₀ : ι → ZMod 2) (g : Gate ι) (ops : List (NoisyOp ι)) :
    doubleIdleErrorSum K x₀ (.gate g :: ops) =
      doubleIdleErrorSum K (gatePerm g x₀) ops := rfl

private lemma singleIdleErrorSum_maskToVec {n : ℕ} {K : Finset (Fin n)} {ks : List ℕ}
    (hnd : ks.Nodup) (hlt : ∀ k ∈ ks, k < n) (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks)
    (ops : List (NoisyOp (Fin n))) (m : ℕ) :
    singleIdleErrorSum K (maskToVec n m) ops =
      treeSum (maskSingleIdleAux ks m (opsGates ops) ops) := by
  rw [treeSum_eq_sum]
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | idle q =>
      simp only [singleIdleErrorSum_idle, opsGates, maskSingleIdleAux, List.sum_cons, ih m,
        ← maskToVec_xor_one_shift m q, ← maskToVec_maskRunOps, maskRunOps_eq_maskRunGates,
        outputErrorWeight_maskToVec hnd hlt hK]
      omega
    | gate g =>
      simp only [singleIdleErrorSum_gate, opsGates, maskSingleIdleAux,
        ← maskToVec_maskStepGate m g, ih]

private lemma singleIdleErrorSum_zero_maskToVec {n : ℕ} {K : Finset (Fin n)} {ks : List ℕ}
    (hnd : ks.Nodup) (hlt : ∀ k ∈ ks, k < n) (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks)
    (ops : List (NoisyOp (Fin n))) :
    singleIdleErrorSum K 0 ops =
      treeSum (maskSingleIdleZeroAux ks (opsGates ops) ops) := by
  rw [← maskToVec_zero n, singleIdleErrorSum_maskToVec hnd hlt hK, treeSum_eq_sum, treeSum_eq_sum]
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | idle q =>
      simp only [opsGates, maskSingleIdleAux, maskSingleIdleZeroAux, List.sum_cons,
        maskRunGates_zero, maskOutWeight_zero, Nat.zero_xor, zero_add, ih]
    | gate g =>
      simpa only [opsGates, maskSingleIdleAux, maskSingleIdleZeroAux, maskStepGate_zero] using ih

private lemma singleCNOTErrorSum_maskToVec {n : ℕ} {K : Finset (Fin n)} {ks : List ℕ}
    (hnd : ks.Nodup) (hlt : ∀ k ∈ ks, k < n) (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks)
    (ops : List (NoisyOp (Fin n))) (m : ℕ) :
    singleCNOTErrorSum K (maskToVec n m) ops =
      treeSum (maskSingleCNOTAux ks m (opsGates ops) ops) := by
  rw [treeSum_eq_sum]
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | idle _ => simp only [singleCNOTErrorSum_idle, opsGates, maskSingleCNOTAux, ih]
    | gate g => cases g with
      | cnot c t h =>
        simp only [singleCNOTErrorSum_cnot, opsGates, maskSingleCNOTAux, List.sum_cons,
          ← maskToVec_maskStepGate m (.cnot c t h), ih, ← maskToVec_xor_one_shift,
          ← maskToVec_maskRunOps, maskRunOps_eq_maskRunGates,
          outputErrorWeight_maskToVec hnd hlt hK]
        omega
      | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
        simp only [singleCNOTErrorSum_toffoli, opsGates, maskSingleCNOTAux,
          ← maskToVec_maskStepGate m (.toffoli c₁ c₂ t h₁₂ h₁ h₂), ih]

private lemma singleToffoliErrorSum_maskToVec {n : ℕ} {K : Finset (Fin n)} {ks : List ℕ}
    (hnd : ks.Nodup) (hlt : ∀ k ∈ ks, k < n) (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks)
    (ops : List (NoisyOp (Fin n))) (m : ℕ) :
    singleToffoliErrorSum K (maskToVec n m) ops =
      treeSum (maskSingleToffoliAux ks m (opsGates ops) ops) := by
  rw [treeSum_eq_sum]
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | idle _ => simp only [singleToffoliErrorSum_idle, opsGates, maskSingleToffoliAux, ih]
    | gate g => cases g with
      | cnot c t h =>
        simp only [singleToffoliErrorSum_cnot, opsGates, maskSingleToffoliAux,
          ← maskToVec_maskStepGate m (.cnot c t h), ih]
      | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
        simp only [singleToffoliErrorSum_toffoli, opsGates, maskSingleToffoliAux, List.sum_cons,
          ← maskToVec_maskStepGate m (.toffoli c₁ c₂ t h₁₂ h₁ h₂), ih,
          ← maskToVec_xor_one_shift, ← maskToVec_maskRunOps, maskRunOps_eq_maskRunGates,
          outputErrorWeight_maskToVec hnd hlt hK]
        omega

private lemma doubleIdleErrorSum_maskToVec {n : ℕ} {K : Finset (Fin n)} {ks : List ℕ}
    (hnd : ks.Nodup) (hlt : ∀ k ∈ ks, k < n) (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks)
    (ops : List (NoisyOp (Fin n))) (m : ℕ) :
    doubleIdleErrorSum K (maskToVec n m) ops =
      treeSum (maskDoubleIdleAux ks m (opsGates ops) ops) := by
  rw [treeSum_eq_sum]
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | idle q =>
      simp only [doubleIdleErrorSum_idle, opsGates, maskDoubleIdleAux, List.sum_cons, ih m,
        singleIdleErrorSum_maskToVec hnd hlt hK, ← maskToVec_xor_one_shift m q]
      omega
    | gate g =>
      simp only [doubleIdleErrorSum_gate, opsGates, maskDoubleIdleAux,
        ← maskToVec_maskStepGate m g, ih]

private def weightMasks : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | 0, _ + 1 => []
  | n + 1, k + 1 => weightMasks n (k + 1) ++ (weightMasks n k).map (· ||| (1 <<< n))

private lemma lt_two_pow_of_mem_weightMasks :
    ∀ {n k m : ℕ}, m ∈ weightMasks n k → m < 2 ^ n
  | _, 0, m, hm => by
    simp only [weightMasks, List.mem_singleton] at hm; subst hm; exact Nat.two_pow_pos _
  | 0, _ + 1, _, hm => by simp [weightMasks] at hm
  | n + 1, k + 1, m, hm => by
    simp only [weightMasks, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨m', hm', rfl⟩
    · exact (lt_two_pow_of_mem_weightMasks hm).trans
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
    · have h1 : 1 <<< n < 2 ^ (n + 1) := by
        rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
      exact Nat.or_lt_two_pow ((lt_two_pow_of_mem_weightMasks hm').trans
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))) h1

private lemma maskToVec_succ_of_lt {n m : ℕ} (hm : m < 2 ^ n) :
    maskToVec (n + 1) m = Fin.snoc (maskToVec n m) 0 := by
  ext j; induction j using Fin.lastCases with
  | last => simp [maskToVec, Nat.testBit_lt_two_pow hm]
  | cast i => simp [maskToVec]

private lemma maskToVec_succ_or (n m : ℕ) :
    maskToVec (n + 1) (m ||| (1 <<< n)) = Fin.snoc (maskToVec n m) 1 := by
  ext j; induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, maskToVec, Fin.val_last, Nat.testBit_or, testBit_one_shiftLeft]
    simp
  | cast i =>
    rw [Fin.snoc_castSucc, maskToVec, Fin.val_castSucc, Nat.testBit_or, testBit_one_shiftLeft,
      decide_eq_false (Nat.ne_of_gt i.2)]
    simp [maskToVec]

private lemma sum_powersetCard_eq_weightMasks :
    ∀ (n k : ℕ) (F : (Fin n → ZMod 2) → ℕ),
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          F (fun i ↦ if i ∈ s then 1 else 0) =
        ((weightMasks n k).map (fun m ↦ F (maskToVec n m))).sum
  | 0, 0, F => by
    have hvec : (fun i : Fin 0 ↦ (0 : ZMod 2)) = maskToVec 0 0 := funext fun i ↦ Fin.elim0 i
    simp [weightMasks, hvec]
  | 0, k + 1, F => by
    rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]; rfl
  | n + 1, 0, F => by
    have hvec : (fun _ : Fin (n + 1) ↦ (0 : ZMod 2)) = maskToVec (n + 1) 0 := by
      ext i; simp [maskToVec]
    simp [weightMasks, hvec]
  | n + 1, k + 1, F => by
    let u : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb
    have hnot : Fin.last n ∉ u := by
      simp only [u, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff,
        Fin.coe_castSuccEmb, Fin.val_last]
      rintro ⟨i, hi⟩; exact Nat.ne_of_lt i.isLt hi
    have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert (Fin.last n) u := by
      ext j; have hjlt : j.1 < n + 1 := j.isLt
      simp only [Finset.mem_univ, Finset.mem_insert, u, Finset.mem_map, true_and,
        Fin.ext_iff, Fin.coe_castSuccEmb, Fin.val_last, true_iff]
      by_cases hj : j.1 = n
      · exact Or.inl hj
      · exact Or.inr ⟨⟨j.1, by omega⟩, rfl⟩
    let G : Finset (Fin (n + 1)) → ℕ := fun s ↦ F (fun i ↦ if i ∈ s then 1 else 0)
    have hsplit : ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1), G s =
        ∑ s ∈ u.powersetCard (k + 1), G s +
          ∑ s ∈ u.powersetCard k, G (insert (Fin.last n) s) := by
      rw [huniv, Finset.powersetCard_succ_insert hnot]
      have hdisj : Disjoint (u.powersetCard (k + 1))
          ((u.powersetCard k).image (insert (Fin.last n))) := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
        exact hnot ((Finset.mem_powersetCard.mp hs1).1 (Finset.mem_insert_self _ _))
      rw [Finset.sum_union hdisj, Finset.sum_image]
      intro t₁ ht₁ t₂ ht₂ hteq
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at ht₁ ht₂
      ext x; by_cases hx : x = Fin.last n
      · subst hx; exact iff_of_false (fun hm ↦ hnot (ht₁.1 hm)) (fun hm ↦ hnot (ht₂.1 hm))
      · simpa [Finset.mem_insert, hx] using Finset.ext_iff.mp hteq x
    have hmap1 : ∑ s ∈ u.powersetCard (k + 1), G s =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
          F (Fin.snoc (fun i ↦ if i ∈ s then 1 else 0) 0) := by
      dsimp [u]; rw [Finset.powersetCard_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [G]; congr 1; ext j
      induction j using Fin.lastCases with | last => simp | cast i => simp
    have hmap2 : ∑ s ∈ u.powersetCard k, G (insert (Fin.last n) s) =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          F (Fin.snoc (fun i ↦ if i ∈ s then 1 else 0) 1) := by
      dsimp [u]; rw [Finset.powersetCard_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [G]; congr 1; ext j
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp [Fin.castSucc_ne_last i]
    have hih1 := sum_powersetCard_eq_weightMasks n (k + 1) (fun x ↦ F (Fin.snoc x 0))
    have hih2 := sum_powersetCard_eq_weightMasks n k (fun x ↦ F (Fin.snoc x 1))
    have hlist1 : (weightMasks n (k + 1)).map (fun m ↦ F (Fin.snoc (maskToVec n m) 0)) =
        (weightMasks n (k + 1)).map (fun m ↦ F (maskToVec (n + 1) m)) :=
      List.map_congr_left fun m hm ↦ by rw [maskToVec_succ_of_lt (lt_two_pow_of_mem_weightMasks hm)]
    have hlist2 : (weightMasks n k).map (fun m ↦ F (Fin.snoc (maskToVec n m) 1)) =
        ((weightMasks n k).map (· ||| (1 <<< n))).map (fun m ↦ F (maskToVec (n + 1) m)) := by
      rw [List.map_map]; exact List.map_congr_left fun m _ ↦ by
        dsimp [Function.comp_def]; rw [maskToVec_succ_or n m]
    rw [hsplit, hmap1, hmap2, hih1, hih2, hlist1, hlist2, weightMasks, List.map_append,
      List.sum_append]

/-! ### Pure `Nat`-bitmask greedy scheduler equivalent to `toNoisyOps` -/

private def gateMask {n : ℕ} : Gate (Fin n) → ℕ
  | .cnot c t _ => (1 <<< c.1) ||| (1 <<< t.1)
  | .toffoli c₁ c₂ t _ _ _ => (1 <<< c₁.1) ||| (1 <<< c₂.1) ||| (1 <<< t.1)

private def maskGreedyAux {n : ℕ} :
    List (Gate (Fin n)) → List (Gate (Fin n)) → ℕ → List (List (Gate (Fin n)))
  | [], cur, _ => if cur.isEmpty then [] else [cur.reverse]
  | g :: gs, cur, used =>
      let gm := gateMask g
      if gm &&& used = 0 then maskGreedyAux gs (g :: cur) (gm ||| used)
      else cur.reverse :: maskGreedyAux gs [g] gm

private def maskFinRound {n : ℕ} (r : List (Gate (Fin n))) : List (NoisyOp (Fin n)) :=
  let active := r.foldr (fun g s ↦ gateMask g ||| s) 0
  r.map NoisyOp.gate ++
    (((List.finRange n).filter fun q ↦ !active.testBit q.1).map NoisyOp.idle)

private def maskGreedyOps {n : ℕ} (circ : List (Gate (Fin n))) : List (NoisyOp (Fin n)) :=
  ((maskGreedyAux circ [] 0).map (maskFinRound (n := n))).flatten

private def maskScheduleOps {n : ℕ} (S : ParallelSchedule (Fin n)) : List (NoisyOp (Fin n)) :=
  (S.rounds.map (maskFinRound (n := n))).flatten

private def HasMask {n : ℕ} (s : Finset (Fin n)) (m : ℕ) : Prop :=
  m < 2 ^ n ∧ ∀ q : Fin n, m.testBit q.1 = decide (q ∈ s)

private lemma hasMask_empty (n : ℕ) : HasMask (∅ : Finset (Fin n)) 0 :=
  ⟨Nat.two_pow_pos n, fun q ↦ by simp⟩

private lemma one_shiftLeft_lt {n : ℕ} (q : Fin n) : 1 <<< q.1 < 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) q.isLt

private lemma hasMask_gateMask {n : ℕ} (g : Gate (Fin n)) : HasMask g.support (gateMask g) := by
  cases g with
  | cnot c t h =>
    refine ⟨Nat.or_lt_two_pow (one_shiftLeft_lt c) (one_shiftLeft_lt t), fun q ↦ ?_⟩
    simp_rw [gateMask, Nat.testBit_or, testBit_one_shiftLeft]
    simp [Fin.ext_iff, eq_comm]
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    refine ⟨Nat.or_lt_two_pow
      (Nat.or_lt_two_pow (one_shiftLeft_lt c₁) (one_shiftLeft_lt c₂))
      (one_shiftLeft_lt t), fun q ↦ ?_⟩
    simp_rw [gateMask, Nat.testBit_or, testBit_one_shiftLeft]
    simp [Fin.ext_iff, eq_comm, Bool.or_assoc]

private lemma hasMask_union {n : ℕ} {s₁ s₂ : Finset (Fin n)} {m₁ m₂ : ℕ}
    (h₁ : HasMask s₁ m₁) (h₂ : HasMask s₂ m₂) : HasMask (s₁ ∪ s₂) (m₁ ||| m₂) :=
  ⟨Nat.or_lt_two_pow h₁.1 h₂.1, fun q ↦ by simp [Nat.testBit_or, h₁.2 q, h₂.2 q]⟩

private lemma and_eq_zero_iff_disjoint {n : ℕ} {s₁ s₂ : Finset (Fin n)} {m₁ m₂ : ℕ}
    (h₁ : HasMask s₁ m₁) (h₂ : HasMask s₂ m₂) :
    (m₁ &&& m₂ = 0) ↔ Disjoint s₁ s₂ := by
  rw [Finset.disjoint_left]; constructor
  · intro hand q hq1 hq2
    have htb : (m₁ &&& m₂).testBit q.1 = false := by rw [hand, Nat.zero_testBit]
    rw [Nat.testBit_and, h₁.2 q, h₂.2 q] at htb; simp [hq1, hq2] at htb
  · intro hdisj; refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.zero_testBit, Nat.testBit_and]
    by_cases hi : i < n
    · have h1 := h₁.2 ⟨i, hi⟩; have h2 := h₂.2 ⟨i, hi⟩
      by_cases hm : (⟨i, hi⟩ : Fin n) ∈ s₁
      · simp [h1, h2, hm, hdisj hm]
      · simp [h1, hm]
    · have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (h₁.1.trans_le hpow), Bool.false_and]

private lemma greedyScheduleAux_eq_maskGreedyAux {n : ℕ} :
    ∀ (gs cur : List (Gate (Fin n))) (used : Finset (Fin n)) (usedMask : ℕ),
      HasMask used usedMask → greedyScheduleAux gs cur used = maskGreedyAux gs cur usedMask
  | [], _, _, _, _ => rfl
  | g :: gs, cur, used, usedMask, hm => by
    simp only [greedyScheduleAux, maskGreedyAux]
    have hgm := hasMask_gateMask g; have hdisj := and_eq_zero_iff_disjoint hgm hm
    by_cases hand : gateMask g &&& usedMask = 0
    · simp only [hand, ↓reduceIte, hdisj.mp hand]
      exact greedyScheduleAux_eq_maskGreedyAux gs (g :: cur) (g.support ∪ used)
        (gateMask g ||| usedMask) (hasMask_union hgm hm)
    · have hnd : ¬ Disjoint g.support used := fun h ↦ hand (hdisj.mpr h)
      simp only [hand, ↓reduceIte, hnd]
      exact congrArg (_ :: ·)
        (greedyScheduleAux_eq_maskGreedyAux gs [g] g.support (gateMask g) hgm)

private lemma hasMask_foldr {n : ℕ} (r : List (Gate (Fin n))) :
    HasMask (r.foldr (fun g s ↦ g.support ∪ s) ∅)
      (r.foldr (fun g s ↦ gateMask g ||| s) 0) := by
  induction r with
  | nil => exact hasMask_empty n
  | cons g gs ih => exact hasMask_union (hasMask_gateMask g) ih

private lemma finRoundToNoisyOps_eq_maskFinRound {n : ℕ} (r : List (Gate (Fin n))) :
    finRoundToNoisyOps r = maskFinRound r := by
  rw [finRoundToNoisyOps_def, maskFinRound]; dsimp only
  have hm := hasMask_foldr r
  congr 2; exact List.filter_congr fun q _ ↦ by simp [hm.2 q]

private lemma toNoisyOpsFin_eq_maskScheduleOps {n : ℕ} (S : ParallelSchedule (Fin n)) :
    S.toNoisyOpsFin = maskScheduleOps S := by
  rw [ParallelSchedule.toNoisyOpsFin_def, maskScheduleOps]
  exact congrArg List.flatten (List.map_congr_left fun r _ ↦ finRoundToNoisyOps_eq_maskFinRound r)

private lemma greedySchedule_toNoisyOpsFin_eq_maskGreedyOps {n : ℕ} (circ : List (Gate (Fin n))) :
    (greedySchedule circ).toNoisyOpsFin = maskGreedyOps circ := by
  rw [ParallelSchedule.toNoisyOpsFin_def, maskGreedyOps]
  have hr : (greedySchedule circ).rounds = maskGreedyAux circ [] 0 :=
    greedyScheduleAux_eq_maskGreedyAux circ [] ∅ 0 (hasMask_empty n)
  rw [hr]; exact congrArg List.flatten
    (List.map_congr_left fun r _ ↦ finRoundToNoisyOps_eq_maskFinRound r)

private lemma basisDistCoeff_toNoisyOpsFin {n : ℕ} (S : ParallelSchedule (Fin n)) :
    basisDistCoeff S.toNoisyOpsFin = basisDistCoeff S.toNoisyOps := by
  ext f x; rw [basisDistCoeff_def, basisDistCoeff_def, ParallelSchedule.toNoisyOpsFin_def,
    ParallelSchedule.toNoisyOps_def]
  suffices h : ∀ (rs : List (List (Gate (Fin n)))) c,
      evalBasisCoeff (rs.map finRoundToNoisyOps).flatten c =
        evalBasisCoeff (rs.map roundToNoisyOps).flatten c from
    congrFun (congrFun (h S.rounds initBasisCoeff) f) x
  intro rs; induction rs with
  | nil => intro c; rfl
  | cons r rs ih =>
    intro c; simp only [List.map_cons, List.flatten_cons, evalBasisCoeff_append]
    have hr : evalBasisCoeff (finRoundToNoisyOps r) c = evalBasisCoeff (roundToNoisyOps r) c := by
      rw [finRoundToNoisyOps_def, roundToNoisyOps_def, evalBasisCoeff_append, evalBasisCoeff_append]
      have hperm : ((List.finRange n).filter fun q ↦
            decide (q ∉ r.foldr (fun g s ↦ g.support ∪ s) ∅)).Perm
          (Finset.univ.filter fun q ↦ q ∉ r.foldr (fun g s ↦ g.support ∪ s) ∅).toList :=
        (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
          (Finset.nodup_toList _)).mpr fun q ↦ by simp
      exact evalBasisCoeff_idle_perm hperm _
    rw [hr]; exact ih _

private lemma opsPerm_map_idle {ι : Type*} [DecidableEq ι] (l : List ι) :
    opsPerm (l.map NoisyOp.idle) = 1 := by
  induction l with
  | nil => rfl
  | cons q qs ih => rw [List.map_cons, opsPerm_cons, NoisyOp.perm_idle, ih, mul_one]

private lemma opsPerm_toNoisyOpsFin {n : ℕ} (S : ParallelSchedule (Fin n)) :
    opsPerm S.toNoisyOpsFin = circuitPerm S.toCircuit := by
  rw [ParallelSchedule.toNoisyOpsFin_def, ParallelSchedule.toCircuit_def]
  induction S.rounds with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.flatten_cons, opsPerm_append, List.flatten_cons,
      circuitPerm_append, ih, finRoundToNoisyOps_def]
    dsimp only; rw [opsPerm_append, opsPerm_map_idle, one_mul, opsPerm_map_gate]

private lemma gbo {n : ℕ} (K : Finset (Fin n)) (circ : List (Gate (Fin n))) :
    basisOutCoeff K (greedySchedule circ).toNoisyOps = basisOutCoeff K (maskGreedyOps circ) := by
  ext f; rw [basisOutCoeff_def, basisOutCoeff_def, ← basisDistCoeff_toNoisyOpsFin,
    greedySchedule_toNoisyOpsFin_eq_maskGreedyOps]

private lemma greedy_opsPerm {n : ℕ} (circ : List (Gate (Fin n))) :
    opsPerm (greedySchedule circ).toNoisyOps = circuitPerm circ := by
  rw [opsPerm_toNoisyOps, greedySchedule_toCircuit]

private lemma perf_zero {n k e : ℕ} {K : Finset (Fin n)} {circ : List (Gate (Fin n))}
    (hpur : IsNKEPurification n k e K circ) {a : ℕ} (ha : a ≤ e) :
    basisOutCoeff K (greedySchedule circ).toNoisyOps (a, 0, 0, 0) = 0 := by
  rw [basisOutCoeff_perfect, greedy_opsPerm]
  exact perfectCoeff_eq_zero_of_isPurificationPerm K
    ((isNKEPurification_def _ _ _ _ _).mp hpur).2 ha

private lemma mPerf {n : ℕ} (K : Finset (Fin n)) (ks : List ℕ)
    {ops : List (NoisyOp (Fin n))} {circ : List (Gate (Fin n))}
    (hperm : opsPerm ops = circuitPerm circ) (a val kcard : ℕ) (valR : ℝ)
    (h : treeSum ((weightMasks n a).map (fun m ↦ maskOutWeight ks (maskRunGates circ m))) = val)
    (hnd : ks.Nodup := by decide) (hlt : ∀ k ∈ ks, k < n := by decide)
    (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks := by decide) (hkc : K.card = kcard := by decide)
    (hc : (val : ℝ) / (kcard : ℝ) = valR := by norm_num) :
    basisOutCoeff K ops (a, 0, 0, 0) = valR := by
  rw [basisOutCoeff_perfect, hperm, perfectCoeff_eq_sum_powersetCard]
  have hsum := sum_powersetCard_eq_weightMasks n a
    (fun x ↦ outputErrorWeight K (circuitPerm circ x))
  have hmap : (weightMasks n a).map
        (fun m ↦ outputErrorWeight K (circuitPerm circ (maskToVec n m))) =
      (weightMasks n a).map (fun m ↦ maskOutWeight ks (maskRunGates circ m)) :=
    List.map_congr_left fun m _ ↦ by
      rw [← maskToVec_maskRunGates, outputErrorWeight_maskToVec hnd hlt hK]
  rw [hmap, ← treeSum_eq_sum] at hsum
  have hsumR := congrArg (Nat.cast (R := ℝ)) hsum
  rw [Nat.cast_sum] at hsumR; rw [hsumR, h, hkc, hc]

private lemma mIdle1 {n : ℕ} (K : Finset (Fin n)) (ks : List ℕ)
    (circ : List (Gate (Fin n))) (a val kcard : ℕ) (valR : ℝ)
    (h : treeSum ((weightMasks n a).map (fun m ↦ treeSum
      (maskSingleIdleAux ks m (opsGates (maskGreedyOps circ)) (maskGreedyOps circ)))) = val)
    (hnd : ks.Nodup := by decide) (hlt : ∀ k ∈ ks, k < n := by decide)
    (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks := by decide) (hkc : K.card = kcard := by decide)
    (hc : (val : ℝ) / (kcard : ℝ) = valR := by norm_num) :
    basisOutCoeff K (greedySchedule circ).toNoisyOps (a, 1, 0, 0) = valR := by
  rw [gbo, basisOutCoeff_single_idle]
  have hsum := sum_powersetCard_eq_weightMasks n a
    (fun x ↦ singleIdleErrorSum K x (maskGreedyOps circ))
  have hmap : (weightMasks n a).map
        (fun m ↦ singleIdleErrorSum K (maskToVec n m) (maskGreedyOps circ)) =
      (weightMasks n a).map (fun m ↦ treeSum
        (maskSingleIdleAux ks m (opsGates (maskGreedyOps circ)) (maskGreedyOps circ))) :=
    List.map_congr_left fun m _ ↦ singleIdleErrorSum_maskToVec hnd hlt hK _ m
  rw [hmap, ← treeSum_eq_sum] at hsum; rw [hsum, h, hkc, hc]

private lemma mIdle0 {n : ℕ} (K : Finset (Fin n)) (ks : List ℕ)
    {ops ops' : List (NoisyOp (Fin n))} (heq : basisOutCoeff K ops = basisOutCoeff K ops')
    (val kcard : ℕ) (valR : ℝ) (h : treeSum (maskSingleIdleZeroAux ks (opsGates ops') ops') = val)
    (hnd : ks.Nodup := by decide) (hlt : ∀ k ∈ ks, k < n := by decide)
    (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks := by decide) (hkc : K.card = kcard := by decide)
    (hc : (val : ℝ) / (kcard : ℝ) = valR := by norm_num) :
    basisOutCoeff K ops (0, 1, 0, 0) = valR := by
  rw [heq, basisOutCoeff_zero_single_idle, singleIdleErrorSum_zero_maskToVec hnd hlt hK,
    h, hkc, hc]

private lemma mCNOT0 {n : ℕ} (K : Finset (Fin n)) (ks : List ℕ)
    {ops ops' : List (NoisyOp (Fin n))} (heq : basisOutCoeff K ops = basisOutCoeff K ops')
    (val kcard : ℕ) (valR : ℝ) (h : treeSum (maskSingleCNOTAux ks 0 (opsGates ops') ops') = val)
    (hnd : ks.Nodup := by decide) (hlt : ∀ k ∈ ks, k < n := by decide)
    (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks := by decide) (hkc : K.card = kcard := by decide)
    (hc : (val : ℝ) / (kcard : ℝ) = valR := by norm_num) :
    basisOutCoeff K ops (0, 0, 1, 0) = valR := by
  rw [heq, basisOutCoeff_zero_single_cnot, ← maskToVec_zero n,
    singleCNOTErrorSum_maskToVec hnd hlt hK, h, hkc, hc]

private lemma mTof0 {n : ℕ} (K : Finset (Fin n)) (ks : List ℕ)
    {ops ops' : List (NoisyOp (Fin n))} (heq : basisOutCoeff K ops = basisOutCoeff K ops')
    (val kcard : ℕ) (valR : ℝ)
    (h : treeSum (maskSingleToffoliAux ks 0 (opsGates ops') ops') = val)
    (hnd : ks.Nodup := by decide) (hlt : ∀ k ∈ ks, k < n := by decide)
    (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks := by decide) (hkc : K.card = kcard := by decide)
    (hc : (val : ℝ) / (kcard : ℝ) = valR := by norm_num) :
    basisOutCoeff K ops (0, 0, 0, 1) = valR := by
  rw [heq, basisOutCoeff_zero_single_toffoli, ← maskToVec_zero n,
    singleToffoliErrorSum_maskToVec hnd hlt hK, h, hkc, hc]

private lemma mDbl0 {n : ℕ} (K : Finset (Fin n)) (ks : List ℕ)
    (circ : List (Gate (Fin n))) (val kcard : ℕ) (valR : ℝ)
    (h : treeSum (maskDoubleIdleAux ks 0 (opsGates (maskGreedyOps circ))
      (maskGreedyOps circ)) = val)
    (hnd : ks.Nodup := by decide) (hlt : ∀ k ∈ ks, k < n := by decide)
    (hK : ∀ q : Fin n, q ∈ K ↔ q.1 ∈ ks := by decide) (hkc : K.card = kcard := by decide)
    (hc : (val : ℝ) / (kcard : ℝ) = valR := by norm_num) :
    basisOutCoeff K (greedySchedule circ).toNoisyOps (0, 2, 0, 0) = valR := by
  rw [gbo, basisOutCoeff_zero_double_idle, ← maskToVec_zero n,
    doubleIdleErrorSum_maskToVec hnd hlt hK, h, hkc, hc]

private lemma smallCycleConeOps_eq_mask :
    smallCycleConeOps = maskGreedyOps smallCycleCone ++ [NoisyOp.idle 3] := by
  rw [smallCycleConeOps_def, greedySchedule_toNoisyOpsFin_eq_maskGreedyOps]

private lemma largeCycleConeOps_eq_mask :
    largeCycleConeOps = maskScheduleOps largeCycleConeSchedule := by
  rw [largeCycleConeOps_def, toNoisyOpsFin_eq_maskScheduleOps]

private lemma smallTolerantConeOps_eq_mask :
    smallTolerantConeOps = maskGreedyOps smallTolerantCone ++ [NoisyOp.idle 5] := by
  rw [smallTolerantConeOps_def, greedySchedule_toNoisyOpsFin_eq_maskGreedyOps]

private lemma largeTolerantConeOps_eq_mask :
    largeTolerantConeOps = maskScheduleOps largeTolerantConeSchedule := by
  rw [largeTolerantConeOps_def, toNoisyOpsFin_eq_maskScheduleOps]

private lemma smallCycleConeOps_perm :
    opsPerm smallCycleConeOps = circuitPerm smallCycleCone := by
  rw [smallCycleConeOps_def, opsPerm_append,
    show [NoisyOp.idle (3 : Fin 6)] = ([3] : List (Fin 6)).map NoisyOp.idle from rfl,
    opsPerm_map_idle, one_mul, opsPerm_toNoisyOpsFin, greedySchedule_toCircuit]

private lemma largeCycleConeOps_perm :
    opsPerm largeCycleConeOps = circuitPerm largeCycleCone := by
  rw [largeCycleConeOps_def, opsPerm_toNoisyOpsFin, largeCycleConeSchedule_toCircuit]

private lemma smallTolerantConeOps_perm :
    opsPerm smallTolerantConeOps = circuitPerm smallTolerantCone := by
  rw [smallTolerantConeOps_def, opsPerm_append,
    show [NoisyOp.idle (5 : Fin 10)] = ([5] : List (Fin 10)).map NoisyOp.idle from rfl,
    opsPerm_map_idle, one_mul, opsPerm_toNoisyOpsFin, greedySchedule_toCircuit]

private lemma largeTolerantConeOps_perm :
    opsPerm largeTolerantConeOps = circuitPerm largeTolerantCone := by
  rw [largeTolerantConeOps_def, opsPerm_toNoisyOpsFin, largeTolerantConeSchedule_toCircuit]

/-! ### Table 2 leading-order error polynomials, depths, and gate counts -/

/-- Bare single-qubit row of Table 2 (`purification.tex:675`): `pOut = p₀`, depth `0`,
and `0` gates. -/
theorem table_first_order_bare :
    basisOutCoeff ({0} : Finset (Fin 1)) [] (0, 0, 0, 0) = 0 ∧
    basisOutCoeff ({0} : Finset (Fin 1)) [] (1, 0, 0, 0) = 1 ∧
    countIdle ([] : List (NoisyOp (Fin 1))) = 0 ∧
    countCNOT ([] : List (NoisyOp (Fin 1))) = 0 ∧
    countToffoli ([] : List (NoisyOp (Fin 1))) = 0 ∧
    (greedySchedule ([] : List (Gate (Fin 1)))).depth = 0 ∧
    ([] : List (Gate (Fin 1))).length = 0 ∧
    ∀ p₀ pI pC pT : ℝ, pOut ({0} : Finset (Fin 1)) [] p₀ pI pC pT = p₀ := by
  have h0 : basisOutCoeff ({0} : Finset (Fin 1)) [] (0, 0, 0, 0) = 0 := basisOutCoeff_zero _ _
  have h1 : basisOutCoeff ({0} : Finset (Fin 1)) [] (1, 0, 0, 0) = 1 :=
    mPerf ({0} : Finset (Fin 1)) [0] (ops := []) (circ := []) rfl 1 1 1 1 (by decide)
  refine ⟨h0, h1, countIdle_nil, countCNOT_nil, countToffoli_nil, rfl, rfl, fun p₀ pI pC pT ↦ ?_⟩
  rw [pOut_basis_expansion]
  simp only [Fintype.card_fin, countIdle_nil, countCNOT_nil, countToffoli_nil]
  have his : errorIndexSet 1 0 0 0 = {(0, 0, 0, 0), (1, 0, 0, 0)} := by decide
  rw [his, Finset.sum_pair (by decide), h0, h1]
  simp only [errorBasisTerm_def]; simp

/-- Table 2 row `(3,1,1)` (`purification.tex:676`). -/
theorem table_first_order_311 :
    let ops := (greedySchedule circuit311).toNoisyOps
    let K : Finset (Fin 3) := {0}
    basisOutCoeff K ops (0, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K ops (0, 1, 0, 0) = 0 ∧ basisOutCoeff K ops (2, 0, 0, 0) = 3 ∧
    basisOutCoeff K ops (1, 1, 0, 0) = 4 ∧ basisOutCoeff K ops (0, 2, 0, 0) = 1 ∧
    basisOutCoeff K ops (0, 0, 1, 0) = 3 ∧ basisOutCoeff K ops (0, 0, 0, 1) = 4 ∧
    (greedySchedule circuit311).depth = 3 ∧ circuit311.length = 3 :=
  ⟨basisOutCoeff_zero _ _, perf_zero circuit311_isPurification (by decide),
    mIdle0 {0} [0] (gbo {0} circuit311) 0 1 0 (by decide),
    mPerf {0} [0] (greedy_opsPerm circuit311) 2 3 1 3 (by decide),
    mIdle1 {0} [0] circuit311 1 4 1 4 (by decide), mDbl0 {0} [0] circuit311 1 1 1 (by decide),
    mCNOT0 {0} [0] (gbo {0} circuit311) 3 1 3 (by decide),
    mTof0 {0} [0] (gbo {0} circuit311) 4 1 4 (by decide), circuit311_depth, circuit311_length⟩

/-- Table 2 row `(5,1,1)` (`purification.tex:677`). -/
theorem table_first_order_511 :
    let ops := (greedySchedule circuit511).toNoisyOps
    let K : Finset (Fin 5) := {0}
    basisOutCoeff K ops (0, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K ops (0, 1, 0, 0) = 0 ∧ basisOutCoeff K ops (2, 0, 0, 0) = 1 ∧
    basisOutCoeff K ops (1, 1, 0, 0) = 8 ∧ basisOutCoeff K ops (0, 2, 0, 0) = 16 ∧
    basisOutCoeff K ops (0, 0, 1, 0) = 3 ∧ basisOutCoeff K ops (0, 0, 0, 1) = 4 ∧
    (greedySchedule circuit511).depth = 6 ∧ circuit511.length = 6 :=
  ⟨basisOutCoeff_zero _ _, perf_zero circuit511_isPurification (by decide),
    mIdle0 {0} [0] (gbo {0} circuit511) 0 1 0 (by decide),
    mPerf {0} [0] (greedy_opsPerm circuit511) 2 1 1 1 (by decide),
    mIdle1 {0} [0] circuit511 1 8 1 8 (by decide), mDbl0 {0} [0] circuit511 16 1 16 (by decide),
    mCNOT0 {0} [0] (gbo {0} circuit511) 3 1 3 (by decide),
    mTof0 {0} [0] (gbo {0} circuit511) 4 1 4 (by decide), circuit511_depth, circuit511_length⟩

/-- Table 2 row `(7,1,2)` (`purification.tex:678`). -/
theorem table_first_order_712 :
    let ops := (greedySchedule circuit712).toNoisyOps
    let K : Finset (Fin 7) := {0}
    basisOutCoeff K ops (0, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K ops (2, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (0, 1, 0, 0) = 0 ∧
    basisOutCoeff K ops (3, 0, 0, 0) = 6 ∧ basisOutCoeff K ops (1, 1, 0, 0) = 1 ∧
    basisOutCoeff K ops (0, 2, 0, 0) = 4 ∧ basisOutCoeff K ops (0, 0, 1, 0) = 3 ∧
    basisOutCoeff K ops (0, 0, 0, 1) = 4 ∧
    (greedySchedule circuit712).depth = 6 ∧ circuit712.length = 9 :=
  ⟨basisOutCoeff_zero _ _, perf_zero circuit712_isPurification (by decide),
    perf_zero circuit712_isPurification (by decide),
    mIdle0 {0} [0] (gbo {0} circuit712) 0 1 0 (by decide),
    mPerf {0} [0] (greedy_opsPerm circuit712) 3 6 1 6 (by decide),
    mIdle1 {0} [0] circuit712 1 1 1 1 (by decide), mDbl0 {0} [0] circuit712 4 1 4 (by decide),
    mCNOT0 {0} [0] (gbo {0} circuit712) 3 1 3 (by decide),
    mTof0 {0} [0] (gbo {0} circuit712) 4 1 4 (by decide), circuit712_depth, circuit712_length⟩

/-- Table 2 row `(9,1,3)` (`purification.tex:679`). -/
theorem table_first_order_913 :
    let ops := (greedySchedule circuit913).toNoisyOps
    let K : Finset (Fin 9) := {0}
    basisOutCoeff K ops (0, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K ops (2, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (3, 0, 0, 0) = 0 ∧
    basisOutCoeff K ops (0, 1, 0, 0) = 0 ∧ basisOutCoeff K ops (1, 1, 0, 0) = 0 ∧
    basisOutCoeff K ops (4, 0, 0, 0) = 27 ∧ basisOutCoeff K ops (2, 1, 0, 0) = 12 ∧
    basisOutCoeff K ops (0, 2, 0, 0) = 1 ∧ basisOutCoeff K ops (0, 0, 1, 0) = 3 ∧
    basisOutCoeff K ops (0, 0, 0, 1) = 4 ∧
    (greedySchedule circuit913).depth = 6 ∧ circuit913.length = 12 :=
  ⟨basisOutCoeff_zero _ _, perf_zero circuit913_isPurification (by decide),
    perf_zero circuit913_isPurification (by decide),
    perf_zero circuit913_isPurification (by decide),
    mIdle0 {0} [0] (gbo {0} circuit913) 0 1 0 (by decide),
    mIdle1 {0} [0] circuit913 1 0 1 0 (by decide),
    mPerf {0} [0] (greedy_opsPerm circuit913) 4 27 1 27 (by decide),
    mIdle1 {0} [0] circuit913 2 12 1 12 (by decide), mDbl0 {0} [0] circuit913 1 1 1 (by decide),
    mCNOT0 {0} [0] (gbo {0} circuit913) 3 1 3 (by decide),
    mTof0 {0} [0] (gbo {0} circuit913) 4 1 4 (by decide), circuit913_depth, circuit913_length⟩

/-- Table 2 row `(5,1,2)a` (`purification.tex:680`). -/
theorem table_first_order_512a :
    let ops := (greedySchedule circuit512a).toNoisyOps
    let K : Finset (Fin 5) := {0}
    basisOutCoeff K ops (0, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K ops (2, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (0, 1, 0, 0) = 0 ∧
    basisOutCoeff K ops (3, 0, 0, 0) = 10 ∧ basisOutCoeff K ops (1, 1, 0, 0) = 5 ∧
    basisOutCoeff K ops (0, 2, 0, 0) = 9 ∧ basisOutCoeff K ops (0, 0, 1, 0) = 3 ∧
    basisOutCoeff K ops (0, 0, 0, 1) = 21 ∧
    (greedySchedule circuit512a).depth = 9 ∧ circuit512a.length = 9 :=
  ⟨basisOutCoeff_zero _ _, perf_zero circuit512a_isPurification (by decide),
    perf_zero circuit512a_isPurification (by decide),
    mIdle0 {0} [0] (gbo {0} circuit512a) 0 1 0 (by decide),
    mPerf {0} [0] (greedy_opsPerm circuit512a) 3 10 1 10 (by decide),
    mIdle1 {0} [0] circuit512a 1 5 1 5 (by decide), mDbl0 {0} [0] circuit512a 9 1 9 (by decide),
    mCNOT0 {0} [0] (gbo {0} circuit512a) 3 1 3 (by decide),
    mTof0 {0} [0] (gbo {0} circuit512a) 21 1 21 (by decide), circuit512a_depth, circuit512a_length⟩

/-- Table 2 row `(5,1,2)b` (`purification.tex:681`). -/
theorem table_first_order_512b :
    let ops := (greedySchedule circuit512b).toNoisyOps
    let K : Finset (Fin 5) := {0}
    basisOutCoeff K ops (0, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K ops (2, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (3, 0, 0, 0) = 10 ∧
    basisOutCoeff K ops (0, 1, 0, 0) = 1 ∧ basisOutCoeff K ops (0, 0, 1, 0) = 3 ∧
    basisOutCoeff K ops (0, 0, 0, 1) = 15 ∧
    (greedySchedule circuit512b).depth = 9 ∧ circuit512b.length = 9 :=
  ⟨basisOutCoeff_zero _ _, perf_zero circuit512b_isPurification (by decide),
    perf_zero circuit512b_isPurification (by decide),
    mPerf {0} [0] (greedy_opsPerm circuit512b) 3 10 1 10 (by decide),
    mIdle0 {0} [0] (gbo {0} circuit512b) 1 1 1 (by decide),
    mCNOT0 {0} [0] (gbo {0} circuit512b) 3 1 3 (by decide),
    mTof0 {0} [0] (gbo {0} circuit512b) 15 1 15 (by decide), circuit512b_depth, circuit512b_length⟩

/-- Table 2 row `(8,2,2)` (`purification.tex:682`). -/
theorem table_first_order_822 :
    let ops := (greedySchedule circuit822).toNoisyOps
    let K : Finset (Fin 8) := {0, 7}
    basisOutCoeff K ops (0, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K ops (2, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (3, 0, 0, 0) = 29 / 2 ∧
    basisOutCoeff K ops (0, 1, 0, 0) = 8 / 2 ∧ basisOutCoeff K ops (0, 0, 1, 0) = 6 / 2 ∧
    basisOutCoeff K ops (0, 0, 0, 1) = 42 / 2 ∧
    (greedySchedule circuit822).depth = 13 ∧ circuit822.length = 18 :=
  ⟨basisOutCoeff_zero _ _, perf_zero circuit822_isPurification (by decide),
    perf_zero circuit822_isPurification (by decide),
    mPerf {0, 7} [0, 7] (greedy_opsPerm circuit822) 3 29 2 (29 / 2) (by decide),
    mIdle0 {0, 7} [0, 7] (gbo {0, 7} circuit822) 8 2 (8 / 2) (by decide),
    mCNOT0 {0, 7} [0, 7] (gbo {0, 7} circuit822) 6 2 (6 / 2) (by decide),
    mTof0 {0, 7} [0, 7] (gbo {0, 7} circuit822) 42 2 (42 / 2) (by decide),
    circuit822_depth, circuit822_length⟩

/-- Table 2 row `(7,4,1)` (`purification.tex:683`), matching the simulated `yquant/7-4-1`
circuit `circuit741Scheduled`. -/
theorem table_first_order_741 :
    let ops := (greedySchedule circuit741Scheduled).toNoisyOps
    let K : Finset (Fin 7) := {0, 1, 2, 3}
    basisOutCoeff K ops (0, 0, 0, 0) = 0 ∧ basisOutCoeff K ops (1, 0, 0, 0) = 2 / 4 ∧
    basisOutCoeff K ops (0, 1, 0, 0) = 18 / 4 ∧ basisOutCoeff K ops (0, 0, 1, 0) = 14 / 4 ∧
    basisOutCoeff K ops (0, 0, 0, 1) = 20 / 4 ∧
    (greedySchedule circuit741Scheduled).depth = 8 ∧ circuit741Scheduled.length = 12 :=
  ⟨basisOutCoeff_zero _ _,
    mPerf {0, 1, 2, 3} [0, 1, 2, 3] (greedy_opsPerm circuit741Scheduled) 1 2 4 (2 / 4) (by decide),
    mIdle0 {0, 1, 2, 3} [0, 1, 2, 3] (gbo {0, 1, 2, 3} circuit741Scheduled) 18 4 (18 / 4)
      (by decide),
    mCNOT0 {0, 1, 2, 3} [0, 1, 2, 3] (gbo {0, 1, 2, 3} circuit741Scheduled) 14 4 (14 / 4)
      (by decide),
    mTof0 {0, 1, 2, 3} [0, 1, 2, 3] (gbo {0, 1, 2, 3} circuit741Scheduled) 20 4 (20 / 4)
      (by decide),
    circuit741Scheduled_depth, circuit741Scheduled_length⟩

/-- Table 2 row `cycle (small light cone)` (`purification.tex:684`). -/
theorem table_first_order_smallCycleCone :
    let K : Finset (Fin 6) := {3}
    basisOutCoeff K smallCycleConeOps (0, 0, 0, 0) = 0 ∧
    basisOutCoeff K smallCycleConeOps (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K smallCycleConeOps (2, 0, 0, 0) = 8 ∧
    basisOutCoeff K smallCycleConeOps (0, 1, 0, 0) = 1 ∧
    basisOutCoeff K smallCycleConeOps (0, 0, 1, 0) = 3 ∧
    basisOutCoeff K smallCycleConeOps (0, 0, 0, 1) = 4 ∧
    smallCycleConeSchedule.depth = 4 ∧ smallCycleCone.length = 6 :=
  ⟨basisOutCoeff_zero _ _, mPerf {3} [3] smallCycleConeOps_perm 1 0 1 0 (by decide),
    mPerf {3} [3] smallCycleConeOps_perm 2 8 1 8 (by decide),
    mIdle0 {3} [3] (congrArg (basisOutCoeff {3}) smallCycleConeOps_eq_mask) 1 1 1 (by decide),
    mCNOT0 {3} [3] (congrArg (basisOutCoeff {3}) smallCycleConeOps_eq_mask) 3 1 3 (by decide),
    mTof0 {3} [3] (congrArg (basisOutCoeff {3}) smallCycleConeOps_eq_mask) 4 1 4 (by decide),
    smallCycleConeSchedule_depth, smallCycleCone_length⟩

/-- Table 2 row `cycle (large light cone)` (`purification.tex:685`). -/
theorem table_first_order_largeCycleCone :
    let K : Finset (Fin 10) := {5}
    basisOutCoeff K largeCycleConeOps (0, 0, 0, 0) = 0 ∧
    basisOutCoeff K largeCycleConeOps (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K largeCycleConeOps (2, 0, 0, 0) = 8 ∧
    basisOutCoeff K largeCycleConeOps (0, 1, 0, 0) = 1 ∧
    basisOutCoeff K largeCycleConeOps (0, 0, 1, 0) = 3 ∧
    basisOutCoeff K largeCycleConeOps (0, 0, 0, 1) = 4 ∧
    largeCycleConeSchedule.depth = 4 ∧ largeCycleCone.length = 12 :=
  ⟨basisOutCoeff_zero _ _, mPerf {5} [5] largeCycleConeOps_perm 1 0 1 0 (by decide),
    mPerf {5} [5] largeCycleConeOps_perm 2 8 1 8 (by decide),
    mIdle0 {5} [5] (congrArg (basisOutCoeff {5}) largeCycleConeOps_eq_mask) 1 1 1 (by decide),
    mCNOT0 {5} [5] (congrArg (basisOutCoeff {5}) largeCycleConeOps_eq_mask) 3 1 3 (by decide),
    mTof0 {5} [5] (congrArg (basisOutCoeff {5}) largeCycleConeOps_eq_mask) 4 1 4 (by decide),
    largeCycleConeSchedule_depth, largeCycleCone_length⟩

/-- Table 2 row `fault-tolerant cycle (small light cone)` (`purification.tex:686`). -/
theorem table_first_order_smallTolerantCone :
    let K : Finset (Fin 10) := {5}
    basisOutCoeff K smallTolerantConeOps (0, 0, 0, 0) = 0 ∧
    basisOutCoeff K smallTolerantConeOps (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K smallTolerantConeOps (2, 0, 0, 0) = 6 ∧
    basisOutCoeff K smallTolerantConeOps (0, 1, 0, 0) = 1 ∧
    basisOutCoeff K smallTolerantConeOps (0, 0, 1, 0) = 3 ∧
    basisOutCoeff K smallTolerantConeOps (0, 0, 0, 1) = 12 ∧
    smallTolerantConeSchedule.depth = 6 ∧ smallTolerantCone.length = 13 :=
  ⟨basisOutCoeff_zero _ _, mPerf {5} [5] smallTolerantConeOps_perm 1 0 1 0 (by decide),
    mPerf {5} [5] smallTolerantConeOps_perm 2 6 1 6 (by decide),
    mIdle0 {5} [5] (congrArg (basisOutCoeff {5}) smallTolerantConeOps_eq_mask) 1 1 1 (by decide),
    mCNOT0 {5} [5] (congrArg (basisOutCoeff {5}) smallTolerantConeOps_eq_mask) 3 1 3 (by decide),
    mTof0 {5} [5] (congrArg (basisOutCoeff {5}) smallTolerantConeOps_eq_mask) 12 1 12 (by decide),
    smallTolerantConeSchedule_depth, smallTolerantCone_length⟩

/-- Table 2 row `fault-tolerant cycle (large light cone)` (`purification.tex:687`). -/
theorem table_first_order_largeTolerantCone :
    let K : Finset (Fin 14) := {7}
    basisOutCoeff K largeTolerantConeOps (0, 0, 0, 0) = 0 ∧
    basisOutCoeff K largeTolerantConeOps (1, 0, 0, 0) = 0 ∧
    basisOutCoeff K largeTolerantConeOps (2, 0, 0, 0) = 6 ∧
    basisOutCoeff K largeTolerantConeOps (0, 1, 0, 0) = 1 ∧
    basisOutCoeff K largeTolerantConeOps (0, 0, 1, 0) = 3 ∧
    basisOutCoeff K largeTolerantConeOps (0, 0, 0, 1) = 12 ∧
    largeTolerantConeSchedule.depth = 6 ∧ largeTolerantCone.length = 21 :=
  ⟨basisOutCoeff_zero _ _, mPerf {7} [7] largeTolerantConeOps_perm 1 0 1 0 (by decide),
    mPerf {7} [7] largeTolerantConeOps_perm 2 6 1 6 (by decide),
    mIdle0 {7} [7] (congrArg (basisOutCoeff {7}) largeTolerantConeOps_eq_mask) 1 1 1 (by decide),
    mCNOT0 {7} [7] (congrArg (basisOutCoeff {7}) largeTolerantConeOps_eq_mask) 3 1 3 (by decide),
    mTof0 {7} [7] (congrArg (basisOutCoeff {7}) largeTolerantConeOps_eq_mask) 12 1 12 (by decide),
    largeTolerantConeSchedule_depth, largeTolerantCone_length⟩

end Papers.arxiv_2209_05391


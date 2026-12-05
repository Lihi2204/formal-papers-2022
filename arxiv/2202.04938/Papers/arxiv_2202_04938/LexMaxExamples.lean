module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2202_04938.CounterExamples
public import Papers.arxiv_2202_04938.HollanderConvergence
public import Papers.arxiv_2202_04938.LinearRecurrence

/-!
# Convergent and Non-Convergent Examples for `rep_U(U(i) - 1)`

This module formalizes the convergent and non-convergent examples illustrating Hollander's theorem
on the lexicographically greatest words $\mathrm{rep}_U(U(i) - 1)$ in positional numeration
systems with dominant root $\beta > 1$ under standard Lean axioms.

## Main declarations

- `tendsto_ratio_of_fib_perturb`: convergence of consecutive quotients $U(i + 1) / U(i) \to \varphi$
  for bounded perturbations of the Fibonacci recurrence.
- `intBaseSeq`, `isPositionalNumeration_intBaseSeq`, `tendsto_ratio_intBaseSeq`,
  `betaExpansion_intBase_one`, `hollanderWord_intBase`, `greedyRep_intBaseSeq_sub_one`: integer
  base $b \ge 2$ example.
- `zeckendorfSeq_eq_fib`, `isPositionalNumeration_zeckendorfSeq`, `tendsto_ratio_zeckendorfSeq`,
  `hollanderWord_goldenRatio`, `greedyRep_zeckendorfSeq_sub_one`,
  `take_greedyRep_zeckendorfSeq_eq_hollander`: Zeckendorf numeration system with dominant root
  $\varphi$.
- `goldenSqSeq`, `isPositionalNumeration_goldenSqSeq`, `tendsto_ratio_goldenSqSeq`,
  `betaExpansion_goldenRatio_sq_one`, `greedyRep_goldenSqSeq_sub_one`,
  `greedyRep_goldenSqSeq_sub_one_zero`: the numeration system $U(i) = F_{2i + 2}$ with dominant
  root $\varphi^2$ and $\mathrm{rep}_U(U(i) - 1) = 21^{i - 1}$.
- `nonConvSeq`, `isPositionalNumeration_nonConvSeq`, `tendsto_ratio_nonConvSeq`,
  `greedyRep_nonConvSeq_sub_one_mod_zero_one`, `greedyRep_nonConvSeq_sub_one_mod_two_three`,
  `not_exists_wordSeqTendsto_nonConvSeq`: non-convergent positional numeration system with dominant
  root $\varphi$ oscillating modulo $4$ between $w_0 0^\omega$ and $w_1 0^\omega$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.04938v1`), Section 5:
- `\label{Ex : conv}` (lines 490–511) — `intBaseSeq`, `zeckendorfSeq_eq_fib`,
  `greedyRep_intBaseSeq_sub_one`, `hollanderWord_intBase`, `greedyRep_zeckendorfSeq_sub_one`,
  `hollanderWord_goldenRatio`, `goldenSqSeq`, `betaExpansion_goldenRatio_sq_one`,
  `greedyRep_goldenSqSeq_sub_one`.
- `\label{Ex : NonConvergenceRealBase}` (lines 544–558) — `nonConvSeq`,
  `isPositionalNumeration_nonConvSeq`, `tendsto_ratio_nonConvSeq`,
  `greedyRep_nonConvSeq_sub_one_mod_zero_one`, `greedyRep_nonConvSeq_sub_one_mod_two_three`,
  `not_exists_wordSeqTendsto_nonConvSeq`.

-/

public section

open Filter

namespace Papers.arxiv_2202_04938

section ConvergentAndNonConvergentExamples

/-- Any positional numeration system satisfying `U (i + 2) = U (i + 1) + U i` or
`U (i + 2) = U (i + 1) + U i + 1` for all `i` has dominant root `Real.goldenRatio`. -/
lemma tendsto_ratio_of_fib_perturb {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    (hrec : ∀ i : ℕ, U (i + 2) = U (i + 1) + U i ∨ U (i + 2) = U (i + 1) + U i + 1) :
    Tendsto (fun i : ℕ ↦ (U (i + 1) : ℝ) / (U i : ℝ)) atTop (nhds Real.goldenRatio) := by
  set φ := Real.goldenRatio
  have hφpos : 0 < φ := Real.goldenRatio_pos
  have hinv_lt : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hinv_pos : 0 < φ⁻¹ := inv_pos.mpr hφpos
  have h1sub : 1 - φ = -φ⁻¹ := by
    rw [Real.inv_goldenRatio, neg_neg]
    exact Real.one_sub_goldenConj
  set C := max |(U 1 : ℝ) - φ * (U 0 : ℝ)| (1 / (1 - φ⁻¹))
  have hC_ge : 1 / (1 - φ⁻¹) ≤ C := le_max_right _ _
  have hC_nonneg : 0 ≤ C := le_trans (by positivity) hC_ge
  have hbdd : ∀ i : ℕ, |(U (i + 1) : ℝ) - φ * (U i : ℝ)| ≤ C := by
    intro i
    induction i with
    | zero => exact le_max_left _ _
    | succ i ih =>
      have hstep : ∃ w : ℝ, (0 ≤ w ∧ w ≤ 1) ∧
          (U (i + 2) : ℝ) = (U (i + 1) : ℝ) + (U i : ℝ) + w := by
        rcases hrec i with h0 | h1
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩,
            by exact_mod_cast (by omega : U (i + 2) = U (i + 1) + U i + 0)⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by exact_mod_cast h1⟩
      obtain ⟨w, ⟨hw0, hw1⟩, hw_eq⟩ := hstep
      have hident : (U (i + 2) : ℝ) - φ * (U (i + 1) : ℝ) =
          -φ⁻¹ * ((U (i + 1) : ℝ) - φ * (U i : ℝ)) + w := by
        rw [hw_eq]
        have hmul : -φ⁻¹ * (-φ) = 1 := by
          rw [neg_mul_neg, inv_mul_cancel₀ hφpos.ne']
        calc (U (i + 1) : ℝ) + (U i : ℝ) + w - φ * (U (i + 1) : ℝ)
            = (1 - φ) * (U (i + 1) : ℝ) + 1 * (U i : ℝ) + w := by ring
          _ = -φ⁻¹ * (U (i + 1) : ℝ) + (-φ⁻¹ * (-φ)) * (U i : ℝ) + w := by rw [h1sub, hmul]
          _ = -φ⁻¹ * ((U (i + 1) : ℝ) - φ * (U i : ℝ)) + w := by ring
      rw [hident]
      calc |-φ⁻¹ * ((U (i + 1) : ℝ) - φ * (U i : ℝ)) + w|
          ≤ |-φ⁻¹ * ((U (i + 1) : ℝ) - φ * (U i : ℝ))| + |w| := abs_add_le _ _
        _ = φ⁻¹ * |(U (i + 1) : ℝ) - φ * (U i : ℝ)| + w := by
            rw [abs_mul, abs_neg, abs_of_pos hinv_pos, abs_of_nonneg hw0]
        _ ≤ φ⁻¹ * C + 1 := by gcongr
        _ ≤ C := by
            have h1 : 1 ≤ (1 - φ⁻¹) * C := by
              have hpos' : 0 < 1 - φ⁻¹ := sub_pos.mpr hinv_lt
              rwa [div_le_iff₀ hpos', mul_comm] at hC_ge
            linarith
  have hdiff : Tendsto (fun i : ℕ ↦ |(U (i + 1) : ℝ) / (U i : ℝ) - φ|) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        (tendsto_const_nhds (x := C)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun i ↦ abs_nonneg _) (fun i ↦ ?_)
    have hUi_pos : (0 : ℝ) < (U i : ℝ) := by exact_mod_cast hU.pos_apply i
    have hrewrite : (U (i + 1) : ℝ) / (U i : ℝ) - φ =
        ((U (i + 1) : ℝ) - φ * (U i : ℝ)) / (U i : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ hUi_pos.ne']
    rw [hrewrite, abs_div, abs_of_pos hUi_pos]
    calc |(U (i + 1) : ℝ) - φ * (U i : ℝ)| / (U i : ℝ)
        ≤ C / (U i : ℝ) := div_le_div_of_nonneg_right (hbdd i) hUi_pos.le
      _ ≤ C / ((i : ℝ) + 1) :=
          div_le_div_of_nonneg_left hC_nonneg (by positivity)
            (by exact_mod_cast hU.add_one_le_apply i)
      _ = C * (1 / ((i : ℝ) + 1)) := by ring
  have hsub : Tendsto (fun i : ℕ ↦ (U (i + 1) : ℝ) / (U i : ℝ) - φ) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff)
  simpa only [sub_add_cancel, zero_add] using hsub.add_const φ

/-- Integer base-`b` numeration system `i ↦ b ^ i`. -/
def intBaseSeq (b i : ℕ) : ℕ := b ^ i

/-- Definitional unfolding for `intBaseSeq`. -/
lemma intBaseSeq_def (b i : ℕ) : intBaseSeq b i = b ^ i := by rfl

/-- Evaluation of `intBaseSeq`. -/
@[simp] lemma intBaseSeq_apply (b i : ℕ) : intBaseSeq b i = b ^ i := by rfl

/-- For `b ≥ 2`, `intBaseSeq b` is a positional numeration system. -/
lemma isPositionalNumeration_intBaseSeq {b : ℕ} (hb : 2 ≤ b) :
    IsPositionalNumeration (intBaseSeq b) := by
  rw [isPositionalNumeration_iff_exists_nat_bound]
  refine ⟨strictMono_nat_of_lt_succ fun i ↦ ?_, pow_zero b, b, fun i ↦ by
    simp only [intBaseSeq_apply, pow_succ']; exact le_rfl⟩
  simp only [intBaseSeq_apply, pow_succ]
  have hpos : 0 < b ^ i := pow_pos (by omega) i
  nlinarith

/-- For `b ≥ 2`, `intBaseSeq b` has dominant root `b`. -/
lemma tendsto_ratio_intBaseSeq {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun i : ℕ ↦ (intBaseSeq b (i + 1) : ℝ) / (intBaseSeq b i : ℝ))
      atTop (nhds (b : ℝ)) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  refine tendsto_const_nhds.congr fun i ↦ ?_
  simp only [intBaseSeq_apply, pow_succ, Nat.cast_mul, Nat.cast_pow]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero i hb0)]

/-- For an integer base `b ≥ 2`, `d_b(1) = b 0^ω`. -/
lemma betaExpansion_intBase_one {b : ℕ} (hb : 2 ≤ b) :
    betaExpansion (b : ℝ) 1 0 = b ∧ ∀ i ≥ 1, betaExpansion (b : ℝ) 1 i = 0 := by
  have hb1 : 1 ≤ b := le_trans (by decide : 1 ≤ 2) hb
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans (by decide : 0 ≤ 1) hb1
  have hd0 : betaExpansion (b : ℝ) 1 0 = b := by
    rw [betaExpansion_apply, betaRemainder_zero, mul_one]
    exact (Nat.floor_eq_iff hb0).mpr ⟨le_rfl, lt_add_one _⟩
  have hr1 : betaRemainder (b : ℝ) 1 1 = 0 := by
    rw [betaRemainder_succ, betaRemainder_zero, mul_one, hd0, sub_self]
  refine ⟨hd0, fun i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hzero : ∀ m : ℕ, betaRemainder (b : ℝ) 1 (1 + m) = 0 ∧
      betaExpansion (b : ℝ) 1 (1 + m) = 0 := by
    intro m
    induction m with
    | zero =>
      exact ⟨hr1, by rw [Nat.add_zero, betaExpansion_apply, hr1, mul_zero, Nat.floor_zero]⟩
    | succ m ih =>
      have hr : betaRemainder (b : ℝ) 1 (1 + m + 1) = 0 := by
        rw [betaRemainder_succ, ih.1, ih.2, mul_zero, Nat.cast_zero, sub_zero]
      exact ⟨hr, by rw [← Nat.add_assoc, betaExpansion_apply, hr, mul_zero, Nat.floor_zero]⟩
  exact (hzero k).2

/-- For integer base `b ≥ 2`, `hollanderWord b 1 k = (b - 1)^k b`. -/
lemma hollanderWord_intBase {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    hollanderWord (b : ℝ) 1 k = List.replicate k (b - 1) ++ [b] := by
  rw [hollanderWord_def, List.infPrefix_one, (betaExpansion_intBase_one hb).1]
  congr 1
  have hblk : (List.ofFn fun j : Fin 1 ↦
      if j.1 = 1 - 1 then b - 1 else betaExpansion (b : ℝ) 1 j.1) = [b - 1] := by
    simp
  rw [hblk]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, ih]
    rfl

/-- For integer base `b ≥ 2`, `greedyRep (intBaseSeq b) (b ^ i - 1) = (b - 1)^i`. -/
theorem greedyRep_intBaseSeq_sub_one {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    greedyRep (intBaseSeq b) (intBaseSeq b i - 1) = List.replicate i (b - 1) := by
  have heval : ∀ k : ℕ, evalDigits (intBaseSeq b) (List.replicate k (b - 1)) = b ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, evalDigits_cons, List.length_replicate, intBaseSeq_apply, ih]
      have hpos : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
      have h1 : (b - 1) * b ^ k + (b ^ k - 1) + 1 = b ^ (k + 1) := by
        rw [pow_succ', Nat.sub_mul, one_mul, Nat.add_assoc, Nat.sub_add_cancel hpos,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
      omega
  refine (greedyRep_unique (isPositionalNumeration_intBaseSeq hb) (heval i) ?_ ?_).symm
  · intro a ha
    cases i with
    | zero => simp at ha
    | succ i =>
      simp only [List.replicate_succ, List.head?_cons, Option.mem_some_iff] at ha
      omega
  · intro k _ hk
    rw [List.length_replicate] at hk ⊢
    rw [List.drop_replicate, heval (i - (i - k)), Nat.sub_sub_self hk]
    exact Nat.sub_lt (pow_pos (by omega) k) Nat.zero_lt_one

/-- Closed form `zeckendorfSeq i = Nat.fib (i + 2)` proved by strong induction. -/
lemma zeckendorfSeq_eq_fib (i : ℕ) : zeckendorfSeq i = Nat.fib (i + 2) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      rw [zeckendorfSeq_succ_succ, ih (n + 1) (by omega), ih n (by omega)]
      have hfib : Nat.fib (n + 2 + 2) = Nat.fib (n + 2) + Nat.fib (n + 1 + 2) := by
        rw [show n + 1 + 2 = n + 2 + 1 by omega]
        exact Nat.fib_add_two
      omega

/-- `zeckendorfSeq` is a positional numeration system. -/
lemma isPositionalNumeration_zeckendorfSeq : IsPositionalNumeration zeckendorfSeq := by
  rw [isPositionalNumeration_iff_exists_nat_bound]
  have hpos : ∀ i, 0 < zeckendorfSeq i := fun i ↦ by
    rw [zeckendorfSeq_eq_fib]
    exact Nat.fib_pos.mpr (by omega)
  have hlt : ∀ i, zeckendorfSeq i < zeckendorfSeq (i + 1) := fun i ↦ by
    cases i with
    | zero => decide
    | succ i => rw [zeckendorfSeq_succ_succ]; have := hpos i; omega
  refine ⟨strictMono_nat_of_lt_succ hlt, rfl, 2, fun i ↦ ?_⟩
  cases i with
  | zero => decide
  | succ i => rw [zeckendorfSeq_succ_succ]; have := (hlt i).le; omega

/-- `zeckendorfSeq` has dominant root `Real.goldenRatio`. -/
lemma tendsto_ratio_zeckendorfSeq :
    Tendsto (fun i : ℕ ↦ (zeckendorfSeq (i + 1) : ℝ) / (zeckendorfSeq i : ℝ))
      atTop (nhds Real.goldenRatio) :=
  tendsto_ratio_of_fib_perturb isPositionalNumeration_zeckendorfSeq
    fun i ↦ Or.inl (zeckendorfSeq_succ_succ i)

/-- For the golden ratio `φ`, `hollanderWord φ 2 k = (10)^k 11`. -/
lemma hollanderWord_goldenRatio (k : ℕ) :
    hollanderWord Real.goldenRatio 2 k = (List.replicate k [1, 0]).flatten ++ [1, 1] := by
  have h0 : betaExpansion Real.goldenRatio 1 0 = 1 := by
    rw [betaExpansion_goldenRatio_one]; decide
  have h1 : betaExpansion Real.goldenRatio 1 1 = 1 := by
    rw [betaExpansion_goldenRatio_one]; decide
  rw [hollanderWord_def]
  have hpref : List.infPrefix (betaExpansion Real.goldenRatio 1) 2 = [1, 1] := by
    rw [List.infPrefix_succ, List.infPrefix_one, h0, h1]; rfl
  have hblk : (List.ofFn fun j : Fin 2 ↦
      if j.1 = 2 - 1 then betaExpansion Real.goldenRatio 1 (2 - 1) - 1
      else betaExpansion Real.goldenRatio 1 j.1) = [1, 0] := by
    simp [List.ofFn_succ, h0, h1]
  rw [hpref, hblk]

/-- Exact formula for `greedyRep zeckendorfSeq (zeckendorfSeq i - 1)` matching the alternating
`10`-pattern `(10)^{i/2}` (even `i`) or `(10)^{(i-1)/2} 1` (odd `i`). -/
theorem greedyRep_zeckendorfSeq_sub_one (i : ℕ) :
    greedyRep zeckendorfSeq (zeckendorfSeq i - 1) =
      List.infPrefix (quasiGreedyBetaExpansion Real.goldenRatio) i := by
  have hq := quasiGreedyBetaExpansion_goldenRatio
  have heval : ∀ n : ℕ,
      evalDigits zeckendorfSeq (List.infPrefix (fun j ↦ if j % 2 = 0 then 1 else 0) n) =
        zeckendorfSeq n - 1 ∧
      evalDigits zeckendorfSeq (List.infPrefix (fun j ↦ if j % 2 = 1 then 1 else 0) n) =
        zeckendorfSeq (n + 1) - zeckendorfSeq n - 1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have h1_eq : List.infPrefix (fun j ↦ if j % 2 = 0 then 1 else 0) (n + 1) =
          1 :: List.infPrefix (fun j ↦ if j % 2 = 1 then 1 else 0) n := by
        apply List.ext_getElem (by simp)
        intro j hj _
        cases j with
        | zero => simp [List.getElem_infPrefix]
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_infPrefix]
          split_ifs <;> omega
      have h2_eq : List.infPrefix (fun j ↦ if j % 2 = 1 then 1 else 0) (n + 1) =
          0 :: List.infPrefix (fun j ↦ if j % 2 = 0 then 1 else 0) n := by
        apply List.ext_getElem (by simp)
        intro j hj _
        cases j with
        | zero => simp [List.getElem_infPrefix]
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_infPrefix]
          split_ifs <;> omega
      rw [h1_eq, h2_eq, evalDigits_cons, evalDigits_cons, List.length_infPrefix, ih.1, ih.2,
        one_mul, zero_mul, zero_add]
      have hrec := zeckendorfSeq_succ_succ n
      have hlt : zeckendorfSeq n < zeckendorfSeq (n + 1) :=
        isPositionalNumeration_zeckendorfSeq.strictMono (Nat.lt_succ_self n)
      rw [show n + 1 + 1 = n + 2 by omega]
      omega
  rw [hq]
  refine (greedyRep_unique isPositionalNumeration_zeckendorfSeq (heval i).1 ?_ ?_).symm
  · intro a ha
    cases i with
    | zero => simp at ha
    | succ i =>
      have hhd : (List.infPrefix (fun j ↦ if j % 2 = 0 then 1 else 0) (i + 1)).head? =
          some 1 := by
        rw [List.head?_eq_getElem?, List.getElem?_infPrefix]
        simp
      rw [hhd, Option.mem_some_iff] at ha
      omega
  · intro k _ hk2
    rw [List.length_infPrefix] at hk2 ⊢
    have hdrop : (List.infPrefix (fun j ↦ if j % 2 = 0 then 1 else 0) i).drop (i - k) =
        if (i - k) % 2 = 0 then List.infPrefix (fun j ↦ if j % 2 = 0 then 1 else 0) k
        else List.infPrefix (fun j ↦ if j % 2 = 1 then 1 else 0) k := by
      split_ifs with hpar
      · apply List.ext_getElem (by simp; omega)
        intro j hj _
        rw [List.getElem_drop, List.getElem_infPrefix, List.getElem_infPrefix]
        have : (i - k + j) % 2 = j % 2 := by omega
        simp [this]
      · apply List.ext_getElem (by simp; omega)
        intro j hj _
        rw [List.getElem_drop, List.getElem_infPrefix, List.getElem_infPrefix]
        have : (i - k + j) % 2 = 0 ↔ j % 2 = 1 := by omega
        simp [this]
    rw [hdrop]
    split_ifs
    · rw [(heval k).1]
      exact Nat.sub_lt (isPositionalNumeration_zeckendorfSeq.pos_apply k) Nat.zero_lt_one
    · rw [(heval k).2]
      have hle : zeckendorfSeq (k + 1) - zeckendorfSeq k ≤ zeckendorfSeq k := by
        cases k with
        | zero => omega
        | succ k =>
          rw [show k + 1 + 1 = k + 2 by omega]
          have hrec := zeckendorfSeq_succ_succ k
          have hlt := isPositionalNumeration_zeckendorfSeq.strictMono (by omega : k < k + 1)
          omega
      have hpos := isPositionalNumeration_zeckendorfSeq.pos_apply k
      omega

/-- Prefix agreement of `greedyRep zeckendorfSeq (zeckendorfSeq i - 1)` with
`hollanderInfWord φ 2 (ℓ / 2)` for all `i ≥ ℓ`. -/
lemma take_greedyRep_zeckendorfSeq_eq_hollander (ℓ i : ℕ) (hi : ℓ ≤ i) :
    (greedyRep zeckendorfSeq (zeckendorfSeq i - 1)).take ℓ =
      List.infPrefix (hollanderInfWord Real.goldenRatio 2 (ℓ / 2)) ℓ := by
  have h0 : betaExpansion Real.goldenRatio 1 0 = 1 := by
    rw [betaExpansion_goldenRatio_one]; decide
  have h1 : betaExpansion Real.goldenRatio 1 1 = 1 := by
    rw [betaExpansion_goldenRatio_one]; decide
  have h2 : ∀ j ≥ 2, betaExpansion Real.goldenRatio 1 j = 0 := fun j hj ↦ by
    rw [betaExpansion_goldenRatio_one]; simp [show ¬ j < 2 by omega]
  rw [greedyRep_zeckendorfSeq_sub_one]
  apply List.ext_getElem (by simp [hi])
  intro j hj _
  simp only [List.length_take, List.length_infPrefix, Nat.min_eq_left hi] at hj
  rw [List.getElem_take, List.getElem_infPrefix, List.getElem_infPrefix]
  by_cases hlt : j < ℓ / 2 * 2
  · exact (hollanderInfWord_eq_quasiGreedy_of_lt Real.one_lt_goldenRatio (by decide)
      (by simp [h1]) h2 hlt).symm
  · have hjeq : j = ℓ / 2 * 2 := by omega
    subst hjeq
    rw [hollanderInfWord_apply Real.goldenRatio (by decide),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
      ite_eq_left_iff.mpr (fun _ ↦ by omega), Nat.sub_self, h0,
      quasiGreedyBetaExpansion_of_isSimpleParry Real.one_lt_goldenRatio (by decide)
        (by simp [h1]) h2]
    simp [h0]

/-- Third convergent example: `U(0) = 1`, `U(1) = 3`, `U(i + 2) = 3 U(i + 1) - U(i)`, realized as
`Nat.fib (2 * i + 2)`. -/
def goldenSqSeq (i : ℕ) : ℕ := Nat.fib (2 * i + 2)

/-- Definitional unfolding for `goldenSqSeq`. -/
lemma goldenSqSeq_def (i : ℕ) : goldenSqSeq i = Nat.fib (2 * i + 2) := by rfl

/-- Initial value `goldenSqSeq 0 = 1`. -/
lemma goldenSqSeq_zero : goldenSqSeq 0 = 1 := by rfl

/-- Second value `goldenSqSeq 1 = 3`. -/
lemma goldenSqSeq_one : goldenSqSeq 1 = 3 := by rfl

/-- Recurrence `U(i + 2) + U(i) = 3 U(i + 1)` for `goldenSqSeq`. -/
lemma goldenSqSeq_recurrence (i : ℕ) :
    goldenSqSeq (i + 2) + goldenSqSeq i = 3 * goldenSqSeq (i + 1) := by
  simp only [goldenSqSeq]
  have h1 : Nat.fib (2 * i + 6) = Nat.fib (2 * i + 4) + Nat.fib (2 * i + 5) :=
    Nat.fib_add_two
  have h2 : Nat.fib (2 * i + 5) = Nat.fib (2 * i + 3) + Nat.fib (2 * i + 4) :=
    Nat.fib_add_two
  have h3 : Nat.fib (2 * i + 4) = Nat.fib (2 * i + 2) + Nat.fib (2 * i + 3) :=
    Nat.fib_add_two
  have e1 : 2 * (i + 2) + 2 = 2 * i + 6 := by omega
  have e2 : 2 * (i + 1) + 2 = 2 * i + 4 := by omega
  rw [e1, e2]
  omega

/-- `goldenSqSeq` is a positional numeration system. -/
lemma isPositionalNumeration_goldenSqSeq : IsPositionalNumeration goldenSqSeq := by
  rw [isPositionalNumeration_iff_exists_nat_bound]
  refine ⟨strictMono_nat_of_lt_succ fun i ↦ ?_, rfl, 3, fun i ↦ ?_⟩
  · have h1 := isPositionalNumeration_zeckendorfSeq.strictMono (show 2 * i < 2 * i + 2 by omega)
    simpa only [zeckendorfSeq_eq_fib, goldenSqSeq_def,
      show 2 * (i + 1) + 2 = 2 * i + 2 + 2 by omega] using h1
  · cases i with
    | zero => decide
    | succ i =>
      rw [show i + 1 + 1 = i + 2 by omega]
      have h := goldenSqSeq_recurrence i
      omega

/-- `goldenSqSeq` has dominant root `Real.goldenRatio ^ 2`. -/
lemma tendsto_ratio_goldenSqSeq :
    Tendsto (fun i : ℕ ↦ (goldenSqSeq (i + 1) : ℝ) / (goldenSqSeq i : ℝ))
      atTop (nhds (Real.goldenRatio ^ 2)) := by
  have h1 : Tendsto (fun i : ℕ ↦ (zeckendorfSeq (2 * i + 1) : ℝ) / (zeckendorfSeq (2 * i) : ℝ))
      atTop (nhds Real.goldenRatio) :=
    tendsto_ratio_zeckendorfSeq.comp (tendsto_atTop.mpr fun b ↦
      eventually_atTop.mpr ⟨b, fun i hi ↦ by omega⟩)
  have h2 : Tendsto
      (fun i : ℕ ↦ (zeckendorfSeq (2 * i + 2) : ℝ) / (zeckendorfSeq (2 * i + 1) : ℝ))
      atTop (nhds Real.goldenRatio) :=
    tendsto_ratio_zeckendorfSeq.comp (tendsto_atTop.mpr fun b ↦
      eventually_atTop.mpr ⟨b, fun i hi ↦ by omega⟩)
  have hmul := h2.mul h1
  rw [← sq] at hmul
  refine hmul.congr fun i ↦ ?_
  have hpos : (zeckendorfSeq (2 * i + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (isPositionalNumeration_zeckendorfSeq.pos_apply (2 * i + 1)).ne'
  rw [div_mul_div_cancel₀ hpos]
  simp only [goldenSqSeq_def, zeckendorfSeq_eq_fib, show 2 * (i + 1) + 2 = 2 * i + 2 + 2 by omega]

/-- The greedy `φ²`-expansion of `1` is `2 1^ω`. -/
theorem betaExpansion_goldenRatio_sq_one :
    betaExpansion (Real.goldenRatio ^ 2) 1 0 = 2 ∧
      ∀ j ≥ 1, betaExpansion (Real.goldenRatio ^ 2) 1 j = 1 := by
  set φ := Real.goldenRatio
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have hφ2 : φ < 2 := Real.goldenRatio_lt_two
  have hd0 : betaExpansion (φ ^ 2) 1 0 = 2 := by
    rw [betaExpansion_apply, betaRemainder_zero, mul_one, hsq]
    exact (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hr1 : betaRemainder (φ ^ 2) 1 1 = φ - 1 := by
    rw [betaRemainder_succ, betaRemainder_zero, mul_one, hd0, hsq]; norm_num; ring
  have hstep : ∀ k : ℕ, betaRemainder (φ ^ 2) 1 (k + 1) = φ - 1 ∧
      betaExpansion (φ ^ 2) 1 (k + 1) = 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨hr1, ?_⟩
      rw [betaExpansion_apply, hr1]
      have hprod : φ ^ 2 * (φ - 1) = φ := by nlinarith [hsq]
      rw [hprod]
      exact (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    | succ k ih =>
      have hprod : φ ^ 2 * betaRemainder (φ ^ 2) 1 (k + 1) = φ := by
        rw [ih.1]; nlinarith [hsq]
      have hr : betaRemainder (φ ^ 2) 1 (k + 2) = φ - 1 := by
        rw [betaRemainder_succ, hprod, ih.2, Nat.cast_one]
      refine ⟨hr, ?_⟩
      rw [betaExpansion_apply, hr]
      have hprod' : φ ^ 2 * (φ - 1) = φ := by nlinarith [hsq]
      rw [hprod']
      exact (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  exact ⟨hd0, fun j hj ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; exact (hstep k).2⟩

/-- For `i ≥ 1`, `greedyRep goldenSqSeq (goldenSqSeq i - 1) = 2 :: 1^{i - 1}`. -/
theorem greedyRep_goldenSqSeq_sub_one {i : ℕ} (hi : 1 ≤ i) :
    greedyRep goldenSqSeq (goldenSqSeq i - 1) = 2 :: List.replicate (i - 1) 1 := by
  have hones : ∀ k : ℕ, evalDigits goldenSqSeq (List.replicate k 1) = Nat.fib (2 * k + 1) - 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [List.replicate_succ, evalDigits_cons, List.length_replicate, one_mul, ih, goldenSqSeq]
      have hpos : 1 ≤ Nat.fib (2 * k + 1) := Nat.fib_pos.mpr (by omega)
      have hfib : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 1) := by
        have hf : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) :=
          Nat.fib_add_two
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hf]
        ring
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.add_sub_cancel]
  have heval : evalDigits goldenSqSeq (2 :: List.replicate k 1) = goldenSqSeq (k + 1) - 1 := by
    rw [evalDigits_cons, List.length_replicate, hones k, goldenSqSeq, goldenSqSeq]
    have hpos : 1 ≤ Nat.fib (2 * k + 1) := Nat.fib_pos.mpr (by omega)
    have hfib1 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) :=
      Nat.fib_add_two
    have hfib2 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) :=
      Nat.fib_add_two
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega]
    omega
  refine (greedyRep_unique isPositionalNumeration_goldenSqSeq heval ?_ ?_).symm
  · intro a ha; simp only [List.head?_cons, Option.mem_some_iff] at ha; omega
  · intro m _ hm2
    simp only [List.length_cons, List.length_replicate] at hm2 ⊢
    rcases eq_or_lt_of_le hm2 with rfl | hlt
    · rw [Nat.sub_self, List.drop_zero, heval]
      exact Nat.sub_lt (isPositionalNumeration_goldenSqSeq.pos_apply (k + 1)) Nat.zero_lt_one
    · have hsub : k + 1 - m = (k - m) + 1 := by omega
      rw [hsub, List.drop_succ_cons, List.drop_replicate, hones (k - (k - m)),
        Nat.sub_sub_self (by omega), goldenSqSeq]
      have hle : Nat.fib (2 * m + 1) ≤ Nat.fib (2 * m + 2) := Nat.fib_mono (by omega)
      have hpos : 0 < Nat.fib (2 * m + 1) := Nat.fib_pos.mpr (by omega)
      omega

/-- Base case `i = 0` for `greedyRep goldenSqSeq (goldenSqSeq 0 - 1)`. -/
lemma greedyRep_goldenSqSeq_sub_one_zero :
    greedyRep goldenSqSeq (goldenSqSeq 0 - 1) = [] := by
  rw [goldenSqSeq_zero, Nat.sub_self, greedyRep_zero goldenSqSeq_zero]

/-- The non-convergent numeration sequence with dominant root `φ`:
`U(0) = 1, U(1) = 2, U(2) = 3, U(3) = 5` and `U(i) = U(i - 1) + U(i - 3) + U(i - 4) + 1`. -/
def nonConvSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | n + 4 => nonConvSeq (n + 3) + nonConvSeq (n + 1) + nonConvSeq n + 1

/-- Base value `nonConvSeq 0 = 1`. -/
lemma nonConvSeq_zero : nonConvSeq 0 = 1 := by rfl

/-- Term `nonConvSeq 1 = 2`. -/
lemma nonConvSeq_one : nonConvSeq 1 = 2 := by rfl

/-- Term `nonConvSeq 2 = 3`. -/
lemma nonConvSeq_two : nonConvSeq 2 = 3 := by rfl

/-- Term `nonConvSeq 3 = 5`. -/
lemma nonConvSeq_three : nonConvSeq 3 = 5 := by rfl

/-- Defining recurrence step `nonConvSeq (n + 4)`. -/
lemma nonConvSeq_add_four (n : ℕ) :
    nonConvSeq (n + 4) = nonConvSeq (n + 3) + nonConvSeq (n + 1) + nonConvSeq n + 1 := by rfl

/-- Equivalent period-4 perturbed Fibonacci recurrence for `nonConvSeq`. -/
lemma nonConvSeq_add_two (i : ℕ) :
    nonConvSeq (i + 2) = nonConvSeq (i + 1) + nonConvSeq i + if i % 4 < 2 then 0 else 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      have hprev := ih n (by omega)
      rw [show n + 2 + 2 = n + 4 by rfl, show n + 2 + 1 = n + 3 by rfl, nonConvSeq_add_four]
      have hpar : (if (n + 2) % 4 < 2 then 0 else 1) + (if n % 4 < 2 then 0 else 1) = 1 := by
        split_ifs <;> omega
      omega

/-- `nonConvSeq` is a positional numeration system. -/
lemma isPositionalNumeration_nonConvSeq : IsPositionalNumeration nonConvSeq := by
  rw [isPositionalNumeration_iff_exists_nat_bound]
  have hpos : ∀ i, 0 < nonConvSeq i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih => match i with
      | 0 => decide
      | 1 => decide
      | n + 2 =>
        rw [nonConvSeq_add_two]
        have := ih (n + 1) (by omega)
        omega
  have hlt : ∀ i, nonConvSeq i < nonConvSeq (i + 1) := fun i ↦ by
    cases i with
    | zero => decide
    | succ i => rw [nonConvSeq_add_two]; have := hpos i; omega
  refine ⟨strictMono_nat_of_lt_succ hlt, rfl, 3, fun i ↦ ?_⟩
  cases i with
  | zero => decide
  | succ i =>
    rw [nonConvSeq_add_two]
    have hle := (hlt i).le
    have hp := hpos (i + 1)
    split_ifs <;> omega

/-- `nonConvSeq` has dominant root `Real.goldenRatio`. -/
theorem tendsto_ratio_nonConvSeq :
    Tendsto (fun i : ℕ ↦ (nonConvSeq (i + 1) : ℝ) / (nonConvSeq i : ℝ))
      atTop (nhds Real.goldenRatio) :=
  tendsto_ratio_of_fib_perturb isPositionalNumeration_nonConvSeq fun i ↦ by
    have h := nonConvSeq_add_two i
    split_ifs at h
    · exact Or.inl (by omega)
    · exact Or.inr h

/-- For `i ≥ 4` with `i ≡ 0, 1 (mod 4)`, `greedyRep nonConvSeq (nonConvSeq i - 1) = 110^{i - 2}`,
which coincides with `Pref_i(w_0 0^ω)`. -/
theorem greedyRep_nonConvSeq_sub_one_mod_zero_one {i : ℕ} (hi : 4 ≤ i) (hmod : i % 4 < 2) :
    greedyRep nonConvSeq (nonConvSeq i - 1) = 1 :: 1 :: List.replicate (i - 2) 0 ∧
      greedyRep nonConvSeq (nonConvSeq i - 1) =
        List.infPrefix (hollanderInfWord Real.goldenRatio 2 0) i := by
  have hrec : nonConvSeq i = nonConvSeq (i - 1) + nonConvSeq (i - 2) + 1 := by
    have h := nonConvSeq_add_two (i - 2)
    have hpar : ¬ (i - 2) % 4 < 2 := by omega
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hpar),
      show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega] at h
    exact h
  have hw : greedyRep nonConvSeq (nonConvSeq i - 1) = 1 :: 1 :: List.replicate (i - 2) 0 := by
    refine (greedyRep_unique isPositionalNumeration_nonConvSeq ?_ ?_ ?_).symm
    · simp only [evalDigits_cons, List.length_cons, List.length_replicate,
        evalDigits_replicate_zero, one_mul, Nat.add_zero, show i - 2 + 1 = i - 1 by omega]
      omega
    · intro a ha; simp only [List.head?_cons, Option.mem_some_iff] at ha; omega
    · intro k _ hk2
      simp only [List.length_cons, List.length_replicate, show i - 2 + 1 + 1 = i by omega] at hk2 ⊢
      by_cases hk : k ≤ i - 2
      · have hsub : i - k = (i - 2 - k) + 2 := by omega
        rw [hsub, List.drop_succ_cons, List.drop_succ_cons, List.drop_replicate,
          evalDigits_replicate_zero]
        exact isPositionalNumeration_nonConvSeq.pos_apply k
      · rcases show k = i - 1 ∨ k = i by omega with hk_eq | hk_eq
        · rw [hk_eq, show i - (i - 1) = 1 by omega, List.drop_succ_cons, List.drop_zero]
          simp only [evalDigits_cons, List.length_replicate, evalDigits_replicate_zero, one_mul,
            Nat.add_zero]
          exact isPositionalNumeration_nonConvSeq.strictMono (by omega)
        · rw [hk_eq, Nat.sub_self, List.drop_zero]
          simp only [evalDigits_cons, List.length_cons, List.length_replicate,
            evalDigits_replicate_zero, one_mul, Nat.add_zero, show i - 2 + 1 = i - 1 by omega]
          omega
  refine ⟨hw, hw.trans ?_⟩
  have h0 : betaExpansion Real.goldenRatio 1 0 = 1 := by
    rw [betaExpansion_goldenRatio_one]; decide
  have h1 : betaExpansion Real.goldenRatio 1 1 = 1 := by
    rw [betaExpansion_goldenRatio_one]; decide
  have h2 : ∀ j ≥ 2, betaExpansion Real.goldenRatio 1 j = 0 := fun j hj ↦ by
    rw [betaExpansion_goldenRatio_one]; simp [show ¬ j < 2 by omega]
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  rw [List.getElem_infPrefix, hollanderInfWord_zero_eq_betaExpansion (by decide) h2]
  match j with
  | 0 => simp [h0]
  | 1 => simp [h1]
  | j + 2 => simp [h2 (j + 2) (by omega)]

/-- For `i ≥ 4` with `i ≡ 2, 3 (mod 4)`, `greedyRep nonConvSeq (nonConvSeq i - 1) = 10110^{i - 4}`,
which coincides with `Pref_i(w_1 0^ω)`. -/
theorem greedyRep_nonConvSeq_sub_one_mod_two_three {i : ℕ} (hi : 4 ≤ i) (hmod : 2 ≤ i % 4) :
    greedyRep nonConvSeq (nonConvSeq i - 1) = 1 :: 0 :: 1 :: 1 :: List.replicate (i - 4) 0 ∧
      greedyRep nonConvSeq (nonConvSeq i - 1) =
        List.infPrefix (hollanderInfWord Real.goldenRatio 2 1) i := by
  have hrec1 : nonConvSeq i = nonConvSeq (i - 1) + nonConvSeq (i - 2) := by
    have h := nonConvSeq_add_two (i - 2)
    have hpar : (i - 2) % 4 < 2 := by omega
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hpar hc), Nat.add_zero,
      show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega] at h
    exact h
  have hrec2 : nonConvSeq (i - 2) = nonConvSeq (i - 3) + nonConvSeq (i - 4) + 1 := by
    have h := nonConvSeq_add_two (i - 4)
    have hpar : ¬ (i - 4) % 4 < 2 := by omega
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hpar),
      show i - 4 + 2 = i - 2 by omega, show i - 4 + 1 = i - 3 by omega] at h
    exact h
  have hw : greedyRep nonConvSeq (nonConvSeq i - 1) =
      1 :: 0 :: 1 :: 1 :: List.replicate (i - 4) 0 := by
    refine (greedyRep_unique isPositionalNumeration_nonConvSeq ?_ ?_ ?_).symm
    · simp only [evalDigits_cons, List.length_cons, List.length_replicate,
        evalDigits_replicate_zero, one_mul, zero_mul, zero_add, Nat.add_zero,
        show i - 4 + 1 = i - 3 by omega, show i - 3 + 1 + 1 = i - 1 by omega]
      omega
    · intro a ha; simp only [List.head?_cons, Option.mem_some_iff] at ha; omega
    · intro k _ hk2
      simp only [List.length_cons, List.length_replicate,
        show i - 4 + 1 + 1 + 1 + 1 = i by omega] at hk2 ⊢
      by_cases hk : k ≤ i - 4
      · have hsub : i - k = (i - 4 - k) + 4 := by omega
        rw [hsub, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
          List.drop_succ_cons, List.drop_replicate, evalDigits_replicate_zero]
        exact isPositionalNumeration_nonConvSeq.pos_apply k
      · rcases show k = i - 3 ∨ k = i - 2 ∨ k = i - 1 ∨ k = i by omega with
            hk_eq | hk_eq | hk_eq | hk_eq
        · rw [hk_eq, show i - (i - 3) = 3 by omega, List.drop_succ_cons, List.drop_succ_cons,
            List.drop_succ_cons, List.drop_zero]
          simp only [evalDigits_cons, List.length_replicate, evalDigits_replicate_zero, one_mul,
            Nat.add_zero]
          exact isPositionalNumeration_nonConvSeq.strictMono (by omega)
        · rw [hk_eq, show i - (i - 2) = 2 by omega, List.drop_succ_cons, List.drop_succ_cons,
            List.drop_zero]
          simp only [evalDigits_cons, List.length_cons, List.length_replicate,
            evalDigits_replicate_zero, one_mul, Nat.add_zero, show i - 4 + 1 = i - 3 by omega]
          omega
        · rw [hk_eq, show i - (i - 1) = 1 by omega, List.drop_succ_cons, List.drop_zero]
          simp only [evalDigits_cons, List.length_cons, List.length_replicate,
            evalDigits_replicate_zero, one_mul, zero_mul, zero_add, Nat.add_zero,
            show i - 4 + 1 = i - 3 by omega]
          have hlt := isPositionalNumeration_nonConvSeq.strictMono (show i - 2 < i - 1 by omega)
          omega
        · rw [hk_eq, Nat.sub_self, List.drop_zero]
          simp only [evalDigits_cons, List.length_cons, List.length_replicate,
            evalDigits_replicate_zero, one_mul, zero_mul, zero_add, Nat.add_zero,
            show i - 4 + 1 = i - 3 by omega, show i - 3 + 1 + 1 = i - 1 by omega]
          omega
  refine ⟨hw, hw.trans ?_⟩
  have h0 : betaExpansion Real.goldenRatio 1 0 = 1 := by
    rw [betaExpansion_goldenRatio_one]; decide
  have h1 : betaExpansion Real.goldenRatio 1 1 = 1 := by
    rw [betaExpansion_goldenRatio_one]; decide
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  rw [List.getElem_infPrefix, hollanderInfWord_apply Real.goldenRatio (by decide)]
  match j with
  | 0 => simp [h0]
  | 1 => simp [h1]
  | 2 => simp [h0]
  | 3 => simp [h1]
  | j + 4 => simp

/-- The sequence `i ↦ greedyRep nonConvSeq (nonConvSeq i - 1)` does not converge in the prefix
topology. -/
theorem not_exists_wordSeqTendsto_nonConvSeq :
    ¬ ∃ a : ℕ → ℕ, WordSeqTendsto (fun i ↦ greedyRep nonConvSeq (nonConvSeq i - 1)) a := by
  rintro ⟨a, ha⟩
  obtain ⟨I, hI⟩ := wordSeqTendsto_iff.mp ha 2
  set m := I + 1
  have h1 := hI (4 * m) (by omega)
  have h2 := hI (4 * m + 2) (by omega)
  rw [(greedyRep_nonConvSeq_sub_one_mod_zero_one (by omega) (by omega)).1] at h1
  rw [(greedyRep_nonConvSeq_sub_one_mod_two_three (by omega) (by omega)).1] at h2
  have heq : [1, 1] = [1, 0] := by simpa using h1.trans h2.symm
  simp at heq

end ConvergentAndNonConvergentExamples

end Papers.arxiv_2202_04938

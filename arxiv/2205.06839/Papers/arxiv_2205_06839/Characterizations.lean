module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "On Weighted Greedy-type
   Bases", arXiv:2205.06839 (v1), https://arxiv.org/abs/2205.06839. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06839.Foundations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.TFAE

/-!
# Characterizations of `ω`-Greedy and `ω`-Almost Greedy Bases

Characterizations of `ω`-greedy and `ω`-almost greedy bases via unconditionality /
quasi-greediness, `ω`-Property (A), and `ω`-disjoint (super)democracy in Lean with standard
axioms.

## Main declarations

- Lemma 2.4: `hasOmegaPropertyAWith_iff_sub_proj`.
- Proposition 2.5 & erratum counterexample:
  `norm_sum_le_suppressionUnconditionalConst_of_sign_or_zero`,
  `prop_2_5_literal_a0_counterexample`.
- Theorem 2.3:
  `IsOmegaGreedyWith.isSuppressionUnconditionalWith_and_hasOmegaPropertyAWith`,
  `IsOmegaGreedyWith.of_suppressionUnconditional_and_omegaPropertyA`.
- Theorem 2.8: `hasOmegaPropertyA_of_unconditional_and_disjointDemocratic`,
  `isOmegaGreedy_tfae`.
- Theorem 2.9:
  `IsOmegaAlmostGreedyWith.isSuppressionQuasiGreedyWith_and_hasOmegaPropertyAWith`,
  `IsOmegaAlmostGreedyWith.of_suppressionQuasiGreedy_and_omegaPropertyA`.
- Theorem 2.10: `isOmegaAlmostGreedy_tfae`.
- Corollary 2.11: `isUnconditional_iff_exists_isOmegaGreedy`,
  `isQuasiGreedy_iff_exists_isOmegaAlmostGreedy`.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 197–344, and Appendix
lines 698–710):
- Theorem 2.3 (`\label{m1}`, lines 221–227, proof lines 258–275):
  `IsOmegaGreedyWith.isSuppressionUnconditionalWith_and_hasOmegaPropertyAWith`,
  `IsOmegaGreedyWith.of_suppressionUnconditional_and_omegaPropertyA`.
- Lemma 2.4 (`\label{l1}`, eq. `\label{e2}`, lines 231–247): `hasOmegaPropertyAWith_iff_sub_proj`.
- Proposition 2.5 (`\label{p1}`, lines 249–255):
  `norm_sum_le_suppressionUnconditionalConst_of_sign_or_zero` (repaired `a_n = 0` hypothesis).
- Theorem 2.8 (`\label{m4}`, lines 291–310): `isOmegaGreedy_tfae`.
- Theorem 2.9 (`\label{m2}`, lines 313–319, proof lines 698–710):
  `IsOmegaAlmostGreedyWith.isSuppressionQuasiGreedyWith_and_hasOmegaPropertyAWith`,
  `IsOmegaAlmostGreedyWith.of_suppressionQuasiGreedy_and_omegaPropertyA`.
- Theorem 2.10 (`\label{m5}`, lines 321–329): `isOmegaAlmostGreedy_tfae`.
- Corollary 2.11 (`\label{cc}`, lines 331–343): `isUnconditional_iff_exists_isOmegaGreedy`,
  `isQuasiGreedy_iff_exists_isOmegaAlmostGreedy`.

## Formalization Notes

In `main.tex` (Proposition 2.5, line 249), the text
writes "either `a_0 = 0` or `sgn(a_n) = sgn(b_n)` and `|a_n| ≤ |b_n|` for all `1 ≤ n ≤ N`", which
is a typographical error for "for all `1 ≤ n ≤ N`, either `a_n = 0` or `sgn(a_n) = sgn(b_n)` and
`|a_n| ≤ |b_n|`". See `prop_2_5_literal_a0_counterexample` for a counterexample to the literal
text and `norm_sum_le_suppressionUnconditionalConst_of_sign_or_zero` for the repaired statement.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Papers.arxiv_2205_06839

/-! ### Lemma 2.4: Sub-projection reformulation of `ω`-Property (A) -/

section Lemma24

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma norm_add_sum_le_of_sign_bound (b : SchauderBasis 𝕜 X) (u : X) (F : Finset ℕ)
    (c : ℕ → 𝕜) (hc : ∀ n ∈ F, ‖c n‖ ≤ 1) {M : ℝ}
    (hM : ∀ δ : ℕ → 𝕜, IsSignSeq δ → ‖u + signedIndicatorVec b δ F‖ ≤ M) :
    ‖u + ∑ n ∈ F, c n • b n‖ ≤ M := by
  classical
  induction F using Finset.induction_on generalizing u with
  | empty =>
    simpa only [Finset.sum_empty, signedIndicatorVec_empty, add_zero] using
      hM (fun _ ↦ 1) isSignSeq_const_one
  | @insert a F ha ih =>
    have hca : ‖c a‖ ≤ 1 := hc a (Finset.mem_insert_self a F)
    let s : 𝕜 := scalarSign (c a)
    have hs_norm : ‖s‖ = 1 := norm_scalarSign (c a)
    let p : ℝ := (1 + ‖c a‖) / 2
    let q : ℝ := (1 - ‖c a‖) / 2
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith [norm_nonneg (c a)]
    have hq0 : 0 ≤ q := by dsimp only [q]; linarith
    have hpq : p + q = 1 := by dsimp only [p, q]; ring
    have hca_conv : ((p : ℝ) : 𝕜) * s + ((q : ℝ) : 𝕜) * (-s) = c a := by
      have hsub : p - q = ‖c a‖ := by dsimp only [p, q]; ring
      calc ((p : ℝ) : 𝕜) * s + ((q : ℝ) : 𝕜) * (-s)
          = (((p - q : ℝ) : 𝕜)) * s := by rw [RCLike.ofReal_sub]; ring
        _ = ((‖c a‖ : ℝ) : 𝕜) * scalarSign (c a) := by rw [hsub]
        _ = c a := by rw [mul_comm, scalarSign_mul_norm]
    have hvec_conv : u + ∑ n ∈ insert a F, c n • b n =
        ((p : ℝ) : 𝕜) • ((u + s • b a) + ∑ n ∈ F, c n • b n) +
          ((q : ℝ) : 𝕜) • ((u + (-s) • b a) + ∑ n ∈ F, c n • b n) := by
      rw [Finset.sum_insert ha]
      have hpq_k : ((p : ℝ) : 𝕜) + ((q : ℝ) : 𝕜) = 1 := by
        rw [← RCLike.ofReal_add, hpq, RCLike.ofReal_one]
      calc u + (c a • b a + ∑ n ∈ F, c n • b n)
          = (((p : ℝ) : 𝕜) + ((q : ℝ) : 𝕜)) • u +
              (((p : ℝ) : 𝕜) * s + ((q : ℝ) : 𝕜) * (-s)) • b a +
              (((p : ℝ) : 𝕜) + ((q : ℝ) : 𝕜)) • ∑ n ∈ F, c n • b n := by
            rw [hpq_k, hca_conv, one_smul, one_smul, add_assoc]
        _ = ((p : ℝ) : 𝕜) • ((u + s • b a) + ∑ n ∈ F, c n • b n) +
              ((q : ℝ) : 𝕜) • ((u + (-s) • b a) + ∑ n ∈ F, c n • b n) := by
            simp only [add_smul, smul_add, mul_smul]
            abel
    have hcF : ∀ n ∈ F, ‖c n‖ ≤ 1 := fun n hn ↦ hc n (Finset.mem_insert_of_mem hn)
    have hpos_bound : ‖(u + s • b a) + ∑ n ∈ F, c n • b n‖ ≤ M := by
      refine ih (u + s • b a) hcF fun δ hδ ↦ ?_
      let δ₁ : ℕ → 𝕜 := fun n ↦ if n = a then s else δ n
      have hδ₁ : IsSignSeq δ₁ := (isSignSeq_iff δ₁).mpr fun n ↦ by
        dsimp only [δ₁]; split_ifs; · exact hs_norm
        · exact (isSignSeq_iff δ).mp hδ n
      have heq : (u + s • b a) + signedIndicatorVec b δ F =
          u + signedIndicatorVec b δ₁ (insert a F) := by
        rw [signedIndicatorVec_def, signedIndicatorVec_def, Finset.sum_insert ha]
        simp only [δ₁, ↓reduceIte]
        have hsum : ∑ n ∈ F, (if n = a then s else δ n) • b n = ∑ n ∈ F, δ n • b n :=
          Finset.sum_congr rfl fun n hn ↦ by simp [ne_of_mem_of_not_mem hn ha]
        rw [hsum]; abel
      rw [heq]
      exact hM δ₁ hδ₁
    have hneg_bound : ‖(u + (-s) • b a) + ∑ n ∈ F, c n • b n‖ ≤ M := by
      refine ih (u + (-s) • b a) hcF fun δ hδ ↦ ?_
      let δ₂ : ℕ → 𝕜 := fun n ↦ if n = a then -s else δ n
      have hδ₂ : IsSignSeq δ₂ := (isSignSeq_iff δ₂).mpr fun n ↦ by
        dsimp only [δ₂]; split_ifs; · rw [norm_neg]; exact hs_norm
        · exact (isSignSeq_iff δ).mp hδ n
      have heq : (u + (-s) • b a) + signedIndicatorVec b δ F =
          u + signedIndicatorVec b δ₂ (insert a F) := by
        rw [signedIndicatorVec_def, signedIndicatorVec_def, Finset.sum_insert ha]
        simp only [δ₂, ↓reduceIte]
        have hsum : ∑ n ∈ F, (if n = a then -s else δ n) • b n = ∑ n ∈ F, δ n • b n :=
          Finset.sum_congr rfl fun n hn ↦ by simp [ne_of_mem_of_not_mem hn ha]
        rw [hsum]; abel
      rw [heq]
      exact hM δ₂ hδ₂
    rw [hvec_conv]
    calc ‖((p : ℝ) : 𝕜) • ((u + s • b a) + ∑ n ∈ F, c n • b n) +
            ((q : ℝ) : 𝕜) • ((u + (-s) • b a) + ∑ n ∈ F, c n • b n)‖
        ≤ ‖((p : ℝ) : 𝕜) • ((u + s • b a) + ∑ n ∈ F, c n • b n)‖ +
            ‖((q : ℝ) : 𝕜) • ((u + (-s) • b a) + ∑ n ∈ F, c n • b n)‖ := norm_add_le _ _
      _ = p * ‖(u + s • b a) + ∑ n ∈ F, c n • b n‖ +
            q * ‖(u + (-s) • b a) + ∑ n ∈ F, c n • b n‖ := by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg hp0, abs_of_nonneg hq0]
      _ ≤ p * M + q * M :=
          add_le_add (mul_le_mul_of_nonneg_left hpos_bound hp0)
            (mul_le_mul_of_nonneg_left hneg_bound hq0)
      _ = (p + q) * M := by ring
      _ = M := by rw [hpq, one_mul]

/-- **Lemma 2.4** (`\label{l1}`, eq. `\label{e2}`): `b` has `C_b`-`ω`-Property (A) if and only
if `‖x‖ ≤ C_b * ‖x - P_A(x) + 1_{ε B}‖` whenever `‖x‖_∞ ≤ 1`, `ω(A) ≤ ω(B)`,
`B ∩ (A ∪ supp(x)) = ∅`, and `ε` is a sign sequence. -/
theorem hasOmegaPropertyAWith_iff_sub_proj (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (ω : Set ℕ → ℝ≥0∞) (C_b : ℝ) :
    HasOmegaPropertyAWith b ω C_b ↔
      1 ≤ C_b ∧ ∀ (x : X) (A B : Finset ℕ) (ε : ℕ → 𝕜),
        coordSupNorm b x ≤ 1 → ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) →
        Disjoint (↑B : Set ℕ) ((↑A : Set ℕ) ∪ supp b x) → IsSignSeq ε →
        ‖x‖ ≤ C_b * ‖x - finsetProj b A x + signedIndicatorVec b ε B‖ := by
  classical
  rw [hasOmegaPropertyAWith_iff]
  refine and_congr_right fun _ ↦ ⟨fun hprop x A B ε hx hw hdisj hε ↦ ?_,
    fun hsub x A B ε δ hx hw hdisj hε hδ ↦ ?_⟩
  · let y := x - finsetProj b A x
    have hy_coord : ∀ n : ℕ, b.coord n y = if n ∈ A then 0 else b.coord n x := by
      intro n
      dsimp only [y]
      rw [map_sub, finsetProj_apply, map_sum]
      have hsum : ∑ i ∈ A, b.coord n (b.coord i x • b i) = if n ∈ A then b.coord n x else 0 := by
        simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
      rw [hsum]
      split_ifs <;> ring
    have hy_sup : coordSupNorm b y ≤ 1 := by
      refine (coordSupNorm_le_iff hb).mpr fun n ↦ ?_
      rw [hy_coord]
      split_ifs
      · simp
      · exact (coordSupNorm_le_iff hb).mp hx n
    have hy_disj : AreDisjointWithSupp b A B y := by
      refine (areDisjointWithSupp_iff b A B y).mpr ⟨?_, ?_, ?_⟩
      · exact (Finset.disjoint_coe.mp (hdisj.mono_right Set.subset_union_left)).symm
      · refine Set.disjoint_left.mpr fun n hnA hny ↦ ?_
        rw [mem_supp, hy_coord, ite_eq_left (Finset.mem_coe.mp hnA)] at hny
        exact hny rfl
      · refine Set.disjoint_left.mpr fun n hnB hny ↦ ?_
        have hn_not : n ∉ (↑A : Set ℕ) ∪ supp b x := Set.disjoint_left.mp hdisj hnB
        rw [Set.mem_union, Finset.mem_coe, mem_supp, not_or, not_not] at hn_not
        rw [mem_supp, hy_coord, ite_eq_right hn_not.1, hn_not.2] at hny
        exact hny rfl
    have hx_eq : x = y + ∑ n ∈ A, b.coord n x • b n := by
      dsimp only [y]; rw [← finsetProj_apply, sub_add_cancel]
    calc ‖x‖ = ‖y + ∑ n ∈ A, b.coord n x • b n‖ := by conv_lhs => rw [hx_eq]
      _ ≤ C_b * ‖y + signedIndicatorVec b ε B‖ :=
          norm_add_sum_le_of_sign_bound b y A (fun n ↦ b.coord n x)
            (fun n _ ↦ (coordSupNorm_le_iff hb).mp hx n)
            fun δ hδ ↦ hprop y A B δ ε hy_sup hw hy_disj hδ hε
  · obtain ⟨hAB, hAx, hBx⟩ := (areDisjointWithSupp_iff b A B x).mp hdisj
    let y := x + signedIndicatorVec b ε A
    have hy_coord : ∀ n : ℕ, b.coord n y = if n ∈ A then ε n else b.coord n x := by
      intro n
      dsimp only [y]
      rw [map_add, signedIndicatorVec_def, map_sum]
      have hsum : ∑ i ∈ A, b.coord n (ε i • b i) = if n ∈ A then ε n else 0 := by
        simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
      rw [hsum]
      split_ifs with hnA
      · have hx0 : b.coord n x = 0 := by
          by_contra hne
          exact Set.disjoint_left.mp hAx (Finset.mem_coe.mpr hnA) ((mem_supp b).mpr hne)
        rw [hx0, zero_add]
      · rw [add_zero]
    have hy_sup : coordSupNorm b y ≤ 1 := by
      refine (coordSupNorm_le_iff hb).mpr fun n ↦ ?_
      rw [hy_coord]
      split_ifs
      · exact ((isSignSeq_iff ε).mp hε n).le
      · exact (coordSupNorm_le_iff hb).mp hx n
    have hy_disj : Disjoint (↑B : Set ℕ) ((↑A : Set ℕ) ∪ supp b y) := by
      refine Set.disjoint_left.mpr fun n hnB hmem ↦ ?_
      rw [Set.mem_union, Finset.mem_coe, mem_supp] at hmem
      rcases hmem with hnA | hny
      · exact Finset.disjoint_left.mp hAB hnA (Finset.mem_coe.mp hnB)
      · have hnA : n ∉ A := fun h ↦ Finset.disjoint_left.mp hAB h (Finset.mem_coe.mp hnB)
        rw [hy_coord, ite_eq_right hnA] at hny
        exact Set.disjoint_left.mp hBx hnB ((mem_supp b).mpr hny)
    have hy_sub : y - finsetProj b A y = x := by
      have hproj : finsetProj b A y = signedIndicatorVec b ε A := by
        rw [finsetProj_apply, signedIndicatorVec_def]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [hy_coord, ite_eq_left hn]
      dsimp only [y]
      rw [hproj, add_sub_cancel_right]
    simpa only [y, hy_sub] using hsub y A B δ hy_sup hw hy_disj hδ

end Lemma24

/-! ### Proposition 2.5 and Erratum Counterexample -/

section Proposition25

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Proposition 2.5** (`\label{p1}`, repaired): for a `K_s`-suppression unconditional basis, if
for every `n < N` either `a n = 0` or (`scalarSign (a n) = scalarSign (d n)` and
`‖a n‖ ≤ ‖d n‖`), then `‖∑ n < N, a n • b n‖ ≤ K_s * ‖∑ n < N, d n • b n‖`. -/
theorem norm_sum_le_suppressionUnconditionalConst_of_sign_or_zero
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] {K_s : ℝ}
    (hu : IsSuppressionUnconditionalWith b K_s) (N : ℕ) (a d : ℕ → 𝕜)
    (had : ∀ n < N, a n = 0 ∨ (scalarSign (a n) = scalarSign (d n) ∧ ‖a n‖ ≤ ‖d n‖)) :
    ‖∑ n ∈ Finset.range N, a n • b n‖ ≤ K_s * ‖∑ n ∈ Finset.range N, d n • b n‖ := by
  classical
  have hu' := (isSuppressionUnconditionalWith_iff_finset b K_s).mp hu
  let r : ℕ → ℝ := fun n ↦ if a n = 0 ∨ d n = 0 then 0 else ‖a n‖ / ‖d n‖
  have hr_bounds : ∀ n < N, 0 ≤ r n ∧ r n ≤ 1 := by
    intro n hn
    dsimp only [r]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · push Not at h0
      rcases had n hn with ha0 | ⟨_, hnorm⟩
      · exact False.elim (h0.1 ha0)
      · refine ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
        exact (div_le_one (norm_pos_iff.mpr h0.2)).mpr hnorm
  have ha_eq : ∀ n < N, a n = ((r n : ℝ) : 𝕜) * d n := by
    intro n hn
    rcases had n hn with ha0 | ⟨hsign, hnorm⟩
    · simp [r, ha0]
    · by_cases ha0 : a n = 0
      · simp [r, ha0]
      · have hd0 : d n ≠ 0 := by
          intro hd0
          rw [hd0, norm_zero] at hnorm
          exact ha0 (norm_le_zero_iff.mp hnorm)
        have hr_val : r n = ‖a n‖ / ‖d n‖ := by simp [r, ha0, hd0]
        rw [hr_val]
        conv_lhs => rw [← scalarSign_mul_norm (a n), hsign]
        conv_rhs => arg 2; rw [← scalarSign_mul_norm (d n)]
        rw [← mul_assoc, mul_comm ((‖a n‖ / ‖d n‖ : ℝ) : 𝕜), mul_assoc, ← RCLike.ofReal_mul,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd0)]
  let e : Fin N ≃ Fin N := Tuple.sort (fun j : Fin N ↦ r j.1)
  have he_mono : ∀ {j₁ j₂ : Fin N}, j₁ ≤ j₂ → r (e j₁).1 ≤ r (e j₂).1 := fun hle ↦
    Tuple.monotone_sort (fun j : Fin N ↦ r j.1) hle
  let idx : ℕ → ℕ := fun j ↦ if hj : j < N then (e ⟨j, hj⟩).1 else 0
  have hidx_eq : ∀ {j : ℕ} (hj : j < N), idx j = (e ⟨j, hj⟩).1 := fun hj ↦ by
    simp only [idx, dite_eq_left hj]
  have hidx_lt : ∀ {j : ℕ} (hj : j < N), idx j < N := fun {j} hj ↦ by
    rw [hidx_eq hj]; exact (e ⟨j, hj⟩).2
  have hidx_inj : ∀ {j₁ j₂ : ℕ} (h₁ : j₁ < N) (h₂ : j₂ < N), idx j₁ = idx j₂ → j₁ = j₂ := by
    intro j₁ j₂ h₁ h₂ heq
    rw [hidx_eq h₁, hidx_eq h₂] at heq
    exact Fin.ext_iff.mp (e.injective (Fin.ext heq))
  have hidx_mono : ∀ {j₁ j₂ : ℕ} (h₁ : j₁ < N) (h₂ : j₂ < N), j₁ ≤ j₂ →
      r (idx j₁) ≤ r (idx j₂) := by
    intro j₁ j₂ h₁ h₂ hle
    rw [hidx_eq h₁, hidx_eq h₂]
    exact he_mono (Fin.mk_le_mk.mpr hle)
  let G : ℕ → Finset ℕ := fun k ↦ (Finset.Ico k N).image idx
  have hG_sub : ∀ k, G k ⊆ Finset.range N := by
    intro k n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (hidx_lt (Finset.mem_Ico.mp hj).2)
  have hG0 : G 0 = Finset.range N := by
    apply Finset.eq_of_subset_of_card_le (hG_sub 0)
    rw [Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ heq ↦
      hidx_inj (Finset.mem_Ico.mp hj₁).2 (Finset.mem_Ico.mp hj₂).2 heq), Nat.card_Ico,
      Nat.sub_zero, Finset.card_range]
  let lam : ℕ → ℝ := fun k ↦
    if hk : k < N then
      if k = 0 then r (idx 0) else r (idx k) - r (idx (k - 1))
    else 0
  have hlam_nonneg : ∀ k ∈ Finset.range N, 0 ≤ lam k := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    dsimp only [lam]
    rw [dite_eq_left hkN]
    split_ifs with hk0
    · exact (hr_bounds (idx 0) (hidx_lt (by omega))).1
    · exact sub_nonneg.mpr (hidx_mono (by omega) hkN (by omega))
  have hlam_sum : ∀ {j : ℕ}, j < N → ∑ k ∈ Finset.range (j + 1), lam k = r (idx j) := by
    intro j hj
    induction j with
    | zero => simp [lam, hj]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      dsimp only [lam]
      rw [dite_eq_left hj, ite_eq_right (Nat.succ_ne_zero n)]
      simp only [Nat.add_sub_cancel]
      ring
  have hlam_total : ∑ k ∈ Finset.range N, lam k ≤ 1 := by
    by_cases hN0 : N = 0
    · simp [hN0]
    · have hN1 : N - 1 < N := by omega
      have h1 : Finset.range N = Finset.range ((N - 1) + 1) := by congr 1; omega
      rw [h1, hlam_sum hN1]
      exact (hr_bounds (idx (N - 1)) (hidx_lt hN1)).2
  let y := ∑ n ∈ Finset.range N, d n • b n
  have hprojG : ∀ k, finsetProj b (G k) y = ∑ n ∈ G k, d n • b n := by
    intro k
    rw [finsetProj_apply]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n ∈ Finset.range N := hG_sub k hn
    dsimp only [y]
    rw [GeneralSchauderBasis.coord_sum b d hnN]
  have hdecomp : ∑ n ∈ Finset.range N, a n • b n =
      ∑ k ∈ Finset.range N, ((lam k : ℝ) : 𝕜) • finsetProj b (G k) y := by
    have ha_sum : ∑ n ∈ Finset.range N, a n • b n =
        ∑ n ∈ Finset.range N, ((r n : ℝ) : 𝕜) • (d n • b n) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [ha_eq n (Finset.mem_range.mp hn), mul_smul]
    rw [ha_sum]
    conv_lhs =>
      rw [← hG0, Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq ↦
        hidx_inj (Finset.mem_Ico.mp hj₁).2 (Finset.mem_Ico.mp hj₂).2 heq)]
    have hswap : ∑ k ∈ Finset.range N, ((lam k : ℝ) : 𝕜) • finsetProj b (G k) y =
        ∑ j ∈ Finset.Ico 0 N, (((∑ k ∈ Finset.range (j + 1), lam k : ℝ) : 𝕜)) •
          (d (idx j) • b (idx j)) := by
      have hGsum : ∀ k ∈ Finset.range N,
          finsetProj b (G k) y = ∑ j ∈ Finset.Ico k N, d (idx j) • b (idx j) := by
        intro k _
        rw [hprojG k, Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq ↦
          hidx_inj (Finset.mem_Ico.mp hj₁).2 (Finset.mem_Ico.mp hj₂).2 heq)]
      have h1 : ∀ k ∈ Finset.range N,
          ((lam k : ℝ) : 𝕜) • finsetProj b (G k) y =
            ∑ j ∈ Finset.Ico 0 N,
              ((if j ∈ Finset.Ico k N then lam k else 0 : ℝ) : 𝕜) •
                (d (idx j) • b (idx j)) := by
        intro k hk
        rw [hGsum k hk, Finset.smul_sum]
        refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
          (Finset.sum_subset
            (f := fun j ↦ ((if j ∈ Finset.Ico k N then lam k else 0 : ℝ) : 𝕜) •
              (d (idx j) • b (idx j)))
            (s₁ := Finset.Ico k N) (s₂ := Finset.Ico 0 N)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hj).2⟩)
            fun j _ hnot ↦ by simp [hnot])
        simp [hj]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j < N := (Finset.mem_Ico.mp hj).2
      rw [RCLike.ofReal_sum, Finset.sum_smul]
      have hfilter : (Finset.range N).filter (fun k ↦ j ∈ Finset.Ico k N) =
          Finset.range (j + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.lt_succ_iff]
        omega
      rw [← hfilter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hswap]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hlam_sum (Finset.mem_Ico.mp hj).2]
  rw [hdecomp]
  have hKy_nonneg : 0 ≤ K_s * ‖y‖ :=
    mul_nonneg (zero_le_one.trans hu'.1) (norm_nonneg y)
  calc ‖∑ k ∈ Finset.range N, ((lam k : ℝ) : 𝕜) • finsetProj b (G k) y‖
      ≤ ∑ k ∈ Finset.range N, ‖((lam k : ℝ) : 𝕜) • finsetProj b (G k) y‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range N, lam k * ‖finsetProj b (G k) y‖ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hlam_nonneg k hk)]
    _ ≤ ∑ k ∈ Finset.range N, lam k * (K_s * ‖y‖) :=
        Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (hu'.2 (G k) y) (hlam_nonneg k hk)
    _ = (∑ k ∈ Finset.range N, lam k) * (K_s * ‖y‖) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (K_s * ‖y‖) := mul_le_mul_of_nonneg_right hlam_total hKy_nonneg
    _ = K_s * ‖y‖ := one_mul _

/-- Counterexample to the literal printed text of Proposition 2.5 (`\label{p1}`, line 249 of
`main.tex`), where `a_0 = 0` appears in place of `a_n = 0`. -/
theorem prop_2_5_literal_a0_counterexample :
    ∃ (N : ℕ) (a d : ℕ → ℝ),
      IsSuppressionUnconditionalWith (c0Basis ℝ) 1 ∧ a 0 = 0 ∧
      ¬ (‖∑ n ∈ Finset.range N, a n • c0Basis ℝ n‖ ≤
        1 * ‖∑ n ∈ Finset.range N, d n • c0Basis ℝ n‖) := by
  classical
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 2
  let d : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1
  refine ⟨2, a, d, ?_, rfl, ?_⟩
  · refine (isSuppressionUnconditionalWith_iff_finset (c0Basis ℝ) 1).mpr ⟨le_rfl, fun F x ↦ ?_⟩
    rw [one_mul]
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).mpr fun k ↦ ?_
    have heval : (finsetProj (c0Basis ℝ) F x) k = if k ∈ F then x k else 0 := by
      simp only [finsetProj_apply, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, c0Basis_apply, c0Basis_coord,
        ZeroAtInftyContinuousMap.evalCLM_apply, ZeroAtInftyContinuousMap.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    rw [heval]
    split_ifs
    · exact ZeroAtInftyContinuousMap.norm_coe_le_norm x k
    · simp
  · have ha_sum : ∑ n ∈ Finset.range 2, a n • c0Basis ℝ n = (2 : ℝ) • c0Basis ℝ 1 := by
      simp [Finset.sum_range_succ, a]
    have hd_sum : ∑ n ∈ Finset.range 2, d n • c0Basis ℝ n = (1 : ℝ) • c0Basis ℝ 1 := by
      simp [Finset.sum_range_succ, d]
    have ha_norm : (2 : ℝ) ≤ ‖∑ n ∈ Finset.range 2, a n • c0Basis ℝ n‖ := by
      rw [ha_sum]
      have heval : (((2 : ℝ) • c0Basis ℝ 1) : C₀(ℕ, ℝ)) 1 = 2 := by
        simp [c0Basis_apply, ZeroAtInftyContinuousMap.single_apply]
      calc (2 : ℝ) = ‖(((2 : ℝ) • c0Basis ℝ 1) : C₀(ℕ, ℝ)) 1‖ := by simp
        _ ≤ ‖(2 : ℝ) • c0Basis ℝ 1‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ 1
    have hd_norm : ‖∑ n ∈ Finset.range 2, d n • c0Basis ℝ n‖ ≤ 1 := by
      rw [hd_sum]
      refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun k ↦ ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, c0Basis_apply,
        ZeroAtInftyContinuousMap.single_apply, smul_eq_mul, one_mul]
      split_ifs <;> norm_num
    linarith

end Proposition25

/-! ### Theorem 2.3: Characterization of `ω`-greedy bases -/

section Theorem23

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma norm_sub_finsetProj_le_of_isOmegaGreedyWith (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} {C : ℝ}
    (hg : IsOmegaGreedyWith b ω C) (x : X) (F : Finset ℕ) :
    ‖x - finsetProj b F x‖ ≤ C * ‖x‖ := by
  classical
  have hg' := (isOmegaGreedyWith_iff b ω C).mp hg
  let α : ℝ := 2 * coordSupNorm b x + 1
  have hα_pos : 0 < α := by
    have h0 : 0 ≤ coordSupNorm b x :=
      (norm_nonneg (b.coord 0 x)).trans ((coordSupNorm_le_iff hb).mp le_rfl 0)
    dsimp only [α]; linarith
  let y := x + ((α : ℝ) : 𝕜) • indicatorVec b F
  have hy_coord : ∀ n : ℕ, b.coord n y = b.coord n x + if n ∈ F then ((α : ℝ) : 𝕜) else 0 := by
    intro n
    dsimp only [y]
    rw [map_add, map_smul, indicatorVec_def, map_sum]
    have hsum : ∑ i ∈ F, b.coord n (b i) = if n ∈ F then 1 else 0 := by
      split_ifs with hn
      · rw [Finset.sum_eq_single n]
        · simp [b.ortho]
        · intro i _ hne; simp [b.ortho, hne.symm]
        · intro hnot; exact False.elim (hnot hn)
      · exact Finset.sum_eq_zero fun i hi ↦ by
          have hne : i ≠ n := ne_of_mem_of_not_mem hi hn
          simp [b.ortho, hne.symm]
    rw [hsum]
    split_ifs <;> simp
  have hFg : IsGreedySet b y F.card F := by
    refine (isGreedySet_iff b y F.card F).mpr ⟨rfl, fun n hn k hk ↦ ?_⟩
    rw [hy_coord n, hy_coord k, ite_eq_left hn, ite_eq_right hk, add_zero]
    have hxn : ‖b.coord n x‖ ≤ coordSupNorm b x := (coordSupNorm_le_iff hb).mp le_rfl n
    have hxk : ‖b.coord k x‖ ≤ coordSupNorm b x := (coordSupNorm_le_iff hb).mp le_rfl k
    have hlow : 2 * coordSupNorm b x + 1 - ‖b.coord n x‖ ≤ ‖b.coord n x + ((α : ℝ) : 𝕜)‖ := by
      have htri := norm_sub_norm_le ((α : ℝ) : 𝕜) (-b.coord n x)
      rw [sub_neg_eq_add, add_comm ((α : ℝ) : 𝕜), norm_neg, RCLike.norm_ofReal,
        abs_of_pos hα_pos] at htri
      change 2 * coordSupNorm b x + 1 - ‖b.coord n x‖ ≤ ‖b.coord n x + ((α : ℝ) : 𝕜)‖ at htri
      exact htri
    linarith
  have hy_sub : y - finsetProj b F y = x - finsetProj b F x := by
    have hproj : finsetProj b F y = finsetProj b F x + ((α : ℝ) : 𝕜) • indicatorVec b F := by
      rw [finsetProj_apply, finsetProj_apply, indicatorVec_def, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hy_coord n, ite_eq_left hn, add_smul]
    dsimp only [y]
    rw [hproj]
    abel
  have hsig : omegaSigmaError b ω F y ≤ ‖x‖ := by
    rw [omegaSigmaError_def]
    refine csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
      ⟨F, fun _ ↦ ((α : ℝ) : 𝕜), by simp, ?_⟩
    dsimp only [y]
    rw [indicatorVec_def, Finset.smul_sum, add_sub_cancel_right]
  calc ‖x - finsetProj b F x‖ = ‖y - finsetProj b F y‖ := by rw [hy_sub]
    _ ≤ C * omegaSigmaError b ω F y := hg'.2 y F.card F hFg
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left hsig (zero_le_one.trans hg'.1)

private lemma hasOmegaPropertyAWith_of_proj_bound (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} {C : ℝ} (hC1 : 1 ≤ C)
    (hproj_bound : ∀ (y : X) (B : Finset ℕ), IsGreedySet b y B.card B →
      ‖y - finsetProj b B y‖ ≤ C * omegaProjSigmaError b ω B y) :
    HasOmegaPropertyAWith b ω C := by
  classical
  refine (hasOmegaPropertyAWith_iff b ω C).mpr ⟨hC1, fun x A B ε δ hx hw hdisj hε hδ ↦ ?_⟩
  obtain ⟨hAB, hAx, hBx⟩ := (areDisjointWithSupp_iff b A B x).mp hdisj
  let y := x + signedIndicatorVec b ε A + signedIndicatorVec b δ B
  have hy_coord : ∀ n : ℕ,
      b.coord n y = b.coord n x + (if n ∈ A then ε n else 0) + (if n ∈ B then δ n else 0) := by
    intro n
    dsimp only [y]
    rw [map_add, map_add, signedIndicatorVec_def, signedIndicatorVec_def, map_sum, map_sum]
    have hA : ∑ i ∈ A, b.coord n (ε i • b i) = if n ∈ A then ε n else 0 := by
      simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
    have hB : ∑ i ∈ B, b.coord n (δ i • b i) = if n ∈ B then δ n else 0 := by
      simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
    rw [hA, hB]
  have hy_B : ∀ n ∈ B, b.coord n y = δ n := by
    intro n hnB
    have hnA : n ∉ A := fun hnA ↦ Finset.disjoint_left.mp hAB hnA hnB
    have hnx : b.coord n x = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp hBx (Finset.mem_coe.mpr hnB) ((mem_supp b).mpr hne)
    rw [hy_coord n, hnx, ite_eq_right hnA, ite_eq_left hnB, zero_add, zero_add]
  have hBg : IsGreedySet b y B.card B := by
    refine (isGreedySet_iff b y B.card B).mpr ⟨rfl, fun n hnB k hkB ↦ ?_⟩
    rw [hy_B n hnB, (isSignSeq_iff δ).mp hδ n, hy_coord k, ite_eq_right hkB, add_zero]
    by_cases hkA : k ∈ A
    · have hkx : b.coord k x = 0 := by
        by_contra hne
        exact Set.disjoint_left.mp hAx (Finset.mem_coe.mpr hkA) ((mem_supp b).mpr hne)
      rw [hkx, zero_add, ite_eq_left hkA, (isSignSeq_iff ε).mp hε k]
    · rw [ite_eq_right hkA, add_zero]
      exact (coordSupNorm_le_iff hb).mp hx k
  have hy_subB : y - finsetProj b B y = x + signedIndicatorVec b ε A := by
    have hprojB : finsetProj b B y = signedIndicatorVec b δ B := by
      rw [finsetProj_apply, signedIndicatorVec_def]
      refine Finset.sum_congr rfl fun n hnB ↦ ?_
      rw [hy_B n hnB]
    dsimp only [y]
    rw [hprojB, add_sub_cancel_right]
  have hy_subA : y - finsetProj b A y = x + signedIndicatorVec b δ B := by
    have hprojA : finsetProj b A y = signedIndicatorVec b ε A := by
      rw [finsetProj_apply, signedIndicatorVec_def]
      refine Finset.sum_congr rfl fun n hnA ↦ ?_
      have hnB : n ∉ B := fun hnB ↦ Finset.disjoint_left.mp hAB hnA hnB
      have hnx : b.coord n x = 0 := by
        by_contra hne
        exact Set.disjoint_left.mp hAx (Finset.mem_coe.mpr hnA) ((mem_supp b).mpr hne)
      rw [hy_coord n, hnx, ite_eq_left hnA, ite_eq_right hnB, zero_add, add_zero]
    dsimp only [y]
    rw [hprojA]
    abel
  have hsig : omegaProjSigmaError b ω B y ≤ ‖x + signedIndicatorVec b δ B‖ := by
    rw [omegaProjSigmaError_def]
    refine csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨A, ?_, by rw [hy_subA]⟩
    rwa [Finset.sdiff_eq_self_iff_disjoint.mpr hAB,
      Finset.sdiff_eq_self_iff_disjoint.mpr hAB.symm]
  calc ‖x + signedIndicatorVec b ε A‖ = ‖y - finsetProj b B y‖ := by rw [hy_subB]
    _ ≤ C * omegaProjSigmaError b ω B y := hproj_bound y B hBg
    _ ≤ C * ‖x + signedIndicatorVec b δ B‖ :=
        mul_le_mul_of_nonneg_left hsig (zero_le_one.trans hC1)

private lemma norm_sub_finsetProj_le_of_hasOmegaPropertyAWith (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω)
    {C_b : ℝ} (hA : HasOmegaPropertyAWith b ω C_b) {x : X} {m : ℕ} {A : Finset ℕ}
    (hAg : IsGreedySet b x m A) {B : Finset ℕ}
    (hw : ω (↑(B \ A) : Set ℕ) ≤ ω (↑(A \ B) : Set ℕ)) {rhs : ℝ} (hrhs0 : 0 ≤ rhs)
    (hempty : A = ∅ → B = ∅ → ‖x‖ ≤ rhs)
    (hstep : ∀ (hAne : A.Nonempty), 0 < A.inf' hAne (fun k ↦ ‖b.coord k x‖) →
      ‖(x - finsetProj b (A ∪ B) x) +
        ((A.inf' hAne (fun k ↦ ‖b.coord k x‖) : ℝ) : 𝕜) •
          signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) (A \ B)‖ ≤ rhs) :
    ‖x - finsetProj b A x‖ ≤ C_b * rhs := by
  classical
  have hA' := (isGreedySet_iff b x m A).mp hAg
  have hCb1 : 1 ≤ C_b := ((hasOmegaPropertyAWith_iff b ω C_b).mp hA).1
  by_cases hAne : A.Nonempty
  · let α : ℝ := A.inf' hAne (fun n ↦ ‖b.coord n x‖)
    have hα0 : 0 ≤ α := (Finset.le_inf'_iff hAne _).mpr fun n _ ↦ norm_nonneg _
    by_cases hα_eq : α = 0
    · have hsupp : supp b x ⊆ (A : Set ℕ) := by
        intro k hk
        rw [Finset.mem_coe]
        by_contra hkA
        have hle : ‖b.coord k x‖ ≤ α :=
          (Finset.le_inf'_iff hAne _).mpr fun n hn ↦ hA'.2 n hn k hkA
        rw [hα_eq] at hle
        exact (mem_supp b).mp hk (norm_le_zero_iff.mp hle)
      have hfix : finsetProj b A x = x := (supp_subset_iff_eq_finsetProj b x A).mp hsupp
      rw [hfix, sub_self, norm_zero]
      exact mul_nonneg (zero_le_one.trans hCb1) hrhs0
    · have hα : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_eq)
      let z := ((α⁻¹ : ℝ) : 𝕜) • (x - finsetProj b A x)
      have hz_coord : ∀ n : ℕ,
          b.coord n z = if n ∈ A then 0 else ((α⁻¹ : ℝ) : 𝕜) * b.coord n x := by
        intro n
        dsimp only [z]
        rw [map_smul, map_sub, finsetProj_apply, map_sum, smul_eq_mul]
        have hsum : ∑ i ∈ A, b.coord n (b.coord i x • b i) =
            if n ∈ A then b.coord n x else 0 := by
          simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
        rw [hsum]
        split_ifs <;> ring
      have hz_sup : coordSupNorm b z ≤ 1 := by
        refine (coordSupNorm_le_iff hb).mpr fun n ↦ ?_
        rw [hz_coord]
        split_ifs with hnA
        · simp
        · rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hα)]
          have hle : ‖b.coord n x‖ ≤ α :=
            (Finset.le_inf'_iff hAne _).mpr fun k hk ↦ hA'.2 k hk n hnA
          calc α⁻¹ * ‖b.coord n x‖ ≤ α⁻¹ * α := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.le)
            _ = 1 := inv_mul_cancel₀ hα.ne'
      have hz_disj : Disjoint (↑(A \ B) : Set ℕ) ((↑(B \ A) : Set ℕ) ∪ supp b z) := by
        refine Set.disjoint_left.mpr fun n hnAB hmem ↦ ?_
        obtain ⟨hnA, hnB⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hnAB)
        rw [Set.mem_union, Finset.mem_coe, Finset.mem_sdiff, mem_supp] at hmem
        rcases hmem with ⟨_, hnA'⟩ | hnz
        · exact hnA' hnA
        · rw [hz_coord, ite_eq_left hnA] at hnz
          exact hnz rfl
      let ε : ℕ → 𝕜 := fun n ↦ scalarSign (b.coord n x)
      have hε : IsSignSeq ε := (isSignSeq_iff ε).mpr fun n ↦ norm_scalarSign _
      have hz_ineq := ((hasOmegaPropertyAWith_iff_sub_proj b hb ω C_b).mp hA).2
        z (B \ A) (A \ B) ε hz_sup hw hz_disj hε
      have hscale_lhs : α * ‖z‖ = ‖x - finsetProj b A x‖ := by
        dsimp only [z]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hα), ← mul_assoc,
          mul_inv_cancel₀ hα.ne', one_mul]
      have hscale_rhs :
          ((α : ℝ) : 𝕜) • (z - finsetProj b (B \ A) z + signedIndicatorVec b ε (A \ B)) =
            (x - finsetProj b (A ∪ B) x) + ((α : ℝ) : 𝕜) • signedIndicatorVec b ε (A \ B) := by
        have h1 : ((α : ℝ) : 𝕜) • z = x - finsetProj b A x := by
          dsimp only [z]
          rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hα.ne', RCLike.ofReal_one, one_smul]
        have h2 : ((α : ℝ) : 𝕜) • finsetProj b (B \ A) z =
            finsetProj b (B \ A) (x - finsetProj b A x) := by
          rw [← map_smul, h1]
        have h3 : finsetProj b (B \ A) (x - finsetProj b A x) = finsetProj b (B \ A) x := by
          rw [map_sub, finsetProj_comp, Finset.sdiff_inter_self, finsetProj_empty,
            zero_apply, sub_zero]
        have h4 : finsetProj b A x + finsetProj b (B \ A) x = finsetProj b (A ∪ B) x := by
          rw [← finsetProj_union b disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union]
        rw [smul_add, smul_sub, h1, h2, h3, ← h4]
        abel
      calc ‖x - finsetProj b A x‖ = α * ‖z‖ := hscale_lhs.symm
        _ ≤ α * (C_b * ‖z - finsetProj b (B \ A) z + signedIndicatorVec b ε (A \ B)‖) :=
            mul_le_mul_of_nonneg_left hz_ineq hα.le
        _ = C_b * (α * ‖z - finsetProj b (B \ A) z + signedIndicatorVec b ε (A \ B)‖) := by ring
        _ = C_b *
              ‖((α : ℝ) : 𝕜) • (z - finsetProj b (B \ A) z + signedIndicatorVec b ε (A \ B))‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hα]
        _ = C_b * ‖(x - finsetProj b (A ∪ B) x) +
              ((α : ℝ) : 𝕜) • signedIndicatorVec b ε (A \ B)‖ := by rw [hscale_rhs]
        _ ≤ C_b * rhs := mul_le_mul_of_nonneg_left (hstep hAne hα) (zero_le_one.trans hCb1)
  · have hω' := (isSetWeight_iff ω).mp hω
    rw [Finset.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    have hw0 : ω (↑(B \ ∅) : Set ℕ) ≤ 0 := by
      simpa only [Finset.empty_sdiff, Finset.coe_empty, hω'.1] using hw
    have hB : B = ∅ := by
      by_contra hBne
      have hne : (↑(B \ ∅) : Set ℕ).Nonempty := by
        rw [Finset.sdiff_empty, Finset.coe_nonempty]
        exact Finset.nonempty_iff_ne_empty.mpr hBne
      exact not_lt_of_ge hw0 (hω'.2 _ hne)
    subst hB
    simp only [finsetProj_empty, zero_apply, sub_zero]
    calc ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
      _ ≤ C_b * rhs := mul_le_mul hCb1 (hempty rfl rfl) (norm_nonneg x) (zero_le_one.trans hCb1)

/-- **Theorem 2.3 (1)**: every `C`-`ω`-greedy basis is `C`-suppression
unconditional and satisfies `C`-`ω`-Property (A). -/
theorem IsOmegaGreedyWith.isSuppressionUnconditionalWith_and_hasOmegaPropertyAWith
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) {C : ℝ} (hg : IsOmegaGreedyWith b ω C) :
    IsSuppressionUnconditionalWith b C ∧ HasOmegaPropertyAWith b ω C := by
  classical
  have hω' := (isSetWeight_iff ω).mp hω
  have hg' := (isOmegaGreedyWith_iff b ω C).mp hg
  refine ⟨(isSuppressionUnconditionalWith_iff_finset b C).mpr ⟨hg'.1, fun F x ↦ ?_⟩, ?_⟩
  · have hlim : Tendsto (fun N : ℕ ↦ C * ‖b.proj N x‖) atTop (𝓝 (C * ‖x‖)) :=
      tendsto_const_nhds.mul (b.tendsto_proj x).norm
    refine ge_of_tendsto hlim ?_
    refine eventually_atTop.mpr ⟨F.sup id + 1, fun N hN ↦ ?_⟩
    have hFN : F ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hn) hN)
    let G := Finset.range N \ F
    have hprojN : b.proj N x = finsetProj b F x + finsetProj b G x := by
      rw [proj_eq_finsetProj_range, ← finsetProj_union b disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hFN]
    have hprojG : finsetProj b G (b.proj N x) = finsetProj b G x := by
      rw [proj_eq_finsetProj_range, finsetProj_comp,
        Finset.inter_eq_left.mpr Finset.sdiff_subset]
    have hsub : b.proj N x - finsetProj b G (b.proj N x) = finsetProj b F x := by
      rw [hprojG, hprojN, add_sub_cancel_right]
    rw [← hsub]
    exact norm_sub_finsetProj_le_of_isOmegaGreedyWith b hb hg (b.proj N x) G
  · refine hasOmegaPropertyAWith_of_proj_bound b hb hg'.1 fun y B hBg ↦ ?_
    have hle : omegaSigmaError b ω B y ≤ omegaProjSigmaError b ω B y := by
      rw [omegaSigmaError_def, omegaProjSigmaError_def]
      refine le_csInf ⟨‖y‖, ∅, by simp [hω'.1]⟩ fun _ ⟨A, hw, hr⟩ ↦ ?_
      refine csInf_le ⟨0, fun _ ⟨_, _, _, hr'⟩ ↦ hr' ▸ norm_nonneg _⟩
        ⟨A, fun n ↦ b.coord n y, hw, ?_⟩
      rwa [← finsetProj_apply]
    exact (hg'.2 y B.card B hBg).trans (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hg'.1))

/-- **Theorem 2.3 (2)**: if `b` is `K_s`-suppression unconditional and satisfies
`C_b`-`ω`-Property (A), then `b` is `(K_s * C_b)`-`ω`-greedy. -/
theorem IsOmegaGreedyWith.of_suppressionUnconditional_and_omegaPropertyA
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) {K_s C_b : ℝ}
    (hu : IsSuppressionUnconditionalWith b K_s) (hA : HasOmegaPropertyAWith b ω C_b) :
    IsOmegaGreedyWith b ω (K_s * C_b) := by
  classical
  have hω' := (isSetWeight_iff ω).mp hω
  have hu' := (isSuppressionUnconditionalWith_iff_finset b K_s).mp hu
  have hA' := (hasOmegaPropertyAWith_iff b ω C_b).mp hA
  have hKC1 : 1 ≤ K_s * C_b := one_le_mul_of_one_le_of_one_le hu'.1 hA'.1
  have hKC_pos : 0 < K_s * C_b := zero_lt_one.trans_le hKC1
  refine (isOmegaGreedyWith_iff b ω (K_s * C_b)).mpr ⟨hKC1, fun x m A hAg ↦ ?_⟩
  rw [mul_comm (K_s * C_b), ← div_le_iff₀ hKC_pos, omegaSigmaError_def]
  refine le_csInf ⟨‖x‖, ∅, fun _ ↦ 0, by simp [hω'.1]⟩ fun _ ⟨B, a, hw, hr⟩ ↦ ?_
  rw [hr, div_le_iff₀ hKC_pos, mul_comm _ (K_s * C_b), mul_comm K_s C_b, mul_assoc]
  let w₂ := x - ∑ n ∈ B, a n • b n
  refine norm_sub_finsetProj_le_of_hasOmegaPropertyAWith b hb hω hA hAg hw
    (mul_nonneg (zero_le_one.trans hu'.1) (norm_nonneg w₂))
    (fun _ hB ↦ by
      rw [hB, Finset.sum_empty, sub_zero]
      exact le_mul_of_one_le_left (norm_nonneg x) hu'.1)
    fun hAne hα ↦ ?_
  let α : ℝ := A.inf' hAne (fun k ↦ ‖b.coord k x‖)
  let ε : ℕ → 𝕜 := fun n ↦ scalarSign (b.coord n x)
  let w₁ := (x - finsetProj b (A ∪ B) x) + ((α : ℝ) : 𝕜) • signedIndicatorVec b ε (A \ B)
  have hw₁_coord : ∀ n : ℕ, b.coord n w₁ =
      if n ∈ B then 0 else if n ∈ A \ B then ((α : ℝ) : 𝕜) * ε n else b.coord n x := by
    intro n
    dsimp only [w₁]
    rw [map_add, map_sub, finsetProj_apply, map_sum, map_smul, signedIndicatorVec_def, map_sum,
      smul_eq_mul]
    have hAB_sum : ∑ i ∈ A ∪ B, b.coord n (b.coord i x • b i) =
        if n ∈ A ∪ B then b.coord n x else 0 := by
      simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
    have hdiff_sum : ∑ i ∈ A \ B, b.coord n (ε i • b i) = if n ∈ A \ B then ε n else 0 := by
      simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
    rw [hAB_sum, hdiff_sum]
    by_cases hnB : n ∈ B
    · have hnAB : n ∈ A ∪ B := Finset.mem_union_right _ hnB
      have hndiff : n ∉ A \ B := fun h ↦ (Finset.mem_sdiff.mp h).2 hnB
      rw [ite_eq_left hnB, ite_eq_left hnAB, ite_eq_right hndiff]
      ring
    · rw [ite_eq_right hnB]
      by_cases hnA : n ∈ A
      · have hnAB : n ∈ A ∪ B := Finset.mem_union_left _ hnA
        have hndiff : n ∈ A \ B := Finset.mem_sdiff.mpr ⟨hnA, hnB⟩
        conv_lhs => rw [ite_eq_left hnAB, ite_eq_left hndiff]
        conv_rhs => rw [ite_eq_left hndiff]
        ring
      · have hnAB : n ∉ A ∪ B := by simp [hnA, hnB]
        have hndiff : n ∉ A \ B := fun h ↦ hnA (Finset.mem_sdiff.mp h).1
        conv_lhs => rw [ite_eq_right hnAB, ite_eq_right hndiff]
        conv_rhs => rw [ite_eq_right hndiff]
        ring
  have hw₂_coord : ∀ n : ℕ, b.coord n w₂ =
      if n ∈ B then b.coord n x - a n else b.coord n x := by
    intro n
    dsimp only [w₂]
    rw [map_sub, map_sum]
    have hB_sum : ∑ i ∈ B, b.coord n (a i • b i) = if n ∈ B then a n else 0 := by
      simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
    rw [hB_sum]
    split_ifs <;> ring
  have hlim₁ : Tendsto (fun N : ℕ ↦ ‖b.proj N w₁‖) atTop (𝓝 ‖w₁‖) := (b.tendsto_proj w₁).norm
  have hlim₂ : Tendsto (fun N : ℕ ↦ K_s * ‖b.proj N w₂‖) atTop (𝓝 (K_s * ‖w₂‖)) :=
    tendsto_const_nhds.mul (b.tendsto_proj w₂).norm
  change ‖w₁‖ ≤ K_s * ‖w₂‖
  refine le_of_tendsto_of_tendsto hlim₁ hlim₂ (eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
  dsimp only
  rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply]
  refine norm_sum_le_suppressionUnconditionalConst_of_sign_or_zero b hu N
    (fun n ↦ b.coord n w₁) (fun n ↦ b.coord n w₂) fun n _ ↦ ?_
  rw [hw₁_coord n, hw₂_coord n]
  by_cases hnB : n ∈ B
  · left; exact ite_eq_left hnB
  · rw [ite_eq_right hnB, ite_eq_right hnB]
    by_cases hndiff : n ∈ A \ B
    · right
      rw [ite_eq_left hndiff]
      have hnA : n ∈ A := (Finset.mem_sdiff.mp hndiff).1
      have hα_le : α ≤ ‖b.coord n x‖ := Finset.inf'_le (fun k ↦ ‖b.coord k x‖) hnA
      have hcx_ne : b.coord n x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hα_le
        linarith
      refine ⟨?_, ?_⟩
      · dsimp only [ε]
        have hs_ne : scalarSign (b.coord n x) ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [norm_scalarSign]; exact one_ne_zero)
        rw [scalarSign_def, GreedyBasis.unitSign_ofReal_mul hα, ← scalarSign_def,
          scalarSign_def, GreedyBasis.unitSign_def, ite_eq_right hs_ne, norm_scalarSign,
          RCLike.ofReal_one, inv_one, one_mul]
      · rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hα, norm_scalarSign, mul_one]
        exact hα_le
    · right
      rw [ite_eq_right hndiff]
      exact ⟨rfl, le_rfl⟩

end Theorem23

/-! ### Theorem 2.8: TFAE characterization of `ω`-greedy bases -/

section Theorem28

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Theorem 2.8 ((4) → (2))** (`\label{m4}`, lines 303–309): an unconditional,
`ω`-disjoint democratic semi-normalized Schauder basis of a Banach space satisfies
`ω`-Property (A). -/
theorem hasOmegaPropertyA_of_unconditional_and_disjointDemocratic
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {ω : Set ℕ → ℝ≥0∞} (hu : IsUnconditional b) (hd : IsOmegaDisjointDemocratic b ω) :
    HasOmegaPropertyA b ω := by
  classical
  obtain ⟨K_s, hKs⟩ := (isUnconditional_iff b).mp hu
  have hKs' := (isSuppressionUnconditionalWith_iff_finset b K_s).mp hKs
  obtain ⟨K_u, hKu⟩ := exists_isLatticeUnconditionalWith_of_isUnconditional hb hu
  have hKu' := (isLatticeUnconditionalWith_iff b K_u).mp hKu
  obtain ⟨C_d, hCd⟩ := (isOmegaDisjointDemocratic_iff b ω).mp hd
  have hCd' := (isOmegaDisjointDemocraticWith_iff b ω C_d).mp hCd
  let C_b : ℝ := K_s + K_u ^ 2 * C_d
  have hCb1 : 1 ≤ C_b := by
    dsimp only [C_b]
    have hnonneg : 0 ≤ K_u ^ 2 * C_d :=
      mul_nonneg (sq_nonneg K_u) (zero_le_one.trans hCd'.1)
    linarith [hKs'.1]
  refine (hasOmegaPropertyA_iff b ω).mpr
    ⟨C_b, (hasOmegaPropertyAWith_iff b ω C_b).mpr ⟨hCb1, fun x A B ε δ _ hw hdisj hε hδ ↦ ?_⟩⟩
  obtain ⟨hAB, _, hBx⟩ := (areDisjointWithSupp_iff b A B x).mp hdisj
  let y := x + signedIndicatorVec b δ B
  have h1 : ‖x‖ ≤ K_s * ‖y‖ := by
    have hlim : Tendsto (fun N : ℕ ↦ ‖b.proj N x‖) atTop (𝓝 ‖x‖) := (b.tendsto_proj x).norm
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨B.sup id + 1, fun N hN ↦ ?_⟩)
    have hBN : B ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hn) hN)
    let G := Finset.range N \ B
    have hprojG : finsetProj b G y = b.proj N x := by
      dsimp only [y]
      rw [map_add, proj_eq_finsetProj_range]
      have hG_ind : finsetProj b G (signedIndicatorVec b δ B) = 0 := by
        rw [finsetProj_apply, signedIndicatorVec_def]
        refine Finset.sum_eq_zero fun n hnG ↦ ?_
        have hnB : n ∉ B := (Finset.mem_sdiff.mp hnG).2
        have hcoord0 : b.coord n (∑ i ∈ B, δ i • b i) = 0 := by
          rw [map_sum]
          exact Finset.sum_eq_zero fun i hiB ↦ by
            rw [map_smul, show b.coord n (b i) = 0 by simp [b.ortho, ne_of_mem_of_not_mem hiB hnB],
              smul_zero]
        rw [hcoord0, zero_smul]
      have hB_x : finsetProj b B x = 0 := by
        rw [finsetProj_apply]
        refine Finset.sum_eq_zero fun n hnB ↦ ?_
        have hnx : b.coord n x = 0 := by
          by_contra hne
          exact Set.disjoint_left.mp hBx (Finset.mem_coe.mpr hnB) ((mem_supp b).mpr hne)
        rw [hnx, zero_smul]
      have hunion : finsetProj b (Finset.range N) x = finsetProj b B x + finsetProj b G x := by
        rw [← finsetProj_union b disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hBN]
      rw [hG_ind, add_zero, hunion, hB_x, zero_add]
    rw [← hprojG]
    exact hKs'.2 G y
  have h2 : ‖signedIndicatorVec b ε A‖ ≤ K_u * ‖indicatorVec b A‖ := by
    let N := A.sup id + 1
    have hAN : A ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hn) (Nat.lt_succ_self _))
    have hs1 : signedIndicatorVec b ε A =
        ∑ n ∈ Finset.range N, (if n ∈ A then ε n else 0) • b n := by
      rw [signedIndicatorVec_def]
      refine (Finset.sum_congr rfl fun n hn ↦ by simp [hn]).trans
        (Finset.sum_subset hAN fun n _ hnA ↦ by simp [hnA])
    have hs2 : indicatorVec b A =
        ∑ n ∈ Finset.range N, (if n ∈ A then (1 : 𝕜) else 0) • b n := by
      rw [indicatorVec_def]
      refine (Finset.sum_congr rfl fun n hn ↦ by simp [hn]).trans
        (Finset.sum_subset hAN fun n _ hnA ↦ by simp [hnA])
    rw [hs1, hs2]
    refine hKu'.2 N _ _ fun n _ ↦ ?_
    split_ifs
    · simp [(isSignSeq_iff ε).mp hε n]
    · simp
  have h3 : ‖indicatorVec b A‖ ≤ C_d * ‖indicatorVec b B‖ := hCd'.2 A B hw hAB
  have h4 : ‖indicatorVec b B‖ ≤ K_u * ‖y‖ := by
    have hlim : Tendsto (fun N : ℕ ↦ K_u * ‖b.proj N y‖) atTop (𝓝 (K_u * ‖y‖)) :=
      tendsto_const_nhds.mul (b.tendsto_proj y).norm
    refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨B.sup id + 1, fun N hN ↦ ?_⟩)
    have hBN : B ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hn) hN)
    have hs1 : indicatorVec b B =
        ∑ n ∈ Finset.range N, (if n ∈ B then (1 : 𝕜) else 0) • b n := by
      rw [indicatorVec_def]
      refine (Finset.sum_congr rfl fun n hn ↦ by simp [hn]).trans
        (Finset.sum_subset hBN fun n _ hnB ↦ by simp [hnB])
    rw [hs1, SchauderBasis.proj_apply]
    refine hKu'.2 N _ _ fun n _ ↦ ?_
    split_ifs with hnB
    · have hny : b.coord n y = δ n := by
        dsimp only [y]
        rw [map_add, signedIndicatorVec_def, map_sum]
        have hnx : b.coord n x = 0 := by
          by_contra hne
          exact Set.disjoint_left.mp hBx (Finset.mem_coe.mpr hnB) ((mem_supp b).mpr hne)
        have hsum : ∑ i ∈ B, b.coord n (δ i • b i) = δ n := by
          simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq, hnB]
        rw [hnx, hsum, zero_add]
      rw [hny, (isSignSeq_iff δ).mp hδ n, norm_one]
    · simp
  have hKu0 : 0 ≤ K_u := zero_le_one.trans hKu'.1
  have hCd0 : 0 ≤ C_d := zero_le_one.trans hCd'.1
  calc ‖x + signedIndicatorVec b ε A‖
      ≤ ‖x‖ + ‖signedIndicatorVec b ε A‖ := norm_add_le _ _
    _ ≤ K_s * ‖y‖ + K_u * (C_d * (K_u * ‖y‖)) := by
        refine add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left ?_ hKu0))
        exact h3.trans (mul_le_mul_of_nonneg_left h4 hCd0)
    _ = C_b * ‖y‖ := by dsimp only [C_b]; ring

/-- **Theorem 2.8**: for a semi-normalized Schauder basis of a Banach space and
any set weight `ω`, the following are equivalent:
1. `b` is `ω`-greedy;
2. `b` is unconditional and has `ω`-Property (A);
3. `b` is unconditional and `ω`-disjoint superdemocratic;
4. `b` is unconditional and `ω`-disjoint democratic. -/
theorem isOmegaGreedy_tfae (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) :
    List.TFAE [IsOmegaGreedy b ω,
      IsUnconditional b ∧ HasOmegaPropertyA b ω,
      IsUnconditional b ∧ IsOmegaDisjointSuperDemocratic b ω,
      IsUnconditional b ∧ IsOmegaDisjointDemocratic b ω] := by
  have hsupp0 : supp b (0 : X) = ∅ := by ext n; simp [mem_supp]
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨C, hg⟩ := (isOmegaGreedy_iff b ω).mp h
    obtain ⟨hu, hA⟩ := hg.isSuppressionUnconditionalWith_and_hasOmegaPropertyAWith b hb hω
    exact ⟨(isUnconditional_iff b).mpr ⟨C, hu⟩, (hasOmegaPropertyA_iff b ω).mpr ⟨C, hA⟩⟩
  tfae_have 2 → 1 := fun ⟨hu, hA⟩ ↦ by
    obtain ⟨K_s, hu'⟩ := (isUnconditional_iff b).mp hu
    obtain ⟨C_b, hA'⟩ := (hasOmegaPropertyA_iff b ω).mp hA
    exact (isOmegaGreedy_iff b ω).mpr ⟨K_s * C_b,
      IsOmegaGreedyWith.of_suppressionUnconditional_and_omegaPropertyA b hb hω hu' hA'⟩
  tfae_have 2 → 3 := fun ⟨hu, hA⟩ ↦ by
    obtain ⟨C_b, hCb⟩ := (hasOmegaPropertyA_iff b ω).mp hA
    have hCb' := (hasOmegaPropertyAWith_iff b ω C_b).mp hCb
    refine ⟨hu, (isOmegaDisjointSuperDemocratic_iff b ω).mpr ⟨C_b,
      (isOmegaDisjointSuperDemocraticWith_iff b ω C_b).mpr
        ⟨hCb'.1, fun A B ε δ hw hdisj hε hδ ↦ ?_⟩⟩⟩
    have hdisj0 : AreDisjointWithSupp b A B (0 : X) :=
      (areDisjointWithSupp_iff b A B 0).mpr
        ⟨hdisj, by rw [hsupp0]; exact Set.disjoint_empty _,
          by rw [hsupp0]; exact Set.disjoint_empty _⟩
    simpa only [zero_add] using hCb'.2 0 A B ε δ (by simp) hw hdisj0 hε hδ
  tfae_have 3 → 4 := fun ⟨hu, hsd⟩ ↦ by
    obtain ⟨C_sd, hCsd⟩ := (isOmegaDisjointSuperDemocratic_iff b ω).mp hsd
    have hCsd' := (isOmegaDisjointSuperDemocraticWith_iff b ω C_sd).mp hCsd
    refine ⟨hu, (isOmegaDisjointDemocratic_iff b ω).mpr ⟨C_sd,
      (isOmegaDisjointDemocraticWith_iff b ω C_sd).mpr ⟨hCsd'.1, fun A B hw hdisj ↦ ?_⟩⟩⟩
    simpa only [signedIndicatorVec_const_one] using
      hCsd'.2 A B (fun _ ↦ 1) (fun _ ↦ 1) hw hdisj isSignSeq_const_one isSignSeq_const_one
  tfae_have 4 → 2 := fun ⟨hu, hd⟩ ↦
    ⟨hu, hasOmegaPropertyA_of_unconditional_and_disjointDemocratic b hb hu hd⟩
  tfae_finish

end Theorem28

/-! ### Theorem 2.9: Characterization of `ω`-almost greedy bases -/

section Theorem29

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Theorem 2.9 (1)**: every `C`-`ω`-almost greedy basis is `C`-suppression
quasi-greedy and satisfies `C`-`ω`-Property (A). -/
theorem IsOmegaAlmostGreedyWith.isSuppressionQuasiGreedyWith_and_hasOmegaPropertyAWith
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) {C : ℝ} (hag : IsOmegaAlmostGreedyWith b ω C) :
    IsSuppressionQuasiGreedyWith b C ∧ HasOmegaPropertyAWith b ω C := by
  have hω' := (isSetWeight_iff ω).mp hω
  have hag' := (isOmegaAlmostGreedyWith_iff b ω C).mp hag
  refine ⟨(isSuppressionQuasiGreedyWith_iff b C).mpr ⟨hag'.1, fun x m A hAg ↦ ?_⟩,
    hasOmegaPropertyAWith_of_proj_bound b hb hag'.1 fun y B hBg ↦ hag'.2 y B.card B hBg⟩
  have hsig : omegaProjSigmaError b ω A x ≤ ‖x‖ := by
    rw [omegaProjSigmaError_def]
    refine csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨∅, by simp [hω'.1], by simp⟩
  exact (hag'.2 x m A hAg).trans (mul_le_mul_of_nonneg_left hsig (zero_le_one.trans hag'.1))

/-- **Theorem 2.9 (2)** (`\label{m2}`, Appendix lines 703–710): if `b` is `C_ℓ`-suppression
quasi-greedy and satisfies `C_b`-`ω`-Property (A), then `b` is `(C_ℓ * C_b)`-`ω`-almost greedy. -/
theorem IsOmegaAlmostGreedyWith.of_suppressionQuasiGreedy_and_omegaPropertyA
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) {C_ℓ C_b : ℝ}
    (hq : IsSuppressionQuasiGreedyWith b C_ℓ) (hA : HasOmegaPropertyAWith b ω C_b) :
    IsOmegaAlmostGreedyWith b ω (C_ℓ * C_b) := by
  classical
  have hω' := (isSetWeight_iff ω).mp hω
  have hq' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hq
  have hA' := (hasOmegaPropertyAWith_iff b ω C_b).mp hA
  have hClCb1 : 1 ≤ C_ℓ * C_b := one_le_mul_of_one_le_of_one_le hq'.1 hA'.1
  have hClCb_pos : 0 < C_ℓ * C_b := zero_lt_one.trans_le hClCb1
  refine (isOmegaAlmostGreedyWith_iff b ω (C_ℓ * C_b)).mpr ⟨hClCb1, fun x m A hAg ↦ ?_⟩
  have hAg' := (isGreedySet_iff b x m A).mp hAg
  rw [mul_comm (C_ℓ * C_b), ← div_le_iff₀ hClCb_pos, omegaProjSigmaError_def]
  refine le_csInf ⟨‖x‖, ∅, by simp [hω'.1]⟩ fun _ ⟨B, hw, hr⟩ ↦ ?_
  rw [hr, div_le_iff₀ hClCb_pos, mul_comm _ (C_ℓ * C_b), mul_comm C_ℓ C_b, mul_assoc]
  let u := x - finsetProj b B x
  refine norm_sub_finsetProj_le_of_hasOmegaPropertyAWith b hb hω hA hAg hw
    (mul_nonneg (zero_le_one.trans hq'.1) (norm_nonneg u))
    (fun _ hB ↦ by
      rw [hB, finsetProj_empty, zero_apply, sub_zero]
      exact le_mul_of_one_le_left (norm_nonneg x) hq'.1)
    fun hAne hα ↦ ?_
  let α : ℝ := A.inf' hAne (fun k ↦ ‖b.coord k x‖)
  let ε : ℕ → 𝕜 := fun n ↦ scalarSign (b.coord n x)
  let rhsVec := (x - finsetProj b (A ∪ B) x) + ((α : ℝ) : 𝕜) • signedIndicatorVec b ε (A \ B)
  have hu_coord : ∀ n : ℕ, b.coord n u = if n ∈ B then 0 else b.coord n x := by
    intro n
    dsimp only [u]
    rw [map_sub, finsetProj_apply, map_sum]
    have hsum : ∑ i ∈ B, b.coord n (b.coord i x • b i) = if n ∈ B then b.coord n x else 0 := by
      simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
    rw [hsum]
    split_ifs <;> ring
  have hrhs_coord : ∀ n : ℕ, b.coord n rhsVec =
      if n ∈ B then 0 else if n ∈ A \ B then ((α : ℝ) : 𝕜) * ε n else b.coord n x := by
    intro n
    dsimp only [rhsVec]
    rw [map_add, map_sub, finsetProj_apply, map_sum, map_smul, signedIndicatorVec_def, map_sum,
      smul_eq_mul]
    have hAB_sum : ∑ i ∈ A ∪ B, b.coord n (b.coord i x • b i) =
        if n ∈ A ∪ B then b.coord n x else 0 := by
      simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
    have hdiff_sum : ∑ i ∈ A \ B, b.coord n (ε i • b i) = if n ∈ A \ B then ε n else 0 := by
      simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq]
    rw [hAB_sum, hdiff_sum]
    by_cases hnB : n ∈ B
    · have hnAB : n ∈ A ∪ B := Finset.mem_union_right _ hnB
      have hndiff : n ∉ A \ B := fun h ↦ (Finset.mem_sdiff.mp h).2 hnB
      rw [ite_eq_left hnB, ite_eq_left hnAB, ite_eq_right hndiff]
      ring
    · rw [ite_eq_right hnB]
      by_cases hnA : n ∈ A
      · have hnAB : n ∈ A ∪ B := Finset.mem_union_left _ hnA
        have hndiff : n ∈ A \ B := Finset.mem_sdiff.mpr ⟨hnA, hnB⟩
        conv_lhs => rw [ite_eq_left hnAB, ite_eq_left hndiff]
        conv_rhs => rw [ite_eq_left hndiff]
        ring
      · have hnAB : n ∉ A ∪ B := by simp [hnA, hnB]
        have hndiff : n ∉ A \ B := fun h ↦ hnA (Finset.mem_sdiff.mp h).1
        conv_lhs => rw [ite_eq_right hnAB, ite_eq_right hndiff]
        conv_rhs => rw [ite_eq_right hndiff]
        ring
  have htrunc_eq : rhsVec = truncOp b hb α hα u := by
    have hlim₁ : Tendsto (fun N : ℕ ↦ b.proj N rhsVec) atTop (𝓝 rhsVec) := b.tendsto_proj rhsVec
    have hlim₂ : Tendsto (fun N : ℕ ↦ b.proj N (truncOp b hb α hα u)) atTop
        (𝓝 (truncOp b hb α hα u)) := b.tendsto_proj _
    have hproj_eq : ∀ N : ℕ, b.proj N rhsVec = b.proj N (truncOp b hb α hα u) := by
      intro N
      rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      rw [coord_truncOp b hb hα u n, hrhs_coord n, hu_coord n]
      by_cases hnB : n ∈ B
      · rw [ite_eq_left hnB, ite_eq_left hnB, truncScalar_zero α hα.le]
      · rw [ite_eq_right hnB, ite_eq_right hnB]
        by_cases hndiff : n ∈ A \ B
        · rw [ite_eq_left hndiff]
          have hnA : n ∈ A := (Finset.mem_sdiff.mp hndiff).1
          have hα_le : α ≤ ‖b.coord n x‖ := Finset.inf'_le (fun k ↦ ‖b.coord k x‖) hnA
          by_cases hlt : α < ‖b.coord n x‖
          · rw [truncScalar_of_lt_norm hlt]
          · have heq : ‖b.coord n x‖ = α := le_antisymm (le_of_not_gt hlt) hα_le
            rw [truncScalar_of_norm_le (le_of_not_gt hlt)]
            dsimp only [ε]
            conv_rhs => rw [← scalarSign_mul_norm (b.coord n x), heq, mul_comm]
        · rw [ite_eq_right hndiff]
          have hnA : n ∉ A := fun hnA ↦ hndiff (Finset.mem_sdiff.mpr ⟨hnA, hnB⟩)
          have hle : ‖b.coord n x‖ ≤ α :=
            (Finset.le_inf'_iff hAne (fun k ↦ ‖b.coord k x‖)).mpr fun k hk ↦ hAg'.2 k hk n hnA
          rw [truncScalar_of_norm_le hle]
    simp_rw [hproj_eq] at hlim₁
    exact tendsto_nhds_unique hlim₁ hlim₂
  change ‖rhsVec‖ ≤ C_ℓ * ‖u‖
  rw [htrunc_eq]
  exact norm_truncOp_le b hb hq hα u

end Theorem29

/-! ### Theorem 2.10 and Corollary 2.11 -/

section Theorem210AndCorollary211

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Theorem 2.10**: for a semi-normalized Schauder basis of a Banach space and
any set weight `ω`, the following are equivalent:
1. `b` is `ω`-almost greedy;
2. `b` is quasi-greedy and has `ω`-Property (A);
3. `b` is quasi-greedy and `ω`-disjoint superdemocratic;
4. `b` is quasi-greedy and `ω`-disjoint democratic. -/
theorem isOmegaAlmostGreedy_tfae (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) :
    List.TFAE [IsOmegaAlmostGreedy b ω,
      IsQuasiGreedy b ∧ HasOmegaPropertyA b ω,
      IsQuasiGreedy b ∧ IsOmegaDisjointSuperDemocratic b ω,
      IsQuasiGreedy b ∧ IsOmegaDisjointDemocratic b ω] := by
  classical
  have hsupp0 : supp b (0 : X) = ∅ := by ext n; simp [mem_supp]
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨C, hag⟩ := (isOmegaAlmostGreedy_iff b ω).mp h
    obtain ⟨hq, hA⟩ := hag.isSuppressionQuasiGreedyWith_and_hasOmegaPropertyAWith b hb hω
    exact ⟨(isQuasiGreedy_iff b).mpr ⟨C, hq⟩, (hasOmegaPropertyA_iff b ω).mpr ⟨C, hA⟩⟩
  tfae_have 2 → 1 := fun ⟨hq, hA⟩ ↦ by
    obtain ⟨C_ℓ, hq'⟩ := (isQuasiGreedy_iff b).mp hq
    obtain ⟨C_b, hA'⟩ := (hasOmegaPropertyA_iff b ω).mp hA
    exact (isOmegaAlmostGreedy_iff b ω).mpr ⟨C_ℓ * C_b,
      IsOmegaAlmostGreedyWith.of_suppressionQuasiGreedy_and_omegaPropertyA b hb hω hq' hA'⟩
  tfae_have 2 → 3 := fun ⟨hq, hA⟩ ↦ by
    obtain ⟨C_b, hCb⟩ := (hasOmegaPropertyA_iff b ω).mp hA
    have hCb' := (hasOmegaPropertyAWith_iff b ω C_b).mp hCb
    refine ⟨hq, (isOmegaDisjointSuperDemocratic_iff b ω).mpr ⟨C_b,
      (isOmegaDisjointSuperDemocraticWith_iff b ω C_b).mpr
        ⟨hCb'.1, fun A B ε δ hw hdisj hε hδ ↦ ?_⟩⟩⟩
    have hdisj0 : AreDisjointWithSupp b A B (0 : X) :=
      (areDisjointWithSupp_iff b A B 0).mpr
        ⟨hdisj, by rw [hsupp0]; exact Set.disjoint_empty _,
          by rw [hsupp0]; exact Set.disjoint_empty _⟩
    simpa only [zero_add] using hCb'.2 0 A B ε δ (by simp) hw hdisj0 hε hδ
  tfae_have 3 → 4 := fun ⟨hq, hsd⟩ ↦ by
    obtain ⟨C_sd, hCsd⟩ := (isOmegaDisjointSuperDemocratic_iff b ω).mp hsd
    have hCsd' := (isOmegaDisjointSuperDemocraticWith_iff b ω C_sd).mp hCsd
    refine ⟨hq, (isOmegaDisjointDemocratic_iff b ω).mpr ⟨C_sd,
      (isOmegaDisjointDemocraticWith_iff b ω C_sd).mpr ⟨hCsd'.1, fun A B hw hdisj ↦ ?_⟩⟩⟩
    simpa only [signedIndicatorVec_const_one] using
      hCsd'.2 A B (fun _ ↦ 1) (fun _ ↦ 1) hw hdisj isSignSeq_const_one isSignSeq_const_one
  tfae_have 4 → 2 := fun ⟨hq, hd⟩ ↦ by
    obtain ⟨C_ℓ, hCl⟩ := (isQuasiGreedy_iff b).mp hq
    obtain ⟨C_d, hCd⟩ := (isOmegaDisjointDemocratic_iff b ω).mp hd
    have hCl' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hCl
    have hCd' := (isOmegaDisjointDemocraticWith_iff b ω C_d).mp hCd
    let C_b : ℝ := C_ℓ + 64 * C_ℓ ^ 2 * C_d * (1 + C_ℓ)
    have hCb1 : 1 ≤ C_b := by
      dsimp only [C_b]
      have hnonneg : 0 ≤ 64 * C_ℓ ^ 2 * C_d * (1 + C_ℓ) := by
        have := hCl'.1; have := hCd'.1; positivity
      linarith [hCl'.1]
    refine ⟨hq, (hasOmegaPropertyA_iff b ω).mpr ⟨C_b,
      (hasOmegaPropertyAWith_iff b ω C_b).mpr ⟨hCb1, fun x A B ε δ hx hw hdisj hε hδ ↦ ?_⟩⟩⟩
    obtain ⟨hAB, _, hBx⟩ := (areDisjointWithSupp_iff b A B x).mp hdisj
    let y := x + signedIndicatorVec b δ B
    have hy_B : ∀ n ∈ B, b.coord n y = δ n := by
      intro n hnB
      dsimp only [y]
      rw [map_add, signedIndicatorVec_def, map_sum]
      have hnx : b.coord n x = 0 := by
        by_contra hne
        exact Set.disjoint_left.mp hBx (Finset.mem_coe.mpr hnB) ((mem_supp b).mpr hne)
      have hsum : ∑ i ∈ B, b.coord n (δ i • b i) = δ n := by
        simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq, hnB]
      rw [hnx, hsum, zero_add]
    have hBg : IsGreedySet b y B.card B := by
      refine (isGreedySet_iff b y B.card B).mpr ⟨rfl, fun n hnB k hkB ↦ ?_⟩
      rw [hy_B n hnB, (isSignSeq_iff δ).mp hδ n]
      have hky : b.coord k y = b.coord k x := by
        dsimp only [y]
        rw [map_add, signedIndicatorVec_def, map_sum]
        have hsum : ∑ i ∈ B, b.coord k (δ i • b i) = 0 :=
          Finset.sum_eq_zero fun i hiB ↦ by
            rw [map_smul, show b.coord k (b i) = 0 by simp [b.ortho, ne_of_mem_of_not_mem hiB hkB],
              smul_zero]
        rw [hsum, add_zero]
      rw [hky]
      exact (coordSupNorm_le_iff hb).mp hx k
    have hy_sub : y - finsetProj b B y = x := by
      have hprojB : finsetProj b B y = signedIndicatorVec b δ B := by
        rw [finsetProj_apply, signedIndicatorVec_def]
        refine Finset.sum_congr rfl fun n hnB ↦ ?_
        rw [hy_B n hnB]
      dsimp only [y]
      rw [hprojB, add_sub_cancel_right]
    have hx_le : ‖x‖ ≤ C_ℓ * ‖y‖ := by
      rw [← hy_sub]
      exact hCl'.2 y B.card B hBg
    have h1B_le : ‖signedIndicatorVec b δ B‖ ≤ (1 + C_ℓ) * ‖y‖ := by
      have heq : signedIndicatorVec b δ B = y - x := by dsimp only [y]; abel
      calc ‖signedIndicatorVec b δ B‖ = ‖y - x‖ := by rw [heq]
        _ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + C_ℓ * ‖y‖ := add_le_add le_rfl hx_le
        _ = (1 + C_ℓ) * ‖y‖ := by ring
    have hA_le : ‖signedIndicatorVec b ε A‖ ≤ 8 * C_ℓ * ‖indicatorVec b A‖ := by
      simpa only [signedIndicatorVec_const_one] using
        norm_signedIndicator_le_eight_mul_quasiGreedy b hCl A hε isSignSeq_const_one
    have hAB_le : ‖indicatorVec b A‖ ≤ C_d * ‖indicatorVec b B‖ := hCd'.2 A B hw hAB
    have hB_le : ‖indicatorVec b B‖ ≤ 8 * C_ℓ * ‖signedIndicatorVec b δ B‖ := by
      simpa only [signedIndicatorVec_const_one] using
        norm_signedIndicator_le_eight_mul_quasiGreedy b hCl B isSignSeq_const_one hδ
    have hCl0 : 0 ≤ C_ℓ := zero_le_one.trans hCl'.1
    have hCd0 : 0 ≤ C_d := zero_le_one.trans hCd'.1
    calc ‖x + signedIndicatorVec b ε A‖
        ≤ ‖x‖ + ‖signedIndicatorVec b ε A‖ := norm_add_le _ _
      _ ≤ C_ℓ * ‖y‖ + 8 * C_ℓ * (C_d * (8 * C_ℓ * ((1 + C_ℓ) * ‖y‖))) := by
          refine add_le_add hx_le (hA_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
          refine hAB_le.trans (mul_le_mul_of_nonneg_left ?_ hCd0)
          exact hB_le.trans (mul_le_mul_of_nonneg_left h1B_le (by positivity))
      _ = C_b * ‖y‖ := by dsimp only [C_b]; ring
  tfae_finish

private lemma exists_setWeight_isOmegaDisjointDemocratic (b : SchauderBasis 𝕜 X) :
    ∃ ω : Set ℕ → ℝ≥0∞, IsSetWeight ω ∧ IsOmegaDisjointDemocratic b ω := by
  classical
  let ω : Set ℕ → ℝ≥0∞ :=
    fun A ↦ if h : A.Finite then ENNReal.ofReal ‖indicatorVec b h.toFinset‖ else ⊤
  refine ⟨ω, (isSetWeight_iff ω).mpr ⟨?_, fun A hA ↦ ?_⟩,
    (isOmegaDisjointDemocratic_iff b ω).mpr
      ⟨1, (isOmegaDisjointDemocraticWith_iff b ω 1).mpr ⟨le_rfl, fun A B hw _ ↦ ?_⟩⟩⟩
  · simp [ω]
  · dsimp only [ω]
    split_ifs with hf
    · rw [ENNReal.ofReal_pos]
      obtain ⟨n₀, hn₀⟩ := hA
      have hn₀_fin : n₀ ∈ hf.toFinset := hf.mem_toFinset.mpr hn₀
      have hcoord : b.coord n₀ (indicatorVec b hf.toFinset) = 1 := by
        rw [indicatorVec_def, map_sum, Finset.sum_eq_single n₀]
        · simp [b.ortho]
        · intro i _ hne; simp [b.ortho, hne.symm]
        · intro hnot; exact False.elim (hnot hn₀_fin)
      by_contra hle
      have hvec0 : indicatorVec b hf.toFinset = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
      rw [hvec0, map_zero] at hcoord
      exact zero_ne_one hcoord
    · exact ENNReal.zero_lt_top
  · have hA_fin : (Finset.finite_toSet A).toFinset = A := by ext n; simp
    have hB_fin : (Finset.finite_toSet B).toFinset = B := by ext n; simp
    have hA_eq : ω (↑A : Set ℕ) = ENNReal.ofReal ‖indicatorVec b A‖ := by
      dsimp only [ω]
      rw [dite_eq_left (Finset.finite_toSet A), hA_fin]
    have hB_eq : ω (↑B : Set ℕ) = ENNReal.ofReal ‖indicatorVec b B‖ := by
      dsimp only [ω]
      rw [dite_eq_left (Finset.finite_toSet B), hB_fin]
    rw [hA_eq, hB_eq, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hw
    simpa only [one_mul] using hw

/-- **Corollary 2.11 (1)**: a semi-normalized Schauder basis of a Banach space is
unconditional if and only if it is `ω`-greedy for some set weight `ω`. -/
theorem isUnconditional_iff_exists_isOmegaGreedy (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    IsUnconditional b ↔ ∃ ω : Set ℕ → ℝ≥0∞, IsSetWeight ω ∧ IsOmegaGreedy b ω := by
  constructor
  · intro hu
    obtain ⟨ω, hω, hd⟩ := exists_setWeight_isOmegaDisjointDemocratic b
    have h41 : (IsUnconditional b ∧ IsOmegaDisjointDemocratic b ω) ↔ IsOmegaGreedy b ω :=
      (isOmegaGreedy_tfae b hb hω).out 4 1
    exact ⟨ω, hω, h41.mp ⟨hu, hd⟩⟩
  · rintro ⟨ω, hω, hg⟩
    have h12 : IsOmegaGreedy b ω ↔ (IsUnconditional b ∧ HasOmegaPropertyA b ω) :=
      (isOmegaGreedy_tfae b hb hω).out 1 2
    exact (h12.mp hg).1

/-- **Corollary 2.11 (2)**: a semi-normalized Schauder basis of a Banach space is
quasi-greedy if and only if it is `ω`-almost greedy for some set weight `ω`. -/
theorem isQuasiGreedy_iff_exists_isOmegaAlmostGreedy (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    IsQuasiGreedy b ↔ ∃ ω : Set ℕ → ℝ≥0∞, IsSetWeight ω ∧ IsOmegaAlmostGreedy b ω := by
  constructor
  · intro hq
    obtain ⟨ω, hω, hd⟩ := exists_setWeight_isOmegaDisjointDemocratic b
    have h41 : (IsQuasiGreedy b ∧ IsOmegaDisjointDemocratic b ω) ↔ IsOmegaAlmostGreedy b ω :=
      (isOmegaAlmostGreedy_tfae b hb hω).out 4 1
    exact ⟨ω, hω, h41.mp ⟨hq, hd⟩⟩
  · rintro ⟨ω, hω, hag⟩
    have h12 : IsOmegaAlmostGreedy b ω ↔ (IsQuasiGreedy b ∧ HasOmegaPropertyA b ω) :=
      (isOmegaAlmostGreedy_tfae b hb hω).out 1 2
    exact (h12.mp hag).1

end Theorem210AndCorollary211

end Papers.arxiv_2205_06839

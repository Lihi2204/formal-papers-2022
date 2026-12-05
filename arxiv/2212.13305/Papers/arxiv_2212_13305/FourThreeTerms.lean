module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Applications of a class
   of transformations of complex sequences", arXiv:2212.13305, https://arxiv.org/abs/2212.13305.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.SpecialFunctions.Racah
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Terms, Recurrence, and Uniform Decay for the `₄F₃(-1)` Series

This module defines the unsigned terms, consecutive pair differences, and paired sum for the
three-parameter `₄F₃(-1)` hypergeometric series appearing in John M. Campbell, *"Applications of a
class of transformations of complex sequences"* (`arXiv:2212.13305`), Sections 2 and 3, and proves
the alternating-pairing convergence principle together with the uniform compact-set `O((k+1)^{-δ})`
asymptotic decay bound on the terms.

## Main declarations

* `Papers.arxiv_2212_13305.tendsto_sum_range_neg_one_pow_of_pair`: alternating partial sums
  converge to the paired sum `∑' j, (c (2j) - c (2j+1))` whenever `c k → 0`.
* `Papers.arxiv_2212_13305.fourThreeTerm`, `Papers.arxiv_2212_13305.fourThreePairTerm`,
  `Papers.arxiv_2212_13305.fourThreePairSum`: unsigned terms, consecutive pair differences, and
  paired sum of `₄F₃[a, -n, a/2 + 1, a - b + 1; b, a/2, 1 + a + n; -1]`.
* `Papers.arxiv_2212_13305.fourThreeTerm_succ_eq_ratio_mul`,
  `Papers.arxiv_2212_13305.continuousOn_fourThreeTerm`: one-step ratio recurrence and joint
  continuity in `(a, b, n)`.
* `Papers.arxiv_2212_13305.exists_norm_fourThreeTerm_le_on_compact`: uniform `O((k+1)^{-δ})`
  decay on compact subsets of the non-resonant convergence domain.

## Source correspondence

Term definitions and compact-set asymptotic infrastructure supporting
`ComplexV8.tex` (`arXiv:2212.13305`), Theorem `\label{threereal}`
and Section 3.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13305

open Filter Finset Topology Metric Set

/-! ### 1. Alternating Partial Sums via Consecutive Pairing -/

/-- If the paired differences `c (2j) - c (2j + 1)` have sum `L` and `c k → 0`, then the
alternating partial sums `∑ k < N, (-1)^k • c k` converge to `L`. -/
theorem tendsto_sum_range_neg_one_pow_of_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℕ → E} {L : E}
    (hpair : HasSum (fun j : ℕ ↦ c (2 * j) - c (2 * j + 1)) L)
    (hzero : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (-1 : ℝ) ^ k • c k) atTop (𝓝 L) := by
  have heven_eq : ∀ M : ℕ,
      ∑ k ∈ range (2 * M), (-1 : ℝ) ^ k • c k = ∑ j ∈ range M, (c (2 * j) - c (2 * j + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * M) = 1 := by simp [pow_mul]
      have h2 : (-1 : ℝ) ^ (2 * M + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [h1, h2, one_smul, neg_one_smul, sub_eq_add_neg, add_assoc]
  have hodd_eq : ∀ M : ℕ,
      ∑ k ∈ range (2 * M + 1), (-1 : ℝ) ^ k • c k =
        (∑ j ∈ range M, (c (2 * j) - c (2 * j + 1))) + c (2 * M) := by
    intro M
    rw [sum_range_succ, heven_eq]
    have h1 : (-1 : ℝ) ^ (2 * M) = 1 := by simp [pow_mul]
    rw [h1, one_smul]
  have heven : Tendsto (fun M : ℕ ↦ ∑ j ∈ range M, (c (2 * j) - c (2 * j + 1))) atTop (𝓝 L) :=
    hpair.tendsto_sum_nat
  have h2M : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_mono (fun M : ℕ ↦ by dsimp; omega) tendsto_id
  have hodd_lim : Tendsto (fun M : ℕ ↦
      (∑ j ∈ range M, (c (2 * j) - c (2 * j + 1))) + c (2 * M)) atTop (𝓝 L) := by
    simpa [add_zero] using heven.add (hzero.comp h2M)
  rw [Metric.tendsto_atTop] at heven hodd_lim ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := heven ε hε
  obtain ⟨M₂, hM₂⟩ := hodd_lim ε hε
  refine ⟨2 * max M₁ M₂, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
  · rw [heven_eq]
    exact hM₁ M (by omega)
  · rw [hodd_eq]
    exact hM₂ M (by omega)

/-- Complex-scalar specialization of `tendsto_sum_range_neg_one_pow_of_pair`. -/
theorem tendsto_sum_range_neg_one_pow_of_pair_complex {c : ℕ → ℂ} {L : ℂ}
    (hpair : HasSum (fun j : ℕ ↦ c (2 * j) - c (2 * j + 1)) L)
    (hzero : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (-1 : ℂ) ^ k * c k) atTop (𝓝 L) := by
  have h := tendsto_sum_range_neg_one_pow_of_pair hpair hzero
  refine h.congr fun N ↦ sum_congr rfl fun k _ ↦ ?_
  rw [Complex.real_smul]; push_cast; rfl

/-! ### 2. Terms, Paired Differences, and Recurrence -/

/-- The `k`-th unsigned term of `₄F₃[a, -n, a/2 + 1, a - b + 1; b, a/2, 1 + a + n; -1]`,
i.e., `Hypergeometric.generalizedCoeff ![a, -n, a/2 + 1, a - b + 1] ![b, a/2, 1 + a + n] 1 k`. -/
noncomputable def fourThreeTerm (a b n : ℂ) (k : ℕ) : ℂ :=
  Hypergeometric.generalizedCoeff ![a, -n, a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + n] 1 k

/-- Definitional expansion of `fourThreeTerm`. -/
theorem fourThreeTerm_def (a b n : ℂ) (k : ℕ) :
    fourThreeTerm a b n k =
      Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + n] 1 k := by rfl

@[simp]
theorem fourThreeTerm_zero (a b n : ℂ) : fourThreeTerm a b n 0 = 1 := by
  simp [fourThreeTerm_def]

/-- The `k`-th term of the `-1`-argument `₄F₃` equals `(-1)^k * fourThreeTerm a b n k`. -/
theorem generalizedCoeff_fourThree_neg_one_eq (a b n : ℂ) (k : ℕ) :
    Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + n] (-1) k =
      (-1 : ℂ) ^ k * fourThreeTerm a b n k := by
  rw [fourThreeTerm_def, Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
  rw [one_pow, mul_one]
  ring

/-- Consecutive pair difference `fourThreeTerm a b n (2 * j) - fourThreeTerm a b n (2 * j + 1)`. -/
noncomputable def fourThreePairTerm (a b n : ℂ) (j : ℕ) : ℂ :=
  fourThreeTerm a b n (2 * j) - fourThreeTerm a b n (2 * j + 1)

/-- Definitional expansion of `fourThreePairTerm`. -/
theorem fourThreePairTerm_def (a b n : ℂ) (j : ℕ) :
    fourThreePairTerm a b n j =
      fourThreeTerm a b n (2 * j) - fourThreeTerm a b n (2 * j + 1) := by rfl

/-- The paired sum `∑' j, (fourThreeTerm a b n (2j) - fourThreeTerm a b n (2j + 1))`. -/
noncomputable def fourThreePairSum (a b n : ℂ) : ℂ :=
  ∑' j : ℕ, fourThreePairTerm a b n j

/-- Definitional expansion of `fourThreePairSum`. -/
theorem fourThreePairSum_def (a b n : ℂ) :
    fourThreePairSum a b n = ∑' j : ℕ, fourThreePairTerm a b n j := by rfl

/-- When `n = (m : ℂ)`, `fourThreeTerm a b (m : ℂ) k = 0` for `m < k`. -/
theorem fourThreeTerm_natCast_eq_zero_of_lt (a b : ℂ) {m k : ℕ} (hmk : m < k) :
    fourThreeTerm a b (m : ℂ) k = 0 := by
  rw [fourThreeTerm_def]
  exact Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt (i₀ := (1 : Fin 4)) _ _ rfl hmk

/-- At nonnegative integers `n = (m : ℂ)`, `fourThreePairSum` agrees with the terminating `₄F₃(-1)`
sum. -/
theorem fourThreePairSum_natCast (a b : ℂ) (m : ℕ) :
    fourThreePairSum a b (m : ℂ) =
      Hypergeometric.terminatingGeneralized m
        ![a, -(m : ℂ), a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + (m : ℂ)] (-1) := by
  rw [fourThreePairSum_def]
  have hvan : ∀ j : ℕ, m + 1 ≤ j → fourThreePairTerm a b (m : ℂ) j = 0 := by
    intro j hj
    rw [fourThreePairTerm_def, fourThreeTerm_natCast_eq_zero_of_lt a b (by omega),
      fourThreeTerm_natCast_eq_zero_of_lt a b (by omega), sub_self]
  rw [tsum_eq_sum (s := range (m + 1))
    (fun j hj ↦ hvan j (by rw [Finset.mem_range] at hj; omega))]
  have heven : ∑ j ∈ range (m + 1), fourThreePairTerm a b (m : ℂ) j =
      ∑ k ∈ range (2 * (m + 1)), (-1 : ℂ) ^ k * fourThreeTerm a b (m : ℂ) k := by
    clear hvan
    induction (m + 1) with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih, show 2 * (M + 1) = 2 * M + 1 + 1 by omega, sum_range_succ,
        sum_range_succ, fourThreePairTerm_def]
      have h1 : (-1 : ℂ) ^ (2 * M) = 1 := by simp [pow_mul]
      have h2 : (-1 : ℂ) ^ (2 * M + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [h1, h2]
      ring
  rw [heven]
  have hcongr :
      ∑ k ∈ range (2 * (m + 1)), (-1 : ℂ) ^ k * fourThreeTerm a b (m : ℂ) k =
        ∑ k ∈ range (2 * (m + 1)),
          Hypergeometric.generalizedCoeff
            ![a, -(m : ℂ), a / 2 + 1, a - b + 1] ![b, a / 2, 1 + a + (m : ℂ)] (-1) k :=
    sum_congr rfl fun k _ ↦ (generalizedCoeff_fourThree_neg_one_eq a b (m : ℂ) k).symm
  rw [hcongr]
  have hsub := Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := (1 : Fin 4))
    (m := m) (M := 2 * m + 1) (a := ![a, -(m : ℂ), a / 2 + 1, a - b + 1])
    ![b, a / 2, 1 + a + (m : ℂ)] (-1) rfl (by omega)
  simpa [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] using hsub.symm

/-- Non-vanishing of the ascending Pochhammer symbol when `w ∉ {0, -1, -2, …}`. -/
theorem ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero {w : ℂ}
    (hw : ∀ m : ℕ, w + (m : ℂ) ≠ 0) (k : ℕ) : (ascPochhammer ℂ k).eval w ≠ 0 := by
  intro h0
  rw [ascPochhammer_eval_eq_zero_iff] at h0
  rcases h0 with ⟨m, _, hm⟩
  exact hw m (by linear_combination hm)

/-- Ratio step for `fourThreeTerm a b n (k + 1)`. -/
theorem fourThreeTerm_succ_eq_ratio_mul {a b n : ℂ}
    (hb : ∀ m : ℕ, b + (m : ℂ) ≠ 0) (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0)
    (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0) (k : ℕ) :
    fourThreeTerm a b n (k + 1) =
      (((a + k) * (-n + k) * (a / 2 + 1 + k) * (a - b + 1 + k)) /
        (((k : ℂ) + 1) * (b + k) * (a / 2 + k) * (1 + a + n + k))) *
      fourThreeTerm a b n k := by
  rw [fourThreeTerm_def, fourThreeTerm_def]
  have hfac : (((k + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hlow : ∀ j : Fin 3,
      (ascPochhammer ℂ (k + 1)).eval (![b, a / 2, 1 + a + n] j) ≠ 0 := by
    intro j; fin_cases j
    · exact ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero hb (k + 1)
    · exact ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero ha2 (k + 1)
    · exact ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero han (k + 1)
  rw [Hypergeometric.generalizedCoeff_succ _ _ _ k hfac hlow]
  rw [Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_one]
  ring

/-! ### 3. Joint Continuity and Uniform `O((k + 1)^{-δ})` Decay -/

private lemma ascPochhammer_eval_eq_shift_mul_gamma_div {k₀ k : ℕ} (hk : k₀ ≤ k)
    {w : ℂ} (hw : 0 < ((k₀ : ℂ) + w).re) :
    (ascPochhammer ℂ k).eval w =
      ((ascPochhammer ℂ k₀).eval w / Complex.Gamma ((k₀ : ℂ) + w)) *
        Complex.Gamma ((k : ℂ) + w) := by
  have hsplit : (ascPochhammer ℂ k).eval w =
      (ascPochhammer ℂ k₀).eval w * (ascPochhammer ℂ (k - k₀)).eval (w + (k₀ : ℂ)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, Hypergeometric.ascPochhammer_eval_add]
  have hne : ∀ m : ℕ, (w + (k₀ : ℂ)) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.neg_re] at hre hw
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgam := Complex.Gamma_add_nat_div_Gamma_eq (n := k - k₀) (w + (k₀ : ℂ)) hne
  have hadd : w + (k₀ : ℂ) + ((k - k₀ : ℕ) : ℂ) = (k : ℂ) + w := by
    have : ((k - k₀ : ℕ) : ℂ) + (k₀ : ℂ) = (k : ℂ) := by exact_mod_cast Nat.sub_add_cancel hk
    linear_combination this
  rw [hadd, add_comm w (k₀ : ℂ)] at hgam
  rw [hsplit, add_comm w (k₀ : ℂ), ← hgam]
  ring

private lemma continuousOn_ascPochhammer_eval {X : Type*} [TopologicalSpace X] {S : Set X}
    {f : X → ℂ} (hf : ContinuousOn f S) (k : ℕ) :
    ContinuousOn (fun x ↦ (ascPochhammer ℂ k).eval (f x)) S := by
  induction k with
  | zero => simpa using continuousOn_const
  | succ k ih =>
    have h : (fun x ↦ (ascPochhammer ℂ (k + 1)).eval (f x)) =
        fun x ↦ (ascPochhammer ℂ k).eval (f x) * (f x + (k : ℂ)) := by
      funext x; exact ascPochhammer_succ_eval k (f x)
    rw [h]
    exact ih.mul (hf.add continuousOn_const)

/-- Joint continuity of `fourThreeTerm` in `(a, b, n)` away from lower-parameter poles. -/
theorem continuousOn_fourThreeTerm {K : Set (ℂ × ℂ × ℂ)}
    (hb : ∀ p ∈ K, ∀ m : ℕ, p.2.1 + (m : ℂ) ≠ 0)
    (ha2 : ∀ p ∈ K, ∀ m : ℕ, p.1 / 2 + (m : ℂ) ≠ 0)
    (han : ∀ p ∈ K, ∀ m : ℕ, 1 + p.1 + p.2.2 + (m : ℂ) ≠ 0) (k : ℕ) :
    ContinuousOn (fun p : ℂ × ℂ × ℂ ↦ fourThreeTerm p.1 p.2.1 p.2.2 k) K := by
  have h_eq : (fun p : ℂ × ℂ × ℂ ↦ fourThreeTerm p.1 p.2.1 p.2.2 k) =
      fun p ↦ ((ascPochhammer ℂ k).eval p.1 * (ascPochhammer ℂ k).eval (-p.2.2) *
        (ascPochhammer ℂ k).eval (p.1 / 2 + 1) * (ascPochhammer ℂ k).eval (p.1 - p.2.1 + 1)) /
        ((k.factorial : ℂ) * ((ascPochhammer ℂ k).eval p.2.1 *
          (ascPochhammer ℂ k).eval (p.1 / 2) *
          (ascPochhammer ℂ k).eval (1 + p.1 + p.2.2))) := by
    funext p
    rw [fourThreeTerm_def, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four,
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  rw [h_eq]
  have h1 : ContinuousOn (fun p : ℂ × ℂ × ℂ ↦ p.1) K := continuous_fst.continuousOn
  have h2 : ContinuousOn (fun p : ℂ × ℂ × ℂ ↦ p.2.1) K :=
    (continuous_fst.comp continuous_snd).continuousOn
  have h3 : ContinuousOn (fun p : ℂ × ℂ × ℂ ↦ p.2.2) K :=
    (continuous_snd.comp continuous_snd).continuousOn
  refine (((continuousOn_ascPochhammer_eval h1 k).mul
    (continuousOn_ascPochhammer_eval h3.neg k)).mul
    (continuousOn_ascPochhammer_eval ((h1.div_const 2).add continuousOn_const) k)).mul
    (continuousOn_ascPochhammer_eval ((h1.sub h2).add continuousOn_const) k)
    |>.div ?_ ?_
  · exact continuousOn_const.mul (((continuousOn_ascPochhammer_eval h2 k).mul
      (continuousOn_ascPochhammer_eval (h1.div_const 2) k)).mul
      (continuousOn_ascPochhammer_eval ((continuousOn_const.add h1).add h3) k))
  · intro p hp
    refine mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero) ?_
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero (hb p hp) k
    · exact ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero (ha2 p hp) k
    · exact ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero (han p hp) k

private lemma continuousOn_gamma_shift {K : Set (ℂ × ℂ × ℂ)} {f : ℂ × ℂ × ℂ → ℂ}
    (hf : ContinuousOn f K) (hre : ∀ p ∈ K, 0 < (f p).re) :
    ContinuousOn (fun p ↦ Complex.Gamma (f p)) K := by
  intro p hp
  have hne : ∀ m : ℕ, f p ≠ -(m : ℂ) := by
    intro m hm
    have := congrArg Complex.re hm
    have hpos := hre p hp
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (Complex.continuousAt_Gamma (f p) hne).comp_continuousWithinAt (hf p hp)

/-- Uniform `O((k + 1)^{-δ})` decay of `fourThreeTerm` on any compact subset `K ⊆ ℂ³` avoiding
lower poles and satisfying `δ ≤ Re(2b - a + 2n)`. -/
theorem exists_norm_fourThreeTerm_le_on_compact {K : Set (ℂ × ℂ × ℂ)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ p ∈ K, ∀ m : ℕ, p.2.1 + (m : ℂ) ≠ 0)
    (ha2 : ∀ p ∈ K, ∀ m : ℕ, p.1 / 2 + (m : ℂ) ≠ 0)
    (han : ∀ p ∈ K, ∀ m : ℕ, 1 + p.1 + p.2.2 + (m : ℂ) ≠ 0)
    (hconv : ∀ p ∈ K, δ ≤ (2 * p.2.1 - p.1 + 2 * p.2.2).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ k : ℕ,
      ‖fourThreeTerm p.1 p.2.1 p.2.2 k‖ ≤ C * ((k : ℝ) + 1) ^ (-δ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_refl 0, fun _ h ↦ h.elim⟩
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ × ℂ × ℂ)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnorm_le : ∀ p ∈ K, ‖p.1‖ ≤ R ∧ ‖p.2.1‖ ≤ R ∧ ‖p.2.2‖ ≤ R := by
    intro p hp
    have hmem := mem_closedBall_zero_iff.mp (hR₀ hp)
    have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    have h21 : ‖p.2.1‖ ≤ ‖p.2‖ := norm_fst_le p.2
    have h22 : ‖p.2.2‖ ≤ ‖p.2‖ := norm_snd_le p.2
    exact ⟨h1.trans (hmem.trans (le_max_left _ _)),
      (h21.trans h2).trans (hmem.trans (le_max_left _ _)),
      (h22.trans h2).trans (hmem.trans (le_max_left _ _))⟩
  set k₀ : ℕ := Nat.ceil (3 * R + 4)
  have hk₀_ge : 3 * R + 4 ≤ (k₀ : ℝ) := Nat.le_ceil _
  have hshift_re : ∀ w : ℂ, ‖w‖ ≤ 3 * R + 2 → 1 ≤ ((k₀ : ℂ) + w).re := by
    intro w hw
    have hre : -‖w‖ ≤ w.re := neg_le_of_abs_le (Complex.abs_re_le_norm w)
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hparam_norm : ∀ p ∈ K,
      ‖p.1‖ ≤ 3 * R + 2 ∧ ‖-p.2.2‖ ≤ 3 * R + 2 ∧ ‖p.1 / 2 + 1‖ ≤ 3 * R + 2 ∧
      ‖p.1 - p.2.1 + 1‖ ≤ 3 * R + 2 ∧ ‖(1 : ℂ)‖ ≤ 3 * R + 2 ∧ ‖p.2.1‖ ≤ 3 * R + 2 ∧
      ‖p.1 / 2‖ ≤ 3 * R + 2 ∧ ‖1 + p.1 + p.2.2‖ ≤ 3 * R + 2 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hnorm_le p hp
    refine ⟨by linarith, by simpa using by linarith, ?_, ?_, ?_, by linarith, ?_, ?_⟩
    · calc ‖p.1 / 2 + 1‖ ≤ ‖p.1 / 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖p.1‖ / 2 + 1 := by simp
        _ ≤ 3 * R + 2 := by linarith
    · calc ‖p.1 - p.2.1 + 1‖ ≤ ‖p.1 - p.2.1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖p.1‖ + ‖p.2.1‖ + 1 := by rw [norm_one]; linarith [norm_sub_le p.1 p.2.1]
        _ ≤ 3 * R + 2 := by linarith
    · simp only [norm_one]; linarith
    · simp only [norm_div, Complex.norm_ofNat]; linarith
    · calc ‖1 + p.1 + p.2.2‖ ≤ ‖(1 : ℂ) + p.1‖ + ‖p.2.2‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖p.1‖) + ‖p.2.2‖ := by linarith [norm_add_le (1 : ℂ) p.1]
        _ ≤ 3 * R + 2 := by simp only [norm_one]; linarith
  let A : ℂ × ℂ × ℂ → ℂ := fun p ↦
    fourThreeTerm p.1 p.2.1 p.2.2 k₀ *
      (Complex.Gamma ((k₀ : ℂ) + 1) * Complex.Gamma ((k₀ : ℂ) + p.2.1) *
        Complex.Gamma ((k₀ : ℂ) + p.1 / 2) * Complex.Gamma ((k₀ : ℂ) + (1 + p.1 + p.2.2))) /
      (Complex.Gamma ((k₀ : ℂ) + p.1) * Complex.Gamma ((k₀ : ℂ) + (-p.2.2)) *
        Complex.Gamma ((k₀ : ℂ) + (p.1 / 2 + 1)) * Complex.Gamma ((k₀ : ℂ) + (p.1 - p.2.1 + 1)))
  have hA_cont : ContinuousOn A K := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ × ℂ ↦ p.1) K := continuous_fst.continuousOn
    have h2 : ContinuousOn (fun p : ℂ × ℂ × ℂ ↦ p.2.1) K :=
      (continuous_fst.comp continuous_snd).continuousOn
    have h3 : ContinuousOn (fun p : ℂ × ℂ × ℂ ↦ p.2.2) K :=
      (continuous_snd.comp continuous_snd).continuousOn
    have hpos : ∀ w : ℂ, ‖w‖ ≤ 3 * R + 2 → 0 < ((k₀ : ℂ) + w).re :=
      fun w hw ↦ lt_of_lt_of_le zero_lt_one (hshift_re w hw)
    refine ((continuousOn_fourThreeTerm hb ha2 han k₀).mul
      ((((continuousOn_gamma_shift (continuousOn_const.add continuousOn_const)
          fun p hp ↦ hpos 1 (hparam_norm p hp).2.2.2.2.1).mul
        (continuousOn_gamma_shift (continuousOn_const.add h2)
          fun p hp ↦ hpos p.2.1 (hparam_norm p hp).2.2.2.2.2.1)).mul
        (continuousOn_gamma_shift (continuousOn_const.add (h1.div_const 2))
          fun p hp ↦ hpos (p.1 / 2) (hparam_norm p hp).2.2.2.2.2.2.1)).mul
        (continuousOn_gamma_shift (continuousOn_const.add ((continuousOn_const.add h1).add h3))
          fun p hp ↦ hpos (1 + p.1 + p.2.2) (hparam_norm p hp).2.2.2.2.2.2.2))).div ?_ ?_
    · exact (((continuousOn_gamma_shift (continuousOn_const.add h1)
          fun p hp ↦ hpos p.1 (hparam_norm p hp).1).mul
        (continuousOn_gamma_shift (continuousOn_const.add h3.neg)
          fun p hp ↦ hpos (-p.2.2) (hparam_norm p hp).2.1)).mul
        (continuousOn_gamma_shift (continuousOn_const.add ((h1.div_const 2).add continuousOn_const))
          fun p hp ↦ hpos (p.1 / 2 + 1) (hparam_norm p hp).2.2.1)).mul
        (continuousOn_gamma_shift (continuousOn_const.add ((h1.sub h2).add continuousOn_const))
          fun p hp ↦ hpos (p.1 - p.2.1 + 1) (hparam_norm p hp).2.2.2.1)
    · intro p hp
      have hpn := hparam_norm p hp
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact Complex.Gamma_ne_zero_of_re_pos (hpos _ hpn.1)
      · exact Complex.Gamma_ne_zero_of_re_pos (hpos _ hpn.2.1)
      · exact Complex.Gamma_ne_zero_of_re_pos (hpos _ hpn.2.2.1)
      · exact Complex.Gamma_ne_zero_of_re_pos (hpos _ hpn.2.2.2.1)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hA_cont
  have hC₁_nn : 0 ≤ max C₁ 0 := le_max_right _ _
  set α : ℝ := 3 * R + 2
  have hα_nn : 0 ≤ α := by linarith
  obtain ⟨N₀, C₀, hC₀_nn, hgam_asymp⟩ :=
    PaperLib.Complex.exists_norm_gamma_ratio_div_cpow_sub_one_le hα_nn hα_nn
  set N₁ : ℕ := max (max N₀ k₀) (max (Nat.ceil C₀ + 1) 1)
  have hratio_le : ∀ k : ℕ, N₁ ≤ k → ∀ u v : ℂ, ‖u‖ ≤ α → ‖v‖ ≤ α →
      ‖Complex.Gamma ((k : ℂ) + u) / Complex.Gamma ((k : ℂ) + v)‖ ≤
        2 * (k : ℝ) ^ (u - v).re := by
    intro k hk u v hu hv
    have hk1 : 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hkN₀ : N₀ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hCk : C₀ / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]
      have hceil : C₀ ≤ (Nat.ceil C₀ : ℝ) := Nat.le_ceil C₀
      have hk_ceil : Nat.ceil C₀ + 1 ≤ k :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
      have hk_ceil' : (Nat.ceil C₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ceil
      linarith
    have hasymp := hgam_asymp k hkN₀ u v
      ((Complex.abs_re_le_norm u).trans hu) ((Complex.abs_re_le_norm v).trans hv)
      ((Complex.abs_im_le_norm u).trans hu) ((Complex.abs_im_le_norm v).trans hv)
    have hnorm_div : ‖Complex.Gamma ((k : ℂ) + u) / Complex.Gamma ((k : ℂ) + v) /
        ((k : ℂ) ^ (u - v))‖ ≤ 2 := by
      set z : ℂ := Complex.Gamma ((k : ℂ) + u) / Complex.Gamma ((k : ℂ) + v) / ((k : ℂ) ^ (u - v))
      have htri : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (z - 1) (1 : ℂ)
      rw [norm_one] at htri
      linarith
    have hcpow_ne : (k : ℂ) ^ (u - v) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
      exact Complex.exp_ne_zero _
    have hcpow_norm : ‖(k : ℂ) ^ (u - v)‖ = (k : ℝ) ^ (u - v).re := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hcpow_ne), hcpow_norm] at hnorm_div
    exact hnorm_div
  have hfactor : ∀ p ∈ K, ∀ k : ℕ, k₀ ≤ k →
      fourThreeTerm p.1 p.2.1 p.2.2 k =
        A p *
          (Complex.Gamma ((k : ℂ) + p.1) / Complex.Gamma ((k : ℂ) + 1)) *
          (Complex.Gamma ((k : ℂ) + (-p.2.2)) / Complex.Gamma ((k : ℂ) + (1 + p.1 + p.2.2))) *
          (Complex.Gamma ((k : ℂ) + (p.1 / 2 + 1)) / Complex.Gamma ((k : ℂ) + p.1 / 2)) *
          (Complex.Gamma ((k : ℂ) + (p.1 - p.2.1 + 1)) / Complex.Gamma ((k : ℂ) + p.2.1)) := by
    intro p hp k hk
    have hpn := hparam_norm p hp
    have hfac_eq : ∀ m : ℕ, (m.factorial : ℂ) = (ascPochhammer ℂ m).eval (1 : ℂ) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [ascPochhammer_succ_eval, ← ih, Nat.factorial_succ]; push_cast; ring
    have heval_eq : ∀ m : ℕ, fourThreeTerm p.1 p.2.1 p.2.2 m =
        ((ascPochhammer ℂ m).eval p.1 * (ascPochhammer ℂ m).eval (-p.2.2) *
          (ascPochhammer ℂ m).eval (p.1 / 2 + 1) * (ascPochhammer ℂ m).eval (p.1 - p.2.1 + 1)) /
          ((ascPochhammer ℂ m).eval (1 : ℂ) * (ascPochhammer ℂ m).eval p.2.1 *
            (ascPochhammer ℂ m).eval (p.1 / 2) *
            (ascPochhammer ℂ m).eval (1 + p.1 + p.2.2)) := by
      intro m
      rw [fourThreeTerm_def, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four,
        Fin.prod_univ_three, hfac_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
      ring
    have hre_pos : ∀ w : ℂ, ‖w‖ ≤ α → 0 < ((k₀ : ℂ) + w).re := fun w hw ↦
      lt_of_lt_of_le zero_lt_one (hshift_re w hw)
    rw [heval_eq k]
    rw [ascPochhammer_eval_eq_shift_mul_gamma_div hk (hre_pos _ hpn.1),
      ascPochhammer_eval_eq_shift_mul_gamma_div hk (hre_pos _ hpn.2.1),
      ascPochhammer_eval_eq_shift_mul_gamma_div hk (hre_pos _ hpn.2.2.1),
      ascPochhammer_eval_eq_shift_mul_gamma_div hk (hre_pos _ hpn.2.2.2.1),
      ascPochhammer_eval_eq_shift_mul_gamma_div hk (hre_pos _ hpn.2.2.2.2.1),
      ascPochhammer_eval_eq_shift_mul_gamma_div hk (hre_pos _ hpn.2.2.2.2.2.1),
      ascPochhammer_eval_eq_shift_mul_gamma_div hk (hre_pos _ hpn.2.2.2.2.2.2.1),
      ascPochhammer_eval_eq_shift_mul_gamma_div hk (hre_pos _ hpn.2.2.2.2.2.2.2)]
    dsimp only [A]
    rw [heval_eq k₀]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have htail : ∀ p ∈ K, ∀ k : ℕ, N₁ ≤ k →
      ‖fourThreeTerm p.1 p.2.1 p.2.2 k‖ ≤
        (16 * max C₁ 0 * (2 : ℝ) ^ δ) * ((k : ℝ) + 1) ^ (-δ) := by
    intro p hp k hk
    have hk₀_le : k₀ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have hk1 : 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpn := hparam_norm p hp
    rw [hfactor p hp k hk₀_le]
    simp only [norm_mul]
    have hA_le : ‖A p‖ ≤ max C₁ 0 := (hC₁ p hp).trans (le_max_left _ _)
    have hr1 := hratio_le k hk p.1 1 hpn.1 hpn.2.2.2.2.1
    have hr2 := hratio_le k hk (-p.2.2) (1 + p.1 + p.2.2) hpn.2.1 hpn.2.2.2.2.2.2.2
    have hr3 := hratio_le k hk (p.1 / 2 + 1) (p.1 / 2) hpn.2.2.1 hpn.2.2.2.2.2.2.1
    have hr4 := hratio_le k hk (p.1 - p.2.1 + 1) p.2.1 hpn.2.2.2.1 hpn.2.2.2.2.2.1
    have hprod_le :
        ‖A p‖ * ‖Complex.Gamma ((k : ℂ) + p.1) / Complex.Gamma ((k : ℂ) + 1)‖ *
          ‖Complex.Gamma ((k : ℂ) + (-p.2.2)) / Complex.Gamma ((k : ℂ) + (1 + p.1 + p.2.2))‖ *
          ‖Complex.Gamma ((k : ℂ) + (p.1 / 2 + 1)) / Complex.Gamma ((k : ℂ) + p.1 / 2)‖ *
          ‖Complex.Gamma ((k : ℂ) + (p.1 - p.2.1 + 1)) / Complex.Gamma ((k : ℂ) + p.2.1)‖ ≤
        max C₁ 0 * (2 * (k : ℝ) ^ (p.1 - 1).re) *
          (2 * (k : ℝ) ^ (-p.2.2 - (1 + p.1 + p.2.2)).re) *
          (2 * (k : ℝ) ^ (p.1 / 2 + 1 - p.1 / 2).re) *
          (2 * (k : ℝ) ^ (p.1 - p.2.1 + 1 - p.2.1).re) := by
      gcongr
    have hexp_sum :
        (p.1 - 1).re + (-p.2.2 - (1 + p.1 + p.2.2)).re +
          (p.1 / 2 + 1 - p.1 / 2).re + (p.1 - p.2.1 + 1 - p.2.1).re =
        -(2 * p.2.1 - p.1 + 2 * p.2.2).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
        Complex.one_re, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hrpow_mul :
        (k : ℝ) ^ (p.1 - 1).re * (k : ℝ) ^ (-p.2.2 - (1 + p.1 + p.2.2)).re *
          (k : ℝ) ^ (p.1 / 2 + 1 - p.1 / 2).re * (k : ℝ) ^ (p.1 - p.2.1 + 1 - p.2.1).re =
        (k : ℝ) ^ (-(2 * p.2.1 - p.1 + 2 * p.2.2).re) := by
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, hexp_sum]
    have hpow_le1 : (k : ℝ) ^ (-(2 * p.2.1 - p.1 + 2 * p.2.2).re) ≤ (k : ℝ) ^ (-δ) := by
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (neg_le_neg (hconv p hp))
    have hpow_le2 : (k : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ δ * ((k : ℝ) + 1) ^ (-δ) := by
      have hk1' : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have h1 : (2 * (k : ℝ)) ^ (-δ) ≤ ((k : ℝ) + 1) ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hk1' (by linarith)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hk_pos.le] at h1
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
      calc (k : ℝ) ^ (-δ) = (2 : ℝ) ^ δ * ((2 : ℝ) ^ (-δ) * (k : ℝ) ^ (-δ)) := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
              Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ δ * ((k : ℝ) + 1) ^ (-δ) := mul_le_mul_of_nonneg_left h1 h2pos.le
    calc ‖A p‖ * ‖Complex.Gamma ((k : ℂ) + p.1) / Complex.Gamma ((k : ℂ) + 1)‖ *
          ‖Complex.Gamma ((k : ℂ) + (-p.2.2)) / Complex.Gamma ((k : ℂ) + (1 + p.1 + p.2.2))‖ *
          ‖Complex.Gamma ((k : ℂ) + (p.1 / 2 + 1)) / Complex.Gamma ((k : ℂ) + p.1 / 2)‖ *
          ‖Complex.Gamma ((k : ℂ) + (p.1 - p.2.1 + 1)) / Complex.Gamma ((k : ℂ) + p.2.1)‖
        ≤ max C₁ 0 * (2 * (k : ℝ) ^ (p.1 - 1).re) *
          (2 * (k : ℝ) ^ (-p.2.2 - (1 + p.1 + p.2.2)).re) *
          (2 * (k : ℝ) ^ (p.1 / 2 + 1 - p.1 / 2).re) *
          (2 * (k : ℝ) ^ (p.1 - p.2.1 + 1 - p.2.1).re) := hprod_le
      _ = 16 * max C₁ 0 * (k : ℝ) ^ (-(2 * p.2.1 - p.1 + 2 * p.2.2).re) := by
          rw [← hrpow_mul]; ring
      _ ≤ 16 * max C₁ 0 * ((2 : ℝ) ^ δ * ((k : ℝ) + 1) ^ (-δ)) := by
          exact mul_le_mul_of_nonneg_left (hpow_le1.trans hpow_le2) (by positivity)
      _ = (16 * max C₁ 0 * (2 : ℝ) ^ δ) * ((k : ℝ) + 1) ^ (-δ) := by ring
  have hfin_bdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K,
      ‖fourThreeTerm p.1 p.2.1 p.2.2 k‖ ≤ M * ((k : ℝ) + 1) ^ (-δ) := by
    intro k
    obtain ⟨Mk, hMk⟩ := hK.exists_bound_of_continuousOn (continuousOn_fourThreeTerm hb ha2 han k)
    refine ⟨max Mk 0 * ((k : ℝ) + 1) ^ δ, by positivity, fun p hp ↦ ?_⟩
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc ‖fourThreeTerm p.1 p.2.1 p.2.2 k‖ ≤ max Mk 0 := (hMk p hp).trans (le_max_left _ _)
      _ = max Mk 0 * ((k : ℝ) + 1) ^ δ * ((k : ℝ) + 1) ^ (-δ) := by
          rw [mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
  choose Mfun hMfun_nn hMfun using hfin_bdd
  let C : ℝ := max (16 * max C₁ 0 * (2 : ℝ) ^ δ) (∑ k ∈ range N₁, Mfun k)
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun p hp k ↦ ?_⟩
  by_cases hk : N₁ ≤ k
  · exact (htail p hp k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hk
    have hle : Mfun k ≤ ∑ j ∈ range N₁, Mfun j :=
      single_le_sum (fun j _ ↦ hMfun_nn j) (Finset.mem_range.mpr hk)
    exact (hMfun k p hp).trans
      (mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _)) (by positivity))

end Papers.arxiv_2212_13305

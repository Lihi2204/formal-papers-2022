module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14996.Basic
public import Papers.arxiv_2205_14996.ContinuousLogHelpers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2205_14996.LocalLimit
import Papers.arxiv_2205_14996.SignChanges

/-!
# Almost Sure $C$-Recurrence of the Continuous Logarithmic Walk $a_k = c \ln k$

This module formalizes Section 4 of Bhattacharya and Volkov (`arXiv:2205.14996`), proving that for
every $c > 0$ and every $C > 0$, the Rademacher walk with continuous logarithmic step sizes
$a_i = c \ln i$ ($i \ge 2$, with $a_0 = a_1 = 0$) is almost surely $C$-recurrent:

1. **Scaling reduction to $C = 3$** (`ae_isCRecurrentAt_const_mul_log`): using
   `isCRecurrentAt_const_mul_iff`, $C$-recurrence for $a_i = c \ln i$ reduces to $3$-recurrence for
   $a'_i = \frac{3c}{C} \ln i$.
2. **Even-level boundary-block decomposition & conditional Borel–Cantelli**
   (`ae_isCRecurrentAt_three_const_mul_log`): along the even subsequence
   $k_m \approx (m + 3)\ln(m + 3)$ (`evenLogSeq`) with threshold indices
   $i_k = \lceil e^{k/c} \rceil$, decomposes $S(j)$ on $[i_{k_m}, i_{k_m + 1})$ into
   $\Sigma_1 + \Sigma_2 + \Sigma_3 + \Sigma_4(j)$, combines Proposition `prop:Saty`, Lemma
   `lem:CLT`, and Corollary 3 (`cor:dense`, `prob_logBoundaryBlock_mem_Icc_ge`) with the modified
   conditional Borel–Cantelli lemma (`prob_limsup_eq_one_of_cond_ge_of_summable`) to deduce
   $\mathbb{P}(|S(n)| \le 3 \text{ i.o.}) = 1$.

## Main declarations

- `Papers.arxiv_2205_14996.ae_isCRecurrentAt_three_const_mul_log`: $3$-recurrence of
  `logWalkSeq c`.
- `Papers.arxiv_2205_14996.ae_isCRecurrentAt_const_mul_log`: Theorem 6 (`th:contlog`) on
  `logWalkSeq c`.
- `Papers.arxiv_2205_14996.ae_isCRecurrentAt_const_mul_log_succ`: Theorem 6 (`th:contlog`) on the
  exact 0-based sequence `i ↦ c * Real.log ((i + 1 : ℕ) : ℝ)`.
- `Papers.arxiv_2205_14996.ae_isCRecurrentAt_log_base_succ`: Theorem 6 (`th:contlog`) for
  base-$\gamma$ logarithmic step sizes `i ↦ Real.log ((i + 1 : ℕ) : ℝ) / Real.log γ` ($\gamma > 1$).

## Source correspondence

- `main.tex` (`arXiv:2205.14996`):
  - Abstract & Section 4: `ae_isCRecurrentAt_three_const_mul_log`,
    `ae_isCRecurrentAt_const_mul_log`, `ae_isCRecurrentAt_const_mul_log_succ`,
    `ae_isCRecurrentAt_log_base_succ`.

## Formalization Notes

None.
-/

@[expose] public section
open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2205_14996

/-! ### Good Target Tuples & Two-Sided Crossing Lower Bound -/
section GoodTargetsSection
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma prob_logGoodTargets_inter_one_side {P : Measure Ω} {X Y : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (hY : IsRademacherSeq Y P) {c : ℝ} (hc : 0 < c)
    {k₁ b₁ b₃ L_a N_clt1 N_clt2 : ℕ} {c₂ c₃ : ℝ}
    (hc₂_pos : 0 < c₂) (hc₃_pos : 0 < c₃)
    (hk20 : 20 ≤ k₁) (hLa_ge_N1 : N_clt1 ≤ L_a) (hk_N2 : N_clt2 ≤ k₁)
    (hb3_eq : b₃ = logThresholdIdx c k₁) (hb3_big : 8 * c * (k₁ : ℝ) ^ 4 ≤ (b₃ : ℝ))
    (hb4_ge : b₃ + L_a + k₁ ^ 2 + 1 ≤ logThresholdIdx c (k₁ + 1))
    (hLa_half : ((Real.exp (1 / c) - 1) / 2) * (b₃ : ℝ) ≤ (L_a : ℝ))
    (h_clt1 : ∀ m L, N_clt1 ≤ L →
      c₂ ≤ P.real {ω | ∃ d ∈ Finset.Icc 1 L,
        (5 / Real.sqrt (Real.exp (1 / c) - 1)) * Real.sqrt L ≤ srwWalk X m d ω})
    (h_clt2 : ∀ m L, N_clt2 ≤ L →
      c₃ ≤ P.real {ω | ∃ d ∈ Finset.Icc 1 L, 1 * Real.sqrt L ≤ srwWalk X m d ω})
    {S₁ S₂ S₄ : Finset ℕ}
    (hS₁ : S₁ = Finset.range b₁)
    (hS₄ : S₄ = Finset.Ico b₃ (b₃ + L_a + k₁ ^ 2 + 1))
    (hdisj12_4 : Disjoint (S₁ ∪ S₂) S₄)
    {U : Set Ω}
    (hU_meas12 : MeasurableSet[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (Y i) inferInstance] U)
    (hU_bounds : ∀ ω ∈ U,
      0 ≤ aWalk (logWalkSeq c) Y b₁ ω + ∑ i ∈ S₂, logWalkSeq c i * Y i ω ∧
      aWalk (logWalkSeq c) Y b₁ ω + ∑ i ∈ S₂, logWalkSeq c i * Y i ω <
        3 * (k₁ : ℝ) * Real.sqrt b₃) :
    (c₂ * min c₃ (1 / 5)) * P.real U ≤ P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y ∩ U) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let a := logWalkSeq c
  let K_tgt := k₁ - 1
  let p_min := min c₃ (1 / 5)
  let γ1 := Real.exp (1 / c)
  have hγ1_gt1 : 1 < γ1 := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hc)
  have hγ1_sub_pos : 0 < γ1 - 1 := by linarith
  let C_s : ℝ := 5 / Real.sqrt (γ1 - 1)
  have hCs_pos : 0 < C_s := by dsimp [C_s]; positivity
  have h_a_on_S4 : ∀ i ∈ S₄, (k₁ : ℝ) ≤ a i ∧ a i ≤ (k₁ : ℝ) + 1 := by
    intro i hi
    rw [hS₄, Finset.mem_Ico] at hi
    have hi2 : 2 ≤ i := by
      have : 1 < b₃ := by
        rw [hb3_eq]; exact Nat.lt_ceil.mpr (by simpa using Real.one_lt_exp_iff.mpr (by positivity))
      omega
    exact ⟨le_logWalkSeq_of_ge_threshold hc k₁ i hi2 (hb3_eq ▸ hi.1),
      by simpa using logWalkSeq_le_of_lt_threshold hc (k₁ + 1) i (by omega)⟩
  let S₁Y : Ω → ℝ := aWalk a Y b₁
  let S₂Y : Ω → ℝ := fun ω ↦ ∑ i ∈ S₂, a i * Y i ω
  have hS_w12Y_meas :
      Measurable[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (Y i) inferInstance]
        (fun ω ↦ S₁Y ω + S₂Y ω) := by
    dsimp [S₁Y, aWalk_def]
    refine (measurable_sum_finset_iSup a (Finset.range b₁) (S₁ ∪ S₂) ?_).add
      (measurable_sum_finset_iSup a S₂ (S₁ ∪ S₂) Finset.subset_union_right)
    rw [← hS₁]; exact Finset.subset_union_left
  let CrossY : ℕ → Set Ω := fun t ↦
    U ∩
    (⋂ s ∈ Finset.Icc 1 (t - 1),
      {ω | 0 < S₁Y ω + S₂Y ω + (aWalk a Y (b₃ + s) ω - aWalk a Y b₃ ω)}) ∩
    {ω | S₁Y ω + S₂Y ω + (aWalk a Y (b₃ + t) ω - aWalk a Y b₃ ω) ≤ 0}
  have hCross_meas : ∀ t ∈ Finset.Icc 1 L_a,
      MeasurableSet[⨆ i ∈ S₁ ∪ S₂ ∪ Finset.Ico b₃ (b₃ + t),
        MeasurableSpace.comap (Y i) inferInstance] (CrossY t) := by
    intro t ht
    obtain ⟨ht1, htLa⟩ := Finset.mem_Icc.mp ht
    let S_pref := S₁ ∪ S₂ ∪ Finset.Ico b₃ (b₃ + t)
    have hU_p : MeasurableSet[⨆ i ∈ S_pref, MeasurableSpace.comap (Y i) inferInstance] U :=
      (biSup_mono (f := fun i ↦ MeasurableSpace.comap (Y i) inferInstance)
        fun i hi ↦ Finset.mem_union_left _ hi) _ hU_meas12
    have hS_w12_p : Measurable[⨆ i ∈ S_pref, MeasurableSpace.comap (Y i) inferInstance]
        (fun ω ↦ S₁Y ω + S₂Y ω) :=
      hS_w12Y_meas.mono
        (biSup_mono (f := fun i ↦ MeasurableSpace.comap (Y i) inferInstance)
          fun i hi ↦ Finset.mem_union_left _ hi) le_rfl
    have h_inc_s : ∀ s ≤ t,
        Measurable[⨆ i ∈ S_pref, MeasurableSpace.comap (Y i) inferInstance]
          (fun ω ↦ aWalk a Y (b₃ + s) ω - aWalk a Y b₃ ω) := by
      intro s hs
      have heq_fn : (fun ω ↦ aWalk a Y (b₃ + s) ω - aWalk a Y b₃ ω) =
          fun ω ↦ ∑ i ∈ Finset.Ico b₃ (b₃ + s), a i * Y i ω := by
        ext ω; dsimp [aWalk_def]
        rw [← Finset.sum_range_add_sum_Ico (fun i ↦ a i * Y i ω) le_self_add]; ring
      rw [heq_fn]
      refine measurable_sum_finset_iSup a (Finset.Ico b₃ (b₃ + s)) S_pref ?_
      intro i hi; rw [Finset.mem_Ico] at hi
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hi.1, by omega⟩)
    refine (hU_p.inter (MeasurableSet.biInter (Finset.Icc 1 (t - 1)).countable_toSet
      fun s hs ↦ measurableSet_lt measurable_const
        (hS_w12_p.add (h_inc_s s
          (by have := (Finset.mem_Icc.mp (Finset.mem_def.mpr hs)).2; omega))))).inter ?_
    exact measurableSet_le (hS_w12_p.add (h_inc_s t le_rfl)) measurable_const
  have hCross_meas_amb : ∀ t ∈ Finset.Icc 1 L_a, MeasurableSet (CrossY t) :=
    fun t ht ↦ (iSup₂_le fun i _ ↦ (hY.1 i).comap_le) _ (hCross_meas t ht)
  have hCross_disj : (Finset.Icc 1 L_a : Set ℕ).PairwiseDisjoint CrossY := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < S₁Y ω + S₂Y ω + (aWalk a Y (b₃ + t₁) ω - aWalk a Y b₃ ω) :=
        Set.mem_iInter₂.mp h2.1.2 t₁
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht₁).1, by omega⟩)
      have hle : S₁Y ω + S₂Y ω + (aWalk a Y (b₃ + t₁) ω - aWalk a Y b₃ ω) ≤ 0 := h1.2
      linarith
    · have hpos : 0 < S₁Y ω + S₂Y ω + (aWalk a Y (b₃ + t₂) ω - aWalk a Y b₃ ω) :=
        Set.mem_iInter₂.mp h1.1.2 t₂
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht₂).1, by omega⟩)
      have hle : S₁Y ω + S₂Y ω + (aWalk a Y (b₃ + t₂) ω - aWalk a Y b₃ ω) ≤ 0 := h2.2
      linarith
  let DownY : Set Ω :=
    {ω | ∃ d ∈ Finset.Icc 1 L_a, C_s * Real.sqrt L_a ≤ srwWalk (fun i η ↦ -Y i η) b₃ d ω}
  have hDownY_prob : c₂ ≤ P.real DownY := by
    rw [prob_srwWalk_exists_ge_eq hX hY.neg b₃ b₃ L_a (C_s * Real.sqrt L_a)]
    exact h_clt1 b₃ L_a hLa_ge_N1
  have hDownY_meas4 :
      MeasurableSet[⨆ i ∈ S₄, MeasurableSpace.comap (Y i) inferInstance] DownY := by
    have heq : DownY = ⋃ d ∈ Finset.Icc 1 L_a,
        {ω | C_s * Real.sqrt L_a ≤ srwWalk (fun i η ↦ -Y i η) b₃ d ω} := by
      ext ω; simp [DownY]
    rw [heq]
    refine MeasurableSet.biUnion (Finset.Icc 1 L_a).countable_toSet fun d hd ↦ ?_
    have hdLa : d ≤ L_a := (Finset.mem_Icc.mp hd).2
    refine measurableSet_le measurable_const ?_
    refine Finset.measurable_sum (Finset.range d) fun l hl ↦ ?_
    have hlS₄ : b₃ + l ∈ S₄ := by
      rw [hS₄, Finset.mem_Ico]
      rw [Finset.mem_range] at hl
      exact ⟨le_self_add, by omega⟩
    exact ((comap_measurable (Y (b₃ + l))).mono
      (le_biSup (fun r ↦ MeasurableSpace.comap (Y r) inferInstance) hlS₄) le_rfl).neg
  have h_ae_absY : ∀ᵐ ω ∂P, ∀ i ∈ S₁ ∪ S₂ ∪ S₄, |Y i ω| = 1 :=
    (ae_ball_iff (S₁ ∪ S₂ ∪ S₄).countable_toSet).mpr fun i _ ↦ hY.ae_abs_eq_one i
  have hUD_sub : ∀ᵐ ω ∂P, ω ∈ DownY ∩ U → ω ∈ ⋃ t ∈ Finset.Icc 1 L_a, CrossY t := by
    filter_upwards [h_ae_absY] with ω habs ⟨hDown, hU⟩
    obtain ⟨hU_lo, hU_hi⟩ := hU_bounds ω hU
    obtain ⟨d, hdIcc, hd_ge⟩ := hDown
    obtain ⟨hd1, hdLa⟩ := Finset.mem_Icc.mp hdIcc
    have hb3_ge1 : (1 : ℝ) ≤ (b₃ : ℝ) := by
      have : 1 ≤ b₃ := by
        rw [hb3_eq]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
      exact_mod_cast this
    have hCs_sqrt : 3 * Real.sqrt b₃ + 1 / 2 ≤ C_s * Real.sqrt L_a := by
      have h1 : (49 / 4 : ℝ) * (b₃ : ℝ) ≤ (25 / (γ1 - 1)) * (L_a : ℝ) := by
        have h2 : (25 / (γ1 - 1)) * (((γ1 - 1) / 2) * (b₃ : ℝ)) = (25 / 2 : ℝ) * (b₃ : ℝ) := by
          field_simp
        have h3 : (25 / (γ1 - 1)) * (((γ1 - 1) / 2) * (b₃ : ℝ)) ≤
            (25 / (γ1 - 1)) * (L_a : ℝ) :=
          mul_le_mul_of_nonneg_left hLa_half (by positivity)
        linarith [show (0 : ℝ) ≤ (b₃ : ℝ) from Nat.cast_nonneg b₃]
      have hsq : ((7 / 2 : ℝ) * Real.sqrt b₃) ^ 2 ≤ (C_s * Real.sqrt L_a) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]
        have hCs_sq : C_s ^ 2 = 25 / (γ1 - 1) := by
          dsimp [C_s]; rw [div_pow, Real.sq_sqrt hγ1_sub_pos.le]; norm_num
        rw [hCs_sq]; linarith
      have h72 : (7 / 2 : ℝ) * Real.sqrt b₃ ≤ C_s * Real.sqrt L_a := by
        nlinarith [show 0 ≤ (7 / 2 : ℝ) * Real.sqrt b₃ by positivity,
          show 0 ≤ C_s * Real.sqrt L_a by positivity]
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt b₃ := Real.one_le_sqrt.mpr hb3_ge1
      linarith
    have hpm_La : ∀ j < L_a, Y (b₃ + j) ω = 1 ∨ Y (b₃ + j) ω = -1 := fun j hj ↦
      eq_or_eq_neg_of_abs_eq (habs (b₃ + j) (Finset.mem_union_right _
        (by rw [hS₄, Finset.mem_Ico]; exact ⟨le_self_add, by omega⟩)))
    let Y_aux : ℕ → Ω → ℝ := fun i η ↦ if i < b₃ + L_a then Y i η else 1
    have hY_pm : ∀ j : ℕ, Y_aux (b₃ + j) ω = 1 ∨ Y_aux (b₃ + j) ω = -1 := by
      intro j; dsimp [Y_aux]; split_ifs with hj
      · exact hpm_La j (by omega)
      · exact Or.inl rfl
    have hb3_mem : b₃ ∈ S₄ := by rw [hS₄, Finset.mem_Ico]; exact ⟨le_rfl, by omega⟩
    have hab3_pos : 0 < a b₃ := by
      have h1 := (h_a_on_S4 b₃ hb3_mem).1
      have : (20 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk20
      linarith
    let A_start : ℝ := S₁Y ω + S₂Y ω + 1
    have hA_pos : 0 < A_start := by dsimp [A_start]; linarith
    have hceil_le : Nat.ceil (A_start / a b₃) ≤ Nat.ceil (C_s * Real.sqrt L_a) := by
      apply Nat.ceil_mono
      have ha_ge_k1 : (k₁ : ℝ) ≤ a b₃ := (h_a_on_S4 b₃ hb3_mem).1
      have hk1_ge20 : (20 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk20
      have hsplit_div : A_start / a b₃ = (S₁Y ω + S₂Y ω) / a b₃ + 1 / a b₃ := by
        dsimp [A_start]; rw [add_div]
      have h1 : (S₁Y ω + S₂Y ω) / a b₃ ≤ (3 * (k₁ : ℝ) * Real.sqrt b₃) / (k₁ : ℝ) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) ha_ge_k1
      have h2 : (3 * (k₁ : ℝ) * Real.sqrt b₃) / (k₁ : ℝ) = 3 * Real.sqrt b₃ := by
        have hk1_ne : (k₁ : ℝ) ≠ 0 := by positivity
        field_simp
      have h3 : 1 / a b₃ ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hsrw_hit : srwHittingLeNegTime Y_aux b₃ (Nat.ceil (C_s * Real.sqrt L_a)) ω ≤
        (d : WithTop ℕ) := by
      refine sInf_le ⟨d, rfl, ?_⟩
      have hsrw_eq : srwWalk Y_aux b₃ d ω = -srwWalk (fun i η ↦ -Y i η) b₃ d ω := by
        simp only [srwWalk_def, Finset.sum_neg_distrib, neg_neg]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        dsimp [Y_aux]; split_ifs with hlt
        · rfl
        · omega
      have hsrw_int : ∃ z : ℤ, srwWalk Y_aux b₃ d ω = (z : ℝ) := by
        generalize d = m
        induction m with
        | zero => exact ⟨0, by simp [srwWalk_def]⟩
        | succ m ihm =>
            obtain ⟨z, hz⟩ := ihm
            have hst : srwWalk Y_aux b₃ (m + 1) ω = srwWalk Y_aux b₃ m ω + Y_aux (b₃ + m) ω := by
              simp [srwWalk_def, Finset.sum_range_succ]
            rcases hY_pm m with h1 | hm1
            · exact ⟨z + 1, by rw [hst, hz, h1]; push_cast; ring⟩
            · exact ⟨z - 1, by rw [hst, hz, hm1]; push_cast; ring⟩
      obtain ⟨z, hz⟩ := hsrw_int
      have hz_le : (z : ℝ) ≤ -(C_s * Real.sqrt L_a) := by linarith [hd_ge, hsrw_eq, hz]
      have hz_nonpos : z ≤ 0 := by
        have : (z : ℝ) ≤ 0 := by linarith [show 0 ≤ C_s * Real.sqrt L_a by positivity]
        exact_mod_cast this
      have hcast : ((-z).toNat : ℝ) = -(z : ℝ) := by
        have : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (neg_nonneg.mpr hz_nonpos)
        exact_mod_cast this
      have hceil_z : Nat.ceil (C_s * Real.sqrt L_a) ≤ (-z).toNat :=
        Nat.ceil_le.mpr (by linarith)
      rw [hz]
      have hceil_r : (Nat.ceil (C_s * Real.sqrt L_a) : ℝ) ≤ ((-z).toNat : ℝ) :=
        Nat.cast_le.mpr hceil_z
      linarith
    have hsrw_mono : srwHittingLeNegTime Y_aux b₃ (Nat.ceil (A_start / a b₃)) ω ≤
        srwHittingLeNegTime Y_aux b₃ (Nat.ceil (C_s * Real.sqrt L_a)) ω := by
      refine le_sInf ?_
      rintro t ⟨N, rfl, hN⟩
      refine sInf_le ⟨N, rfl, le_trans hN ?_⟩
      have : (Nat.ceil (A_start / a b₃) : ℝ) ≤ (Nat.ceil (C_s * Real.sqrt L_a) : ℝ) :=
        Nat.cast_le.mpr hceil_le
      linarith
    have hcouple := hittingNonposTime_le_srwHittingLeNegTime (logWalkSeq_mono hc) hab3_pos
      hA_pos (X := Y_aux) (ω := ω) hY_pm
    have hhit_le_d : hittingNonposTime a b₃ A_start Y_aux ω ≤ (d : WithTop ℕ) :=
      le_trans hcouple (le_trans hsrw_mono hsrw_hit)
    have hex_t : ∃ t ≤ L_a, 1 ≤ t ∧
        S₁Y ω + S₂Y ω + (aWalk a Y (b₃ + t) ω - aWalk a Y b₃ ω) ≤ 0 := by
      by_contra hnone
      push Not at hnone
      have hlt_d : (d : WithTop ℕ) < hittingNonposTime a b₃ A_start Y_aux ω := by
        rw [lt_hittingNonposTime_iff]
        intro s hsd
        rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
        · simp [shiftedWalk_def, A_start]; linarith
        · have hs_gt := hnone s (le_trans hsd hdLa) hs_pos
          have hshift_eq : shiftedWalk a b₃ A_start Y_aux s ω =
              (S₁Y ω + S₂Y ω + (aWalk a Y (b₃ + s) ω - aWalk a Y b₃ ω)) + 1 := by
            dsimp [shiftedWalk_def, A_start, aWalk_def]
            rw [← Finset.sum_range_add_sum_Ico (fun i ↦ a i * Y i ω) le_self_add]
            have hsum_eq : ∑ j ∈ Finset.range s, a (b₃ + j) * Y_aux (b₃ + j) ω =
                ∑ i ∈ Finset.Ico b₃ (b₃ + s), a i * Y i ω := by
              refine Finset.sum_bij (fun j _ ↦ b₃ + j)
                (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
                (fun _ _ _ _ h ↦ by omega)
                (fun i hi ↦ ⟨i - b₃, by simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega,
                  by simp only [Finset.mem_Ico] at hi; omega⟩)
                (fun j hj ↦ ?_)
              rw [Finset.mem_range] at hj
              dsimp [Y_aux]; split_ifs with hlt
              · rfl
              · omega
            rw [hsum_eq]; ring
          rw [hshift_eq]; linarith
      exact not_lt_of_ge hhit_le_d hlt_d
    let t₀ : ℕ := Nat.find hex_t
    have ht₀_spec := Nat.find_spec hex_t
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨ht₀_spec.2.1, ht₀_spec.1⟩) ⟨⟨hU, ?_⟩, ht₀_spec.2.2⟩
    refine Set.mem_iInter₂.mpr fun s hs ↦ ?_
    obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
    by_contra hle
    exact Nat.find_min hex_t (by omega : s < t₀) ⟨by omega, hs1, not_lt.mp hle⟩
  have h_each_t : ∀ t ∈ Finset.Icc 1 L_a,
      p_min * P.real (CrossY t) ≤ P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y ∩ CrossY t) := by
    intro t ht
    obtain ⟨ht1, htLa⟩ := Finset.mem_Icc.mp ht
    let Up_t : Set Ω := {ω | ∃ d ∈ Finset.Icc 1 (k₁ ^ 2), ((k₁ : ℝ)) ≤ srwWalk Y (b₃ + t) d ω}
    have hUp_meas :
        MeasurableSet[⨆ i ∈ Finset.Ico (b₃ + t) (b₃ + t + k₁ ^ 2),
          MeasurableSpace.comap (Y i) inferInstance] Up_t := by
      have heq : Up_t = ⋃ d ∈ Finset.Icc 1 (k₁ ^ 2),
          {ω | ((k₁ : ℝ)) ≤ srwWalk Y (b₃ + t) d ω} := by
        ext ω; simp [Up_t]
      rw [heq]
      refine MeasurableSet.biUnion (Finset.Icc 1 (k₁ ^ 2)).countable_toSet fun d hd ↦ ?_
      have hdk : d ≤ k₁ ^ 2 := (Finset.mem_Icc.mp hd).2
      refine measurableSet_le measurable_const ?_
      refine Finset.measurable_sum (Finset.range d) fun l hl ↦ ?_
      have hl_mem : b₃ + t + l ∈ Finset.Ico (b₃ + t) (b₃ + t + k₁ ^ 2) :=
        Finset.mem_Ico.mpr ⟨le_self_add, by rw [Finset.mem_range] at hl; omega⟩
      exact (comap_measurable (Y (b₃ + t + l))).mono
        (le_biSup (fun r ↦ MeasurableSpace.comap (Y r) inferInstance) hl_mem) le_rfl
    have hdisj_t : Disjoint (S₁ ∪ S₂ ∪ Finset.Ico b₃ (b₃ + t))
        (Finset.Ico (b₃ + t) (b₃ + t + k₁ ^ 2)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_union, Finset.mem_Ico] at hi1 hi2
      rcases hi1 with hi12 | hi3
      · have hnot4 : i ∉ S₄ := Finset.disjoint_left.mp hdisj12_4 (Finset.mem_union.mpr hi12)
        rw [hS₄, Finset.mem_Ico] at hnot4; omega
      · omega
    have hind_t := (Indep_iff _ _ P).mp
      (indep_finset_iSup_rademacher hY hdisj_t) (CrossY t) Up_t (hCross_meas t ht) hUp_meas
    have hUp_prob : p_min ≤ P.real Up_t := by
      have hk1_cast : ((k₁ : ℝ)) = 1 * Real.sqrt (k₁ ^ 2 : ℕ) := by
        push_cast; rw [one_mul, Real.sqrt_sq (Nat.cast_nonneg k₁)]
      have hUp_eq : Up_t =
          {ω | ∃ d ∈ Finset.Icc 1 (k₁ ^ 2),
            1 * Real.sqrt (k₁ ^ 2 : ℕ) ≤ srwWalk Y (b₃ + t) d ω} := by
        ext ω; simp only [Up_t, Set.mem_ofPred_eq]; rw [hk1_cast]
      rw [hUp_eq, prob_srwWalk_exists_ge_eq hX hY (b₃ + t) (b₃ + t) (k₁ ^ 2)
        (1 * Real.sqrt (k₁ ^ 2 : ℕ))]
      exact le_trans (min_le_left _ _)
        (h_clt2 (b₃ + t) (k₁ ^ 2) (le_trans hk_N2 (Nat.le_self_pow (by norm_num) k₁)))
    have hsub_t : ∀ᵐ ω ∂P,
        ω ∈ Up_t ∩ CrossY t → ω ∈ logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y ∩ CrossY t := by
      filter_upwards [h_ae_absY] with ω habs ⟨hUp, hCr⟩
      refine ⟨?_, hCr⟩
      have hpm_k2 : ∀ r < k₁ ^ 2, Y (b₃ + t + r) ω = 1 ∨ Y (b₃ + t + r) ω = -1 := fun r hr ↦
        eq_or_eq_neg_of_abs_eq (habs (b₃ + t + r) (Finset.mem_union_right _
          (by rw [hS₄, Finset.mem_Ico]; exact ⟨by omega, by omega⟩)))
      obtain ⟨g, hg_rng, hg_mono, hg_eq⟩ := srwWalk_upward_targets hpm_k2 hUp
      let b₀ : ℝ := S₁Y ω + S₂Y ω + (aWalk a Y (b₃ + t) ω - aWalk a Y b₃ ω)
      have hb₀_le0 : b₀ ≤ 0 := hCr.2
      have hb3_mem : b₃ ∈ S₄ := by rw [hS₄, Finset.mem_Ico]; exact ⟨le_rfl, by omega⟩
      have hb₀_ge : -((k₁ : ℝ) + 1) ≤ b₀ := by
        rcases eq_or_lt_of_le ht1 with rfl | ht_gt1
        · have hstep1 : aWalk a Y (b₃ + 1) ω - aWalk a Y b₃ ω = a b₃ * Y b₃ ω := by
            simp [aWalk_succ]
          have hab3 := (h_a_on_S4 b₃ hb3_mem).2
          have hyb3 : |Y b₃ ω| = 1 := habs b₃ (Finset.mem_union_right _ hb3_mem)
          have hprod_le : |a b₃ * Y b₃ ω| ≤ (k₁ : ℝ) + 1 := by
            rw [abs_mul, hyb3, mul_one, abs_of_nonneg (logWalkSeq_nonneg hc b₃)]
            exact hab3
          have h1 := (abs_le.mp hprod_le).1
          have h2 := (hU_bounds ω hCr.1.1).1
          dsimp [b₀]; linarith
        · have hprev_pos : 0 < S₁Y ω + S₂Y ω + (aWalk a Y (b₃ + (t - 1)) ω - aWalk a Y b₃ ω) :=
            Set.mem_iInter₂.mp hCr.1.2 (t - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          have hstep_t : aWalk a Y (b₃ + t) ω - aWalk a Y (b₃ + (t - 1)) ω =
              a (b₃ + (t - 1)) * Y (b₃ + (t - 1)) ω := by
            have : (b₃ + (t - 1)) + 1 = b₃ + t := by omega
            conv_lhs => rw [← this, aWalk_succ]
            ring
          have hmem_t : b₃ + (t - 1) ∈ S₄ := by
            rw [hS₄, Finset.mem_Ico]; exact ⟨le_self_add, by omega⟩
          have hab_t := (h_a_on_S4 (b₃ + (t - 1)) hmem_t).2
          have hy_t : |Y (b₃ + (t - 1)) ω| = 1 :=
            habs (b₃ + (t - 1)) (Finset.mem_union_right _ hmem_t)
          have hprod_le : |a (b₃ + (t - 1)) * Y (b₃ + (t - 1)) ω| ≤ (k₁ : ℝ) + 1 := by
            rw [abs_mul, hy_t, mul_one, abs_of_nonneg (logWalkSeq_nonneg hc _)]
            exact hab_t
          have h1 := (abs_le.mp hprod_le).1
          dsimp [b₀]; linarith
      let j : Fin K_tgt → ℕ := fun ℓ ↦ if ℓ.1 = 0 then b₃ + t else b₃ + t + g (ℓ.1 - 1)
      have hjS : ∀ ℓ : Fin K_tgt, j ℓ ∈ S₄ := by
        intro ℓ; dsimp [j]; rw [hS₄, Finset.mem_Ico]; split_ifs
        · exact ⟨le_self_add, by omega⟩
        · have := hg_rng (ℓ.1 - 1) (by dsimp [K_tgt] at ℓ; omega)
          exact ⟨by omega, by omega⟩
      have hj_mono : StrictMono j := by
        intro ℓ₁ ℓ₂ hlt
        dsimp [j]; split_ifs with h1 h2 h2
        · omega
        · have := (hg_rng (ℓ₂.1 - 1) (by dsimp [K_tgt] at ℓ₂; omega)).1; omega
        · omega
        · have := hg_mono (ℓ₁.1 - 1) (by dsimp [K_tgt] at ℓ₁; omega)
            (ℓ₂.1 - 1) (by dsimp [K_tgt] at ℓ₂; omega) (by omega)
          omega
      have hval_approx : ∀ ℓ : Fin K_tgt,
          |(aWalk a Y b₁ ω + ∑ i ∈ S₂, a i * Y i ω +
            (aWalk a Y (j ℓ) ω - aWalk a Y b₃ ω)) -
            (b₀ + a (b₃ + t) * (ℓ.1 : ℝ))| ≤ 1 / 8 := by
        intro ℓ
        dsimp [j]; split_ifs with h0
        · simp [b₀, S₁Y, S₂Y, h0]
        · have hℓ_lt : ℓ.1 - 1 < k₁ := by have := ℓ.2; dsimp [K_tgt] at this; omega
          have hgrng := hg_rng (ℓ.1 - 1) hℓ_lt
          have hgeq := hg_eq (ℓ.1 - 1) hℓ_lt
          have hsplit : aWalk a Y (b₃ + t + g (ℓ.1 - 1)) ω - aWalk a Y b₃ ω =
              (aWalk a Y (b₃ + t) ω - aWalk a Y b₃ ω) +
                ∑ r ∈ Finset.range (g (ℓ.1 - 1)), a (b₃ + t + r) * Y (b₃ + t + r) ω := by
            dsimp [aWalk_def]
            rw [← Finset.sum_range_add_sum_Ico (fun i ↦ a i * Y i ω)
              (le_self_add : b₃ + t ≤ b₃ + t + g (ℓ.1 - 1))]
            have hbij : ∑ i ∈ Finset.Ico (b₃ + t) (b₃ + t + g (ℓ.1 - 1)), a i * Y i ω =
                ∑ r ∈ Finset.range (g (ℓ.1 - 1)), a (b₃ + t + r) * Y (b₃ + t + r) ω := by
              refine Finset.sum_bij (fun i _ ↦ i - (b₃ + t))
                (fun i hi ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
                (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
                (fun r hr ↦ ⟨b₃ + t + r,
                  by simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega, by omega⟩)
                (fun i hi ↦ by
                  simp only [Finset.mem_Ico] at hi
                  simp only [show b₃ + t + (i - (b₃ + t)) = i by omega])
            rw [hbij]; ring
          have hℓ_cast : (ℓ.1 : ℝ) = ((ℓ.1 - 1 + 1 : ℕ) : ℝ) := by
            have : ℓ.1 - 1 + 1 = ℓ.1 := by omega
            rw [this]
          have h_err : (aWalk a Y b₁ ω + ∑ i ∈ S₂, a i * Y i ω +
              (aWalk a Y (b₃ + t + g (ℓ.1 - 1)) ω - aWalk a Y b₃ ω)) -
              (b₀ + a (b₃ + t) * (ℓ.1 : ℝ)) =
              ∑ r ∈ Finset.range (g (ℓ.1 - 1)),
                (a (b₃ + t + r) - a (b₃ + t)) * Y (b₃ + t + r) ω := by
            rw [hsplit, hℓ_cast, ← hgeq]
            dsimp [b₀, S₁Y, S₂Y, srwWalk_def]
            rw [Finset.mul_sum]
            have hcancel : (aWalk a Y b₁ ω + ∑ i ∈ S₂, a i * Y i ω +
                (aWalk a Y (b₃ + t) ω - aWalk a Y b₃ ω +
                  ∑ r ∈ Finset.range (g (ℓ.1 - 1)), a (b₃ + t + r) * Y (b₃ + t + r) ω)) -
                (aWalk a Y b₁ ω + ∑ i ∈ S₂, a i * Y i ω + (aWalk a Y (b₃ + t) ω - aWalk a Y b₃ ω) +
                  ∑ i ∈ Finset.range (g (ℓ.1 - 1)), a (b₃ + t) * Y (b₃ + t + i) ω) =
                ∑ r ∈ Finset.range (g (ℓ.1 - 1)),
                  (a (b₃ + t + r) * Y (b₃ + t + r) ω - a (b₃ + t) * Y (b₃ + t + r) ω) := by
              rw [Finset.sum_sub_distrib]; ring
            rw [hcancel]
            have hsub_sum : ∀ x ∈ Finset.range (g (ℓ.1 - 1)),
                a (b₃ + t + x) * Y (b₃ + t + x) ω - a (b₃ + t) * Y (b₃ + t + x) ω =
                  (a (b₃ + t + x) - a (b₃ + t)) * Y (b₃ + t + x) ω := fun _ _ ↦ by ring
            rw [Finset.sum_congr rfl hsub_sum]
          rw [h_err]
          calc |∑ r ∈ Finset.range (g (ℓ.1 - 1)),
                  (a (b₃ + t + r) - a (b₃ + t)) * Y (b₃ + t + r) ω|
              ≤ ∑ r ∈ Finset.range (g (ℓ.1 - 1)),
                  |(a (b₃ + t + r) - a (b₃ + t)) * Y (b₃ + t + r) ω| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _r ∈ Finset.range (g (ℓ.1 - 1)), 1 / (8 * (k₁ : ℝ) ^ 2) := by
                refine Finset.sum_le_sum fun r hr ↦ ?_
                rw [Finset.mem_range] at hr
                have hyr := hpm_k2 r (lt_of_lt_of_le hr hgrng.2)
                have habs_yr : |Y (b₃ + t + r) ω| = 1 := by
                  rcases hyr with h1 | hm1
                  · simp [h1]
                  · simp [hm1]
                rw [abs_mul, habs_yr, mul_one]
                exact logWalkSeq_diff_le_on_block hc hb3_big (by omega) le_self_add le_self_add
                  (by omega)
            _ = (g (ℓ.1 - 1) : ℝ) * (1 / (8 * (k₁ : ℝ) ^ 2)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (k₁ : ℝ) ^ 2 * (1 / (8 * (k₁ : ℝ) ^ 2)) := by
                have hg_r : (g (ℓ.1 - 1) : ℝ) ≤ (k₁ : ℝ) ^ 2 := by exact_mod_cast hgrng.2
                exact mul_le_mul_of_nonneg_right hg_r (by positivity)
            _ = 1 / 8 := by
                have hk1_ne : (k₁ : ℝ) ≠ 0 := by positivity
                field_simp
      have ha_bt := h_a_on_S4 (b₃ + t) (by rw [hS₄, Finset.mem_Ico]; exact ⟨le_self_add, by omega⟩)
      have hk₁_r : (20 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk20
      refine ⟨fun ℓ ↦ ⟨j ℓ, hjS ℓ⟩, hj_mono, ?_, ?_⟩
      · intro ℓ
        have happrox := abs_le.mp (hval_approx ℓ)
        have hℓ_le : (ℓ.1 : ℝ) ≤ (k₁ : ℝ) - 2 := by
          have hℓ_isLt : ℓ.1 < k₁ - 1 := ℓ.2
          have : ℓ.1 ≤ k₁ - 2 := by omega
          have hcast : ((k₁ - 2 : ℕ) : ℝ) = (k₁ : ℝ) - 2 := Nat.cast_sub (by omega)
          rw [← hcast]; exact Nat.cast_le.mpr this
        have hℓ_nonneg : (0 : ℝ) ≤ (ℓ.1 : ℝ) := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> nlinarith
      · intro ℓ₁ ℓ₂ hlt
        have ha1 := abs_le.mp (hval_approx ℓ₁)
        have ha2 := abs_le.mp (hval_approx ℓ₂)
        have hℓ_diff : (1 : ℝ) ≤ (ℓ₂.1 : ℝ) - (ℓ₁.1 : ℝ) := by
          have : ℓ₁.1 + 1 ≤ ℓ₂.1 := hlt
          have : ((ℓ₁.1 + 1 : ℕ) : ℝ) ≤ (ℓ₂.1 : ℝ) := Nat.cast_le.mpr this
          push_cast at this; linarith
        exact le_trans (by nlinarith) (le_abs_self _)
    calc p_min * P.real (CrossY t)
        ≤ P.real Up_t * P.real (CrossY t) :=
          mul_le_mul_of_nonneg_right hUp_prob measureReal_nonneg
      _ = P.real (Up_t ∩ CrossY t) := by
          calc P.real Up_t * P.real (CrossY t)
              = (P Up_t).toReal * (P (CrossY t)).toReal := rfl
            _ = (P (CrossY t) * P Up_t).toReal := by rw [ENNReal.toReal_mul, mul_comm]
            _ = P.real (Up_t ∩ CrossY t) := by rw [Set.inter_comm, ← hind_t]; rfl
      _ ≤ P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y ∩ CrossY t) :=
          ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_t)
  have hU_le_sum : P.real U ≤ (∑ t ∈ Finset.Icc 1 L_a, P.real (CrossY t)) / c₂ := by
    calc P.real U
        ≤ P.real (DownY ∩ U) / c₂ := by
          have hreal : P.real (DownY ∩ U) = P.real DownY * P.real U := by
            have hind := (Indep_iff _ _ P).mp
              (indep_finset_iSup_rademacher hY hdisj12_4) U DownY hU_meas12 hDownY_meas4
            calc P.real (DownY ∩ U)
                = (P (U ∩ DownY)).toReal := by rw [Set.inter_comm]; rfl
              _ = (P U * P DownY).toReal := by rw [hind]
              _ = P.real DownY * P.real U := by rw [ENNReal.toReal_mul, mul_comm]; rfl
          rw [hreal, le_div_iff₀ hc₂_pos, mul_comm]
          exact mul_le_mul_of_nonneg_right hDownY_prob measureReal_nonneg
      _ ≤ P.real (⋃ t ∈ Finset.Icc 1 L_a, CrossY t) / c₂ :=
          div_le_div_of_nonneg_right
            (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hUD_sub)) hc₂_pos.le
      _ = (∑ t ∈ Finset.Icc 1 L_a, P.real (CrossY t)) / c₂ := by
          rw [measureReal_biUnion_finset hCross_disj (fun t ht ↦ hCross_meas_amb t ht)
            (fun _ _ ↦ measure_ne_top P _)]
  have h_scaled : (c₂ * p_min) * P.real U ≤
      p_min * ∑ t ∈ Finset.Icc 1 L_a, P.real (CrossY t) := by
    have h1 := (le_div_iff₀ hc₂_pos).mp hU_le_sum
    have hp_nonneg : 0 ≤ p_min := le_min hc₃_pos.le (by norm_num); nlinarith
  have hdisj_GC : (Finset.Icc 1 L_a : Set ℕ).PairwiseDisjoint
      fun t ↦ logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y ∩ CrossY t := fun _ ht₁ _ ht₂ hne ↦
    (hCross_disj ht₁ ht₂ hne).mono Set.inter_subset_right Set.inter_subset_right
  have hsub_GU : (⋃ t ∈ Finset.Icc 1 L_a, logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y ∩ CrossY t) ⊆
      logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y ∩ U := by
    intro ω hω; simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω
    obtain ⟨t, _, hG_ω, hCr_ω⟩ := hω; exact ⟨hG_ω, hCr_ω.1.1⟩
  have hGood_meas_Y : MeasurableSet (logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y) :=
    (iSup₂_le fun i _ ↦ (hY.1 i).comap_le) _ (measurableSet_logGoodTargets c k₁ hS₁ hS₄ Y)
  calc (c₂ * p_min) * P.real U ≤ p_min * ∑ t ∈ Finset.Icc 1 L_a, P.real (CrossY t) := h_scaled
    _ = ∑ t ∈ Finset.Icc 1 L_a, p_min * P.real (CrossY t) := Finset.mul_sum _ _ _
    _ ≤ ∑ t ∈ Finset.Icc 1 L_a, P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y ∩ CrossY t) :=
        Finset.sum_le_sum h_each_t
    _ = P.real (⋃ t ∈ Finset.Icc 1 L_a, logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y ∩ CrossY t) :=
        (measureReal_biUnion_finset hdisj_GC
          (fun t ht ↦ hGood_meas_Y.inter (hCross_meas_amb t ht))
          (fun _ _ ↦ measure_ne_top P _)).symm
    _ ≤ P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y ∩ U) :=
        measureReal_mono hsub_GU (measure_ne_top P _)

private lemma prob_logGoodTargets_inter_both_sides {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {c : ℝ} (hc : 0 < c) {k₁ b₁ b₃ L_a N_clt1 N_clt2 : ℕ}
    {c₂ c₃ : ℝ} (hc₂_pos : 0 < c₂) (hc₃_pos : 0 < c₃)
    (hk20 : 20 ≤ k₁) (hLa_ge_N1 : N_clt1 ≤ L_a) (hk_N2 : N_clt2 ≤ k₁)
    (hb3_eq : b₃ = logThresholdIdx c k₁) (hb3_big : 8 * c * (k₁ : ℝ) ^ 4 ≤ (b₃ : ℝ))
    (hb4_ge : b₃ + L_a + k₁ ^ 2 + 1 ≤ logThresholdIdx c (k₁ + 1))
    (hLa_half : ((Real.exp (1 / c) - 1) / 2) * (b₃ : ℝ) ≤ (L_a : ℝ))
    (h_clt1 : ∀ m L, N_clt1 ≤ L →
      c₂ ≤ P.real {ω | ∃ d ∈ Finset.Icc 1 L,
        (5 / Real.sqrt (Real.exp (1 / c) - 1)) * Real.sqrt L ≤ srwWalk X m d ω})
    (h_clt2 : ∀ m L, N_clt2 ≤ L →
      c₃ ≤ P.real {ω | ∃ d ∈ Finset.Icc 1 L, 1 * Real.sqrt L ≤ srwWalk X m d ω})
    {S₁ S₂ S₄ : Finset ℕ} (hS₁ : S₁ = Finset.range b₁)
    (hS₄ : S₄ = Finset.Ico b₃ (b₃ + L_a + k₁ ^ 2 + 1)) (hdisj12_4 : Disjoint (S₁ ∪ S₂) S₄)
    {F₂ G : Set Ω}
    (hF₂G_meas12 :
      MeasurableSet[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance] (F₂ ∩ G))
    (hFG_bounds : ∀ ω ∈ F₂ ∩ G,
      |aWalk (logWalkSeq c) X b₁ ω + ∑ i ∈ S₂, logWalkSeq c i * X i ω| <
        3 * (k₁ : ℝ) * Real.sqrt b₃) :
    (c₂ * min c₃ (1 / 5)) * P.real (F₂ ∩ G) ≤
      P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ (F₂ ∩ G)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let a := logWalkSeq c; let p_min := min c₃ (1 / 5)
  let S₁w : Ω → ℝ := aWalk a X b₁; let S₂w : Ω → ℝ := fun ω ↦ ∑ i ∈ S₂, a i * X i ω
  have hS_w12_meas12 :
      Measurable[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance]
        (fun ω ↦ S₁w ω + S₂w ω) := by
    dsimp [S₁w, aWalk_def]
    refine (measurable_sum_finset_iSup a (Finset.range b₁) (S₁ ∪ S₂) ?_).add
      (measurable_sum_finset_iSup a S₂ (S₁ ∪ S₂) Finset.subset_union_right)
    rw [← hS₁]; exact Finset.subset_union_left
  let U_pos : Set Ω := (F₂ ∩ G) ∩ {ω | 0 ≤ S₁w ω + S₂w ω}
  let U_neg : Set Ω := (F₂ ∩ G) ∩ {ω | S₁w ω + S₂w ω < 0}
  have hU_pos_meas12 :
      MeasurableSet[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance] U_pos :=
    hF₂G_meas12.inter (measurableSet_le measurable_const hS_w12_meas12)
  have hU_neg_meas12 :
      MeasurableSet[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance] U_neg :=
    hF₂G_meas12.inter (measurableSet_lt hS_w12_meas12 measurable_const)
  have hU_neg_meas : MeasurableSet U_neg :=
    (iSup₂_le fun i _ ↦ (hX.1 i).comap_le) _ hU_neg_meas12
  have hGood_meas : MeasurableSet (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X) :=
    (iSup₂_le fun i _ ↦ (hX.1 i).comap_le) _ (measurableSet_logGoodTargets c k₁ hS₁ hS₄ X)
  have hU_disj : Disjoint U_pos U_neg := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    simp only [U_pos, U_neg, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
    linarith only [h1.2, h2.2]
  have hU_union : U_pos ∪ U_neg = F₂ ∩ G := by
    ext ω; simp only [U_pos, U_neg, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨by rintro (h | h) <;> exact h.1, fun hFG ↦ ?_⟩
    rcases le_or_gt 0 (S₁w ω + S₂w ω) with hle | hlt
    · exact Or.inl ⟨hFG, hle⟩
    · exact Or.inr ⟨hFG, hlt⟩
  have hU_sum : P.real U_pos + P.real U_neg = P.real (F₂ ∩ G) := by
    rw [← measureReal_union hU_disj hU_neg_meas, hU_union]
  have hpos_part := prob_logGoodTargets_inter_one_side hX hX hc hc₂_pos hc₃_pos hk20 hLa_ge_N1 hk_N2
    hb3_eq hb3_big hb4_ge hLa_half h_clt1 h_clt2 hS₁ hS₄ hdisj12_4 hU_pos_meas12 fun ω hU ↦
    ⟨hU.2, (abs_lt.mp (hFG_bounds ω hU.1)).2⟩
  have hneg_part : (c₂ * p_min) * P.real U_neg ≤
      P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ U_neg) := by
    have hU_neg_meas_neg :
        MeasurableSet[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (fun η ↦ -X i η) inferInstance]
          U_neg := by
      have heq_sup : (⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (fun η ↦ -X i η) inferInstance) =
          (⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance) := by
        refine iSup_congr fun i ↦ iSup_congr fun _ ↦ le_antisymm
          (Measurable.comap_le (measurable_neg.comp (comap_measurable (X i))))
          (by simpa [Function.comp_def] using
            Measurable.comap_le (measurable_neg.comp (comap_measurable (fun η ↦ -X i η))))
      rw [heq_sup]; exact hU_neg_meas12
    have h1 := prob_logGoodTargets_inter_one_side hX hX.neg hc hc₂_pos hc₃_pos hk20 hLa_ge_N1 hk_N2
      hb3_eq hb3_big hb4_ge hLa_half h_clt1 h_clt2 hS₁ hS₄ hdisj12_4 hU_neg_meas_neg fun ω hU ↦ by
      have hneg_sum : aWalk a (fun i η ↦ -X i η) b₁ ω + ∑ i ∈ S₂, a i * (-X i ω) =
          -(S₁w ω + S₂w ω) := by dsimp [S₁w, S₂w, aWalk_def]; simp [Finset.sum_neg_distrib]; ring
      have hU2 : S₁w ω + S₂w ω < 0 := hU.2
      rw [hneg_sum]; exact ⟨by linarith only [hU2], by linarith [(abs_lt.mp (hFG_bounds ω hU.1)).1]⟩
    rwa [logGoodTargets_neg] at h1
  have hdisj_GU : Disjoint (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ U_pos)
      (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ U_neg) := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    simp only [U_pos, U_neg, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
    linarith only [h1.2.2, h2.2.2]
  have hunion_GU : (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ U_pos) ∪
      (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ U_neg) =
      logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ (F₂ ∩ G) := by
    ext ω; simp only [U_pos, U_neg, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨by rintro (h | h) <;> exact ⟨h.1, h.2.1⟩, fun ⟨hG1, hFG⟩ ↦ ?_⟩
    rcases le_or_gt 0 (S₁w ω + S₂w ω) with hle | hlt
    · exact Or.inl ⟨hG1, hFG, hle⟩
    · exact Or.inr ⟨hG1, hFG, hlt⟩
  calc (c₂ * p_min) * P.real (F₂ ∩ G)
      = (c₂ * p_min) * P.real U_pos + (c₂ * p_min) * P.real U_neg := by rw [← hU_sum]; ring
    _ ≤ P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ U_pos) +
          P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ U_neg) := add_le_add hpos_part hneg_part
    _ = P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ (F₂ ∩ G)) := by
        rw [← measureReal_union hdisj_GU (hGood_meas.inter hU_neg_meas), hunion_GU]
end GoodTargetsSection

/-! ### Boundary-Block Lattice Coverage via Corollary 3 (`cor:dense`) -/
section BoundarySlabHit
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
private lemma prob_logBoundarySlab_hit_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {c : ℝ} (hc : 0 < c) {k₁ b₁ b₂ b₃ b₄ L_a : ℕ}
    (hk20 : 20 ≤ k₁) (hk₁_even : Even k₁)
    (hb2_eq : b₂ = logThresholdIdx c (k₁ - 1)) (hb3_eq : b₃ = logThresholdIdx c k₁)
    (hsep_b23 : 4 * k₁ ^ 2 + 2 ≤ b₃ - b₂) (hLa_le : b₃ + L_a + k₁ ^ 2 + 1 ≤ b₄)
    (hb2_big : 8 * c * (k₁ : ℝ) ^ 4 ≤ Real.exp (((k₁ - 1 : ℕ) : ℝ) / c))
    (hdom_cor : 2 * (k₁ : ℝ) ^ 2 ≤ Real.exp (((k₁ - 1 : ℕ) : ℝ) / c))
    {S₁ S₂ S₃ S₄ : Finset ℕ} (hS₁ : S₁ = Finset.range b₁)
    (hS₃ : S₃ = Finset.Ico b₂ (b₂ + k₁ ^ 2) ∪ Finset.Ico (b₃ - k₁ ^ 2) b₃)
    (hS₄ : S₄ = Finset.Ico b₃ (b₃ + L_a + k₁ ^ 2 + 1))
    (hS₁₂ : Disjoint S₁ S₂) (hS₁₂₃_eq : S₁ ∪ S₂ ∪ S₃ = Finset.range b₃)
    (hdisj123 : Disjoint (S₁ ∪ S₂) S₃) (hdisj124_3 : Disjoint (S₁ ∪ S₂ ∪ S₄) S₃)
    {F₂ G : Set Ω} (_hG_meas : MeasurableSet G)
    (hF₂G_meas12 :
      MeasurableSet[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance] (F₂ ∩ G)) :
    ((k₁ - 1 : ℕ) : ℝ) * (localLimitConst ^ 2 / (4 * (k₁ : ℝ) ^ 2)) *
        P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ (F₂ ∩ G)) ≤
      P.real ({ω | ∃ j ∈ Finset.Ico b₃ b₄, |aWalk (logWalkSeq c) X j ω| ≤ 3} ∩ G) := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let a := logWalkSeq c
  let K_tgt := k₁ - 1
  let S₁w : Ω → ℝ := aWalk a X b₁
  let S₂w : Ω → ℝ := fun ω ↦ ∑ i ∈ S₂, a i * X i ω
  let S₃w : Ω → ℝ := fun ω ↦ ∑ i ∈ S₃, a i * X i ω
  let A_blk : Set Ω := {ω | ∃ j ∈ Finset.Ico b₃ b₄, |aWalk a X j ω| ≤ 3}
  have hA_meas : MeasurableSet A_blk := by
    have heq : A_blk = ⋃ j ∈ Finset.Ico b₃ b₄, {ω | |aWalk a X j ω| ≤ 3} := by
      ext ω; simp [A_blk]
    rw [heq]
    exact MeasurableSet.biUnion (Finset.Ico b₃ b₄).countable_toSet fun j _ ↦
      measurableSet_le (measurable_aWalk a hX.1 j).norm measurable_const
  let JType := Fin K_tgt → S₄
  let ℱ₁₂₄ : MeasurableSpace Ω :=
    ⨆ i ∈ S₁ ∪ S₂ ∪ S₄, MeasurableSpace.comap (X i) inferInstance
  let ℱ₃ : MeasurableSpace Ω :=
    ⨆ i ∈ S₃, MeasurableSpace.comap (X i) inferInstance
  have hℱ₁₂₄_le : ℱ₁₂₄ ≤ mΩ := iSup₂_le fun i _ ↦ (hX.1 i).comap_le
  have hℱ₃_le : ℱ₃ ≤ mΩ := iSup₂_le fun i _ ↦ (hX.1 i).comap_le
  have hind_124_3 : Indep ℱ₁₂₄ ℱ₃ P := indep_finset_iSup_rademacher hX hdisj124_3
  have hS_w1_124 : Measurable[ℱ₁₂₄] S₁w := by
    dsimp [S₁w, aWalk_def]
    refine measurable_sum_finset_iSup a (Finset.range b₁) (S₁ ∪ S₂ ∪ S₄) ?_
    rw [← hS₁]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hS_w2_124 : Measurable[ℱ₁₂₄] S₂w :=
    measurable_sum_finset_iSup a S₂ (S₁ ∪ S₂ ∪ S₄)
      (Finset.subset_union_right.trans Finset.subset_union_left)
  have h_inc_124 : ∀ u ∈ S₄,
      Measurable[ℱ₁₂₄] (fun ω ↦ aWalk a X u ω - aWalk a X b₃ ω) := by
    intro u hu
    rw [hS₄] at hu
    have hu_bounds := Finset.mem_Ico.mp hu
    have heq_fn : (fun ω ↦ aWalk a X u ω - aWalk a X b₃ ω) =
        fun ω ↦ ∑ i ∈ Finset.Ico b₃ u, a i * X i ω := by
      ext ω; dsimp [aWalk_def]
      rw [← Finset.sum_range_add_sum_Ico (fun i ↦ a i * X i ω) hu_bounds.1]; ring
    rw [heq_fn]
    refine measurable_sum_finset_iSup a (Finset.Ico b₃ u) (S₁ ∪ S₂ ∪ S₄) ?_
    intro i hi; rw [Finset.mem_Ico] at hi
    rw [hS₄]; exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hi.1, by omega⟩)
  have hF₂G_meas124 : MeasurableSet[ℱ₁₂₄] (F₂ ∩ G) :=
    (biSup_mono (f := fun i ↦ MeasurableSpace.comap (X i) inferInstance)
      fun i hi ↦ Finset.mem_union_left S₄ hi) _ hF₂G_meas12
  let N_J : ℕ := Fintype.card JType
  let eJ : JType ≃ Fin N_J := Fintype.equivFin JType
  let PartIdx : Fin N_J → Set Ω := fun idx ↦
    ((F₂ ∩ G) ∩ {ω | logValidTuple c k₁ S₂ S₄ b₁ b₃ X (eJ.symm idx) ω}) \
      ⋃ (idx' : Fin N_J) (_ : idx' < idx),
        {ω | logValidTuple c k₁ S₂ S₄ b₁ b₃ X (eJ.symm idx') ω}
  have hPart_meas124 : ∀ idx : Fin N_J, MeasurableSet[ℱ₁₂₄] (PartIdx idx) := fun idx ↦
    (hF₂G_meas124.inter (measurableSet_logValidTuple c k₁ hS₁ hS₄ X (eJ.symm idx))).diff
      (MeasurableSet.iUnion fun idx' ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_logValidTuple c k₁ hS₁ hS₄ X (eJ.symm idx'))
  have hPart_disj : (Set.univ : Set (Fin N_J)).PairwiseDisjoint PartIdx := by
    intro idx₁ _ idx₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2 (Set.mem_iUnion₂.mpr ⟨idx₁, hlt, h1.1.2⟩)
    · exact h1.2 (Set.mem_iUnion₂.mpr ⟨idx₂, hgt, h2.1.2⟩)
  have hPart_union :
      (⋃ idx : Fin N_J, PartIdx idx) = logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ (F₂ ∩ G) := by
    ext ω
    simp only [Set.mem_iUnion, PartIdx, Set.mem_sdiff, Set.mem_inter_iff, logGoodTargets_def,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨idx, ⟨hFG, hval⟩, _⟩
      exact ⟨⟨eJ.symm idx, hval⟩, hFG⟩
    · rintro ⟨⟨τ₀, hval₀⟩, hFG⟩
      have hex : ∃ n < N_J, ∃ hn : n < N_J,
          logValidTuple c k₁ S₂ S₄ b₁ b₃ X (eJ.symm ⟨n, hn⟩) ω := by
        refine ⟨(eJ τ₀).1, (eJ τ₀).2, (eJ τ₀).2, ?_⟩
        simpa using hval₀
      let n₀ : ℕ := Nat.find hex
      have hn₀_spec := Nat.find_spec hex
      obtain ⟨hn₀_lt, hval_find⟩ := hn₀_spec.2
      refine ⟨⟨n₀, hn₀_lt⟩, ⟨hFG, hval_find⟩, ?_⟩
      rintro ⟨idx', hidx'_lt, hval'⟩
      exact Nat.find_min hex (show idx'.1 < n₀ from hidx'_lt) ⟨idx'.2, idx'.2, hval'⟩
  let ε₃ : ℝ := 2 * c * (k₁ : ℝ) ^ 4 / Real.exp (((k₁ - 1 : ℕ) : ℝ) / c)
  have hε₃_le : ε₃ ≤ 1 / 4 := by
    have hexp_pos : 0 < Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) := Real.exp_pos _
    dsimp [ε₃]
    rw [div_le_div_iff₀ hexp_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  let EvenTargets : Finset ℤ :=
    (Finset.Icc (-((k₁ : ℤ) ^ 2)) ((k₁ : ℤ) ^ 2)).filter Even
  let Slab : ℤ → Set Ω := fun z ↦
    {ω | S₃w ω ∈ Set.Icc ((z : ℝ) - ε₃) ((z : ℝ) + ε₃)}
  have hSlab_meas3 : ∀ z : ℤ, MeasurableSet[ℱ₃] (Slab z) := by
    intro z
    have hS_w3_meas : Measurable[ℱ₃] S₃w := measurable_sum_finset_iSup a S₃ S₃ Finset.Subset.rfl
    have heq_slab : Slab z =
        {ω | (z : ℝ) - ε₃ ≤ S₃w ω} ∩ {ω | S₃w ω ≤ (z : ℝ) + ε₃} := by
      ext ω; simp [Slab, Set.mem_Icc]
    rw [heq_slab]
    exact (measurableSet_le measurable_const hS_w3_meas).inter
      (measurableSet_le hS_w3_meas measurable_const)
  have hSlab_disj : (EvenTargets : Set ℤ).PairwiseDisjoint Slab := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Slab, Set.mem_ofPred_eq, Set.mem_Icc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hz_le : (z₁ : ℝ) + 1 ≤ (z₂ : ℝ) := by exact_mod_cast (show z₁ + 1 ≤ z₂ by omega)
      linarith
    · have hz_le : (z₂ : ℝ) + 1 ≤ (z₁ : ℝ) := by exact_mod_cast (show z₂ + 1 ≤ z₁ by omega)
      linarith
  let p_slab : ℝ := localLimitConst ^ 2 / (4 * (k₁ : ℝ) ^ 2)
  have hp_slab_pos : 0 < p_slab := by dsimp [p_slab]; have := localLimitConst_pos; positivity
  have hSlab_prob : ∀ z ∈ EvenTargets, p_slab ≤ P.real (Slab z) := by
    intro z hz
    simp only [EvenTargets, Finset.mem_filter, Finset.mem_Icc] at hz
    have hz_bound : |z| ≤ (k₁ : ℤ) ^ 2 := abs_le.mpr hz.1
    have hcast_k1 : ((k₁ - 1 : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ k₁ by omega), Nat.cast_one]
    have hsep_cor : Nat.ceil (Real.exp ((k₁ - 1 : ℝ) / c)) + k₁ ^ 2 ≤
        Nat.ceil (Real.exp ((k₁ : ℝ) / c)) - k₁ ^ 2 := by
      have hb2_c : b₂ = Nat.ceil (Real.exp ((k₁ - 1 : ℝ) / c)) := by
        rw [hb2_eq, logThresholdIdx_def, hcast_k1]
      have hb3_c : b₃ = Nat.ceil (Real.exp ((k₁ : ℝ) / c)) := hb3_eq
      omega
    have hdom_cor' : 2 * (k₁ : ℝ) ^ 2 ≤ Real.exp ((k₁ - 1 : ℝ) / c) := by
      rw [← hcast_k1]; exact hdom_cor
    have hcor := prob_logBoundaryBlock_mem_Icc_ge hX hc
      (show 6 ≤ k₁ by omega) hk₁_even hsep_cor hdom_cor' hz.2 hz_bound
    have hS_w3_eq : S₃w = fun ω ↦
        (∑ l ∈ Finset.range (k₁ ^ 2),
          c * Real.log ((Nat.ceil (Real.exp ((k₁ - 1 : ℝ) / c)) + l : ℕ) : ℝ) *
            X (Nat.ceil (Real.exp ((k₁ - 1 : ℝ) / c)) + l) ω) +
        (∑ l ∈ Finset.range (k₁ ^ 2),
          c * Real.log ((Nat.ceil (Real.exp ((k₁ : ℝ) / c)) - 1 - l : ℕ) : ℝ) *
            X (Nat.ceil (Real.exp ((k₁ : ℝ) / c)) - 1 - l) ω) := by
      ext ω
      dsimp [S₃w, a]
      rw [hS₃, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_Ico] at hi1 hi2; omega)]
      have hb2_c : b₂ = Nat.ceil (Real.exp ((k₁ - 1 : ℝ) / c)) := by
        rw [hb2_eq, logThresholdIdx_def, hcast_k1]
      have hb3_c : b₃ = Nat.ceil (Real.exp ((k₁ : ℝ) / c)) := hb3_eq
      have hb2_ge2 : 2 ≤ b₂ := by
        have hk20_r : (20 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk20
        have : 1 < b₂ := by
          rw [hb2_c]
          exact Nat.lt_ceil.mpr (by simpa using Real.one_lt_exp_iff.mpr (div_pos (by linarith) hc))
        omega
      rw [← hb2_c, ← hb3_c]
      congr 1
      · refine Finset.sum_bij (fun i _ ↦ i - b₂)
          (fun i hi ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
          (fun l hl ↦ ⟨b₂ + l,
            by simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega,
            by simp only [Finset.mem_range] at hl; omega⟩)
          (fun i hi ↦ ?_)
        simp only [Finset.mem_Ico] at hi
        have hidx : b₂ + (i - b₂) = i := by omega
        rw [logWalkSeq_of_two_le c (by omega), hidx]
      · refine Finset.sum_bij (fun i _ ↦ b₃ - 1 - i)
          (fun i hi ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
          (fun l hl ↦ ⟨b₃ - 1 - l,
            by simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega,
            by simp only [Finset.mem_range] at hl; omega⟩)
          (fun i hi ↦ ?_)
        simp only [Finset.mem_Ico] at hi
        have hidx : b₃ - 1 - (b₃ - 1 - i) = i := by omega
        rw [logWalkSeq_of_two_le c (by omega), hidx]
    have hslab_eq : Slab z = {ω |
        (∑ l ∈ Finset.range (k₁ ^ 2),
          c * Real.log ((Nat.ceil (Real.exp ((k₁ - 1 : ℝ) / c)) + l : ℕ) : ℝ) *
            X (Nat.ceil (Real.exp ((k₁ - 1 : ℝ) / c)) + l) ω) +
        (∑ l ∈ Finset.range (k₁ ^ 2),
          c * Real.log ((Nat.ceil (Real.exp ((k₁ : ℝ) / c)) - 1 - l : ℕ) : ℝ) *
            X (Nat.ceil (Real.exp ((k₁ : ℝ) / c)) - 1 - l) ω) ∈
        Set.Icc ((z : ℝ) - 2 * c * (k₁ : ℝ) ^ 4 / Real.exp ((k₁ - 1 : ℝ) / c))
          ((z : ℝ) + 2 * c * (k₁ : ℝ) ^ 4 / Real.exp ((k₁ - 1 : ℝ) / c))} := by
      ext ω
      simp only [Slab, ε₃, hcast_k1, Set.mem_ofPred_eq]
      rw [hS_w3_eq]
    rw [hslab_eq]
    simpa [p_slab] using hcor
  have hPart_bound : ∀ idx : Fin N_J,
      ((K_tgt : ℝ) * p_slab) * P.real (PartIdx idx) ≤
        P.real (A_blk ∩ PartIdx idx) := by
    intro idx
    let τ : JType := eJ.symm idx
    let y_fn : Fin K_tgt → Ω → ℝ := fun ℓ ω ↦
      -(S₁w ω + S₂w ω + (aWalk a X (τ ℓ).1 ω - aWalk a X b₃ ω))
    have hy_meas124 : ∀ ℓ : Fin K_tgt, Measurable[ℱ₁₂₄] (y_fn ℓ) := fun ℓ ↦
      ((hS_w1_124.add hS_w2_124).add (h_inc_124 (τ ℓ).1 (τ ℓ).2)).neg
    let Cell : Fin K_tgt → ℤ → Set Ω := fun ℓ z ↦
      PartIdx idx ∩ {ω | evenNear (y_fn ℓ ω) = z}
    have hCell_meas124 : ∀ ℓ z, MeasurableSet[ℱ₁₂₄] (Cell ℓ z) := fun ℓ z ↦
      (hPart_meas124 idx).inter
        ((measurable_evenNear.comp (hy_meas124 ℓ)) (measurableSet_singleton z))
    have hCell_part : ∀ ℓ : Fin K_tgt,
        (⋃ z ∈ EvenTargets, Cell ℓ z) = PartIdx idx := by
      intro ℓ
      ext ω
      simp only [Cell, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, hP, _⟩; exact hP
      · intro hP
        refine ⟨evenNear (y_fn ℓ ω), ?_, hP, rfl⟩
        simp only [EvenTargets, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨?_, evenNear_even _⟩
        have hy_bnd := abs_le.mp (hP.1.2.2.1 ℓ)
        have hnear := abs_le.mp (abs_evenNear_sub_le (y_fn ℓ ω))
        have hlo_r : (-((k₁ : ℤ) ^ 2) : ℝ) ≤ (evenNear (y_fn ℓ ω) : ℝ) := by
          push_cast; dsimp [y_fn] at hy_bnd ⊢; linarith
        have hhi_r : (evenNear (y_fn ℓ ω) : ℝ) ≤ ((k₁ : ℤ) ^ 2 : ℝ) := by
          push_cast; dsimp [y_fn] at hy_bnd ⊢; linarith
        exact ⟨by exact_mod_cast hlo_r, by exact_mod_cast hhi_r⟩
    let Hit : Fin K_tgt → Set Ω := fun ℓ ↦ ⋃ z ∈ EvenTargets, Slab z ∩ Cell ℓ z
    have hHit_meas : ∀ ℓ : Fin K_tgt, MeasurableSet[mΩ] (Hit ℓ) := fun ℓ ↦
      MeasurableSet.biUnion EvenTargets.countable_toSet fun z _ ↦
        (hℱ₃_le _ (hSlab_meas3 z)).inter (hℱ₁₂₄_le _ (hCell_meas124 ℓ z))
    have hHit_prob : ∀ ℓ : Fin K_tgt,
        p_slab * P.real (PartIdx idx) ≤ P.real (Hit ℓ) := by
      intro ℓ
      have hdisj_z : (EvenTargets : Set ℤ).PairwiseDisjoint fun z ↦ Slab z ∩ Cell ℓ z := by
        intro z₁ hz₁ z₂ hz₂ hne
        exact (hSlab_disj hz₁ hz₂ hne).mono Set.inter_subset_left Set.inter_subset_left
      calc p_slab * P.real (PartIdx idx)
          = p_slab * P.real (⋃ z ∈ EvenTargets, Cell ℓ z) := by rw [hCell_part ℓ]
        _ = p_slab * ∑ z ∈ EvenTargets, P.real (Cell ℓ z) := by
            rw [measureReal_biUnion_finset
              (fun z₁ _ z₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
                simp only [Cell, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
                exact hne (h1.2.symm.trans h2.2))
              (fun z _ ↦ hℱ₁₂₄_le _ (hCell_meas124 ℓ z))
              (fun _ _ ↦ measure_ne_top P _)]
        _ = ∑ z ∈ EvenTargets, p_slab * P.real (Cell ℓ z) := Finset.mul_sum _ _ _
        _ ≤ ∑ z ∈ EvenTargets, P.real (Slab z) * P.real (Cell ℓ z) :=
            Finset.sum_le_sum fun z hz ↦
              mul_le_mul_of_nonneg_right (hSlab_prob z hz) measureReal_nonneg
        _ = ∑ z ∈ EvenTargets, P.real (Slab z ∩ Cell ℓ z) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            have hind := (Indep_iff _ _ P).mp hind_124_3 (Cell ℓ z) (Slab z)
              (hCell_meas124 ℓ z) (hSlab_meas3 z)
            rw [Set.inter_comm]
            calc P.real (Slab z) * P.real (Cell ℓ z)
                = (P (Cell ℓ z) * P (Slab z)).toReal := by
                  rw [Measure.real, Measure.real, ENNReal.toReal_mul, mul_comm]
              _ = P.real (Cell ℓ z ∩ Slab z) := by rw [← hind]; rfl
        _ = P.real (Hit ℓ) :=
            (measureReal_biUnion_finset hdisj_z
              (fun z _ ↦ (hℱ₃_le _ (hSlab_meas3 z)).inter (hℱ₁₂₄_le _ (hCell_meas124 ℓ z)))
              (fun _ _ ↦ measure_ne_top P _)).symm
    have hHit_disj : (Set.univ : Set (Fin K_tgt)).PairwiseDisjoint Hit := by
      intro ℓ₁ _ ℓ₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      simp only [Hit, Cell, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      obtain ⟨z₁, hz₁, hS₁_ω, hP₁, hnear₁⟩ := h1
      obtain ⟨z₂, hz₂, hS₂_ω, _, hnear₂⟩ := h2
      have hz_ne : z₁ ≠ z₂ := by
        rw [← hnear₁, ← hnear₂]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases le_abs.mp (hP₁.1.2.2.2 ℓ₁ ℓ₂ hlt) with h1 | h2
          · exact (evenNear_ne_of_add_two_le
              (by dsimp [y_fn, S₁w, S₂w, τ, a] at h1 ⊢; linarith only [h1])).symm
          · exact evenNear_ne_of_add_two_le
              (by dsimp [y_fn, S₁w, S₂w, τ, a] at h2 ⊢; linarith only [h2])
        · rcases le_abs.mp (hP₁.1.2.2.2 ℓ₂ ℓ₁ hgt) with h1 | h2
          · exact evenNear_ne_of_add_two_le
              (by dsimp [y_fn, S₁w, S₂w, τ, a] at h1 ⊢; linarith only [h1])
          · exact (evenNear_ne_of_add_two_le
              (by dsimp [y_fn, S₁w, S₂w, τ, a] at h2 ⊢; linarith only [h2])).symm
      exact Set.disjoint_left.mp (hSlab_disj hz₁ hz₂ hz_ne) hS₁_ω hS₂_ω
    have hHit_sub : (⋃ ℓ : Fin K_tgt, Hit ℓ) ⊆ A_blk ∩ PartIdx idx := by
      intro ω hω
      simp only [Hit, Cell, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
      obtain ⟨ℓ, z, _, hS_ω, hP, rfl⟩ := hω
      refine ⟨?_, hP⟩
      have hu_mem : (τ ℓ).1 ∈ Finset.Ico b₃ b₄ := by
        have hu : (τ ℓ).1 ∈ Finset.Ico b₃ (b₃ + L_a + k₁ ^ 2 + 1) := hS₄ ▸ (τ ℓ).2
        obtain ⟨hu1, hu2⟩ := Finset.mem_Ico.mp hu
        exact Finset.mem_Ico.mpr ⟨hu1, by omega⟩
      refine ⟨(τ ℓ).1, hu_mem, ?_⟩
      have hwalk_eq : aWalk a X (τ ℓ).1 ω = S₃w ω - y_fn ℓ ω := by
        have hb3_sum : aWalk a X b₃ ω = S₁w ω + S₂w ω + S₃w ω := by
          dsimp [aWalk_def, S₁w, S₂w, S₃w]
          rw [← hS₁₂₃_eq, Finset.sum_union hdisj123, Finset.sum_union hS₁₂, ← hS₁]
        dsimp [y_fn]
        linarith
      rw [hwalk_eq]
      simp only [Slab, Set.mem_ofPred_eq, Set.mem_Icc] at hS_ω
      have hnear := abs_le.mp (abs_evenNear_sub_le (y_fn ℓ ω))
      rw [abs_le]
      constructor <;> linarith
    have huniv_hit :
        (⋃ ℓ ∈ (Finset.univ : Finset (Fin K_tgt)), Hit ℓ) = ⋃ ℓ : Fin K_tgt, Hit ℓ := by
      ext ω; simp
    calc ((K_tgt : ℝ) * p_slab) * P.real (PartIdx idx)
        = ∑ _ℓ : Fin K_tgt, p_slab * P.real (PartIdx idx) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ ℓ : Fin K_tgt, P.real (Hit ℓ) := Finset.sum_le_sum fun ℓ _ ↦ hHit_prob ℓ
      _ = P.real (⋃ ℓ : Fin K_tgt, Hit ℓ) := by
          rw [← huniv_hit]
          exact (measureReal_biUnion_finset (by simpa using hHit_disj)
            (fun ℓ _ ↦ hHit_meas ℓ) (fun _ _ ↦ measure_ne_top P _)).symm
      _ ≤ P.real (A_blk ∩ PartIdx idx) :=
          measureReal_mono hHit_sub (measure_ne_top P _)
  have hA_Part_disj :
      (Set.univ : Set (Fin N_J)).PairwiseDisjoint fun idx ↦ A_blk ∩ PartIdx idx := by
    intro idx₁ _ idx₂ _ hne
    exact (hPart_disj (Set.mem_univ idx₁) (Set.mem_univ idx₂) hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hA_Part_sub :
      (⋃ idx : Fin N_J, A_blk ∩ PartIdx idx) ⊆ A_blk ∩ G := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω
    obtain ⟨idx, hA_ω, hP_ω⟩ := hω
    exact ⟨hA_ω, hP_ω.1.1.2⟩
  have huniv_part :
      (⋃ idx ∈ (Finset.univ : Finset (Fin N_J)), PartIdx idx) = ⋃ idx : Fin N_J, PartIdx idx := by
    ext ω; simp
  have huniv_apart :
      (⋃ idx ∈ (Finset.univ : Finset (Fin N_J)), A_blk ∩ PartIdx idx) =
        ⋃ idx : Fin N_J, A_blk ∩ PartIdx idx := by
    ext ω; simp
  calc ((k₁ - 1 : ℕ) : ℝ) * (localLimitConst ^ 2 / (4 * (k₁ : ℝ) ^ 2)) *
        P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ (F₂ ∩ G))
      = ((K_tgt : ℝ) * p_slab) * P.real (⋃ idx : Fin N_J, PartIdx idx) := by
        rw [hPart_union]
    _ = ((K_tgt : ℝ) * p_slab) * ∑ idx : Fin N_J, P.real (PartIdx idx) := by
        rw [← huniv_part, measureReal_biUnion_finset (by simpa using hPart_disj)
          (fun idx _ ↦ hℱ₁₂₄_le _ (hPart_meas124 idx)) (fun _ _ ↦ measure_ne_top P _)]
    _ = ∑ idx : Fin N_J, ((K_tgt : ℝ) * p_slab) * P.real (PartIdx idx) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ idx : Fin N_J, P.real (A_blk ∩ PartIdx idx) :=
        Finset.sum_le_sum fun idx _ ↦ hPart_bound idx
    _ = P.real (⋃ idx : Fin N_J, A_blk ∩ PartIdx idx) := by
        rw [← huniv_apart]
        exact (measureReal_biUnion_finset (by simpa using hA_Part_disj)
          (fun idx _ ↦ hA_meas.inter (hℱ₁₂₄_le _ (hPart_meas124 idx)))
          (fun _ _ ↦ measure_ne_top P _)).symm
    _ ≤ P.real (A_blk ∩ G) := measureReal_mono hA_Part_sub (measure_ne_top P _)
end BoundarySlabHit

/-! ### One-Step Conditional Probability Bound & Theorem 6 (`th:contlog`) -/
section MainTheorem
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
private lemma logStep_threshold_bounds {c : ℝ} (hc : 0 < c) {k' k₁ N_clt1 N_clt2 : ℕ}
    (hk20 : 20 ≤ k₁) (hk'_add2_le_k₁ : k' + 2 ≤ k₁)
    (hB : max ((8 + 2 * ((N_clt1 + N_clt2 + 10 : ℕ) : ℝ)) / (Real.exp (1 / c) - 1))
        (max (max (8 * c * Real.exp (1 / c)) (2 * Real.exp (1 / c)))
          (32 / (Real.exp (1 / c) - 1) ^ 2)) ≤
      Real.exp ((k₁ : ℝ) / c) / ((k₁ : ℝ) ^ 4 + 1)) :
    let b₁ := logThresholdIdx c (k' + 1); let b₂ := logThresholdIdx c (k₁ - 1)
    let b₃ := logThresholdIdx c k₁; let b₄ := logThresholdIdx c (k₁ + 1)
    let L_a := (b₄ - b₃) - 2 * k₁ ^ 2
    b₁ ≤ b₂ ∧ 4 * k₁ ^ 2 + 2 ≤ b₃ - b₂ ∧
      4 * k₁ ^ 2 + (N_clt1 + N_clt2 + 10) ≤ b₄ - b₃ ∧ N_clt1 ≤ L_a ∧
      ((Real.exp (1 / c) - 1) / 2) * (b₃ : ℝ) ≤ (L_a : ℝ) ∧
      8 * c * (k₁ : ℝ) ^ 4 ≤ (b₃ : ℝ) ∧
      8 * c * (k₁ : ℝ) ^ 4 ≤ Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) ∧
      2 * (k₁ : ℝ) ^ 2 ≤ Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) := by
  let ik := logThresholdIdx c; let γ1 : ℝ := Real.exp (1 / c)
  have hγ1_gt1 : 1 < γ1 := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hc)
  have hγ1_sub_pos : 0 < γ1 - 1 := by linarith
  let B_big : ℝ := max ((8 + 2 * ((N_clt1 + N_clt2 + 10 : ℕ) : ℝ)) / (γ1 - 1))
    (max (max (8 * c * γ1) (2 * γ1)) (32 / (γ1 - 1) ^ 2))
  have hB' : B_big ≤ Real.exp ((k₁ : ℝ) / c) / ((k₁ : ℝ) ^ 4 + 1) := hB
  have h_exp_ge : B_big * ((k₁ : ℝ) ^ 4 + 1) ≤ Real.exp ((k₁ : ℝ) / c) :=
    (le_div_iff₀ (show 0 < (k₁ : ℝ) ^ 4 + 1 by positivity)).mp hB'
  have hk4_nn : (0 : ℝ) ≤ (k₁ : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg k₁) 4
  have hB_exp1 : (8 + 2 * ((N_clt1 + N_clt2 + 10 : ℕ) : ℝ)) * ((k₁ : ℝ) ^ 4 + 1) ≤
      (γ1 - 1) * Real.exp ((k₁ : ℝ) / c) := by
    have h2 := (div_le_iff₀ hγ1_sub_pos).mp (le_trans (le_max_left _ _) (le_refl B_big)); nlinarith
  have hB_exp2 : 8 * c * γ1 * ((k₁ : ℝ) ^ 4 + 1) ≤ Real.exp ((k₁ : ℝ) / c) := by
    have h1 : 8 * c * γ1 ≤ B_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)); nlinarith
  have hB_exp2b : 2 * γ1 * ((k₁ : ℝ) ^ 4 + 1) ≤ Real.exp ((k₁ : ℝ) / c) := by
    have h1 : 2 * γ1 ≤ B_big :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)); nlinarith
  let b₁ : ℕ := ik (k' + 1); let b₂ : ℕ := ik (k₁ - 1)
  let b₃ : ℕ := ik k₁; let b₄ : ℕ := ik (k₁ + 1)
  have hexp_k1_sub1 : Real.exp ((k₁ : ℝ) / c) = γ1 * Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) := by
    have hcast : ((k₁ - 1 : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ k₁ by omega), Nat.cast_one]
    rw [hcast, ← Real.exp_add]; congr 1; ring
  have hexp_k1_add1 : Real.exp (((k₁ + 1 : ℕ) : ℝ) / c) = γ1 * Real.exp ((k₁ : ℝ) / c) := by
    push_cast; rw [← Real.exp_add]; congr 1; ring
  have hb₁_le_b₂ : b₁ ≤ b₂ := Nat.ceil_mono (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (show k' + 1 ≤ k₁ - 1 by omega)) hc.le))
  have hb₂_le_b₃ : b₂ ≤ b₃ := Nat.ceil_mono (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (show k₁ - 1 ≤ k₁ by omega)) hc.le))
  have hb₃_le_b₄ : b₃ ≤ b₄ := Nat.ceil_mono (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (show k₁ ≤ k₁ + 1 by omega)) hc.le))
  have hk_ge1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (show 1 ≤ k₁ by omega)
  have hceil_b₂_hi : (b₂ : ℝ) ≤ Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) + 1 :=
    (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le
  have hceil_b₃_lo : Real.exp ((k₁ : ℝ) / c) ≤ (b₃ : ℝ) := Nat.le_ceil _
  have hceil_b₃_hi : (b₃ : ℝ) ≤ Real.exp ((k₁ : ℝ) / c) + 1 :=
    (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le
  have hceil_b₄_lo : Real.exp (((k₁ + 1 : ℕ) : ℝ) / c) ≤ (b₄ : ℝ) := Nat.le_ceil _
  have hcast_43 : ((b₄ - b₃ : ℕ) : ℝ) = (b₄ : ℝ) - (b₃ : ℝ) := Nat.cast_sub hb₃_le_b₄
  have hb₃_sub_b₂_ge : 4 * k₁ ^ 2 + 2 ≤ b₃ - b₂ := by
    have hdiff : (γ1 - 1) * Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) =
        Real.exp ((k₁ : ℝ) / c) - Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) := by linarith [hexp_k1_sub1]
    have hmul_γ1 : 8 * (k₁ : ℝ) ^ 4 + 8 ≤ (γ1 - 1) * Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) := by
      have h2 : 8 * c * ((k₁ : ℝ) ^ 4 + 1) ≤ Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) :=
        le_of_mul_le_mul_left (by linarith [hB_exp2, hexp_k1_sub1]) (Real.exp_pos (1 / c))
      have h3 : 1 / c ≤ γ1 - 1 := by
        have := Real.add_one_le_exp (1 / c); dsimp [γ1]; linarith
      have h4 := mul_le_mul h3 h2 (by positivity) hγ1_sub_pos.le
      have h5 : (1 / c) * (8 * c * ((k₁ : ℝ) ^ 4 + 1)) = 8 * (k₁ : ℝ) ^ 4 + 8 := by field_simp
      linarith
    have h4k2_le : 4 * (k₁ : ℝ) ^ 2 + 4 ≤ 8 * (k₁ : ℝ) ^ 4 + 8 := by
      nlinarith [sq_nonneg ((k₁ : ℝ) ^ 2 - 1)]
    have hcast_32 : ((b₃ - b₂ : ℕ) : ℝ) = (b₃ : ℝ) - (b₂ : ℝ) := Nat.cast_sub hb₂_le_b₃
    have hge3 : ((4 * k₁ ^ 2 + 2 : ℕ) : ℝ) ≤ ((b₃ - b₂ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hge3
  have hb₄_sub_b₃_ge : 4 * k₁ ^ 2 + (N_clt1 + N_clt2 + 10) ≤ b₄ - b₃ := by
    have hdiff : (γ1 - 1) * Real.exp ((k₁ : ℝ) / c) =
        Real.exp (((k₁ + 1 : ℕ) : ℝ) / c) - Real.exp ((k₁ : ℝ) / c) := by linarith [hexp_k1_add1]
    have h4k2 : 4 * (k₁ : ℝ) ^ 2 ≤ 4 * (k₁ : ℝ) ^ 4 := by nlinarith [sq_nonneg ((k₁ : ℝ) ^ 2 - 1)]
    have hB_exp1' : 8 + 2 * ((N_clt1 + N_clt2 + 10 : ℕ) : ℝ) + 4 * (k₁ : ℝ) ^ 4 ≤
        (γ1 - 1) * Real.exp ((k₁ : ℝ) / c) := by nlinarith
    have hge : ((4 * k₁ ^ 2 + (N_clt1 + N_clt2 + 10) : ℕ) : ℝ) ≤ ((b₄ - b₃ : ℕ) : ℝ) := by
      push_cast at hB_exp1' ⊢; linarith
    exact_mod_cast hge
  let L_a : ℕ := (b₄ - b₃) - 2 * k₁ ^ 2
  have hLa_ge_N1 : N_clt1 ≤ L_a := by omega
  have hLa_ge_half_b3 : ((γ1 - 1) / 2) * (b₃ : ℝ) ≤ (L_a : ℝ) := by
    have hcast_La : (L_a : ℝ) = ((b₄ - b₃ : ℕ) : ℝ) - 2 * (k₁ : ℝ) ^ 2 := by
      rw [Nat.cast_sub (show 2 * k₁ ^ 2 ≤ b₄ - b₃ by omega)]; push_cast; ring
    have h2k2 : 2 * (k₁ : ℝ) ^ 2 ≤ 2 * (k₁ : ℝ) ^ 4 := by nlinarith [sq_nonneg ((k₁ : ℝ) ^ 2 - 1)]
    have h_g1 : 2 * γ1 ≤ Real.exp ((k₁ : ℝ) / c) := by nlinarith
    have h_prod1 : 2 * (γ1 - 1) * γ1 ≤ (γ1 - 1) * Real.exp ((k₁ : ℝ) / c) := by
      have := mul_le_mul_of_nonneg_left h_g1 hγ1_sub_pos.le; linarith only [this]
    have h_prod2 : 2 * (γ1 - 1) ≤ 2 * (γ1 - 1) * γ1 := by nlinarith only [hγ1_gt1, hγ1_sub_pos]
    have h_k4 : 8 * (k₁ : ℝ) ^ 4 + 8 ≤ (γ1 - 1) * Real.exp ((k₁ : ℝ) / c) := by
      nlinarith only [hB_exp1, hk4_nn]
    have h_term1 : (γ1 - 1) + 4 * (k₁ : ℝ) ^ 2 + 4 ≤ (γ1 - 1) * Real.exp ((k₁ : ℝ) / c) := by
      linarith only [h_prod1, h_prod2, h_k4, h2k2]
    have h_half1 : ((γ1 - 1) / 2) * (b₃ : ℝ) ≤
        ((γ1 - 1) * Real.exp ((k₁ : ℝ) / c) + (γ1 - 1)) / 2 := by
      nlinarith only [hceil_b₃_hi, hγ1_sub_pos]
    have h_half2 : ((γ1 - 1) * Real.exp ((k₁ : ℝ) / c) + (γ1 - 1)) / 2 + 2 * (k₁ : ℝ) ^ 2 + 2 ≤
        (γ1 - 1) * Real.exp ((k₁ : ℝ) / c) := by linarith only [h_term1]
    have h_diff43 : (γ1 - 1) * Real.exp ((k₁ : ℝ) / c) - 1 ≤ (b₄ : ℝ) - (b₃ : ℝ) := by
      linarith only [hexp_k1_add1, hceil_b₃_hi, hceil_b₄_lo]
    linarith only [h_half1, h_half2, h_diff43, hcast_43, hcast_La]
  have hb3_big : 8 * c * (k₁ : ℝ) ^ 4 ≤ (b₃ : ℝ) := by
    have hγ1_ge1 : (1 : ℝ) ≤ γ1 := hγ1_gt1.le
    have h1 : 8 * c * (k₁ : ℝ) ^ 4 ≤ 8 * c * ((k₁ : ℝ) ^ 4 + 1) := by nlinarith only [hc, hk4_nn]
    have h2 : 8 * c * ((k₁ : ℝ) ^ 4 + 1) ≤ (8 * c * ((k₁ : ℝ) ^ 4 + 1)) * γ1 :=
      le_mul_of_one_le_right (by positivity) hγ1_ge1
    exact le_trans (le_trans (le_trans h1 h2) (by linarith only [hB_exp2])) hceil_b₃_lo
  have hb2_big : 8 * c * (k₁ : ℝ) ^ 4 ≤ Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) := by
    have hγ1_pos : 0 < γ1 := Real.exp_pos _
    nlinarith only [hB_exp2, hexp_k1_sub1, hγ1_pos, hc, hk4_nn]
  have hdom_cor : 2 * (k₁ : ℝ) ^ 2 ≤ Real.exp (((k₁ - 1 : ℕ) : ℝ) / c) := by
    have hγ1_pos : 0 < γ1 := Real.exp_pos _
    have hk24 : (k₁ : ℝ) ^ 2 ≤ (k₁ : ℝ) ^ 4 + 1 := by nlinarith only [sq_nonneg ((k₁ : ℝ) ^ 2 - 1)]
    nlinarith only [hB_exp2b, hexp_k1_sub1, hγ1_pos, hk24]
  exact ⟨hb₁_le_b₂, hb₃_sub_b₂_ge, hb₄_sub_b₃_ge, hLa_ge_N1, hLa_ge_half_b3,
    hb3_big, hb2_big, hdom_cor⟩

private lemma prob_logStep_F2_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {c : ℝ} (hc : 0 < c) {k₁ b₃ : ℕ} (hk_pos : 0 < k₁)
    {S₁ S₂ : Finset ℕ} (hS₁₂ : Disjoint S₁ S₂)
    (hS₂_sub : S₂ ⊆ Finset.range b₃) (hb₃_eq : b₃ = logThresholdIdx c k₁)
    {G : Set Ω} (hG : MeasurableSet[⨆ i ∈ S₁, MeasurableSpace.comap (X i) inferInstance] G) :
    let F₂ := {ω | |∑ i ∈ S₂, logWalkSeq c i * X i ω| < 2 * (k₁ : ℝ) * Real.sqrt b₃}
    MeasurableSet[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance] (F₂ ∩ G) ∧
      (7 / 10 : ℝ) * P.real G ≤ P.real (F₂ ∩ G) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let a := logWalkSeq c
  let S₂w : Ω → ℝ := fun ω ↦ ∑ i ∈ S₂, a i * X i ω
  let F₂ : Set Ω := {ω | |S₂w ω| < 2 * (k₁ : ℝ) * Real.sqrt b₃}
  let ℱ₁₂ : MeasurableSpace Ω := ⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance
  let ℱ₂ : MeasurableSpace Ω := ⨆ i ∈ S₂, MeasurableSpace.comap (X i) inferInstance
  have hF₂_meas_S₂ : MeasurableSet[ℱ₂] F₂ :=
    (measurable_sum_finset_iSup a S₂ S₂ Finset.Subset.rfl).norm measurableSet_Iio
  refine ⟨?_, ?_⟩
  · have hF₂_12 : MeasurableSet[ℱ₁₂] F₂ :=
      (biSup_mono (f := fun i ↦ MeasurableSpace.comap (X i) inferInstance)
        fun i hi ↦ Finset.mem_union_right _ hi) _ hF₂_meas_S₂
    have hG_12 : MeasurableSet[ℱ₁₂] G :=
      (biSup_mono (f := fun i ↦ MeasurableSpace.comap (X i) inferInstance)
        fun i hi ↦ Finset.mem_union_left _ hi) _ hG
    exact hF₂_12.inter hG_12
  · have hF₂_prob : 7 / 10 ≤ P.real F₂ := by
      have hF₂_compl : F₂ᶜ = {ω | 2 * (k₁ : ℝ) * Real.sqrt b₃ ≤ |S₂w ω|} := by ext ω; simp [F₂]
      have hS₂_card : (S₂.card : ℝ) ≤ (b₃ : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hS₂_sub) (Finset.card_range b₃).le
      have hvar2_le : ∑ i ∈ S₂, (a i) ^ 2 ≤ (k₁ : ℝ) ^ 2 * (b₃ : ℝ) := by
        calc ∑ i ∈ S₂, (a i) ^ 2
            ≤ ∑ _i ∈ S₂, (k₁ : ℝ) ^ 2 := Finset.sum_le_sum fun i hi ↦ by
              have hle := logWalkSeq_le_of_lt_threshold hc k₁ i
                (hb₃_eq ▸ Finset.mem_range.mp (hS₂_sub hi))
              have hnonneg := logWalkSeq_nonneg hc i; nlinarith
          _ = (S₂.card : ℝ) * (k₁ : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k₁ : ℝ) ^ 2 * (b₃ : ℝ) := by
              nlinarith [mul_le_mul_of_nonneg_right hS₂_card (sq_nonneg (k₁ : ℝ))]
      have hb3_pos : (0 : ℝ) < (b₃ : ℝ) := by
        have : 1 ≤ b₃ := by rw [hb₃_eq]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
        exact_mod_cast (show 0 < b₃ by omega)
      have hF₂_le : P.real F₂ᶜ ≤ 3 / 10 := by
        rw [hF₂_compl]
        rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ S₂) ↦
            sq_nonneg (a i)) with hsum0 | hsum_pos
        · have hall0 : ∀ i ∈ S₂, a i = 0 := fun i hi ↦ sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).mp hsum0.symm i hi)
          have hset0 : {ω | 2 * (k₁ : ℝ) * Real.sqrt b₃ ≤ |S₂w ω|} = ∅ := by
            ext ω; have hsig0 : S₂w ω = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hall0 i hi]
            simp only [Set.mem_ofPred_eq, hsig0, abs_zero, Set.mem_empty_iff_false,
              iff_false, not_le]; positivity
          rw [hset0, measureReal_empty]; norm_num
        · have hah := azuma_hoeffding_rademacher hX S₂ a
            (by positivity : 0 < 2 * (k₁ : ℝ) * Real.sqrt b₃)
          have hexp_le : -((2 * (k₁ : ℝ) * Real.sqrt b₃) ^ 2 /
              (2 * ∑ i ∈ S₂, (a i) ^ 2)) ≤ -2 := by
            have hnum_eq : (2 * (k₁ : ℝ) * Real.sqrt b₃) ^ 2 = 4 * (k₁ : ℝ) ^ 2 * (b₃ : ℝ) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hb3_pos.le]; ring
            rw [hnum_eq]
            have hdiv1 : 4 * (k₁ : ℝ) ^ 2 * (b₃ : ℝ) / (2 * ((k₁ : ℝ) ^ 2 * (b₃ : ℝ))) ≤
                4 * (k₁ : ℝ) ^ 2 * (b₃ : ℝ) / (2 * ∑ i ∈ S₂, (a i) ^ 2) :=
              div_le_div_of_nonneg_left
                (by positivity) (by positivity) (by linarith only [hvar2_le])
            have hdiv2 : 4 * (k₁ : ℝ) ^ 2 * (b₃ : ℝ) / (2 * ((k₁ : ℝ) ^ 2 * (b₃ : ℝ))) = 2 := by
              have hk_ne : (k₁ : ℝ) ^ 2 * (b₃ : ℝ) ≠ 0 := by positivity
              calc 4 * (k₁ : ℝ) ^ 2 * (b₃ : ℝ) / (2 * ((k₁ : ℝ) ^ 2 * (b₃ : ℝ)))
                  = (2 * ((k₁ : ℝ) ^ 2 * (b₃ : ℝ))) / ((k₁ : ℝ) ^ 2 * (b₃ : ℝ)) := by ring
                _ = 2 := mul_div_cancel_right₀ 2 hk_ne
            linarith only [hdiv1, hdiv2]
          have he2 : 2 * Real.exp (-2) ≤ 3 / 10 := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
            have he1 : 163 / 60 ≤ Real.exp 1 := by
              have := Real.sum_le_exp_of_nonneg zero_le_one 6
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
              norm_num at this ⊢; linarith
            have he2_ge : 7 ≤ Real.exp 2 := by
              have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
              rw [this]; nlinarith
            linarith
          have hexp_mon : 2 * Real.exp (-(2 * (k₁ : ℝ) * Real.sqrt b₃) ^ 2 /
              (2 * ∑ i ∈ S₂, (a i) ^ 2)) ≤ 2 * Real.exp (-2) := by
            rw [neg_div]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
          exact le_trans hah (le_trans hexp_mon he2)
      have hcompl_add : P.real F₂ + P.real F₂ᶜ = 1 := by
        have h1 := measureReal_add_measureReal_compl (μ := P)
          ((iSup₂_le fun i _ ↦ (hX.1 i).comap_le) _ hF₂_meas_S₂)
        simpa [Measure.real] using h1
      linarith only [hcompl_add, hF₂_le]
    have hind := (Indep_iff _ _ P).mp
      (indep_finset_iSup_rademacher hX hS₁₂) G F₂ hG hF₂_meas_S₂
    rw [Set.inter_comm]
    calc (7 / 10 : ℝ) * P.real G
        ≤ P.real F₂ * P.real G := mul_le_mul_of_nonneg_right hF₂_prob measureReal_nonneg
      _ = (P G * P F₂).toReal := by
          rw [Measure.real, Measure.real, ENNReal.toReal_mul, mul_comm]
      _ = P.real (G ∩ F₂) := by rw [← hind]; rfl

private lemma prob_logStep_cond_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {c : ℝ} (hc : 0 < c)
    {N_clt1 N_clt2 m : ℕ} {c₂ c₃ : ℝ} (hc₂_pos : 0 < c₂) (hc₃_pos : 0 < c₃)
    (h_clt1 : ∀ m L, N_clt1 ≤ L →
      c₂ ≤ P.real {ω | ∃ d ∈ Finset.Icc 1 L,
        (5 / Real.sqrt (Real.exp (1 / c) - 1)) * Real.sqrt L ≤ srwWalk X m d ω})
    (h_clt2 : ∀ m L, N_clt2 ≤ L →
      c₃ ≤ P.real {ω | ∃ d ∈ Finset.Icc 1 L, 1 * Real.sqrt L ≤ srwWalk X m d ω})
    (hk20 : 20 ≤ evenLogSeq (m + 1)) (hk_N2 : N_clt2 ≤ evenLogSeq (m + 1))
    (hB : max ((8 + 2 * ((N_clt1 + N_clt2 + 10 : ℕ) : ℝ)) / (Real.exp (1 / c) - 1))
        (max (max (8 * c * Real.exp (1 / c)) (2 * Real.exp (1 / c)))
          (32 / (Real.exp (1 / c) - 1) ^ 2)) ≤
      Real.exp ((evenLogSeq (m + 1) : ℝ) / c) / ((evenLogSeq (m + 1) : ℝ) ^ 4 + 1))
    {G : Set Ω}
    (hG : MeasurableSet[⨆ i ∈ Finset.range (logThresholdIdx c (evenLogSeq m + 1)),
      MeasurableSpace.comap (X i) inferInstance] G)
    (hGE : G ⊆ {ω | |aWalk (logWalkSeq c) X (logThresholdIdx c (evenLogSeq m + 1)) ω| <
      (evenLogSeq (m + 1) : ℝ) * Real.sqrt (logThresholdIdx c (evenLogSeq (m + 1)))}) :
    (((7 / 10 : ℝ) * (c₂ * min c₃ (1 / 5)) * localLimitConst ^ 2) /
        (8 * (evenLogSeq (m + 1) : ℝ))) * P.real G ≤
      P.real ({ω | ∃ j ∈ Finset.Ico (logThresholdIdx c (evenLogSeq (m + 1)))
          (logThresholdIdx c (evenLogSeq (m + 1) + 1)),
        |aWalk (logWalkSeq c) X j ω| ≤ 3} ∩ G) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let a := logWalkSeq c; let p_min : ℝ := min c₃ (1 / 5)
  let k₁ : ℕ := evenLogSeq (m + 1); let k' : ℕ := evenLogSeq m
  have hp_min_pos : 0 < p_min := lt_min hc₃_pos (by norm_num)
  have hk₁_even : Even k₁ := evenLogSeq_even (m + 1)
  have hk'_even : Even k' := evenLogSeq_even m
  have hk'_lt_k₁ : k' < k₁ := evenLogSeq_strictMono (Nat.lt_succ_self m)
  have hk'_add2_le_k₁ : k' + 2 ≤ k₁ := by
    obtain ⟨r', hr'⟩ := hk'_even; obtain ⟨r₁, hr₁⟩ := hk₁_even; omega
  let b₁ : ℕ := logThresholdIdx c (k' + 1); let b₂ : ℕ := logThresholdIdx c (k₁ - 1)
  let b₂' : ℕ := b₂ + k₁ ^ 2; let b₃' : ℕ := logThresholdIdx c k₁ - k₁ ^ 2
  let b₃ : ℕ := logThresholdIdx c k₁; let b₄ : ℕ := logThresholdIdx c (k₁ + 1)
  let L_a : ℕ := (b₄ - b₃) - 2 * k₁ ^ 2
  obtain ⟨hb₁_le_b₂, hb₃_sub_b₂_ge, hb₄_sub_b₃_ge, hLa_ge_N1, hLa_ge_half_b3,
    hb3_big, hb2_big, hdom_cor⟩ := logStep_threshold_bounds hc hk20 hk'_add2_le_k₁ hB
  have hb₁_le_b₂' : b₁ ≤ b₂ := hb₁_le_b₂
  have hb₃_sub_b₂_ge' : 4 * k₁ ^ 2 + 2 ≤ b₃ - b₂ := hb₃_sub_b₂_ge
  have hb₄_sub_b₃_ge' : 4 * k₁ ^ 2 + (N_clt1 + N_clt2 + 10) ≤ b₄ - b₃ := hb₄_sub_b₃_ge
  have hLa_ge_N1' : N_clt1 ≤ L_a := hLa_ge_N1
  let S₁ : Finset ℕ := Finset.range b₁; let S₂ : Finset ℕ := Finset.Ico b₁ b₂ ∪ Finset.Ico b₂' b₃'
  let S₃ : Finset ℕ := Finset.Ico b₂ b₂' ∪ Finset.Ico b₃' b₃
  let S₄ : Finset ℕ := Finset.Ico b₃ (b₃ + L_a + k₁ ^ 2 + 1)
  have hS₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [S₁, S₂, b₂', b₃', Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hi1 hi2
    omega
  have hdisj12_4 : Disjoint (S₁ ∪ S₂) S₄ := by
    rw [Finset.disjoint_left]; intro i hi12 hi4
    simp only [S₁, S₂, S₄, b₂', b₃', Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi12 hi4
    omega
  have hS₁₂₃_eq : S₁ ∪ S₂ ∪ S₃ = Finset.range b₃ := by
    ext i; simp only [S₁, S₂, S₃, b₂', b₃', Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]; intro i hi12 hi3
    simp only [S₁, S₂, S₃, b₂', b₃', Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi12 hi3
    omega
  have hdisj124_3 : Disjoint (S₁ ∪ S₂ ∪ S₄) S₃ := by
    rw [Finset.disjoint_left]; intro i hi124 hi3
    simp only [S₁, S₂, S₃, S₄, b₂', b₃', Finset.mem_union, Finset.mem_range,
      Finset.mem_Ico] at hi124 hi3
    omega
  have hS₂_sub : S₂ ⊆ Finset.range b₃ := fun i hi ↦ by
    simp only [S₂, b₂', b₃', Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
  let F₂ : Set Ω := {ω | |∑ i ∈ S₂, a i * X i ω| < 2 * (k₁ : ℝ) * Real.sqrt b₃}
  obtain ⟨hF₂G_meas12, hF₂G_prob⟩ := prob_logStep_F2_ge hX hc (by omega) hS₁₂ hS₂_sub rfl hG
  have hb4_ge_La : b₃ + L_a + k₁ ^ 2 + 1 ≤ b₄ := by
    have hk1_sq : 1 ≤ k₁ ^ 2 := one_le_pow₀ (show 1 ≤ k₁ by dsimp [k₁]; omega)
    have hsub := Nat.sub_add_cancel (show 2 * k₁ ^ 2 ≤ b₄ - b₃ by linarith only [hb₄_sub_b₃_ge'])
    have hb34 : b₃ + (b₄ - b₃) = b₄ := Nat.add_sub_of_le (Nat.ceil_mono (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k₁)) hc.le)))
    change b₃ + ((b₄ - b₃) - 2 * k₁ ^ 2) + k₁ ^ 2 + 1 ≤ b₄; linarith only [hk1_sq, hsub, hb34]
  have hGood_prob := prob_logGoodTargets_inter_both_sides hX hc hc₂_pos hc₃_pos hk20 hLa_ge_N1'
    hk_N2 rfl hb3_big hb4_ge_La hLa_ge_half_b3 h_clt1 h_clt2 rfl rfl hdisj12_4 hF₂G_meas12
    fun ω hFG ↦ by
      have hE_ω := hGE hFG.2; have hF₂_ω := hFG.1
      simp only [Set.mem_ofPred_eq] at hE_ω hF₂_ω
      exact lt_of_le_of_lt (abs_add_le _ _) (by dsimp [b₁, b₃, k₁, k', a] at *; linarith)
  have hG_meas : MeasurableSet G := (iSup₂_le fun i _ ↦ (hX.1 i).comap_le) _ hG
  have hSlab_hit := prob_logBoundarySlab_hit_ge hX hc hk20 hk₁_even rfl rfl hb₃_sub_b₂_ge'
    hb4_ge_La hb2_big hdom_cor rfl rfl rfl hS₁₂ hS₁₂₃_eq hdisj123 hdisj124_3 hG_meas hF₂G_meas12
  have hk_ratio : 1 / (8 * (k₁ : ℝ)) ≤
      ((k₁ - 1 : ℕ) : ℝ) * (localLimitConst ^ 2 / (4 * (k₁ : ℝ) ^ 2)) / localLimitConst ^ 2 := by
    have hll1 : localLimitConst ≠ 0 := localLimitConst_pos.ne'
    have hll_ne : localLimitConst ^ 2 ≠ 0 := by positivity
    have hcast : ((k₁ - 1 : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ k₁ by omega), Nat.cast_one]
    have h20 : (20 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk20
    have hsimp : ((k₁ - 1 : ℕ) : ℝ) * (localLimitConst ^ 2 / (4 * (k₁ : ℝ) ^ 2)) /
        localLimitConst ^ 2 = ((k₁ : ℝ) - 1) / (4 * (k₁ : ℝ) ^ 2) := by rw [hcast]; field_simp
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hll_ne : localLimitConst ^ 2 ≠ 0 := by have := localLimitConst_pos; positivity
  calc (((7 / 10 : ℝ) * (c₂ * p_min) * localLimitConst ^ 2) / (8 * (k₁ : ℝ))) * P.real G
      = (localLimitConst ^ 2 * (1 / (8 * (k₁ : ℝ)))) *
          ((c₂ * p_min) * ((7 / 10 : ℝ) * P.real G)) := by ring
    _ ≤ (localLimitConst ^ 2 *
          (((k₁ - 1 : ℕ) : ℝ) * (localLimitConst ^ 2 / (4 * (k₁ : ℝ) ^ 2)) /
            localLimitConst ^ 2)) * P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ (F₂ ∩ G)) := by
        have h1 := le_trans (mul_le_mul_of_nonneg_left hF₂G_prob (by positivity)) hGood_prob; gcongr
    _ = ((k₁ - 1 : ℕ) : ℝ) * (localLimitConst ^ 2 / (4 * (k₁ : ℝ) ^ 2)) *
          P.real (logGoodTargets c k₁ S₂ S₄ b₁ b₃ X ∩ (F₂ ∩ G)) := by field_simp
    _ ≤ P.real ({ω | ∃ j ∈ Finset.Ico b₃ b₄, |aWalk a X j ω| ≤ 3} ∩ G) := hSlab_hit

/-- Almost sure $3$-recurrence of the continuous logarithmic walk `logWalkSeq c` for `c > 0`. -/
theorem ae_isCRecurrentAt_three_const_mul_log {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂P, IsCRecurrentAt (logWalkSeq c) X 3 ω := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let a := logWalkSeq c; let ik := logThresholdIdx c; let k := evenLogSeq
  let γ1 : ℝ := Real.exp (1 / c)
  have hγ1_gt1 : 1 < γ1 := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hc)
  have hγ1_sub_pos : 0 < γ1 - 1 := by linarith
  obtain ⟨c₂, N_clt1, hc₂_pos, h_clt1⟩ := prob_srw_running_max_ge_const hX
    (5 / Real.sqrt (γ1 - 1)) (by positivity)
  obtain ⟨c₃, N_clt2, hc₃_pos, h_clt2⟩ := prob_srw_running_max_ge_const hX 1 (by norm_num)
  let B_big : ℝ := max ((8 + 2 * ((N_clt1 + N_clt2 + 10 : ℕ) : ℝ)) / (γ1 - 1))
    (max (max (8 * c * γ1) (2 * γ1)) (32 / (γ1 - 1) ^ 2))
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp evenLogSeq_gap_eventually
  have h_tendsto_k : Tendsto k atTop atTop := evenLogSeq_tendsto
  obtain ⟨m₂, hm₂⟩ := tendsto_atTop_atTop.mp h_tendsto_k (max 20 N_clt2)
  obtain ⟨m₃, hm₃⟩ := tendsto_atTop_atTop.mp
    (Filter.Tendsto.comp (tendsto_exp_div_pow_four_atTop hc) h_tendsto_k) B_big
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, max m₁ (max m₂ m₃) ≤ m₀ := ⟨_, le_rfl⟩
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun m ↦ ⨆ i ∈ Finset.range (ik (k m + 1)), MeasurableSpace.comap (X i) inferInstance
      mono' := fun i j hij ↦ biSup_mono fun r hr ↦ by
        have hkij : k i ≤ k j := evenLogSeq_strictMono.monotone hij
        have hik : ik (k i + 1) ≤ ik (k j + 1) := Nat.ceil_mono (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hc.le))
        exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hik)
      le' := fun m ↦ iSup₂_le fun r _ ↦ (hX.1 r).comap_le }
  let A : ℕ → Set Ω := fun m ↦
    {ω | ∃ j ∈ Finset.Ico (ik (k m)) (ik (k m + 1)), |aWalk a X j ω| ≤ 3}
  let E : ℕ → Set Ω := fun m ↦
    {ω | |aWalk a X (ik (k m + 1)) ω| < (k (m + 1) : ℝ) * Real.sqrt (ik (k (m + 1)))}
  have hA : ∀ m, MeasurableSet[ℱ m] (A m) := fun m ↦ by
    let ℱm := ⨆ i ∈ Finset.range (ik (k m + 1)), MeasurableSpace.comap (X i) inferInstance
    have heq : A m = ⋃ j ∈ Finset.Ico (ik (k m)) (ik (k m + 1)), {ω | |aWalk a X j ω| ≤ 3} := by
      ext ω; simp [A]
    rw [heq]
    refine MeasurableSet.biUnion
      (Finset.Ico (ik (k m)) (ik (k m + 1))).countable_toSet fun j hj ↦ ?_
    exact measurableSet_le
      (measurable_sum_finset_iSup a (Finset.range j) (Finset.range (ik (k m + 1)))
        (Finset.range_mono (Finset.mem_Ico.mp hj).2.le)).norm measurable_const
  have hE : ∀ m, MeasurableSet[ℱ m] (E m) := fun m ↦ by
    let ℱm := ⨆ i ∈ Finset.range (ik (k m + 1)), MeasurableSpace.comap (X i) inferInstance
    exact measurableSet_lt
      (measurable_sum_finset_iSup a (Finset.range (ik (k m + 1)))
        (Finset.range (ik (k m + 1))) Finset.Subset.rfl).norm measurable_const
  let C_α : ℝ := ((7 / 10 : ℝ) * (c₂ * min c₃ (1 / 5)) * localLimitConst ^ 2) / 8
  have hCα_pos : 0 < C_α := by
    dsimp [C_α]; have := localLimitConst_pos; have := lt_min hc₃_pos (by norm_num : (0 : ℝ) < 1 / 5)
    positivity
  let α : ℕ → ℝ := fun m ↦ if m ≤ m₀ then 0 else C_α / (k m : ℝ)
  have hα_nonneg : ∀ m, 0 ≤ α m := fun m ↦ by dsimp [α]; split_ifs <;> positivity
  have hα_div : ¬ Summable α := not_summable_ite_div_evenLogSeq m₀ hCα_pos
  have hε_sum : Summable (logBadSeq c m₀) :=
    summable_logBadSeq hc fun m hm ↦ hm₁ m (le_trans (le_trans (le_max_left _ _) hm₀) hm)
  have hcond : ∀ m, ∀ G : Set Ω, MeasurableSet[ℱ m] G → G ⊆ E m →
      α (m + 1) * P.real G ≤ P.real (A (m + 1) ∩ G) := by
    intro m G hG hGE
    by_cases hm : m + 1 ≤ m₀
    · simp [α, hm, measureReal_nonneg]
    · simp only [α, hm, ↓reduceIte]
      have hm_ge : max m₁ (max m₂ m₃) ≤ m + 1 := le_trans hm₀ (by omega)
      have hk_m1 := hm₂ (m + 1) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge)
      have hB_m1 := hm₃ (m + 1) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge)
      have hstep := prob_logStep_cond_ge hX hc hc₂_pos hc₃_pos h_clt1 h_clt2
        (le_trans (le_max_left _ _) hk_m1) (le_trans (le_max_right _ _) hk_m1) hB_m1 hG hGE
      dsimp [C_α, A, k] at hstep ⊢; rw [div_div]; exact hstep
  have hlimsup := prob_limsup_eq_one_of_cond_ge_of_summable hA hE hα_nonneg
    (logBadSeq_nonneg c m₀) hα_div hε_sum (prob_compl_logGoodEvent_le hX hc m₀) hcond
  have hlimsup_meas : MeasurableSet (Filter.limsup A atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦
      MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ ℱ.le i _ (hA i)
  have hae_lim : ∀ᵐ ω ∂P, ω ∈ Filter.limsup A atTop := by
    rw [ae_iff]
    simpa [Set.compl_def] using (prob_compl_eq_zero_iff hlimsup_meas).mpr hlimsup
  filter_upwards [hae_lim] with ω hω
  rw [isCRecurrentAt_def, Filter.frequently_atTop]; intro N
  obtain ⟨M_ik, hM_ik⟩ := tendsto_atTop_atTop.mp (tendsto_logThresholdIdx_evenLogSeq hc) N
  obtain ⟨m, hmM, j, hjIco, hj3⟩ :=
    Filter.frequently_atTop.mp (Filter.mem_limsup_iff_frequently_mem.mp hω) M_ik
  exact ⟨j, le_trans (hM_ik m hmM) (Finset.mem_Ico.mp hjIco).1, hj3⟩

/-- **Almost sure $C$-recurrence of the continuous logarithmic walk** (`arXiv:2205.14996`,
Section 4, Theorem 6 `th:contlog`): for every `c > 0` and every `C > 0`, the Rademacher walk with
step sizes `a_i = c ln i` (`i ≥ 2`, `a_0 = a_1 = 0`) visits `[-C, C]` infinitely often almost
surely. -/
theorem ae_isCRecurrentAt_const_mul_log {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᵐ ω ∂P, IsCRecurrentAt (logWalkSeq c) X C ω := by
  let c' : ℝ := (3 / C) * c; have hc' : 0 < c' := by dsimp [c']; positivity
  have hscale_a : logWalkSeq c = fun i ↦ (C / 3) * logWalkSeq c' i := by
    ext i; by_cases h : i < 2 <;> simp [logWalkSeq_def, c', h]; field_simp
  filter_upwards [ae_isCRecurrentAt_three_const_mul_log hX hc'] with ω hω
  have h_iff := isCRecurrentAt_const_mul_iff (show 0 < C / 3 by positivity) (logWalkSeq c') X 3 ω
  rw [← hscale_a, ← (show C = (C / 3) * 3 by ring)] at h_iff; exact h_iff.mpr hω

/-- **Theorem 6 (`th:contlog`, exact 0-based indexing)** (Section 4): for every `c > 0` and every
`C > 0`, the Rademacher walk with 0-based step sizes `a_i = c ln (i + 1)` (corresponding to
1-based `a_k = c ln k`, `k ≥ 1`) visits `[-C, C]` infinitely often almost surely. -/
theorem ae_isCRecurrentAt_const_mul_log_succ {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᵐ ω ∂P, IsCRecurrentAt (fun i : ℕ ↦ c * Real.log ((i + 1 : ℕ) : ℝ)) X C ω := by
  have ha0 : logWalkSeq c 0 = 0 := by simp [logWalkSeq_def]
  have hsucc : (fun i : ℕ ↦ logWalkSeq c (i + 1)) =
      fun i : ℕ ↦ c * Real.log ((i + 1 : ℕ) : ℝ) := by
    ext i; rcases eq_or_ne i 0 with rfl | hi0
    · simp [logWalkSeq_def]
    · rw [logWalkSeq_of_two_le c (by omega)]
  rw [← hsucc]
  exact (ae_isCRecurrentAt_succ_iff hX ha0 C).mpr (ae_isCRecurrentAt_const_mul_log hX hc hC)

/-- **Base-$\gamma$ logarithmic walk $C$-recurrence** (Abstract & Section 4, Theorem 6
`th:contlog`): for every $\gamma > 1$ and every $C > 0$, the Rademacher walk with 0-based step
sizes `a_i = log_γ (i + 1) = ln (i + 1) / ln γ` is almost surely $C$-recurrent. -/
theorem ae_isCRecurrentAt_log_base_succ {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {γ C : ℝ} (hγ : 1 < γ) (hC : 0 < C) :
    ∀ᵐ ω ∂P, IsCRecurrentAt (fun i : ℕ ↦ Real.log ((i + 1 : ℕ) : ℝ) / Real.log γ) X C ω := by
  have hc : 0 < (Real.log γ)⁻¹ := inv_pos.mpr (Real.log_pos hγ)
  have heq : (fun i : ℕ ↦ Real.log ((i + 1 : ℕ) : ℝ) / Real.log γ) =
      fun i : ℕ ↦ (Real.log γ)⁻¹ * Real.log ((i + 1 : ℕ) : ℝ) := by ext i; ring
  rw [heq]; exact ae_isCRecurrentAt_const_mul_log_succ hX hc hC
end MainTheorem
end Papers.arxiv_2205_14996

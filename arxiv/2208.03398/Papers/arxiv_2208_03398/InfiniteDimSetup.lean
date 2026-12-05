module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Geometric Approach For
   Majorizing Measures", arXiv:2208.03398, https://arxiv.org/abs/2208.03398. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Probability.GenericChaining.GammaAlpha
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset

/-!
# Infinite-Dimensional Counterexample Setup in `ℓ¹(ℕ)`

This module sets up the explicit compact subset `counterSet = counterT1 ∪ counterT2` of the
infinite-dimensional Banach space `L1Seq = lp (fun _ : ℕ ↦ ℝ) 1` used to refute the
infinite-dimensional convexity transfer claim in Section 5 of Shih-Yu Chang,
*Geometric Approach For Majorizing Measures* (`arXiv:2208.03398`,
`GeometricApproach_GC_v2.tex`), under standard Lean axioms.

## Main declarations

- `L1Seq`, `l1Basis`, `seqA`, `seqC`, `tsum_seqC_tail_le`: ambient `ℓ¹(ℕ, ℝ)` carrier and
  coordinate decay sequences `a_k = (k + 1)^(-9/20)` and `c_k = (k + 1)^(-8/5)`.
- `counterT1`, `counterT2`, `counterSet`, `isCompact_counterSet`, `diam_counterSet_pos`:
  compact counterexample set with positive diameter.
- `ennrealGamma2_counterSet_pos` and `ennrealGamma2_counterSet_lt_top`: proof that
  `0 < γ₂(counterSet) < ∞`.
- `exists_hamming_separated_finset`: elementary Gilbert–Varshamov Hamming-ball packing lemma
  yielding `2 ^ (M / 2)` subsets of `Fin M` separated in symmetric difference by `> M / 16`.

## Source correspondence

- `\label{sec:Infinite Dimensional T Discussions}` (`GeometricApproach_GC_v2.tex:467-528`):
  infinite-dimensional counterexample domain for `\label{thm:the existence of L}`.

## Mathematical notes

See `InfiniteDimRefutation.lean` and `README.md#formalization-notes` for the formal refutation of
Theorem 4 (`\label{thm:the existence of L}`).
-/

open scoped ENNReal
open Filter Metric ProbabilityTheory Set Topology

namespace Papers.arxiv_2208_03398

public section

/-! ### 1. Ambient Space and Coordinate Sequences -/

/-- The infinite-dimensional Banach space `ℓ¹(ℕ, ℝ)`. -/
abbrev L1Seq : Type := lp (fun _ : ℕ ↦ ℝ) 1

/-- Slowly decaying coordinate sequence `a_k = (k + 1) ^ (-9/20)` supported on even coordinates. -/
noncomputable def seqA (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-(9 / 20 : ℝ))

lemma seqA_def (k : ℕ) : seqA k = ((k : ℝ) + 1) ^ (-(9 / 20 : ℝ)) := by rfl

/-- Summable coordinate sequence `c_k = (k + 1) ^ (-8/5)` bounding odd coordinates. -/
noncomputable def seqC (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-(8 / 5 : ℝ))

lemma seqC_def (k : ℕ) : seqC k = ((k : ℝ) + 1) ^ (-(8 / 5 : ℝ)) := by rfl

theorem seqA_pos (k : ℕ) : 0 < seqA k := by
  rw [seqA_def]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem seqA_le_one (k : ℕ) : seqA k ≤ 1 := by
  rw [seqA_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)

theorem seqA_anti : Antitone seqA := by
  intro i j hij
  rw [seqA_def, seqA_def]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [Nat.cast_le (α := ℝ).mpr hij]) (by norm_num)

theorem tendsto_seqA_zero : Tendsto seqA atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (tendsto_rpow_neg_atTop (by norm_num)).comp h1

theorem seqC_pos (k : ℕ) : 0 < seqC k := by
  rw [seqC_def]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem seqC_le_one (k : ℕ) : seqC k ≤ 1 := by
  rw [seqC_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)

theorem seqC_anti : Antitone seqC := by
  intro i j hij
  rw [seqC_def, seqC_def]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [Nat.cast_le (α := ℝ).mpr hij]) (by norm_num)

theorem summable_seqC : Summable seqC := by
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(8 / 5 : ℝ))) := by
    have h := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 8 / 5)
    convert h using 1
    ext n
    rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  have hshift := (summable_nat_add_iff 1).mpr hbase
  convert hshift using 1
  ext k
  simp [seqC_def]

private lemma seqC_le_telescope {m : ℕ} (hm : 1 ≤ m) :
    seqC m ≤ (5 / 3 : ℝ) * ((m : ℝ) ^ (-(3 / 5 : ℝ)) - ((m + 1 : ℕ) : ℝ) ^ (-(3 / 5 : ℝ))) := by
  set a : ℝ := (m : ℝ)
  set b : ℝ := ((m + 1 : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hm
  have hb_eq : b = a + 1 := by dsimp [a, b]; push_cast; ring
  have hb : 0 < b := by linarith
  have hpoly : ((5 * a + 8) * a ^ (3 / 5 : ℝ)) ^ 5 ≤ (5 * b ^ (8 / 5 : ℝ)) ^ 5 := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha.le,
      ← Real.rpow_natCast (b ^ _), ← Real.rpow_mul hb.le]
    have h1 : (3 / 5 : ℝ) * (5 : ℕ) = (3 : ℕ) := by norm_num
    have h2 : (8 / 5 : ℝ) * (5 : ℕ) = (8 : ℕ) := by norm_num
    rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast, hb_eq]
    have hdiff : 5 ^ 5 * (a + 1) ^ 8 - (5 * a + 8) ^ 5 * a ^ 3 =
        7500 * a ^ 6 + 47000 * a ^ 5 + 116350 * a ^ 4 + 142232 * a ^ 3 +
          87500 * a ^ 2 + 25000 * a + 3125 := by ring
    have hnn : 0 ≤ 5 ^ 5 * (a + 1) ^ 8 - (5 * a + 8) ^ 5 * a ^ 3 := by
      rw [hdiff]; positivity
    linarith
  have hbase : (5 * a + 8) * a ^ (3 / 5 : ℝ) ≤ 5 * b ^ (8 / 5 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hstrict := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 5 ≠ 0)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hbase
    (mul_nonneg (Real.rpow_nonneg ha.le (-(3 / 5 : ℝ))) (Real.rpow_nonneg hb.le (-(8 / 5 : ℝ))))
  have hlhs : (5 * a + 8) * a ^ (3 / 5 : ℝ) * (a ^ (-(3 / 5 : ℝ)) * b ^ (-(8 / 5 : ℝ))) =
      3 * b ^ (-(8 / 5 : ℝ)) + 5 * b ^ (-(3 / 5 : ℝ)) := by
    have ha_cancel : a ^ (3 / 5 : ℝ) * a ^ (-(3 / 5 : ℝ)) = 1 := by
      rw [← Real.rpow_add ha]; norm_num
    have hb_step : b * b ^ (-(8 / 5 : ℝ)) = b ^ (-(3 / 5 : ℝ)) := by
      rw [show b * b ^ (-(8 / 5 : ℝ)) = b ^ (1 : ℝ) * b ^ (-(8 / 5 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hb]
      norm_num
    calc
      (5 * a + 8) * a ^ (3 / 5 : ℝ) * (a ^ (-(3 / 5 : ℝ)) * b ^ (-(8 / 5 : ℝ)))
          = (5 * a + 8) * (a ^ (3 / 5 : ℝ) * a ^ (-(3 / 5 : ℝ))) * b ^ (-(8 / 5 : ℝ)) := by ring
      _ = (3 + 5 * b) * b ^ (-(8 / 5 : ℝ)) := by rw [ha_cancel, mul_one, hb_eq]; ring
      _ = 3 * b ^ (-(8 / 5 : ℝ)) + 5 * (b * b ^ (-(8 / 5 : ℝ))) := by ring
      _ = 3 * b ^ (-(8 / 5 : ℝ)) + 5 * b ^ (-(3 / 5 : ℝ)) := by rw [hb_step]
  have hrhs : 5 * b ^ (8 / 5 : ℝ) * (a ^ (-(3 / 5 : ℝ)) * b ^ (-(8 / 5 : ℝ))) =
      5 * a ^ (-(3 / 5 : ℝ)) := by
    have hb_cancel : b ^ (8 / 5 : ℝ) * b ^ (-(8 / 5 : ℝ)) = 1 := by
      rw [← Real.rpow_add hb]; norm_num
    calc
      5 * b ^ (8 / 5 : ℝ) * (a ^ (-(3 / 5 : ℝ)) * b ^ (-(8 / 5 : ℝ)))
          = 5 * a ^ (-(3 / 5 : ℝ)) * (b ^ (8 / 5 : ℝ) * b ^ (-(8 / 5 : ℝ))) := by ring
      _ = 5 * a ^ (-(3 / 5 : ℝ)) := by rw [hb_cancel, mul_one]
  rw [hlhs, hrhs] at hmul
  have hseq : seqC m = b ^ (-(8 / 5 : ℝ)) := by simp [seqC_def, b]
  rw [hseq]
  linarith

theorem tsum_seqC_tail_le (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℕ, seqC (k + N) ≤ (5 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) := by
  have hsum : Summable (fun k : ℕ ↦ seqC (k + N)) :=
    (summable_nat_add_iff N).mpr summable_seqC
  refine hsum.tsum_le_of_sum_range_le (fun n ↦ ?_)
  have hstep : ∀ k ∈ Finset.range n,
      seqC (k + N) ≤ (5 / 3 : ℝ) *
        (((k + N : ℕ) : ℝ) ^ (-(3 / 5 : ℝ)) - (((k + 1) + N : ℕ) : ℝ) ^ (-(3 / 5 : ℝ))) := by
    intro k _
    simpa [Nat.add_right_comm] using seqC_le_telescope (Nat.le_add_left_of_le hN)
  calc
    ∑ k ∈ Finset.range n, seqC (k + N)
        ≤ ∑ k ∈ Finset.range n, (5 / 3 : ℝ) *
            (((k + N : ℕ) : ℝ) ^ (-(3 / 5 : ℝ)) -
              (((k + 1) + N : ℕ) : ℝ) ^ (-(3 / 5 : ℝ))) :=
          Finset.sum_le_sum hstep
    _ = (5 / 3 : ℝ) * ∑ k ∈ Finset.range n,
          (((k + N : ℕ) : ℝ) ^ (-(3 / 5 : ℝ)) -
            (((k + 1) + N : ℕ) : ℝ) ^ (-(3 / 5 : ℝ))) := by
          rw [← Finset.mul_sum]
    _ = (5 / 3 : ℝ) * (((0 + N : ℕ) : ℝ) ^ (-(3 / 5 : ℝ)) -
          ((n + N : ℕ) : ℝ) ^ (-(3 / 5 : ℝ))) := by
          rw [Finset.sum_range_sub' (fun k ↦ ((k + N : ℕ) : ℝ) ^ (-(3 / 5 : ℝ))) n]
    _ ≤ (5 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) := by
          have hnonneg : 0 ≤ ((n + N : ℕ) : ℝ) ^ (-(3 / 5 : ℝ)) := by positivity
          simp only [zero_add]
          linarith

/-- Standard basis vector `e_i` in `L1Seq = ℓ¹(ℕ, ℝ)`. -/
noncomputable def l1Basis (i : ℕ) : L1Seq := lp.single 1 i (1 : ℝ)

lemma l1Basis_def (i : ℕ) : l1Basis i = lp.single 1 i (1 : ℝ) := by rfl

@[simp]
theorem l1Basis_apply (i j : ℕ) : l1Basis i j = if j = i then 1 else 0 := by
  rw [l1Basis_def, lp.single_apply]
  simp [Pi.single_apply]

@[simp]
theorem norm_l1Basis (i : ℕ) : ‖l1Basis i‖ = 1 := by
  rw [l1Basis_def, lp.norm_single (by norm_num), Real.norm_eq_abs, abs_one]

theorem norm_smul_l1Basis (c : ℝ) (i : ℕ) : ‖c • l1Basis i‖ = |c| := by
  rw [norm_smul, norm_l1Basis, mul_one, Real.norm_eq_abs]

theorem norm_l1_eq_tsum (x : L1Seq) : ‖x‖ = ∑' i : ℕ, |x i| := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  have h := lp.norm_eq_tsum_rpow hp x
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs] at h
  exact h

theorem norm_sub_l1_eq_tsum (x y : L1Seq) : ‖x - y‖ = ∑' i : ℕ, |x i - y i| := by
  simpa using norm_l1_eq_tsum (x - y)

private lemma summable_abs_l1 (x : L1Seq) : Summable (fun i : ℕ ↦ |x i|) := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  have h := lp.memℓp x
  rw [memℓp_gen_iff hp] at h
  simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h

private lemma abs_apply_le_norm_l1 (x : L1Seq) (i : ℕ) : |x i| ≤ ‖x‖ := by
  have h := lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0) x i
  simpa [Real.norm_eq_abs] using h

private lemma continuous_eval_l1 (i : ℕ) : Continuous (fun x : L1Seq ↦ x i) := by
  refine LipschitzWith.continuous (K := 1) fun x y ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, dist_eq_norm]
  simpa using abs_apply_le_norm_l1 (x - y) i

private lemma tsum_nat_eq_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    ∑' i : ℕ, f i = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
  have heven : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf.comp_injective (fun _ _ h ↦ by omega)
  have hodd : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf.comp_injective (fun _ _ h ↦ by omega)
  have hpair : Summable (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) := heven.add hodd
  rw [← heven.tsum_add hodd]
  have hlim1 : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (2 * n), f i) atTop (𝓝 (∑' i, f i)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone
      (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩))
  have hlim2 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)))
      atTop (𝓝 (∑' k, (f (2 * k) + f (2 * k + 1)))) :=
    hpair.hasSum.tendsto_sum_nat
  have heq : ∀ n : ℕ,
      ∑ i ∈ Finset.range (2 * n), f i = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
  exact tendsto_nhds_unique hlim1 (by simpa [heq] using hlim2)

/-! ### 2. The Compact Sets `counterT1`, `counterT2`, and `counterSet` -/

/-- The discrete sequence `{0} ∪ {a_k e_{2k}}` on even coordinates. -/
noncomputable def counterT1 : Set L1Seq :=
  {0} ∪ Set.range (fun k : ℕ ↦ seqA k • l1Basis (2 * k))

lemma counterT1_def :
    counterT1 = {0} ∪ Set.range (fun k : ℕ ↦ seqA k • l1Basis (2 * k)) := by rfl

@[simp]
theorem mem_counterT1_iff {x : L1Seq} :
    x ∈ counterT1 ↔ x = 0 ∨ ∃ k : ℕ, seqA k • l1Basis (2 * k) = x := by rfl

/-- The compact convex Hilbert-brick-like box `∏ [0, c_k]` on odd coordinates. -/
def counterT2 : Set L1Seq :=
  {x : L1Seq | (∀ k : ℕ, x (2 * k) = 0) ∧
    (∀ k : ℕ, 0 ≤ x (2 * k + 1) ∧ x (2 * k + 1) ≤ seqC k)}

lemma counterT2_def :
    counterT2 = {x : L1Seq | (∀ k : ℕ, x (2 * k) = 0) ∧
      (∀ k : ℕ, 0 ≤ x (2 * k + 1) ∧ x (2 * k + 1) ≤ seqC k)} := by rfl

@[simp]
theorem mem_counterT2_iff {x : L1Seq} :
    x ∈ counterT2 ↔ (∀ k : ℕ, x (2 * k) = 0) ∧
      (∀ k : ℕ, 0 ≤ x (2 * k + 1) ∧ x (2 * k + 1) ≤ seqC k) := by rfl

/-- The compact union `counterSet = counterT1 ∪ counterT2 ⊆ ℓ¹(ℕ, ℝ)`. -/
noncomputable def counterSet : Set L1Seq := counterT1 ∪ counterT2

lemma counterSet_def : counterSet = counterT1 ∪ counterT2 := by rfl

@[simp]
theorem mem_counterSet_iff {x : L1Seq} :
    x ∈ counterSet ↔ x ∈ counterT1 ∨ x ∈ counterT2 := by rfl

theorem zero_mem_counterT1 : (0 : L1Seq) ∈ counterT1 := Or.inl rfl

theorem zero_mem_counterT2 : (0 : L1Seq) ∈ counterT2 := by
  rw [mem_counterT2_iff]
  refine ⟨fun k ↦ by simp, fun k ↦ ⟨by simp, by simpa using (seqC_pos k).le⟩⟩

theorem zero_mem_counterSet : (0 : L1Seq) ∈ counterSet := Or.inl zero_mem_counterT1

theorem counterSet_nonempty : counterSet.Nonempty := ⟨0, zero_mem_counterSet⟩

theorem convex_counterT2 : Convex ℝ counterT2 := by
  intro x hx y hy a b ha hb hab
  rw [mem_counterT2_iff] at hx hy ⊢
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hx.1 k, hy.1 k, mul_zero, add_zero]
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha (hx.2 k).1) (mul_nonneg hb (hy.2 k).1), ?_⟩
    calc
      a * x (2 * k + 1) + b * y (2 * k + 1)
          ≤ a * seqC k + b * seqC k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 k).2 ha)
          (mul_le_mul_of_nonneg_left (hy.2 k).2 hb)
      _ = (a + b) * seqC k := by ring
      _ = seqC k := by rw [hab, one_mul]

theorem isCompact_counterT1 : IsCompact counterT1 := by
  have hlim : Tendsto (fun k : ℕ ↦ seqA k • l1Basis (2 * k)) atTop (𝓝 (0 : L1Seq)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun k : ℕ ↦ ‖seqA k • l1Basis (2 * k)‖) = seqA := by
      ext k
      rw [norm_smul_l1Basis, abs_of_pos (seqA_pos k)]
    rw [hnorm]
    exact tendsto_seqA_zero
  rw [counterT1_def, ← Set.insert_eq]
  exact hlim.isCompact_insert_range

private lemma isClosed_counterT2 : IsClosed counterT2 := by
  have h1 : IsClosed {x : L1Seq | ∀ k : ℕ, x (2 * k) = 0} := by
    have heq : {x : L1Seq | ∀ k : ℕ, x (2 * k) = 0} =
        ⋂ k : ℕ, (fun x : L1Seq ↦ x (2 * k)) ⁻¹' {0} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_singleton.preimage (continuous_eval_l1 (2 * k))
  have h2 : IsClosed {x : L1Seq | ∀ k : ℕ, 0 ≤ x (2 * k + 1) ∧ x (2 * k + 1) ≤ seqC k} := by
    have heq : {x : L1Seq | ∀ k : ℕ, 0 ≤ x (2 * k + 1) ∧ x (2 * k + 1) ≤ seqC k} =
        ⋂ k : ℕ, (fun x : L1Seq ↦ x (2 * k + 1)) ⁻¹' Icc 0 (seqC k) := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (continuous_eval_l1 (2 * k + 1))
  exact h1.inter h2

private noncomputable def gridPt (N m : ℕ) (a : Fin N → Fin m) : L1Seq :=
  ∑ j : Fin N, (((a j : ℕ) : ℝ) / (m : ℝ) * seqC j) • l1Basis (2 * j + 1)

private lemma gridPt_apply_even (N m : ℕ) (a : Fin N → Fin m) (k : ℕ) :
    gridPt N m a (2 * k) = 0 := by
  classical
  have hsum : ∀ (s : Finset (Fin N)),
      (∑ j ∈ s, (((a j : ℕ) : ℝ) / (m : ℝ) * seqC j) • l1Basis (2 * j + 1)) (2 * k) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, lp.coeFn_add, Pi.add_apply, ih, add_zero, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, l1Basis_apply, ite_eq_right_iff.mpr (by omega), mul_zero]
  exact hsum Finset.univ

private lemma gridPt_apply_odd_lt (N m : ℕ) (a : Fin N → Fin m) (j : Fin N) :
    gridPt N m a (2 * (j : ℕ) + 1) = ((a j : ℕ) : ℝ) / (m : ℝ) * seqC j := by
  classical
  have hsum : ∀ (s : Finset (Fin N)),
      (∑ i ∈ s, (((a i : ℕ) : ℝ) / (m : ℝ) * seqC i) • l1Basis (2 * i + 1)) (2 * (j : ℕ) + 1) =
        if j ∈ s then ((a j : ℕ) : ℝ) / (m : ℝ) * seqC j else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, l1Basis_apply]
      by_cases hji : j = i
      · subst hji
        simp [hi]
      · have hne : 2 * (j : ℕ) + 1 ≠ 2 * (i : ℕ) + 1 := fun h ↦ hji (Fin.ext (by omega))
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero, zero_add]
        simp [hji]
  simpa [gridPt] using hsum Finset.univ

private lemma gridPt_apply_odd_ge (N m : ℕ) (a : Fin N → Fin m) {k : ℕ} (hk : N ≤ k) :
    gridPt N m a (2 * k + 1) = 0 := by
  classical
  have hsum : ∀ (s : Finset (Fin N)),
      (∑ i ∈ s, (((a i : ℕ) : ℝ) / (m : ℝ) * seqC i) • l1Basis (2 * i + 1)) (2 * k + 1) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, lp.coeFn_add, Pi.add_apply, ih, add_zero, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, l1Basis_apply, ite_eq_right_iff.mpr (by omega), mul_zero]
  simpa [gridPt] using hsum Finset.univ

private lemma exists_grid_approx_coord {t c : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t) (htc : t ≤ c)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : Fin m, |t - ((q : ℕ) : ℝ) / (m : ℝ) * c| ≤ c / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let idx : ℕ := min (m - 1) ⌊(t / c) * (m : ℝ)⌋₊
  have hidx_lt : idx < m := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hm zero_lt_one)
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  by_cases hle : ⌊(t / c) * (m : ℝ)⌋₊ ≤ m - 1
  · have hidx : idx = ⌊(t / c) * (m : ℝ)⌋₊ := min_eq_right hle
    have h1 : (idx : ℝ) ≤ (t / c) * (m : ℝ) := by rw [hidx]; exact Nat.floor_le (by positivity)
    have h2 : (t / c) * (m : ℝ) < (idx : ℝ) + 1 := by rw [hidx]; exact Nat.lt_floor_add_one _
    have hlower : ((idx : ℝ) / (m : ℝ)) * c ≤ t := by
      have h' := (mul_le_mul_iff_left₀ hc).mpr ((div_le_iff₀ hm_pos).mpr h1)
      rwa [div_mul_cancel₀ _ hc.ne'] at h'
    have hupper : t ≤ ((idx : ℝ) / (m : ℝ)) * c + c / (m : ℝ) := by
      have h' : t / c ≤ ((idx : ℝ) + 1) / (m : ℝ) := ((lt_div_iff₀ hm_pos).mpr h2).le
      have h'' := (mul_le_mul_iff_left₀ hc).mpr h'
      rw [div_mul_cancel₀ _ hc.ne'] at h''
      linarith [show ((idx : ℝ) + 1) / (m : ℝ) * c = (idx : ℝ) / (m : ℝ) * c + c / (m : ℝ) by ring]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · push Not at hle
    have hidx : idx = m - 1 := min_eq_left hle.le
    have hfl : (m : ℝ) ≤ (t / c) * (m : ℝ) :=
      le_trans (Nat.cast_le.mpr (by omega : m ≤ ⌊(t / c) * (m : ℝ)⌋₊))
        (Nat.floor_le (by positivity))
    have hidx_cast : (idx : ℝ) = (m : ℝ) - 1 := by rw [hidx, Nat.cast_sub hm, Nat.cast_one]
    have hlower : ((idx : ℝ) / (m : ℝ)) * c ≤ t := by
      have h1 : ((m : ℝ) - 1) / (m : ℝ) ≤ t / c := (div_le_iff₀ hm_pos).mpr (by linarith)
      have h' := (mul_le_mul_iff_left₀ hc).mpr h1
      rw [div_mul_cancel₀ _ hc.ne', ← hidx_cast] at h'
      exact h'
    rw [abs_of_nonneg (by linarith)]
    have hcalc : ((idx : ℝ) / (m : ℝ)) * c = c - c / (m : ℝ) := by
      rw [hidx_cast]; field_simp [hm_pos.ne']
    linarith

private lemma hasExternalQuasiCover_counterT2_grid {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    HasExternalQuasiCover counterT2 dist (m ^ N)
      ((∑' j : ℕ, seqC j) / (m : ℝ) + (5 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ))) := by
  classical
  refine ⟨Finset.univ.image (gridPt N m), ?_, ?_⟩
  · calc
      (Finset.univ.image (gridPt N m)).card ≤ (Finset.univ : Finset (Fin N → Fin m)).card :=
        Finset.card_image_le
      _ = m ^ N := by simp
  · intro x hx
    rw [mem_counterT2_iff] at hx
    choose a ha using fun j : Fin N ↦
      exists_grid_approx_coord (seqC_pos j) (hx.2 j).1 (hx.2 j).2 hm
    refine ⟨gridPt N m a, Finset.mem_image_of_mem _ (Finset.mem_univ a), ?_⟩
    rw [dist_eq_norm, norm_sub_l1_eq_tsum]
    have hs : Summable (fun i : ℕ ↦ |x i - gridPt N m a i|) := by
      simpa using summable_abs_l1 (x - gridPt N m a)
    rw [tsum_nat_eq_even_add_odd hs]
    have heven : ∑' k : ℕ, |x (2 * k) - gridPt N m a (2 * k)| = 0 := by
      simp [hx.1, gridPt_apply_even]
    rw [heven, zero_add]
    have hodd_sum : Summable (fun k : ℕ ↦ |x (2 * k + 1) - gridPt N m a (2 * k + 1)|) :=
      hs.comp_injective (fun _ _ h ↦ by omega)
    rw [← hodd_sum.sum_add_tsum_nat_add N]
    have hhead : ∑ j ∈ Finset.range N, |x (2 * j + 1) - gridPt N m a (2 * j + 1)| ≤
        (∑' j : ℕ, seqC j) / (m : ℝ) := by
      have h1 : ∑ j ∈ Finset.range N, |x (2 * j + 1) - gridPt N m a (2 * j + 1)| ≤
          ∑ j ∈ Finset.range N, seqC j / (m : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjN : j < N := Finset.mem_range.mp hj
        simpa [gridPt_apply_odd_lt N m a ⟨j, hjN⟩] using ha ⟨j, hjN⟩
      have h3 : ∑ j ∈ Finset.range N, seqC j ≤ ∑' j : ℕ, seqC j :=
        summable_seqC.sum_le_tsum (Finset.range N) (fun j _ ↦ (seqC_pos j).le)
      rw [← Finset.sum_div] at h1
      exact h1.trans (div_le_div_of_nonneg_right h3 (Nat.cast_nonneg m))
    have htail : ∑' k : ℕ, |x (2 * (k + N) + 1) - gridPt N m a (2 * (k + N) + 1)| ≤
        (5 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) := by
      have hterm : ∀ k : ℕ,
          |x (2 * (k + N) + 1) - gridPt N m a (2 * (k + N) + 1)| ≤ seqC (k + N) := by
        intro k
        rw [gridPt_apply_odd_ge N m a (Nat.le_add_left N k), sub_zero,
          abs_of_nonneg (hx.2 (k + N)).1]
        exact (hx.2 (k + N)).2
      exact (((summable_nat_add_iff N).mpr hodd_sum).tsum_le_tsum hterm
        ((summable_nat_add_iff N).mpr summable_seqC)).trans (tsum_seqC_tail_le N hN)
    linarith

theorem isCompact_counterT2 : IsCompact counterT2 := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, isClosed_counterT2.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have htend_N : Tendsto (fun N : ℕ ↦ (5 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (5 / 3 : ℝ)
  have htend_m : Tendsto (fun m : ℕ ↦ (∑' j : ℕ, seqC j) / (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (∑' j : ℕ, seqC j)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend_N) (ε / 2) (by linarith)
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp htend_m) (ε / 2) (by linarith)
  let N : ℕ := max 1 N₀
  let m : ℕ := max 1 m₀
  have hN_lt : (5 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) < ε / 2 := by
    have h := hN₀ N (le_max_right 1 N₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hm_lt : (∑' j : ℕ, seqC j) / (m : ℝ) < ε / 2 := by
    have h := hm₀ m (le_max_right 1 m₀)
    have hsum_nn : 0 ≤ ∑' j : ℕ, seqC j := tsum_nonneg fun j ↦ (seqC_pos j).le
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  obtain ⟨F, _, hcov⟩ := hasExternalQuasiCover_counterT2_grid (le_max_left 1 N₀) (le_max_left 1 m₀)
  refine ⟨(F : Set L1Seq), F.finite_toSet, fun x hx ↦ ?_⟩
  obtain ⟨y, hyF, hxy⟩ := hcov x hx
  exact mem_iUnion₂.mpr ⟨y, hyF, by rw [mem_ball]; linarith⟩

theorem isCompact_counterSet : IsCompact counterSet :=
  isCompact_counterT1.union isCompact_counterT2

theorem diam_counterSet_pos : 0 < Metric.diam counterSet := by
  have hbdd : Bornology.IsBounded counterSet := isCompact_counterSet.isBounded
  have he0 : l1Basis 0 ∈ counterSet := by
    refine Or.inl (Or.inr ⟨0, ?_⟩)
    have ha0 : seqA 0 = 1 := by simp [seqA_def]
    simp [ha0]
  have hdist : dist (l1Basis 0) 0 = 1 := by rw [dist_zero_right, norm_l1Basis]
  calc
    (0 : ℝ) < 1 := zero_lt_one
    _ = dist (l1Basis 0) 0 := hdist.symm
    _ ≤ Metric.diam counterSet := Metric.dist_le_diam_of_mem hbdd he0 zero_mem_counterSet

/-! ### 3. Finiteness and Positivity of `γ₂(counterSet)` -/

private lemma two_mul_le_two_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have h1 : 2 ≤ 2 ^ (k + 1) := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
      rw [pow_succ']
      omega

private noncomputable def radiusT1 (k : ℕ) : ℝ := seqA (2 ^ (2 ^ k) - 1)

private lemma hasExternalQuasiCover_counterT1 (k : ℕ) :
    HasExternalQuasiCover counterT1 dist (2 ^ (2 ^ k)) (radiusT1 k) := by
  classical
  let M : ℕ := 2 ^ (2 ^ k) - 1
  have hpos : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_pow _ _ (by norm_num)
  let F : Finset L1Seq :=
    insert 0 ((Finset.range M).image (fun j ↦ seqA j • l1Basis (2 * j)))
  refine ⟨F, ?_, ?_⟩
  · calc
      F.card ≤ ((Finset.range M).image (fun j ↦ seqA j • l1Basis (2 * j))).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ (Finset.range M).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = M + 1 := by rw [Finset.card_range]
      _ = 2 ^ (2 ^ k) := by omega
  · intro x hx
    rcases mem_counterT1_iff.mp hx with rfl | ⟨j, rfl⟩
    · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
      simpa [radiusT1] using (seqA_pos M).le
    · by_cases hj : j < M
      · refine ⟨seqA j • l1Basis (2 * j),
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)), ?_⟩
        simpa [radiusT1] using (seqA_pos M).le
      · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
        rw [dist_zero_right, norm_smul_l1Basis, abs_of_pos (seqA_pos j)]
        exact seqA_anti (Nat.le_of_not_lt hj)

private lemma summable_weight_radiusT1 :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * radiusT1 k) := by
  have hgeom : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ k) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (seqA_pos _).le)
    (fun k ↦ ?_) hgeom
  have h1 : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_pow _ _ (by norm_num)
  have hcast : ((2 ^ (2 ^ k) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (2 ^ k : ℕ) := by
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
    norm_cast
  have hrad : radiusT1 k = (2 : ℝ) ^ (-(9 / 20 : ℝ) * (2 ^ k : ℕ)) := by
    rw [radiusT1, seqA_def, hcast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hmul : (2 : ℝ) ^ ((k : ℝ) / 2) * radiusT1 k =
      (2 : ℝ) ^ ((k : ℝ) / 2 - (9 / 20 : ℝ) * (2 ^ k : ℕ)) := by
    rw [hrad, ← Real.rpow_add zero_lt_two]
    ring_nf
  have h2k : (2 * k : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast two_mul_le_two_pow k
  rw [hmul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

private lemma ennreal_tsum_ofReal_mul_lt_top {f g : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (hsum : Summable (fun k ↦ f k * g k)) :
    (∑' k : ℕ, ENNReal.ofReal (f k) * ENNReal.ofReal (g k)) < ⊤ := by
  have heq : (∑' k : ℕ, ENNReal.ofReal (f k) * ENNReal.ofReal (g k)) =
      ENNReal.ofReal (∑' k : ℕ, f k * g k) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hf k) (hg k)) hsum]
    congr 1; ext k; exact (ENNReal.ofReal_mul (hf k)).symm
  rw [heq]
  exact ENNReal.ofReal_lt_top

theorem ennrealGamma2_counterT1_lt_top :
    ProbabilityTheory.ennrealGamma2 counterT1 dist < ⊤ := by
  rw [← ennrealGammaAlpha_two_eq_ennrealGamma2]
  have hle := isPseudoQuasiMetric_dist.ennrealGammaAlpha_le_of_externalCovers (2 : ℝ)
    hasExternalQuasiCover_counterT1
  refine lt_of_le_of_lt hle
    (ENNReal.add_lt_top.mpr ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩)
  · rw [quasiEDiam_dist_eq]
    exact (Metric.isBounded_iff_ediam_ne_top.mp isCompact_counterT1.isBounded).lt_top
  · exact ennreal_tsum_ofReal_mul_lt_top (fun _ ↦ by positivity)
      (fun _ ↦ (seqA_pos _).le) summable_weight_radiusT1

private noncomputable def radiusT2 (k : ℕ) : ℝ :=
  if k = 0 then
    (∑' j : ℕ, seqC j) / 2 + (5 / 3 : ℝ)
  else
    (∑' j : ℕ, seqC j) / ((2 ^ k : ℕ) : ℝ) +
      (5 / 3 : ℝ) * (((2 ^ k / k : ℕ) : ℝ)) ^ (-(3 / 5 : ℝ))

private lemma radiusT2_nonneg (k : ℕ) : 0 ≤ radiusT2 k := by
  have hsum_nn : 0 ≤ ∑' j : ℕ, seqC j := tsum_nonneg fun j ↦ (seqC_pos j).le
  rw [radiusT2]
  split_ifs <;> positivity

private lemma hasExternalQuasiCover_counterT2 (k : ℕ) :
    HasExternalQuasiCover counterT2 dist (2 ^ (2 ^ k)) (radiusT2 k) := by
  rcases k with _ | k
  · simpa [radiusT2] using
      hasExternalQuasiCover_counterT2_grid (N := 1) (m := 2) le_rfl (by norm_num)
  · set n : ℕ := k + 1
    have hn_pos : 0 < n := Nat.succ_pos k
    have hle_pow : n ≤ 2 ^ n := by have h2 := two_mul_le_two_pow n; omega
    have hN_pos : 1 ≤ 2 ^ n / n := (Nat.le_div_iff_mul_le hn_pos).mpr (by simpa using hle_pow)
    have h := hasExternalQuasiCover_counterT2_grid (N := 2 ^ n / n) (m := 2 ^ n) hN_pos
      (Nat.one_le_pow _ _ (by norm_num))
    have hcard : (2 ^ n) ^ (2 ^ n / n) ≤ 2 ^ (2 ^ n) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le (2 ^ n) n)
    have hrad : radiusT2 n = (∑' j : ℕ, seqC j) / ((2 ^ n : ℕ) : ℝ) +
        (5 / 3 : ℝ) * (((2 ^ n / n : ℕ) : ℝ)) ^ (-(3 / 5 : ℝ)) := by simp [radiusT2, n]
    rw [hrad]
    exact h.mono_card hcard

private lemma summable_weight_radiusT2 :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * radiusT2 k) := by
  rw [← summable_nat_add_iff 1]
  have hpart1 : Summable (fun k : ℕ ↦
      (∑' j : ℕ, seqC j) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1)) := by
    have hg : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) :=
      summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
    exact ((summable_nat_add_iff 1).mpr hg).mul_left _
  have hpart2 : Summable (fun k : ℕ ↦
      ((5 / 3 : ℝ) * (2 : ℝ) ^ (3 / 5 : ℝ)) *
        (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ (k + 1))) := by
    have hr_lt : ‖(2 : ℝ) ^ (-(1 / 10 : ℝ))‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    have hg := summable_pow_mul_geometric_of_norm_lt_one 1 hr_lt
    have hg' : Summable (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ (k + 1)) := by
      simpa [pow_one] using (summable_nat_add_iff 1).mpr hg
    exact hg'.mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (radiusT2_nonneg _))
    (fun k ↦ ?_) (hpart1.add hpart2)
  set n : ℕ := k + 1
  have hn_pos : 0 < n := Nat.succ_pos k
  have hle_pow : n ≤ 2 ^ n := by have h2 := two_mul_le_two_pow n; omega
  have hN_pos : 1 ≤ 2 ^ n / n := (Nat.le_div_iff_mul_le hn_pos).mpr (by simpa using hle_pow)
  have hdiv_le : 2 ^ n ≤ (2 ^ n / n) * (2 * n) := by
    have h1 : 2 ^ n / n + 1 ≤ 2 * (2 ^ n / n) := by omega
    calc
      2 ^ n ≤ n * (2 ^ n / n + 1) := (Nat.lt_mul_div_succ (2 ^ n) hn_pos).le
      _ ≤ n * (2 * (2 ^ n / n)) := Nat.mul_le_mul_left n h1
      _ = (2 ^ n / n) * (2 * n) := by ring
  have hN_lower : ((2 ^ n : ℕ) : ℝ) / (2 * (n : ℝ)) ≤ ((2 ^ n / n : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hdiv_le
  have hterm1 : (2 : ℝ) ^ ((n : ℝ) / 2) * ((∑' j : ℕ, seqC j) / ((2 ^ n : ℕ) : ℝ)) =
      (∑' j : ℕ, seqC j) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
    have hpow : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    rw [hpow, mul_div_left_comm, ← Real.rpow_sub zero_lt_two, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hterm2 : (2 : ℝ) ^ ((n : ℝ) / 2) *
      ((5 / 3 : ℝ) * (((2 ^ n / n : ℕ) : ℝ)) ^ (-(3 / 5 : ℝ))) ≤
      ((5 / 3 : ℝ) * (2 : ℝ) ^ (3 / 5 : ℝ)) *
        ((n : ℝ) * ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ n) := by
    have hrpow_le : (((2 ^ n / n : ℕ) : ℝ)) ^ (-(3 / 5 : ℝ)) ≤
        (((2 ^ n : ℕ) : ℝ) / (2 * (n : ℝ))) ^ (-(3 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hN_lower (by norm_num)
    have hsplit : (((2 ^ n : ℕ) : ℝ) / (2 * (n : ℝ))) ^ (-(3 / 5 : ℝ)) =
        (2 : ℝ) ^ (-(3 / 5 : ℝ) * (n : ℝ)) * ((2 : ℝ) ^ (3 / 5 : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (Nat.cast_nonneg n), neg_neg]
      have hpow : ((2 ^ n : ℕ) : ℝ) ^ (-(3 / 5 : ℝ)) = (2 : ℝ) ^ (-(3 / 5 : ℝ) * (n : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        ring_nf
      rw [hpow]
    have hn_rpow : (n : ℝ) ^ (3 / 5 : ℝ) ≤ (n : ℝ) := by
      calc
        (n : ℝ) ^ (3 / 5 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have hcomb : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(3 / 5 : ℝ) * (n : ℝ)) =
        ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ n := by
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    calc
      (2 : ℝ) ^ ((n : ℝ) / 2) * ((5 / 3 : ℝ) * (((2 ^ n / n : ℕ) : ℝ)) ^ (-(3 / 5 : ℝ)))
          ≤ (2 : ℝ) ^ ((n : ℝ) / 2) *
            ((5 / 3 : ℝ) * (((2 ^ n : ℕ) : ℝ) / (2 * (n : ℝ))) ^ (-(3 / 5 : ℝ))) := by gcongr
      _ = ((5 / 3 : ℝ) * (2 : ℝ) ^ (3 / 5 : ℝ)) *
            ((n : ℝ) ^ (3 / 5 : ℝ) *
              ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(3 / 5 : ℝ) * (n : ℝ)))) := by
            rw [hsplit]; ring
      _ = ((5 / 3 : ℝ) * (2 : ℝ) ^ (3 / 5 : ℝ)) *
            ((n : ℝ) ^ (3 / 5 : ℝ) * ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ n) := by rw [hcomb]
      _ ≤ ((5 / 3 : ℝ) * (2 : ℝ) ^ (3 / 5 : ℝ)) *
            ((n : ℝ) * ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ n) := by gcongr
  have hrad : radiusT2 n = (∑' j : ℕ, seqC j) / ((2 ^ n : ℕ) : ℝ) +
      (5 / 3 : ℝ) * (((2 ^ n / n : ℕ) : ℝ)) ^ (-(3 / 5 : ℝ)) := by simp [radiusT2, n]
  rw [hrad, mul_add, hterm1]
  linarith

theorem ennrealGamma2_counterT2_lt_top :
    ProbabilityTheory.ennrealGamma2 counterT2 dist < ⊤ := by
  rw [← ennrealGammaAlpha_two_eq_ennrealGamma2]
  have hle := isPseudoQuasiMetric_dist.ennrealGammaAlpha_le_of_externalCovers (2 : ℝ)
    hasExternalQuasiCover_counterT2
  refine lt_of_le_of_lt hle
    (ENNReal.add_lt_top.mpr ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩)
  · rw [quasiEDiam_dist_eq]
    exact (Metric.isBounded_iff_ediam_ne_top.mp isCompact_counterT2.isBounded).lt_top
  · exact ennreal_tsum_ofReal_mul_lt_top (fun _ ↦ by positivity)
      radiusT2_nonneg summable_weight_radiusT2

private noncomputable def radiusSet : ℕ → ℝ
  | 0 => max 1 (∑' j : ℕ, seqC j)
  | k + 1 => radiusT1 k + radiusT2 k

private lemma radiusSet_nonneg (k : ℕ) : 0 ≤ radiusSet k := by
  cases k with
  | zero => exact le_trans zero_le_one (le_max_left _ _)
  | succ k => exact add_nonneg (seqA_pos _).le (radiusT2_nonneg k)

private lemma norm_le_of_mem_counterSet {x : L1Seq} (hx : x ∈ counterSet) :
    ‖x‖ ≤ max 1 (∑' j : ℕ, seqC j) := by
  rcases mem_counterSet_iff.mp hx with hx1 | hx2
  · rcases mem_counterT1_iff.mp hx1 with rfl | ⟨k, rfl⟩
    · simp [le_trans zero_le_one (le_max_left _ _)]
    · rw [norm_smul_l1Basis, abs_of_pos (seqA_pos k)]
      exact (seqA_le_one k).trans (le_max_left _ _)
  · rw [mem_counterT2_iff] at hx2
    rw [norm_l1_eq_tsum, tsum_nat_eq_even_add_odd (summable_abs_l1 x)]
    have heven : ∑' k : ℕ, |x (2 * k)| = 0 := by simp [hx2.1]
    rw [heven, zero_add]
    have hodd_sum : Summable (fun k : ℕ ↦ |x (2 * k + 1)|) :=
      (summable_abs_l1 x).comp_injective (fun _ _ h ↦ by omega)
    have hle : ∑' k : ℕ, |x (2 * k + 1)| ≤ ∑' k : ℕ, seqC k :=
      hodd_sum.tsum_le_tsum (fun k ↦ by rw [abs_of_nonneg (hx2.2 k).1]; exact (hx2.2 k).2)
        summable_seqC
    exact hle.trans (le_max_right _ _)

private lemma hasExternalQuasiCover_counterSet (k : ℕ) :
    HasExternalQuasiCover counterSet dist (2 ^ (2 ^ k)) (radiusSet k) := by
  classical
  cases k with
  | zero =>
    refine ⟨{0}, by simp, fun x hx ↦ ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
    rw [dist_zero_right]
    exact norm_le_of_mem_counterSet hx
  | succ k =>
    obtain ⟨F₁, hF₁_card, hF₁_cov⟩ := hasExternalQuasiCover_counterT1 k
    obtain ⟨F₂, hF₂_card, hF₂_cov⟩ := hasExternalQuasiCover_counterT2 k
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · have hpow : 2 ^ (2 ^ k) + 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ (k + 1)) := by
        rw [← two_mul, ← pow_succ']
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ']
        omega
      exact (Finset.card_union_le F₁ F₂).trans ((Nat.add_le_add hF₁_card hF₂_card).trans hpow)
    · intro x hx
      rcases mem_counterSet_iff.mp hx with hx1 | hx2
      · obtain ⟨y, hy, hxy⟩ := hF₁_cov x hx1
        refine ⟨y, Finset.mem_union_left _ hy, ?_⟩
        rw [radiusSet]
        linarith [radiusT2_nonneg k]
      · obtain ⟨y, hy, hxy⟩ := hF₂_cov x hx2
        refine ⟨y, Finset.mem_union_right _ hy, ?_⟩
        rw [radiusSet]
        linarith [show 0 ≤ radiusT1 k from (seqA_pos _).le]

private lemma summable_weight_radiusSet :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) / 2) * radiusSet k) := by
  rw [← summable_nat_add_iff 1]
  have hsum := ((summable_weight_radiusT1.add summable_weight_radiusT2).mul_left
    ((2 : ℝ) ^ (1 / 2 : ℝ)))
  convert hsum using 1
  ext k
  have hpow : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1; push_cast; ring
  rw [radiusSet, hpow]
  ring

theorem ennrealGamma2_counterSet_lt_top :
    ProbabilityTheory.ennrealGamma2 counterSet dist < ⊤ := by
  rw [← ennrealGammaAlpha_two_eq_ennrealGamma2]
  have hle := isPseudoQuasiMetric_dist.ennrealGammaAlpha_le_of_externalCovers (2 : ℝ)
    hasExternalQuasiCover_counterSet
  refine lt_of_le_of_lt hle
    (ENNReal.add_lt_top.mpr ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩)
  · rw [quasiEDiam_dist_eq]
    exact (Metric.isBounded_iff_ediam_ne_top.mp isCompact_counterSet.isBounded).lt_top
  · exact ennreal_tsum_ofReal_mul_lt_top (fun _ ↦ by positivity)
      radiusSet_nonneg summable_weight_radiusSet

theorem ennrealGamma2_counterSet_pos :
    0 < ProbabilityTheory.ennrealGamma2 counterSet dist := by
  rw [← ennrealGammaAlpha_two_eq_ennrealGamma2]
  have hle : quasiEDiam (dist : L1Seq → L1Seq → ℝ) counterSet ≤
      ennrealGammaAlpha (dist : L1Seq → L1Seq → ℝ) 2 counterSet :=
    quasiEDiam_le_ennrealGammaAlpha _ 2 counterSet
  rw [quasiEDiam_dist_eq] at hle
  have hdiam : 0 < (Metric.ediam counterSet).toReal := by
    simpa [Metric.diam] using diam_counterSet_pos
  exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp hdiam).1 hle

/-! ### 4. Elementary Hamming-Ball Packing Lemma -/

private lemma card_hamming_ball (M d : ℕ) (I : Finset (Fin M)) :
    (Finset.univ.filter fun J : Finset (Fin M) ↦ (symmDiff I J).card ≤ d).card =
      ∑ j ∈ Finset.range (d + 1), M.choose j := by
  classical
  have hbij : (Finset.univ.filter fun J : Finset (Fin M) ↦ (symmDiff I J).card ≤ d).card =
      (Finset.univ.filter fun K : Finset (Fin M) ↦ K.card ≤ d).card := by
    refine Finset.card_bij (fun J _ ↦ symmDiff I J) ?_ ?_ ?_
    · intro J hJ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hJ).2⟩
    · intro J₁ _ J₂ _ h
      have h' : symmDiff I (symmDiff I J₁) = symmDiff I (symmDiff I J₂) := congrArg _ h
      simpa [symmDiff_symmDiff_cancel_left] using h'
    · intro K hK
      refine ⟨symmDiff I K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        symmDiff_symmDiff_cancel_left I K⟩
      simpa [symmDiff_symmDiff_cancel_left] using (Finset.mem_filter.mp hK).2
  rw [hbij]
  have heq : (Finset.univ.filter fun K : Finset (Fin M) ↦ K.card ≤ d) =
      (Finset.range (d + 1)).biUnion
        (fun j ↦ (Finset.univ : Finset (Fin M)).powersetCard j) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun hK ↦ ⟨K.card, Nat.lt_succ_of_le hK, rfl⟩,
      fun ⟨_, hj, hcard⟩ ↦ hcard ▸ Nat.lt_succ_iff.mp hj⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro K hKi hKj
    rw [Finset.mem_powersetCard] at hKi hKj
    exact hij (hKi.2.symm.trans hKj.2)

private lemma hamming_ball_pow16_le (M : ℕ) :
    (∑ j ∈ Finset.range (M / 16 + 1), M.choose j) ^ 16 ≤ (2 ^ M) ^ 6 := by
  set d : ℕ := M / 16
  set B : ℕ := ∑ j ∈ Finset.range (d + 1), M.choose j
  have hB_bound : (1 / 8 : ℝ) ^ d * (B : ℝ) ≤ (9 / 8 : ℝ) ^ M := by
    have h1 : (1 / 8 : ℝ) ^ d * (B : ℝ) ≤
        ∑ j ∈ Finset.range (d + 1), (M.choose j : ℝ) * (1 / 8 : ℝ) ^ j := by
      rw [show (B : ℝ) = ∑ j ∈ Finset.range (d + 1), (M.choose j : ℝ) by simp [B], Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [mul_comm]
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjd) (Nat.cast_nonneg _)
    have h2 : ∑ j ∈ Finset.range (d + 1), (M.choose j : ℝ) * (1 / 8 : ℝ) ^ j ≤
        ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * (1 / 8 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ ↦ by positivity)
    have h3 : ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * (1 / 8 : ℝ) ^ j = (9 / 8 : ℝ) ^ M := by
      have hbin := add_pow (1 / 8 : ℝ) (1 : ℝ) M
      rw [show (1 / 8 : ℝ) + 1 = 9 / 8 by norm_num] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact h1.trans (h2.trans h3.le)
  have hpow16 : ((1 / 8 : ℝ) ^ d * (B : ℝ)) ^ 16 ≤ ((9 / 8 : ℝ) ^ M) ^ 16 :=
    pow_le_pow_left₀ (by positivity) hB_bound 16
  have h8le : (1 / 8 : ℝ) ^ M ≤ ((1 / 8 : ℝ) ^ d) ^ 16 := by
    rw [← pow_mul, mul_comm d 16]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_div_le M 16)
  have hmul : (1 / 8 : ℝ) ^ M * (B : ℝ) ^ 16 ≤ ((9 / 8 : ℝ) ^ M) ^ 16 := by
    rw [mul_pow] at hpow16
    exact (mul_le_mul_of_nonneg_right h8le (by positivity)).trans hpow16
  have hclear : (B : ℝ) ^ 16 ≤ ((9 / 8 : ℝ) ^ 16 * 8) ^ M := by
    have h := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ M)
    have hlhs : (8 : ℝ) ^ M * ((1 / 8 : ℝ) ^ M * (B : ℝ) ^ 16) = (B : ℝ) ^ 16 := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    have hrhs : (8 : ℝ) ^ M * ((9 / 8 : ℝ) ^ M) ^ 16 = ((9 / 8 : ℝ) ^ 16 * 8) ^ M := by
      rw [← pow_mul, mul_comm M 16, pow_mul, mul_comm ((8 : ℝ) ^ M), ← mul_pow]
    linarith
  have hreal : (B : ℝ) ^ 16 ≤ (((2 ^ M) ^ 6 : ℕ) : ℝ) := by
    calc
      (B : ℝ) ^ 16 ≤ ((9 / 8 : ℝ) ^ 16 * 8) ^ M := hclear
      _ ≤ ((2 : ℝ) ^ 6) ^ M := pow_le_pow_left₀ (by positivity) (by norm_num) M
      _ = (((2 ^ M) ^ 6 : ℕ) : ℝ) := by
        rw [← pow_mul, mul_comm 6 M, pow_mul]; push_cast; rfl
  exact_mod_cast hreal

/-- Elementary Gilbert–Varshamov Hamming-ball packing: for every `M : ℕ`, there exist at least
`2 ^ (M / 2)` subsets of `Fin M` whose pairwise symmetric differences have cardinality strictly
greater than `M / 16`. -/
theorem exists_hamming_separated_finset (M : ℕ) :
    ∃ ℱ : Finset (Finset (Fin M)),
      2 ^ (M / 2) ≤ ℱ.card ∧
      ∀ I ∈ ℱ, ∀ J ∈ ℱ, I ≠ J → M / 16 < (symmDiff I J).card := by
  classical
  set d : ℕ := M / 16
  set B : ℕ := ∑ j ∈ Finset.range (d + 1), M.choose j
  let isSep : Finset (Finset (Fin M)) → Prop :=
    fun ℱ ↦ ∀ I ∈ ℱ, ∀ J ∈ ℱ, I ≠ J → d < (symmDiff I J).card
  let valid : Finset (Finset (Finset (Fin M))) := Finset.univ.filter isSep
  have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isSep]⟩⟩
  obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := Finset.exists_max_image valid Finset.card hne
  have hℱ_sep : isSep ℱ := (Finset.mem_filter.mp hℱ_mem).2
  refine ⟨ℱ, ?_, hℱ_sep⟩
  have hcov : ∀ K : Finset (Fin M), ∃ I ∈ ℱ, (symmDiff I K).card ≤ d := by
    intro K
    by_contra hno
    push Not at hno
    have hK_not_mem : K ∉ ℱ := fun hK ↦ by have hlt := hno K hK; simp at hlt
    have hins_sep : isSep (insert K ℱ) := by
      intro I hI J hJ hIJ
      rcases Finset.mem_insert.mp hI with rfl | hI' <;>
        rcases Finset.mem_insert.mp hJ with rfl | hJ'
      · exact (hIJ rfl).elim
      · simpa [symmDiff_comm] using hno J hJ'
      · exact hno I hI'
      · exact hℱ_sep I hI' J hJ' hIJ
    have hle := hℱ_max (insert K ℱ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_sep⟩)
    rw [Finset.card_insert_of_notMem hK_not_mem] at hle
    omega
  have huniv_sub : (Finset.univ : Finset (Finset (Fin M))) ⊆
      ℱ.biUnion (fun I ↦ Finset.univ.filter fun K : Finset (Fin M) ↦ (symmDiff I K).card ≤ d) := by
    intro K _
    obtain ⟨I, hI, hIK⟩ := hcov K
    exact Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIK⟩⟩
  have hcard_bound : 2 ^ M ≤ ℱ.card * B := by
    calc
      2 ^ M = (Finset.univ : Finset (Finset (Fin M))).card := by simp [Fintype.card_finset]
      _ ≤ (ℱ.biUnion fun I ↦ Finset.univ.filter
            fun K : Finset (Fin M) ↦ (symmDiff I K).card ≤ d).card :=
          Finset.card_le_card huniv_sub
      _ ≤ ∑ I ∈ ℱ, (Finset.univ.filter
            fun K : Finset (Fin M) ↦ (symmDiff I K).card ≤ d).card := Finset.card_biUnion_le
      _ = ∑ _I ∈ ℱ, B := Finset.sum_congr rfl fun I _ ↦ card_hamming_ball M d I
      _ = ℱ.card * B := by rw [Finset.sum_const, smul_eq_mul]
  have hpow16 : (2 ^ M) ^ 16 ≤ ℱ.card ^ 16 * (2 ^ M) ^ 6 := by
    calc
      (2 ^ M) ^ 16 ≤ (ℱ.card * B) ^ 16 := Nat.pow_le_pow_left hcard_bound 16
      _ = ℱ.card ^ 16 * B ^ 16 := Nat.mul_pow _ _ _
      _ ≤ ℱ.card ^ 16 * (2 ^ M) ^ 6 := Nat.mul_le_mul_left _ (hamming_ball_pow16_le M)
  have hpow10 : (2 ^ M) ^ 10 ≤ ℱ.card ^ 16 := by
    have hpos : 0 < (2 ^ M) ^ 6 := Nat.pow_pos (Nat.pow_pos (by norm_num))
    exact Nat.le_of_mul_le_mul_right (by simpa [← pow_add] using hpow16) hpos
  have hhalf : (2 ^ (M / 2)) ^ 16 ≤ ℱ.card ^ 16 := by
    calc
      (2 ^ (M / 2)) ^ 16 = 2 ^ (M / 2 * 16) := by rw [← pow_mul]
      _ ≤ 2 ^ (M * 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ M) ^ 10 := by rw [pow_mul]
      _ ≤ ℱ.card ^ 16 := hpow10
  exact (Nat.pow_le_pow_iff_left (by norm_num : 16 ≠ 0)).mp hhalf

end

end Papers.arxiv_2208_03398

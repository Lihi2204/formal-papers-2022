module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.WaveOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Space-Time Norms and A Priori Duhamel Estimates

Defines the unweighted supremum norm `normOne` (`‖·‖₁`), the characteristic-weighted supremum norm
`normTwo` (`‖·‖₂`), and the `p`-th power weighted supremum `normTwoPow`, establishes their basic
properties and Hölder-type product bounds, and proves the linear weighted Duhamel estimates and
Proposition `prop:apriori` (equation (3.3)) of `arXiv:2205.07198v4`.

## Main declarations

- `Papers.arxiv_2205_07198.normOne`, `normTwo`, `normTwoPow`: supremum norms on `ℝ × [0, T]`.
- `Papers.arxiv_2205_07198.normTwoPow_rpow_eq`, `normTwoPow_mul_le`: power and product bounds.
- `Papers.arxiv_2205_07198.duhamelOp_normOne_le_normTwoPow`,
  `duhamelDt_normTwo_le_normTwoPow`, `duhamelDt_normOne_le_normTwoPow`,
  `duhamelOp_normOne_le_normOne`, `duhamelDt_normTwo_le_normOne`,
  `duhamelDt_normOne_le_normOne`: linear weighted Duhamel estimates.
- `Papers.arxiv_2205_07198.prop_apriori`: Proposition `prop:apriori`, equation (3.3).

## Source correspondence

- Equation (3.3), unnumbered norms (lines 709–713), and Section 4 (lines 1004–1166) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v4`, label `prop:apriori`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-- Unweighted space-time supremum norm
`‖u‖₁ = \sup_{(x, t) \in \mathbb{R} \times [0, T]} |u(x, t)|`. -/
noncomputable def normOne (T : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = |u (x, t)|}

/-- Characteristic-weighted space-time supremum norm
`‖w‖₂ = \sup_{(x, t) \in \mathbb{R} \times [0, T]} (t - |x| + 2R) |w(x, t)|`. -/
noncomputable def normTwo (R T : ℝ) (w : ℝ × ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t - |x| + 2 * R) * |w (x, t)|}

/-- Weighted space-time supremum
`\sup_{(x, t) \in \mathbb{R} \times [0, T]} (t - |x| + 2R)^p |v(x, t)|`. -/
noncomputable def normTwoPow (R T p : ℝ) (v : ℝ × ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t - |x| + 2 * R) ^ p * |v (x, t)|}

theorem normOne_def (T : ℝ) (u : ℝ × ℝ → ℝ) :
    normOne T u = sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = |u (x, t)|} := by
  unfold normOne; rfl

@[simp]
theorem normOne_apply (T : ℝ) (u : ℝ × ℝ → ℝ) :
    normOne T u = sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = |u (x, t)|} := by
  unfold normOne; rfl

theorem normTwo_def (R T : ℝ) (w : ℝ × ℝ → ℝ) :
    normTwo R T w =
      sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t - |x| + 2 * R) * |w (x, t)|} := by
  unfold normTwo; rfl

@[simp]
theorem normTwo_apply (R T : ℝ) (w : ℝ × ℝ → ℝ) :
    normTwo R T w =
      sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t - |x| + 2 * R) * |w (x, t)|} := by
  unfold normTwo; rfl

theorem normTwoPow_def (R T p : ℝ) (v : ℝ × ℝ → ℝ) :
    normTwoPow R T p v =
      sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t - |x| + 2 * R) ^ p * |v (x, t)|} := by
  unfold normTwoPow; rfl

@[simp]
theorem normTwoPow_apply (R T p : ℝ) (v : ℝ × ℝ → ℝ) :
    normTwoPow R T p v =
      sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t - |x| + 2 * R) ^ p * |v (x, t)|} := by
  unfold normTwoPow; rfl

/-- Nonnegativity of `normOne T u`. -/
theorem normOne_nonneg (T : ℝ) (u : ℝ × ℝ → ℝ) : 0 ≤ normOne T u := by
  rw [normOne_apply]
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, t, _, rfl⟩
  exact abs_nonneg _

private lemma bddAbove_lightcone_sup {R T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f
      ((Icc (-max 0 (T + R)) (max 0 (T + R)) ×ˢ Icc (0 : ℝ) T) ∩
        {q : ℝ × ℝ | |q.1| ≤ q.2 + R}))
    (hf_van : ∀ x t, t ∈ Icc (0 : ℝ) T → t + R < |x| → f (x, t) = 0) :
    BddAbove {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = f (x, t)} := by
  let B : ℝ := max 0 (T + R)
  let Scone : Set (ℝ × ℝ) :=
    (Icc (-B) B ×ˢ Icc (0 : ℝ) T) ∩ {q : ℝ × ℝ | |q.1| ≤ q.2 + R}
  have hclosed_cone : IsClosed {q : ℝ × ℝ | |q.1| ≤ q.2 + R} :=
    isClosed_le (continuous_abs.comp continuous_fst) (continuous_snd.add continuous_const)
  have hS : IsCompact Scone := (isCompact_Icc.prod isCompact_Icc).inter_right hclosed_cone
  obtain ⟨M, hM⟩ := hS.bddAbove_image hf_cont
  refine ⟨max 0 M, ?_⟩
  rintro r ⟨x, t, ht, rfl⟩
  by_cases hcone : t + R < |x|
  · rw [hf_van x t ht hcone]
    exact le_max_left 0 M
  · push Not at hcone
    have hxB : |x| ≤ B := le_trans hcone (le_trans (by linarith [ht.2]) (le_max_right 0 (T + R)))
    have hmem : (x, t) ∈ Scone := ⟨⟨abs_le.mp hxB, ht⟩, hcone⟩
    exact le_trans (hM ⟨(x, t), hmem, rfl⟩) (le_max_right 0 M)

/-- Boundedness above of the defining set for `normOne` when `u` is continuous on `ℝ × [0, T]`
and supported in the lightcone `|x| ≤ t + R`. -/
theorem bddAbove_normOne {R T : ℝ} {u : ℝ × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Icc (0 : ℝ) T)) (hu_supp : InLightConeOn R T u) :
    BddAbove {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = |u (x, t)|} :=
  bddAbove_lightcone_sup
    (hu_cont.abs.mono (subset_trans inter_subset_left (prod_mono (subset_univ _) subset_rfl)))
    fun x t ht hcone ↦ by rw [inLightConeOn_iff.mp hu_supp x t ht hcone, abs_zero]

/-- Pointwise bound `|u (x, t)| ≤ normOne T u` on `ℝ × [0, T]`. -/
theorem abs_le_normOne {R T : ℝ} {u : ℝ × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Icc (0 : ℝ) T)) (hu_supp : InLightConeOn R T u)
    {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |u (x, t)| ≤ normOne T u := by
  rw [normOne_apply]
  exact le_csSup (bddAbove_normOne hu_cont hu_supp) ⟨x, t, ht, rfl⟩

/-- Upper bound `normOne T u ≤ M` from a uniform pointwise bound on `ℝ × [0, T]`. -/
theorem normOne_le_of_forall {T M : ℝ} {u : ℝ × ℝ → ℝ} (hM : 0 ≤ M)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T → |u (x, t)| ≤ M) :
    normOne T u ≤ M := by
  rw [normOne_apply]
  refine Real.sSup_le ?_ hM
  rintro r ⟨x, t, ht, rfl⟩
  exact hle x t ht

/-- Power identity `normOne T (fun p ↦ |u p| ^ q) = (normOne T u) ^ q` for `0 < q`. -/
theorem normOne_rpow_eq {R T q : ℝ} (hq : 0 < q) {u : ℝ × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Icc (0 : ℝ) T)) (hu_supp : InLightConeOn R T u) :
    normOne T (fun p ↦ |u p| ^ q) = (normOne T u) ^ q := by
  have h_le : normOne T (fun p ↦ |u p| ^ q) ≤ (normOne T u) ^ q := by
    refine normOne_le_of_forall (Real.rpow_nonneg (normOne_nonneg T u) q) fun x t ht ↦ ?_
    have hnonneg : 0 ≤ |u (x, t)| ^ q := Real.rpow_nonneg (abs_nonneg _) q
    rw [abs_of_nonneg hnonneg]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_le_normOne hu_cont hu_supp ht) (le_of_lt hq)
  have h_ge : (normOne T u) ^ q ≤ normOne T (fun p ↦ |u p| ^ q) := by
    have huq_cont : ContinuousOn (fun p ↦ |u p| ^ q) (univ ×ˢ Icc (0 : ℝ) T) :=
      hu_cont.abs.rpow_const fun _ _ ↦ Or.inr (le_of_lt hq)
    have huq_supp : InLightConeOn R T (fun p ↦ |u p| ^ q) := by
      rw [inLightConeOn_iff] at hu_supp ⊢
      intro x t ht hgt
      simp [hu_supp x t ht hgt, Real.zero_rpow (ne_of_gt hq)]
    have hN_nonneg : 0 ≤ normOne T (fun p ↦ |u p| ^ q) := normOne_nonneg T _
    have hbase : normOne T u ≤ (normOne T (fun p ↦ |u p| ^ q)) ^ (1 / q) := by
      refine normOne_le_of_forall (Real.rpow_nonneg hN_nonneg _) fun x t ht ↦ ?_
      have h1 : |u (x, t)| ^ q ≤ normOne T (fun p ↦ |u p| ^ q) := by
        have h := abs_le_normOne huq_cont huq_supp (x := x) ht
        rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)] at h
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) q) h1
        (by positivity : 0 ≤ 1 / q)
      rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (ne_of_gt hq), Real.rpow_one] at h2
    have h3 := Real.rpow_le_rpow (normOne_nonneg T u) hbase (le_of_lt hq)
    rwa [← Real.rpow_mul hN_nonneg, one_div_mul_cancel (ne_of_gt hq), Real.rpow_one] at h3
  exact le_antisymm h_le h_ge

/-- Boundedness above of the defining set for `normTwo` when `w` is continuous on `ℝ × [0, T]`
and supported in `|x| ≤ t + R`. -/
theorem bddAbove_normTwo {R T : ℝ} {w : ℝ × ℝ → ℝ}
    (hw_cont : ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T)) (hw_supp : InLightConeOn R T w) :
    BddAbove {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t - |x| + 2 * R) * |w (x, t)|} := by
  have hweight : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 - |q.1| + 2 * R)
      ((Icc (-max 0 (T + R)) (max 0 (T + R)) ×ˢ Icc (0 : ℝ) T) ∩
        {q : ℝ × ℝ | |q.1| ≤ q.2 + R}) :=
    ((continuous_snd.sub (continuous_abs.comp continuous_fst)).add continuous_const).continuousOn
  refine bddAbove_lightcone_sup
    (hweight.mul (hw_cont.abs.mono
      (subset_trans inter_subset_left (prod_mono (subset_univ _) subset_rfl))))
    fun x t ht hcone ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [inLightConeOn_iff.mp hw_supp x t ht hcone, abs_zero, mul_zero]

/-- Nonnegativity of `normTwo R T w` for `0 ≤ R`, `0 ≤ T`, and lightcone-supported
continuous `w`. -/
theorem normTwo_nonneg {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) {w : ℝ × ℝ → ℝ}
    (hw_cont : ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T)) (hw_supp : InLightConeOn R T w) :
    0 ≤ normTwo R T w := by
  rw [normTwo_apply]
  have hmem : (0 - |(0 : ℝ)| + 2 * R) * |w (0, 0)| ∈
      {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t - |x| + 2 * R) * |w (x, t)|} :=
    ⟨0, 0, ⟨le_rfl, hT⟩, rfl⟩
  have h0 : 0 ≤ (0 - |(0 : ℝ)| + 2 * R) * |w (0, 0)| := by
    simp only [abs_zero, sub_zero, zero_add]
    exact mul_nonneg (by linarith) (abs_nonneg _)
  exact le_trans h0 (le_csSup (bddAbove_normTwo hw_cont hw_supp) hmem)

/-- Pointwise weighted bound `(t - |x| + 2R) * |w (x, t)| ≤ normTwo R T w` on `ℝ × [0, T]`. -/
theorem mul_abs_le_normTwo {R T : ℝ} {w : ℝ × ℝ → ℝ}
    (hw_cont : ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T)) (hw_supp : InLightConeOn R T w)
    {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (t - |x| + 2 * R) * |w (x, t)| ≤ normTwo R T w := by
  rw [normTwo_apply]
  exact le_csSup (bddAbove_normTwo hw_cont hw_supp) ⟨x, t, ht, rfl⟩

/-- Upper bound `normTwo R T w ≤ M` from a uniform weighted bound on `ℝ × [0, T]`. -/
theorem normTwo_le_of_forall {R T M : ℝ} {w : ℝ × ℝ → ℝ} (hM : 0 ≤ M)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T → (t - |x| + 2 * R) * |w (x, t)| ≤ M) :
    normTwo R T w ≤ M := by
  rw [normTwo_apply]
  refine Real.sSup_le ?_ hM
  rintro r ⟨x, t, ht, rfl⟩
  exact hle x t ht

/-- Boundedness above of the defining set for `normTwoPow` when `0 < R`, `v` is continuous on
`ℝ × [0, T]`, and `v` is supported in `|x| ≤ t + R`. -/
theorem bddAbove_normTwoPow {R T p : ℝ} (hR : 0 < R) {v : ℝ × ℝ → ℝ}
    (hv_cont : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T)) (hv_supp : InLightConeOn R T v) :
    BddAbove {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t - |x| + 2 * R) ^ p * |v (x, t)|} := by
  have hweight : ContinuousOn (fun q : ℝ × ℝ ↦ (q.2 - |q.1| + 2 * R) ^ p)
      ((Icc (-max 0 (T + R)) (max 0 (T + R)) ×ˢ Icc (0 : ℝ) T) ∩
        {q : ℝ × ℝ | |q.1| ≤ q.2 + R}) := by
    refine ContinuousOn.rpow_const
      ((continuous_snd.sub (continuous_abs.comp continuous_fst)).add continuous_const).continuousOn
      fun q hq ↦ Or.inl ?_
    have hq_cone : |q.1| ≤ q.2 + R := hq.2
    have hpos : 0 < q.2 - |q.1| + 2 * R := by linarith
    exact ne_of_gt hpos
  refine bddAbove_lightcone_sup
    (hweight.mul (hv_cont.abs.mono
      (subset_trans inter_subset_left (prod_mono (subset_univ _) subset_rfl))))
    fun x t ht hcone ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [inLightConeOn_iff.mp hv_supp x t ht hcone, abs_zero, mul_zero]

/-- Nonnegativity of `normTwoPow R T p v` for `0 < R`, `0 ≤ T`, and lightcone-supported
continuous `v`. -/
theorem normTwoPow_nonneg {R T p : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {v : ℝ × ℝ → ℝ}
    (hv_cont : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T)) (hv_supp : InLightConeOn R T v) :
    0 ≤ normTwoPow R T p v := by
  rw [normTwoPow_apply]
  have hmem : (0 - |(0 : ℝ)| + 2 * R) ^ p * |v (0, 0)| ∈
      {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t - |x| + 2 * R) ^ p * |v (x, t)|} :=
    ⟨0, 0, ⟨le_rfl, hT⟩, rfl⟩
  have h0 : 0 ≤ (0 - |(0 : ℝ)| + 2 * R) ^ p * |v (0, 0)| := by
    simp only [abs_zero, sub_zero, zero_add]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) p) (abs_nonneg _)
  exact le_trans h0 (le_csSup (bddAbove_normTwoPow hR hv_cont hv_supp) hmem)

/-- Pointwise bound `(t - |x| + 2R)^p * |v (x, t)| ≤ normTwoPow R T p v` on `ℝ × [0, T]`. -/
theorem mul_abs_le_normTwoPow {R T p : ℝ} (hR : 0 < R) {v : ℝ × ℝ → ℝ}
    (hv_cont : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T)) (hv_supp : InLightConeOn R T v)
    {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (t - |x| + 2 * R) ^ p * |v (x, t)| ≤ normTwoPow R T p v := by
  rw [normTwoPow_apply]
  exact le_csSup (bddAbove_normTwoPow hR hv_cont hv_supp) ⟨x, t, ht, rfl⟩

/-- Upper bound `normTwoPow R T p v ≤ M` from a uniform pointwise bound on `ℝ × [0, T]`. -/
theorem normTwoPow_le_of_forall {R T p M : ℝ} {v : ℝ × ℝ → ℝ} (hM : 0 ≤ M)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T → (t - |x| + 2 * R) ^ p * |v (x, t)| ≤ M) :
    normTwoPow R T p v ≤ M := by
  rw [normTwoPow_apply]
  refine Real.sSup_le ?_ hM
  rintro r ⟨x, t, ht, rfl⟩
  exact hle x t ht

/-- Power identity `normTwoPow R T p (fun q ↦ |w q| ^ p) = (normTwo R T w) ^ p` for `0 < p`. -/
theorem normTwoPow_rpow_eq {R T p : ℝ} (hR : 0 < R) (hT : 0 ≤ T) (hp : 0 < p) {w : ℝ × ℝ → ℝ}
    (hw_cont : ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T)) (hw_supp : InLightConeOn R T w) :
    normTwoPow R T p (fun q ↦ |w q| ^ p) = (normTwo R T w) ^ p := by
  have hw2_nonneg : 0 ≤ normTwo R T w := normTwo_nonneg (le_of_lt hR) hT hw_cont hw_supp
  have h_le : normTwoPow R T p (fun q ↦ |w q| ^ p) ≤ (normTwo R T w) ^ p := by
    refine normTwoPow_le_of_forall (Real.rpow_nonneg hw2_nonneg p) fun x t ht ↦ ?_
    by_cases hcone : t + R < |x|
    · rw [inLightConeOn_iff.mp hw_supp x t ht hcone, abs_zero, Real.zero_rpow (ne_of_gt hp),
        abs_zero, mul_zero]
      exact Real.rpow_nonneg hw2_nonneg p
    · push Not at hcone
      have ha : 0 ≤ t - |x| + 2 * R := by linarith
      have hb : 0 ≤ |w (x, t)| := abs_nonneg _
      rw [abs_of_nonneg (Real.rpow_nonneg hb p), ← Real.mul_rpow ha hb]
      exact Real.rpow_le_rpow (mul_nonneg ha hb) (mul_abs_le_normTwo hw_cont hw_supp ht)
        (le_of_lt hp)
  have hwp_cont : ContinuousOn (fun q ↦ |w q| ^ p) (univ ×ˢ Icc (0 : ℝ) T) :=
    hw_cont.abs.rpow_const fun _ _ ↦ Or.inr (le_of_lt hp)
  have hwp_supp : InLightConeOn R T (fun q ↦ |w q| ^ p) := by
    rw [inLightConeOn_iff] at hw_supp ⊢
    intro x t ht hgt
    simp [hw_supp x t ht hgt, Real.zero_rpow (ne_of_gt hp)]
  have hNp_nonneg : 0 ≤ normTwoPow R T p (fun q ↦ |w q| ^ p) :=
    normTwoPow_nonneg hR hT hwp_cont hwp_supp
  have h_ge : (normTwo R T w) ^ p ≤ normTwoPow R T p (fun q ↦ |w q| ^ p) := by
    have hbase : normTwo R T w ≤ (normTwoPow R T p (fun q ↦ |w q| ^ p)) ^ (1 / p) := by
      refine normTwo_le_of_forall (Real.rpow_nonneg hNp_nonneg _) fun x t ht ↦ ?_
      by_cases hcone : t + R < |x|
      · rw [inLightConeOn_iff.mp hw_supp x t ht hcone, abs_zero, mul_zero]
        exact Real.rpow_nonneg hNp_nonneg _
      · push Not at hcone
        have ha : 0 ≤ t - |x| + 2 * R := by linarith
        have hb : 0 ≤ |w (x, t)| := abs_nonneg _
        have h1 : ((t - |x| + 2 * R) * |w (x, t)|) ^ p ≤
            normTwoPow R T p (fun q ↦ |w q| ^ p) := by
          rw [Real.mul_rpow ha hb, ← abs_of_nonneg (Real.rpow_nonneg hb p)]
          exact mul_abs_le_normTwoPow hR hwp_cont hwp_supp ht
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg ha hb) p) h1
          (by positivity : 0 ≤ 1 / p)
        rwa [← Real.rpow_mul (mul_nonneg ha hb), mul_one_div_cancel (ne_of_gt hp),
          Real.rpow_one] at h2
    have h3 := Real.rpow_le_rpow hw2_nonneg hbase (le_of_lt hp)
    rwa [← Real.rpow_mul hNp_nonneg, one_div_mul_cancel (ne_of_gt hp), Real.rpow_one] at h3
  exact le_antisymm h_le h_ge

/-- Hölder-type weighted product bound
`normTwoPow R T p (fun q ↦ |w₁ q| ^ (p - 1) * |w₂ q|) ≤ (normTwo R T w₁) ^ (p - 1) * normTwo R T w₂`
for `1 < p`. -/
theorem normTwoPow_mul_le {R T p : ℝ} (hR : 0 < R) (hT : 0 ≤ T) (hp : 1 < p) {w₁ w₂ : ℝ × ℝ → ℝ}
    (hw₁_cont : ContinuousOn w₁ (univ ×ˢ Icc (0 : ℝ) T)) (hw₁_supp : InLightConeOn R T w₁)
    (hw₂_cont : ContinuousOn w₂ (univ ×ˢ Icc (0 : ℝ) T)) (hw₂_supp : InLightConeOn R T w₂) :
    normTwoPow R T p (fun q ↦ |w₁ q| ^ (p - 1) * |w₂ q|) ≤
      (normTwo R T w₁) ^ (p - 1) * normTwo R T w₂ := by
  have hp1 : 0 < p - 1 := by linarith
  have hw₁_nonneg : 0 ≤ normTwo R T w₁ := normTwo_nonneg (le_of_lt hR) hT hw₁_cont hw₁_supp
  have hw₂_nonneg : 0 ≤ normTwo R T w₂ := normTwo_nonneg (le_of_lt hR) hT hw₂_cont hw₂_supp
  refine normTwoPow_le_of_forall
    (mul_nonneg (Real.rpow_nonneg hw₁_nonneg (p - 1)) hw₂_nonneg) fun x t ht ↦ ?_
  by_cases hcone : t + R < |x|
  · rw [inLightConeOn_iff.mp hw₁_supp x t ht hcone, abs_zero, Real.zero_rpow (ne_of_gt hp1),
      zero_mul, abs_zero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hw₁_nonneg (p - 1)) hw₂_nonneg
  · push Not at hcone
    have ha : 0 < t - |x| + 2 * R := by linarith
    have hb₁ : 0 ≤ |w₁ (x, t)| := abs_nonneg _
    have hb₂ : 0 ≤ |w₂ (x, t)| := abs_nonneg _
    have hprod_nonneg : 0 ≤ |w₁ (x, t)| ^ (p - 1) * |w₂ (x, t)| :=
      mul_nonneg (Real.rpow_nonneg hb₁ _) hb₂
    rw [abs_of_nonneg hprod_nonneg]
    have hp_split : (t - |x| + 2 * R) ^ p = (t - |x| + 2 * R) ^ (p - 1) * (t - |x| + 2 * R) := by
      have heq : p = (p - 1) + 1 := by ring
      conv_lhs => rw [heq]
      rw [Real.rpow_add ha (p - 1) 1, Real.rpow_one]
    calc
      (t - |x| + 2 * R) ^ p * (|w₁ (x, t)| ^ (p - 1) * |w₂ (x, t)|)
          = ((t - |x| + 2 * R) ^ (p - 1) * |w₁ (x, t)| ^ (p - 1)) *
              ((t - |x| + 2 * R) * |w₂ (x, t)|) := by
            rw [hp_split]; ring
      _ = ((t - |x| + 2 * R) * |w₁ (x, t)|) ^ (p - 1) * ((t - |x| + 2 * R) * |w₂ (x, t)|) := by
            rw [← Real.mul_rpow (le_of_lt ha) hb₁]
      _ ≤ (normTwo R T w₁) ^ (p - 1) * normTwo R T w₂ := by
            refine mul_le_mul
              (Real.rpow_le_rpow (mul_nonneg (le_of_lt ha) hb₁)
                (mul_abs_le_normTwo hw₁_cont hw₁_supp ht) (le_of_lt hp1))
              (mul_abs_le_normTwo hw₂_cont hw₂_supp ht)
              (mul_nonneg (le_of_lt ha) hb₂)
              (Real.rpow_nonneg hw₁_nonneg (p - 1))

/-! ### Elementary 1D Characteristic Integral Bounds -/

private lemma vanish_of_le_abs {h : ℝ → ℝ} (hh : Continuous h) {B : ℝ}
    (hvan : ∀ y, B < |y| → h y = 0) {y : ℝ} (hy : B ≤ |y|) : h y = 0 := by
  rcases eq_or_lt_of_le hy with heq | hlt
  · have hlim : Filter.Tendsto
        (fun n : ℕ ↦ y + (if 0 ≤ y then (1 : ℝ) else -1) * (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds y) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds (x := y).add
        (tendsto_const_nhds (x := if 0 ≤ y then (1 : ℝ) else -1).mul h0)
    have hvan_n : ∀ n : ℕ, h (y + (if 0 ≤ y then (1 : ℝ) else -1) * (1 / ((n : ℝ) + 1))) = 0 := by
      intro n
      refine hvan _ ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      split_ifs at * with hy0
      · rw [abs_of_nonneg hy0] at heq
        rw [abs_of_pos (by linarith)]
        linarith
      · push Not at hy0
        rw [abs_of_neg hy0] at heq
        rw [abs_of_neg (by linarith)]
        linarith
    exact tendsto_nhds_unique (hh.continuousAt.tendsto.comp hlim)
      (tendsto_const_nhds.congr fun n ↦ (hvan_n n).symm)
  · exact hvan y hlt

private lemma intervalIntegral_eq_zero_of_forall_uIcc {h : ℝ → ℝ} {a b : ℝ}
    (hz : ∀ y ∈ uIcc a b, h y = 0) : ∫ y in a..b, h y = 0 := by
  have heq : EqOn h (fun _ ↦ 0) (uIcc a b) := fun y hy ↦ hz y hy
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

private lemma continuous_inner_duhamel {w : ℝ × ℝ → ℝ} (hw : Continuous w) (x t : ℝ) :
    Continuous (fun s ↦ ∫ y in (x - t + s)..(x + t - s), w (y, s)) := by
  have hchange : ∀ s, (∫ y in (x - t + s)..(x + t - s), w (y, s)) =
      (2 * (t - s)) * ∫ τ in (0 : ℝ)..1, w (x - t + s + τ * (2 * (t - s)), s) := by
    intro s
    by_cases hdiff : 2 * (t - s) = 0
    · have hs : x - t + s = x + t - s := by linarith
      simp [hs, hdiff]
    · have h2 := intervalIntegral.integral_comp_mul_right (fun y ↦ w (x - t + s + y, s))
        (c := 2 * (t - s)) hdiff (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [zero_mul, one_mul, smul_eq_mul] at h2
      have h3 := intervalIntegral.integral_comp_add_left (fun y ↦ w (y, s)) (x - t + s)
        (a := (0 : ℝ)) (b := 2 * (t - s))
      have heq : x - t + s + 2 * (t - s) = x + t - s := by ring
      simp only [add_zero, heq] at h3
      rw [← h3, h2, ← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]
  simp_rw [hchange]
  refine (continuous_const.mul (continuous_const.sub continuous_id)).mul ?_
  have hcomp : Continuous fun p : ℝ × ℝ ↦ w (x - t + p.1 + p.2 * (2 * (t - p.1)), p.1) := by
    refine hw.comp (Continuous.prodMk ?_ continuous_fst)
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s τ ↦ w (x - t + s + τ * (2 * (t - s)), s)) hcomp 0 1

private lemma integral_rpow_sub_bound {p s R a b : ℝ} (hp : 1 < p) (hR : 0 < R)
    (hab : a ≤ b) (hb : b ≤ s + R) :
    ∫ y in a..b, (s - y + 2 * R) ^ (-p) ≤ R ^ (1 - p) / (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have h1p : 1 - p ≤ 0 := by linarith
  let F : ℝ → ℝ := fun y ↦ (1 / (p - 1)) * (s - y + 2 * R) ^ (1 - p)
  have hderiv : ∀ y ∈ uIcc a b, HasDerivAt F ((s - y + 2 * R) ^ (-p)) y := by
    intro y hy
    rw [uIcc_of_le hab] at hy
    have hpos : 0 < s - y + 2 * R := by linarith [hy.2]
    have hlin : HasDerivAt (fun z ↦ s - z + 2 * R) (-1) y := by
      have h1 : HasDerivAt (fun z ↦ s - z + 2 * R) (0 - 1 + 0) y :=
        ((hasDerivAt_const y s).sub (hasDerivAt_id y)).add (hasDerivAt_const y (2 * R))
      simpa using h1
    have hrpow : HasDerivAt (fun z ↦ (s - z + 2 * R) ^ (1 - p))
        ((-1) * (1 - p) * (s - y + 2 * R) ^ (1 - p - 1)) y :=
      HasDerivAt.rpow_const (p := 1 - p) hlin (Or.inl (ne_of_gt hpos))
    have hmul := hrpow.const_mul (1 / (p - 1))
    have hexp : 1 - p - 1 = -p := by ring
    have hcoeff : (1 / (p - 1)) * ((-1) * (1 - p) * (s - y + 2 * R) ^ (-p)) =
        (s - y + 2 * R) ^ (-p) := by
      have hne : p - 1 ≠ 0 := ne_of_gt hp1
      field_simp [hne]
      ring
    rw [hexp, hcoeff] at hmul
    exact hmul
  have hint : IntervalIntegrable (fun y ↦ (s - y + 2 * R) ^ (-p)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.rpow_const ?_ fun y hy ↦ Or.inl ?_
    · exact ((continuous_const.sub continuous_id).add continuous_const).continuousOn
    · rw [uIcc_of_le hab] at hy
      exact ne_of_gt (by linarith [hy.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos_a : 0 ≤ s - a + 2 * R := by linarith
  have hsub_nonneg : 0 ≤ (1 / (p - 1)) * (s - a + 2 * R) ^ (1 - p) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hpos_a _)
  have hrpow_le : (s - b + 2 * R) ^ (1 - p) ≤ R ^ (1 - p) :=
    Real.rpow_le_rpow_of_nonpos hR (by linarith) h1p
  calc
    F b - F a ≤ F b := by dsimp [F]; linarith
    _ = (1 / (p - 1)) * (s - b + 2 * R) ^ (1 - p) := rfl
    _ ≤ (1 / (p - 1)) * R ^ (1 - p) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = R ^ (1 - p) / (p - 1) := by ring

private lemma integral_rpow_add_bound {p s R a b : ℝ} (hp : 1 < p) (hR : 0 < R)
    (ha : -s - R ≤ a) (hab : a ≤ b) :
    ∫ y in a..b, (s + y + 2 * R) ^ (-p) ≤ R ^ (1 - p) / (p - 1) := by
  have hcomp :=
    intervalIntegral.integral_comp_neg (fun y ↦ (s - y + 2 * R) ^ (-p)) (a := a) (b := b)
  have heq_fn : (fun y ↦ (s - -y + 2 * R) ^ (-p)) = (fun y ↦ (s + y + 2 * R) ^ (-p)) := by
    ext y; ring_nf
  rw [heq_fn] at hcomp
  rw [hcomp]
  exact integral_rpow_sub_bound hp hR (by linarith) (by linarith)

private lemma integral_rpow_abs_bound {p s R a b : ℝ} (hp : 1 < p) (hR : 0 < R)
    (ha : -s - R ≤ a) (hab : a ≤ b) (hb : b ≤ s + R) :
    ∫ y in a..b, (s - |y| + 2 * R) ^ (-p) ≤ 2 * R ^ (1 - p) / (p - 1) := by
  have hint : IntervalIntegrable (fun y ↦ (s - |y| + 2 * R) ^ (-p)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.rpow_const ?_ fun y hy ↦ Or.inl ?_
    · exact ((continuous_const.sub continuous_abs).add continuous_const).continuousOn
    · rw [uIcc_of_le hab] at hy
      have hyabs : |y| ≤ s + R := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ne_of_gt (by linarith)
  have hsplit : ∫ y in a..b, (s - |y| + 2 * R) ^ (-p) =
      (∫ y in (min a 0)..(min b 0), (s - |y| + 2 * R) ^ (-p)) +
        (∫ y in (max a 0)..(max b 0), (s - |y| + 2 * R) ^ (-p)) := by
    rcases le_total b 0 with hb0 | hb0
    · rw [min_eq_left (le_trans hab hb0), min_eq_left hb0,
        max_eq_right (le_trans hab hb0), max_eq_right hb0,
        intervalIntegral.integral_same, add_zero]
    · rcases le_total a 0 with ha0 | ha0
      · rw [min_eq_left ha0, min_eq_right hb0, max_eq_right ha0, max_eq_left hb0]
        have h0mem : (0 : ℝ) ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ha0, hb0⟩
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc h0mem))
          (hint.mono_set (uIcc_subset_uIcc h0mem right_mem_uIcc))).symm
      · rw [min_eq_right ha0, min_eq_right (le_trans ha0 hab),
          max_eq_left ha0, max_eq_left (le_trans ha0 hab),
          intervalIntegral.integral_same, zero_add]
  have hneg_eq : ∫ y in (min a 0)..(min b 0), (s - |y| + 2 * R) ^ (-p) =
      ∫ y in (min a 0)..(min b 0), (s + y + 2 * R) ^ (-p) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (min_le_min hab le_rfl)] at hy
    rw [abs_of_nonpos (le_trans hy.2 (min_le_right b 0))]
    ring_nf
  have hpos_eq : ∫ y in (max a 0)..(max b 0), (s - |y| + 2 * R) ^ (-p) =
      ∫ y in (max a 0)..(max b 0), (s - y + 2 * R) ^ (-p) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (max_le_max hab le_rfl)] at hy
    rw [abs_of_nonneg (le_trans (le_max_right a 0) hy.1)]
  rw [hsplit, hneg_eq, hpos_eq]
  have hmin_lo : -s - R ≤ min a 0 := le_min ha (by linarith [ha, hab, hb])
  have hmax_hi : max b 0 ≤ s + R := max_le hb (by linarith [ha, hab, hb])
  have h1 := integral_rpow_add_bound hp hR hmin_lo (min_le_min hab le_rfl)
  have h2 := integral_rpow_sub_bound hp hR (max_le_max hab le_rfl) hmax_hi
  calc
    (∫ y in (min a 0)..(min b 0), (s + y + 2 * R) ^ (-p)) +
        (∫ y in (max a 0)..(max b 0), (s - y + 2 * R) ^ (-p)) ≤
      R ^ (1 - p) / (p - 1) + R ^ (1 - p) / (p - 1) := add_le_add h1 h2
    _ = 2 * R ^ (1 - p) / (p - 1) := by ring

private lemma inner_duhamelOp_weighted_bound {R T p x t s : ℝ} (hp : 1 < p) (hR : 0 < R)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_supp : InLightConeOn R T v)
    (hx : |x| ≤ t + R) (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T) :
    ∫ y in (x - t + s)..(x + t - s), |v (y, s)| ≤
      normTwoPow R T p v * (2 * R ^ (1 - p) / (p - 1)) := by
  have hx_bounds := abs_le.mp hx
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 htT⟩
  have hslice_cont : Continuous (fun y ↦ |v (y, s)|) :=
    hv_cont.abs.comp (Continuous.prodMk continuous_id continuous_const)
  have hslice_van : ∀ y, s + R < |y| → |v (y, s)| = 0 := by
    intro y hy
    rw [inLightConeOn_iff.mp hv_supp y s hsT hy, abs_zero]
  set a : ℝ := max (x - t + s) (-s - R)
  set b : ℝ := min (x + t - s) (s + R)
  have hxa : x - t + s ≤ a := le_max_left _ _
  have hab : a ≤ b := by
    refine max_le (le_min (by linarith [hs.2]) (by linarith [hx_bounds.2]))
      (le_min (by linarith [hx_bounds.1]) (by linarith [hs.1]))
  have hbx : b ≤ x + t - s := min_le_left _ _
  have hint_full : IntervalIntegrable (fun y ↦ |v (y, s)|) volume (x - t + s) (x + t - s) :=
    hslice_cont.intervalIntegrable _ _
  have ha_mem : a ∈ uIcc (x - t + s) (x + t - s) := by
    rw [uIcc_of_le (by linarith [hs.2])]
    exact ⟨hxa, le_trans hab hbx⟩
  have hb_mem : b ∈ uIcc (x - t + s) (x + t - s) := by
    rw [uIcc_of_le (by linarith [hs.2])]
    exact ⟨le_trans hxa hab, hbx⟩
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_full.mono_set (uIcc_subset_uIcc left_mem_uIcc ha_mem))
    (hint_full.mono_set (uIcc_subset_uIcc ha_mem right_mem_uIcc))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_full.mono_set (uIcc_subset_uIcc ha_mem hb_mem))
    (hint_full.mono_set (uIcc_subset_uIcc hb_mem right_mem_uIcc))
  have hzero_left : ∫ y in (x - t + s)..a, |v (y, s)| = 0 := by
    rcases le_or_gt (-s - R) (x - t + s) with hle | hlt
    · have ha_eq : a = x - t + s := max_eq_left hle
      rw [ha_eq, intervalIntegral.integral_same]
    · have ha_eq : a = -s - R := max_eq_right (le_of_lt hlt)
      rw [ha_eq]
      refine intervalIntegral_eq_zero_of_forall_uIcc fun y hy ↦ ?_
      rw [uIcc_of_le (le_of_lt hlt)] at hy
      refine vanish_of_le_abs hslice_cont hslice_van ?_
      exact le_trans (by linarith [hy.2]) (neg_le_abs y)
  have hzero_right : ∫ y in b..(x + t - s), |v (y, s)| = 0 := by
    rcases le_or_gt (x + t - s) (s + R) with hle | hlt
    · have hb_eq : b = x + t - s := min_eq_left hle
      rw [hb_eq, intervalIntegral.integral_same]
    · have hb_eq : b = s + R := min_eq_right (le_of_lt hlt)
      rw [hb_eq]
      refine intervalIntegral_eq_zero_of_forall_uIcc fun y hy ↦ ?_
      rw [uIcc_of_le (le_of_lt hlt)] at hy
      refine vanish_of_le_abs hslice_cont hslice_van ?_
      exact le_trans hy.1 (le_abs_self y)
  have hmid_eq : ∫ y in (x - t + s)..(x + t - s), |v (y, s)| = ∫ y in a..b, |v (y, s)| := by
    rw [← hsplit1, ← hsplit2, hzero_left, hzero_right, zero_add, add_zero]
  rw [hmid_eq]
  have hint_weight : IntervalIntegrable
      (fun y ↦ normTwoPow R T p v * (s - |y| + 2 * R) ^ (-p)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun y hy ↦ Or.inl ?_)
    · exact ((continuous_const.sub continuous_abs).add continuous_const).continuousOn
    · rw [uIcc_of_le hab] at hy
      have hyabs : |y| ≤ s + R :=
        abs_le.mpr ⟨by linarith [hy.1, le_max_right (x - t + s) (-s - R)],
          by linarith [hy.2, min_le_right (x + t - s) (s + R)]⟩
      exact ne_of_gt (by linarith)
  have hmono : ∫ y in a..b, |v (y, s)| ≤
      ∫ y in a..b, normTwoPow R T p v * (s - |y| + 2 * R) ^ (-p) := by
    refine intervalIntegral.integral_mono_on hab
      (hslice_cont.intervalIntegrable a b) hint_weight fun y hy ↦ ?_
    have hyabs : |y| ≤ s + R :=
      abs_le.mpr ⟨by linarith [hy.1, le_max_right (x - t + s) (-s - R)],
        by linarith [hy.2, min_le_right (x + t - s) (s + R)]⟩
    have hw_pos : 0 < s - |y| + 2 * R := by linarith
    have hpt := mul_abs_le_normTwoPow (p := p) hR hv_cont.continuousOn hv_supp (x := y) hsT
    have hmul := mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg (le_of_lt hw_pos) (-p))
    have hcancel : (s - |y| + 2 * R) ^ (-p) * ((s - |y| + 2 * R) ^ p * |v (y, s)|) =
        |v (y, s)| := by
      rw [← mul_assoc, ← Real.rpow_add hw_pos (-p) p, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hcancel] at hmul
    simpa [mul_comm] using hmul
  rw [intervalIntegral.integral_const_mul] at hmono
  have hint_bound := integral_rpow_abs_bound hp hR (le_max_right (x - t + s) (-s - R)) hab
    (min_le_right (x + t - s) (s + R))
  have hN_nonneg : 0 ≤ normTwoPow R T p v :=
    normTwoPow_nonneg hR (le_trans hs.1 hsT.2) hv_cont.continuousOn hv_supp
  exact le_trans hmono (mul_le_mul_of_nonneg_left hint_bound hN_nonneg)

private lemma characteristic_line_minus_bound {R T p x t : ℝ} (hp : 1 < p) (hR : 0 < R)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_supp : InLightConeOn R T v)
    (hx : |x| ≤ t + R) (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ s in (0 : ℝ)..t, |v (x - t + s, s)| ≤
      (p * R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R) := by
  have hx_bounds := abs_le.mp hx
  have hp1 : 0 < p - 1 := by linarith
  have h1p : 1 - p ≤ 0 := by linarith
  have hN_nonneg : 0 ≤ normTwoPow R T p v :=
    normTwoPow_nonneg hR (le_trans ht.1 ht.2) hv_cont.continuousOn hv_supp
  have hweight_xt_pos : 0 < t - |x| + 2 * R := by linarith
  have hweight_xt_le : t - |x| + 2 * R ≤ 2 * (T + R) := by linarith [abs_nonneg x, ht.1, ht.2]
  have hline_cont : Continuous (fun s ↦ |v (x - t + s, s)|) :=
    hv_cont.abs.comp (by fun_prop)
  set s₀ : ℝ := max 0 ((t - x - R) / 2)
  have hs₀_nonneg : 0 ≤ s₀ := le_max_left _ _
  have hs₀_le_t : s₀ ≤ t := max_le ht.1 (by linarith [hx_bounds.1])
  have hint_0t : IntervalIntegrable (fun s ↦ |v (x - t + s, s)|) volume 0 t :=
    hline_cont.intervalIntegrable 0 t
  have hs₀_mem : s₀ ∈ uIcc 0 t := by rw [uIcc_of_le ht.1]; exact ⟨hs₀_nonneg, hs₀_le_t⟩
  have hsplit_s₀ := intervalIntegral.integral_add_adjacent_intervals
    (hint_0t.mono_set (uIcc_subset_uIcc left_mem_uIcc hs₀_mem))
    (hint_0t.mono_set (uIcc_subset_uIcc hs₀_mem right_mem_uIcc))
  have hzero_s₀ : ∫ s in (0 : ℝ)..s₀, |v (x - t + s, s)| = 0 := by
    rcases le_or_gt ((t - x - R) / 2) 0 with hle | hlt
    · have hs₀_eq : s₀ = 0 := max_eq_left hle
      rw [hs₀_eq, intervalIntegral.integral_same]
    · have hs₀_eq : s₀ = (t - x - R) / 2 := max_eq_right (le_of_lt hlt)
      rw [hs₀_eq]
      refine intervalIntegral_eq_zero_of_forall_uIcc fun s hs ↦ ?_
      rw [uIcc_of_le (le_of_lt hlt)] at hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans (le_trans hs.2 (by linarith)) ht.2⟩
      have hslice_cont : Continuous (fun y ↦ |v (y, s)|) :=
        hv_cont.abs.comp (Continuous.prodMk continuous_id continuous_const)
      have hslice_van : ∀ y, s + R < |y| → |v (y, s)| = 0 := fun y hy ↦ by
        rw [inLightConeOn_iff.mp hv_supp y s hsT hy, abs_zero]
      refine vanish_of_le_abs hslice_cont hslice_van ?_
      exact le_trans (by linarith [hs.2]) (neg_le_abs (x - t + s))
  set s₁ : ℝ := min t (max s₀ (t - x))
  have hs₀_le_s₁ : s₀ ≤ s₁ := le_min hs₀_le_t (le_max_left _ _)
  have hs₁_le_t : s₁ ≤ t := min_le_left _ _
  have hs₁_mem : s₁ ∈ uIcc 0 t := by
    rw [uIcc_of_le ht.1]; exact ⟨le_trans hs₀_nonneg hs₀_le_s₁, hs₁_le_t⟩
  have hsplit_s₁ := intervalIntegral.integral_add_adjacent_intervals
    (hint_0t.mono_set (uIcc_subset_uIcc hs₀_mem hs₁_mem))
    (hint_0t.mono_set (uIcc_subset_uIcc hs₁_mem right_mem_uIcc))
  have h_piece1 : ∫ s in s₀..s₁, |v (x - t + s, s)| ≤
      (R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R) := by
    have hTR_nonneg : 0 ≤ T + R := by linarith [ht.1, ht.2]
    rcases le_or_gt (t - x) s₀ with hle_tx | hlt_tx
    · have hs₁_eq : s₁ = s₀ := by
        dsimp [s₁]
        rw [max_eq_left hle_tx, min_eq_right hs₀_le_t]
      rw [hs₁_eq, intervalIntegral.integral_same]
      positivity
    · have hs₁_eq : s₁ = min t (t - x) := by
        dsimp [s₁]; rw [max_eq_right (le_of_lt hlt_tx)]
      have hpos_s₀ : 0 < 2 * s₀ - t + x + 2 * R := by
        have hs₀_ge : (t - x - R) / 2 ≤ s₀ := le_max_right _ _
        linarith
      have hlin_cont : Continuous (fun s : ℝ ↦ 2 * s - t + x + 2 * R) := by fun_prop
      have hint_r1 : IntervalIntegrable
          (fun s ↦ normTwoPow R T p v * (2 * s - t + x + 2 * R) ^ (-p)) volume s₀ s₁ := by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul (ContinuousOn.rpow_const hlin_cont.continuousOn
          fun s hs ↦ Or.inl ?_)
        rw [uIcc_of_le hs₀_le_s₁] at hs
        exact ne_of_gt (by linarith [hs.1])
      have hmono1 : ∫ s in s₀..s₁, |v (x - t + s, s)| ≤
          ∫ s in s₀..s₁, normTwoPow R T p v * (2 * s - t + x + 2 * R) ^ (-p) := by
        refine intervalIntegral.integral_mono_on hs₀_le_s₁
          (hline_cont.intervalIntegrable s₀ s₁) hint_r1 fun s hs ↦ ?_
        have hsT : s ∈ Icc (0 : ℝ) T :=
          ⟨le_trans hs₀_nonneg hs.1, le_trans (le_trans hs.2 hs₁_le_t) ht.2⟩
        have hs_le_tx : s ≤ t - x := le_trans hs.2 (hs₁_eq ▸ min_le_right t (t - x))
        have hneg_y : x - t + s ≤ 0 := by linarith
        have habs_y : |x - t + s| = t - x - s := by
          rw [abs_of_nonpos hneg_y]; ring
        have hw_eq : s - |x - t + s| + 2 * R = 2 * s - t + x + 2 * R := by
          rw [habs_y]; ring
        have hw_pos : 0 < 2 * s - t + x + 2 * R := by linarith [hs.1]
        have hpt := mul_abs_le_normTwoPow (p := p) hR hv_cont.continuousOn hv_supp
          (x := x - t + s) hsT
        rw [hw_eq] at hpt
        have hmul := mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg (le_of_lt hw_pos) (-p))
        have hcancel : (2 * s - t + x + 2 * R) ^ (-p) *
            ((2 * s - t + x + 2 * R) ^ p * |v (x - t + s, s)|) = |v (x - t + s, s)| := by
          rw [← mul_assoc, ← Real.rpow_add hw_pos (-p) p, neg_add_cancel, Real.rpow_zero, one_mul]
        rw [hcancel] at hmul
        simpa [mul_comm] using hmul
      rw [intervalIntegral.integral_const_mul] at hmono1
      let F : ℝ → ℝ := fun s ↦ -(1 / (2 * (p - 1))) * (2 * s - t + x + 2 * R) ^ (1 - p)
      have hderiv : ∀ s ∈ uIcc s₀ s₁, HasDerivAt F ((2 * s - t + x + 2 * R) ^ (-p)) s := by
        intro s hs
        rw [uIcc_of_le hs₀_le_s₁] at hs
        have hpos : 0 < 2 * s - t + x + 2 * R := by linarith [hs.1]
        have h2id : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 s := by
          simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
        have hlin : HasDerivAt (fun z : ℝ ↦ 2 * z - t + x + 2 * R) 2 s := by
          convert ((h2id.sub (hasDerivAt_const s t)).add
            (hasDerivAt_const s x)).add (hasDerivAt_const s (2 * R)) using 1
          ring
        have hrpow : HasDerivAt (fun z : ℝ ↦ (2 * z - t + x + 2 * R) ^ (1 - p))
            (2 * (1 - p) * (2 * s - t + x + 2 * R) ^ (1 - p - 1)) s :=
          HasDerivAt.rpow_const (p := 1 - p) hlin (Or.inl (ne_of_gt hpos))
        have hmul := hrpow.const_mul (-(1 / (2 * (p - 1))))
        have hexp : 1 - p - 1 = -p := by ring
        have hcoeff : -(1 / (2 * (p - 1))) * (2 * (1 - p) * (2 * s - t + x + 2 * R) ^ (-p)) =
            (2 * s - t + x + 2 * R) ^ (-p) := by
          have hne : p - 1 ≠ 0 := ne_of_gt hp1
          field_simp [hne]
          ring
        rw [hexp, hcoeff] at hmul
        exact hmul
      have hint_base :
          IntervalIntegrable (fun s ↦ (2 * s - t + x + 2 * R) ^ (-p)) volume s₀ s₁ := by
        refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.rpow_const hlin_cont.continuousOn fun s hs ↦ Or.inl ?_
        rw [uIcc_of_le hs₀_le_s₁] at hs
        exact ne_of_gt (by linarith [hs.1])
      have hint_eval : ∫ s in s₀..s₁, (2 * s - t + x + 2 * R) ^ (-p) ≤
          R ^ (1 - p) / (2 * (p - 1)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_base]
        have hpos_s₁ : 0 ≤ 2 * s₁ - t + x + 2 * R := by linarith
        have hterm1_nonneg : 0 ≤ (1 / (2 * (p - 1))) * (2 * s₁ - t + x + 2 * R) ^ (1 - p) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hpos_s₁ _)
        have hs₀_ge : (t - x - R) / 2 ≤ s₀ := le_max_right _ _
        have hrpow_le : (2 * s₀ - t + x + 2 * R) ^ (1 - p) ≤ R ^ (1 - p) :=
          Real.rpow_le_rpow_of_nonpos hR (by linarith) h1p
        have hdiff : F s₁ - F s₀ ≤ (1 / (2 * (p - 1))) * (2 * s₀ - t + x + 2 * R) ^ (1 - p) := by
          dsimp [F]
          linarith
        calc
          F s₁ - F s₀ ≤ (1 / (2 * (p - 1))) * (2 * s₀ - t + x + 2 * R) ^ (1 - p) := hdiff
          _ ≤ (1 / (2 * (p - 1))) * R ^ (1 - p) :=
              mul_le_mul_of_nonneg_left hrpow_le (by positivity)
          _ = R ^ (1 - p) / (2 * (p - 1)) := by ring
      have h1_le : (1 : ℝ) ≤ 2 * (t - |x| + 2 * R)⁻¹ * (T + R) := by
        have hmul_pos : (t - |x| + 2 * R) * 1 ≤
            (t - |x| + 2 * R) * (2 * (t - |x| + 2 * R)⁻¹ * (T + R)) := by
          calc
            (t - |x| + 2 * R) * 1 = t - |x| + 2 * R := mul_one _
            _ ≤ 2 * (T + R) := hweight_xt_le
            _ = ((t - |x| + 2 * R) * (t - |x| + 2 * R)⁻¹) * (2 * (T + R)) := by
                  rw [mul_inv_cancel₀ (ne_of_gt hweight_xt_pos), one_mul]
            _ = (t - |x| + 2 * R) * (2 * (t - |x| + 2 * R)⁻¹ * (T + R)) := by ring
        exact le_of_mul_le_mul_left hmul_pos hweight_xt_pos
      have h_step : R ^ (1 - p) / (2 * (p - 1)) ≤
          (R ^ (1 - p) / (p - 1)) * (t - |x| + 2 * R)⁻¹ * (T + R) := by
        have hmul :=
          mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ R ^ (1 - p) / (2 * (p - 1)))
        have hne : p - 1 ≠ 0 := ne_of_gt hp1
        calc
          R ^ (1 - p) / (2 * (p - 1))
              = (R ^ (1 - p) / (2 * (p - 1))) * 1 := (mul_one _).symm
          _ ≤ (R ^ (1 - p) / (2 * (p - 1))) * (2 * (t - |x| + 2 * R)⁻¹ * (T + R)) := hmul
          _ = (R ^ (1 - p) / (p - 1)) * (t - |x| + 2 * R)⁻¹ * (T + R) := by
                field_simp [hne]
      calc
        ∫ s in s₀..s₁, |v (x - t + s, s)|
            ≤ normTwoPow R T p v * ∫ s in s₀..s₁, (2 * s - t + x + 2 * R) ^ (-p) := hmono1
        _ ≤ normTwoPow R T p v * (R ^ (1 - p) / (2 * (p - 1))) :=
            mul_le_mul_of_nonneg_left hint_eval hN_nonneg
        _ ≤ normTwoPow R T p v *
              ((R ^ (1 - p) / (p - 1)) * (t - |x| + 2 * R)⁻¹ * (T + R)) :=
            mul_le_mul_of_nonneg_left h_step hN_nonneg
        _ = (R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R) := by
            ring
  have h_piece2 : ∫ s in s₁..t, |v (x - t + s, s)| ≤
      R ^ (1 - p) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R) := by
    have hTR_nonneg : 0 ≤ T + R := by linarith [ht.1, ht.2]
    rcases eq_or_lt_of_le hs₁_le_t with hs₁_eq | hs₁_lt
    · rw [hs₁_eq, intervalIntegral.integral_same]
      positivity
    · have hmax_lt : max s₀ (t - x) < t := by
        by_contra hle
        push Not at hle
        have : s₁ = t := min_eq_left hle
        linarith
      have hs₁_eq : s₁ = max s₀ (t - x) := min_eq_right (le_of_lt hmax_lt)
      have htx_le_s₁ : t - x ≤ s₁ := hs₁_eq ▸ le_max_right _ _
      have hint_const : IntervalIntegrable
          (fun _ : ℝ ↦ normTwoPow R T p v * (t - |x| + 2 * R) ^ (-p)) volume s₁ t :=
        intervalIntegrable_const
      have hmono2 : ∫ s in s₁..t, |v (x - t + s, s)| ≤
          ∫ _ in s₁..t, normTwoPow R T p v * (t - |x| + 2 * R) ^ (-p) := by
        refine intervalIntegral.integral_mono_on hs₁_le_t
          (hline_cont.intervalIntegrable s₁ t) hint_const fun s hs ↦ ?_
        have hsT : s ∈ Icc (0 : ℝ) T :=
          ⟨le_trans (le_trans hs₀_nonneg hs₀_le_s₁) hs.1, le_trans hs.2 ht.2⟩
        have hpos_y : 0 ≤ x - t + s := by linarith [hs.1]
        have habs_y : |x - t + s| = x - t + s := abs_of_nonneg hpos_y
        have hw_eq : s - |x - t + s| + 2 * R = t - x + 2 * R := by
          rw [habs_y]; ring
        have hw_ge : t - |x| + 2 * R ≤ t - x + 2 * R := by linarith [le_abs_self x]
        have hw_pos : 0 < t - x + 2 * R := lt_of_lt_of_le hweight_xt_pos hw_ge
        have hpt := mul_abs_le_normTwoPow (p := p) hR hv_cont.continuousOn hv_supp
          (x := x - t + s) hsT
        rw [hw_eq] at hpt
        have hmul := mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg (le_of_lt hw_pos) (-p))
        have hcancel : (t - x + 2 * R) ^ (-p) *
            ((t - x + 2 * R) ^ p * |v (x - t + s, s)|) = |v (x - t + s, s)| := by
          rw [← mul_assoc, ← Real.rpow_add hw_pos (-p) p, neg_add_cancel, Real.rpow_zero, one_mul]
        rw [hcancel] at hmul
        rw [mul_comm] at hmul
        have hrpow_mono : (t - x + 2 * R) ^ (-p) ≤ (t - |x| + 2 * R) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos hweight_xt_pos hw_ge (by linarith)
        exact le_trans hmul (mul_le_mul_of_nonneg_left hrpow_mono hN_nonneg)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono2
      have hlen : t - s₁ ≤ T + R := by linarith [ht.2]
      have hrpow_split : (t - |x| + 2 * R) ^ (-p) =
          (t - |x| + 2 * R) ^ (1 - p) * (t - |x| + 2 * R)⁻¹ := by
        have heq : -p = (1 - p) - 1 := by ring
        conv_lhs => rw [heq]
        rw [Real.rpow_sub_one (ne_of_gt hweight_xt_pos), div_eq_mul_inv]
      have hrpow_1p : (t - |x| + 2 * R) ^ (1 - p) ≤ R ^ (1 - p) :=
        Real.rpow_le_rpow_of_nonpos hR (by linarith) h1p
      calc
        ∫ s in s₁..t, |v (x - t + s, s)|
            ≤ (t - s₁) * (normTwoPow R T p v * (t - |x| + 2 * R) ^ (-p)) := hmono2
        _ ≤ (T + R) * (normTwoPow R T p v * (t - |x| + 2 * R) ^ (-p)) :=
            mul_le_mul_of_nonneg_right hlen
              (mul_nonneg hN_nonneg (Real.rpow_nonneg (le_of_lt hweight_xt_pos) _))
        _ = (T + R) * normTwoPow R T p v *
              ((t - |x| + 2 * R) ^ (1 - p) * (t - |x| + 2 * R)⁻¹) := by
            rw [hrpow_split]; ring
        _ ≤ (T + R) * normTwoPow R T p v * (R ^ (1 - p) * (t - |x| + 2 * R)⁻¹) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hrpow_1p (inv_nonneg.mpr (le_of_lt hweight_xt_pos)))
              (mul_nonneg hTR_nonneg hN_nonneg)
        _ = R ^ (1 - p) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R) := by
            ring
  have hsum : (R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R) +
      R ^ (1 - p) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R) =
      (p * R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R) := by
    have hne : p - 1 ≠ 0 := ne_of_gt hp1
    field_simp [hne]
    ring
  rw [← hsplit_s₀, hzero_s₀, zero_add, ← hsplit_s₁]
  linarith

private lemma characteristic_line_plus_bound {R T p x t : ℝ} (hp : 1 < p) (hR : 0 < R)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_supp : InLightConeOn R T v)
    (hx : |x| ≤ t + R) (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ s in (0 : ℝ)..t, |v (x + t - s, s)| ≤
      (p * R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R) := by
  let v_refl : ℝ × ℝ → ℝ := fun q ↦ v (-q.1, q.2)
  have hv_refl_cont : Continuous v_refl :=
    hv_cont.comp (Continuous.prodMk continuous_fst.neg continuous_snd)
  have hv_refl_supp : InLightConeOn R T v_refl := by
    rw [inLightConeOn_iff] at hv_supp ⊢
    intro y s hs hgt
    dsimp [v_refl]
    exact hv_supp (-y) s hs (by simpa [abs_neg] using hgt)
  have hnorm_eq : normTwoPow R T p v_refl = normTwoPow R T p v := by
    simp only [normTwoPow_apply, v_refl]
    congr 1
    ext r
    constructor
    · rintro ⟨y, s, hs, rfl⟩
      refine ⟨-y, s, hs, ?_⟩
      simp [abs_neg]
    · rintro ⟨y, s, hs, rfl⟩
      refine ⟨-y, s, hs, ?_⟩
      simp [abs_neg]
  have h_eq : ∫ s in (0 : ℝ)..t, |v (x + t - s, s)| =
      ∫ s in (0 : ℝ)..t, |v_refl (-x - t + s, s)| := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [v_refl]
    ring_nf
  rw [h_eq]
  have hbound := characteristic_line_minus_bound hp hR hv_refl_cont hv_refl_supp
    (x := -x) (by simpa [abs_neg] using hx) ht
  rw [hnorm_eq, abs_neg] at hbound
  exact hbound

private lemma abs_inLightConeOn {R T : ℝ} {v : ℝ × ℝ → ℝ} (hv_supp : InLightConeOn R T v) :
    InLightConeOn R T (fun r ↦ |v r|) := by
  rw [inLightConeOn_iff] at hv_supp ⊢
  intro y s hs hgt
  simp [hv_supp y s hs hgt]

private lemma weighted_duhamelDt_le_normTwoPow {p R T : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 < T)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_supp : InLightConeOn R T v)
    {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (t - |x| + 2 * R) * |duhamelDt (fun r ↦ |v r|) x t| ≤
      (p * R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (T + R) := by
  have hRpos : 0 < R := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hN_nonneg : 0 ≤ normTwoPow R T p v :=
    normTwoPow_nonneg hRpos (le_of_lt hT) hv_cont.continuousOn hv_supp
  have hsupp_dt := duhamelDt_inLightConeOn (abs_inLightConeOn hv_supp)
  by_cases hcone : t + R < |x|
  · rw [inLightConeOn_iff.mp hsupp_dt x t ht hcone, abs_zero, mul_zero]
    positivity
  · push Not at hcone
    have hweight_pos : 0 < t - |x| + 2 * R := by linarith
    have hdt_nonneg : 0 ≤ duhamelDt (fun r ↦ |v r|) x t :=
      duhamelDt_nonneg ht.1 fun _ _ _ ↦ abs_nonneg _
    rw [abs_of_nonneg hdt_nonneg, duhamelDt_apply]
    have hi1 : IntervalIntegrable (fun s ↦ |v (x + t - s, s)|) volume 0 t :=
      (hv_cont.abs.comp (by fun_prop)).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun s ↦ |v (x - t + s, s)|) volume 0 t :=
      (hv_cont.abs.comp (by fun_prop)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hi1 hi2]
    have hplus := characteristic_line_plus_bound hp hRpos hv_cont hv_supp hcone ht
    have hminus := characteristic_line_minus_bound hp hRpos hv_cont hv_supp hcone ht
    have hdt_bound :
        (1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..t, |v (x + t - s, s)|) +
          ∫ s in (0 : ℝ)..t, |v (x - t + s, s)|) ≤
        (p * R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R) := by
      linarith
    calc
      (t - |x| + 2 * R) *
          ((1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..t, |v (x + t - s, s)|) +
            ∫ s in (0 : ℝ)..t, |v (x - t + s, s)|))
          ≤ (t - |x| + 2 * R) *
              ((p * R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (t - |x| + 2 * R)⁻¹ * (T + R)) :=
            mul_le_mul_of_nonneg_left hdt_bound (le_of_lt hweight_pos)
      _ = ((t - |x| + 2 * R) * (t - |x| + 2 * R)⁻¹) *
            ((p * R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (T + R)) := by
            ring
      _ = (p * R ^ (1 - p) / (p - 1)) * normTwoPow R T p v * (T + R) := by
            rw [mul_inv_cancel₀ (ne_of_gt hweight_pos), one_mul]

/-! ### Main Weighted A Priori Estimates and Proposition `prop:apriori` -/

private lemma normOne_clampTime {T : ℝ} (v : ℝ × ℝ → ℝ) :
    normOne T (fun r ↦ v (r.1, clampTime T r.2)) = normOne T v := by
  simp only [normOne_apply]
  congr 1; ext r; constructor <;> rintro ⟨x, t, ht, rfl⟩
  · exact ⟨x, t, ht, by rw [clampTime_of_mem_Icc ht]⟩
  · exact ⟨x, t, ht, by rw [clampTime_of_mem_Icc ht]⟩

private lemma normTwo_clampTime {R T : ℝ} (v : ℝ × ℝ → ℝ) :
    normTwo R T (fun r ↦ v (r.1, clampTime T r.2)) = normTwo R T v := by
  simp only [normTwo_apply]
  congr 1; ext r; constructor <;> rintro ⟨x, t, ht, rfl⟩
  · exact ⟨x, t, ht, by rw [clampTime_of_mem_Icc ht]⟩
  · exact ⟨x, t, ht, by rw [clampTime_of_mem_Icc ht]⟩

private lemma normTwoPow_clampTime {R T p : ℝ} (v : ℝ × ℝ → ℝ) :
    normTwoPow R T p (fun r ↦ v (r.1, clampTime T r.2)) = normTwoPow R T p v := by
  simp only [normTwoPow_apply]
  congr 1; ext r; constructor <;> rintro ⟨x, t, ht, rfl⟩
  · exact ⟨x, t, ht, by rw [clampTime_of_mem_Icc ht]⟩
  · exact ⟨x, t, ht, by rw [clampTime_of_mem_Icc ht]⟩

private lemma normOne_congr_Icc {T : ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (heq : ∀ x t, t ∈ Icc (0 : ℝ) T → u₁ (x, t) = u₂ (x, t)) :
    normOne T u₁ = normOne T u₂ := by
  simp only [normOne_apply]
  congr 1; ext r; constructor <;> rintro ⟨x, t, ht, rfl⟩
  · exact ⟨x, t, ht, by rw [heq x t ht]⟩
  · exact ⟨x, t, ht, by rw [← heq x t ht]⟩

private lemma normTwo_congr_Icc {R T : ℝ} {w₁ w₂ : ℝ × ℝ → ℝ}
    (heq : ∀ x t, t ∈ Icc (0 : ℝ) T → w₁ (x, t) = w₂ (x, t)) :
    normTwo R T w₁ = normTwo R T w₂ := by
  simp only [normTwo_apply]
  congr 1; ext r; constructor <;> rintro ⟨x, t, ht, rfl⟩
  · exact ⟨x, t, ht, by rw [heq x t ht]⟩
  · exact ⟨x, t, ht, by rw [← heq x t ht]⟩

private lemma continuous_clampTime_comp {T : ℝ} (hT : 0 ≤ T) {v : ℝ × ℝ → ℝ}
    (hv : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T)) :
    Continuous (fun r : ℝ × ℝ ↦ v (r.1, clampTime T r.2)) :=
  hv.comp_continuous (continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd))
    fun r ↦ ⟨trivial, clampTime_mem_Icc hT r.2⟩

private lemma inLightConeOn_clampTime {R T : ℝ} {v : ℝ × ℝ → ℝ} (hv : InLightConeOn R T v) :
    InLightConeOn R T (fun r ↦ v (r.1, clampTime T r.2)) := by
  rw [inLightConeOn_iff] at hv ⊢
  intro x t ht hgt
  rw [clampTime_of_mem_Icc ht]
  exact hv x t ht hgt

private lemma clampTime_normTwoPow_props {p R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {v : ℝ × ℝ → ℝ} (hv_cont : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T))
    (hv_supp : InLightConeOn R T v) :
    Continuous (fun r : ℝ × ℝ ↦ v (r.1, clampTime T r.2)) ∧
      InLightConeOn R T (fun r : ℝ × ℝ ↦ v (r.1, clampTime T r.2)) ∧
      0 ≤ normTwoPow R T p (fun r : ℝ × ℝ ↦ v (r.1, clampTime T r.2)) := by
  have hc := continuous_clampTime_comp hT hv_cont
  have hs := inLightConeOn_clampTime hv_supp
  exact ⟨hc, hs, normTwoPow_nonneg hR hT hc.continuousOn hs⟩

private lemma clampTime_normOne_props {R T : ℝ} (hT : 0 ≤ T)
    {v : ℝ × ℝ → ℝ} (hv_cont : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T))
    (hv_supp : InLightConeOn R T v) :
    Continuous (fun r : ℝ × ℝ ↦ v (r.1, clampTime T r.2)) ∧
      InLightConeOn R T (fun r : ℝ × ℝ ↦ v (r.1, clampTime T r.2)) ∧
      0 ≤ normOne T (fun r : ℝ × ℝ ↦ v (r.1, clampTime T r.2)) :=
  ⟨continuous_clampTime_comp hT hv_cont, inLightConeOn_clampTime hv_supp, normOne_nonneg T _⟩

private lemma normOne_le_inv_mul_normTwo {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {w : ℝ × ℝ → ℝ}
    (hw_cont : ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T)) (hw_supp : InLightConeOn R T w) :
    normOne T w ≤ R⁻¹ * normTwo R T w := by
  have hw2_nn : 0 ≤ normTwo R T w := normTwo_nonneg (le_of_lt hR) hT hw_cont hw_supp
  refine normOne_le_of_forall (by positivity) fun x t ht ↦ ?_
  by_cases hcone : t + R < |x|
  · rw [inLightConeOn_iff.mp hw_supp x t ht hcone, abs_zero]; positivity
  · push Not at hcone
    have hw := mul_abs_le_normTwo hw_cont hw_supp (x := x) ht
    have hmul : R * |w (x, t)| ≤ normTwo R T w :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hw
    rw [inv_mul_eq_div, le_div_iff₀ hR]
    linarith

/-- First weighted Duhamel estimate: `‖L(|v|)‖₁ ≤ C ‖v‖_{2,p} (T + R)` for `1 < p`. -/
theorem duhamelOp_normOne_le_normTwoPow {p R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ {v : ℝ × ℝ → ℝ},
      ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun q ↦ duhamelOp (fun r ↦ |v r|) q.1 q.2) ≤
        C * normTwoPow R T p v * (T + R) := by
  have hRpos : 0 < R := by linarith
  refine ⟨R ^ (1 - p) / (p - 1), div_pos (by positivity) (by linarith), ?_⟩
  intro T hT v hv_cont hv_supp
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  obtain ⟨hv₀_cont, hv₀_supp, hN_nonneg⟩ :=
    clampTime_normTwoPow_props (p := p) hRpos (le_of_lt hT) hv_cont hv_supp
  rw [← normOne_congr_Icc (u₁ := fun q ↦ duhamelOp (fun r ↦ |v₀ r|) q.1 q.2)
    (fun x t ht ↦ duhamelOp_clampTime (fun r ↦ |v r|) x ht), ← normTwoPow_clampTime v]
  refine normOne_le_of_forall (div_nonneg (by positivity) (by linarith) |>.trans_eq rfl |> fun h ↦
    mul_nonneg (mul_nonneg h hN_nonneg) (by linarith)) fun x t ht ↦ ?_
  have hsupp_op := duhamelOp_inLightConeOn (abs_inLightConeOn hv₀_supp)
  by_cases hcone : t + R < |x|
  · rw [inLightConeOn_iff.mp hsupp_op x t ht hcone, abs_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by linarith)) hN_nonneg) (by linarith)
  · push Not at hcone
    rw [abs_of_nonneg (duhamelOp_nonneg ht.1 fun _ _ _ _ ↦ abs_nonneg _), duhamelOp_apply]
    have hint_s : IntervalIntegrable
        (fun s ↦ ∫ y in (x - t + s)..(x + t - s), |v₀ (y, s)|) volume 0 t :=
      (continuous_inner_duhamel hv₀_cont.abs x t).intervalIntegrable 0 t
    have hmono : ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), |v₀ (y, s)| ≤
        ∫ _ in (0 : ℝ)..t, normTwoPow R T p v₀ * (2 * R ^ (1 - p) / (p - 1)) :=
      intervalIntegral.integral_mono_on ht.1 hint_s intervalIntegrable_const fun s hs ↦
        inner_duhamelOp_weighted_bound hp hRpos hv₀_cont hv₀_supp hcone hs ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have ht_le : t ≤ T + R := by linarith [ht.2]
    have hrhs_nn : 0 ≤ normTwoPow R T p v₀ * (2 * R ^ (1 - p) / (p - 1)) :=
      mul_nonneg hN_nonneg (div_nonneg (by positivity) (by linarith))
    calc
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), |v₀ (y, s)|
          ≤ (1 / 2 : ℝ) * (t * (normTwoPow R T p v₀ * (2 * R ^ (1 - p) / (p - 1)))) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ (1 / 2 : ℝ) * ((T + R) * (normTwoPow R T p v₀ * (2 * R ^ (1 - p) / (p - 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_le hrhs_nn) (by positivity)
      _ = (R ^ (1 - p) / (p - 1)) * normTwoPow R T p v₀ * (T + R) := by
            ring

/-- Second weighted Duhamel estimate: `‖L'(|v|)‖₂ ≤ C ‖v‖_{2,p} (T + R)` for `1 < p`. -/
theorem duhamelDt_normTwo_le_normTwoPow {p R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ {v : ℝ × ℝ → ℝ},
      ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normTwo R T (fun q ↦ duhamelDt (fun r ↦ |v r|) q.1 q.2) ≤
        C * normTwoPow R T p v * (T + R) := by
  refine ⟨p * R ^ (1 - p) / (p - 1), div_pos (by positivity) (by linarith), ?_⟩
  intro T hT v hv_cont hv_supp
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  obtain ⟨hv₀_cont, hv₀_supp, hN_nonneg⟩ :=
    clampTime_normTwoPow_props (p := p) (by linarith) (le_of_lt hT) hv_cont hv_supp
  rw [← normTwo_congr_Icc (w₁ := fun q ↦ duhamelDt (fun r ↦ |v₀ r|) q.1 q.2)
    (fun x t ht ↦ duhamelDt_clampTime (fun r ↦ |v r|) x ht), ← normTwoPow_clampTime v]
  exact normTwo_le_of_forall
    (mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by linarith)) hN_nonneg) (by linarith))
    fun x t ht ↦ weighted_duhamelDt_le_normTwoPow hp hR hT hv₀_cont hv₀_supp ht

/-- Third weighted Duhamel estimate: `‖L'(|v|)‖₁ ≤ C ‖v‖_{2,p} (T + R)` for `1 < p`. -/
theorem duhamelDt_normOne_le_normTwoPow {p R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ {v : ℝ × ℝ → ℝ},
      ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun q ↦ duhamelDt (fun r ↦ |v r|) q.1 q.2) ≤
        C * normTwoPow R T p v * (T + R) := by
  obtain ⟨C, hC, hdt⟩ := duhamelDt_normTwo_le_normTwoPow (p := p) hp hR
  have hRpos : 0 < R := by linarith
  refine ⟨R⁻¹ * C, mul_pos (inv_pos.mpr hRpos) hC, ?_⟩
  intro T hT v hv_cont hv_supp
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  have hv₀_cont := continuous_clampTime_comp (le_of_lt hT) hv_cont
  have hv₀_supp := inLightConeOn_clampTime hv_supp
  have hcont : ContinuousOn (fun q ↦ duhamelDt (fun r ↦ |v r|) q.1 q.2)
      (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuous_duhamelDt hv₀_cont.abs).continuousOn.congr
      fun q hq ↦ (duhamelDt_clampTime (fun r ↦ |v r|) q.1 hq.2).symm
  have hsupp : InLightConeOn R T (fun q ↦ duhamelDt (fun r ↦ |v r|) q.1 q.2) := by
    rw [inLightConeOn_iff]
    intro x t ht hgt
    rw [← duhamelDt_clampTime (fun r ↦ |v r|) x ht]
    exact inLightConeOn_iff.mp (duhamelDt_inLightConeOn (abs_inLightConeOn hv₀_supp)) x t ht hgt
  calc normOne T (fun q ↦ duhamelDt (fun r ↦ |v r|) q.1 q.2)
      ≤ R⁻¹ * normTwo R T (fun q ↦ duhamelDt (fun r ↦ |v r|) q.1 q.2) :=
        normOne_le_inv_mul_normTwo hRpos (le_of_lt hT) hcont hsupp
    _ ≤ R⁻¹ * (C * normTwoPow R T p v * (T + R)) :=
        mul_le_mul_of_nonneg_left (hdt hT hv_cont hv_supp) (inv_nonneg.mpr (le_of_lt hRpos))
    _ = (R⁻¹ * C) * normTwoPow R T p v * (T + R) := by ring

/-- Fourth weighted Duhamel estimate: `‖L(|v|)‖₁ ≤ C ‖v‖₁ (T + R)^2`. -/
theorem duhamelOp_normOne_le_normOne {R : ℝ} (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ {v : ℝ × ℝ → ℝ},
      ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun q ↦ duhamelOp (fun r ↦ |v r|) q.1 q.2) ≤
        C * normOne T v * (T + R) ^ 2 := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro T hT v hv_cont hv_supp
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  obtain ⟨hv₀_cont, hv₀_supp, hN_nonneg⟩ :=
    clampTime_normOne_props (le_of_lt hT) hv_cont hv_supp
  rw [← normOne_congr_Icc (u₁ := fun q ↦ duhamelOp (fun r ↦ |v₀ r|) q.1 q.2)
    (fun x t ht ↦ duhamelOp_clampTime (fun r ↦ |v r|) x ht),
    ← normOne_clampTime v]
  refine normOne_le_of_forall (by positivity) fun x t ht ↦ ?_
  rw [abs_of_nonneg (duhamelOp_nonneg ht.1 fun _ _ _ _ ↦ abs_nonneg _), duhamelOp_apply]
  have hint_s : IntervalIntegrable
      (fun s ↦ ∫ y in (x - t + s)..(x + t - s), |v₀ (y, s)|) volume 0 t :=
    (continuous_inner_duhamel hv₀_cont.abs x t).intervalIntegrable 0 t
  have hmono : ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), |v₀ (y, s)| ≤
      ∫ _ in (0 : ℝ)..t, normOne T v₀ * (2 * t) := by
    refine intervalIntegral.integral_mono_on ht.1 hint_s intervalIntegrable_const fun s hs ↦ ?_
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
    have hslice : Continuous (fun y ↦ |v₀ (y, s)|) :=
      hv₀_cont.abs.comp (Continuous.prodMk continuous_id continuous_const)
    have hinner : ∫ y in (x - t + s)..(x + t - s), |v₀ (y, s)| ≤
        ∫ _ in (x - t + s)..(x + t - s), normOne T v₀ :=
      intervalIntegral.integral_mono_on (by linarith [hs.2])
        (hslice.intervalIntegrable _ _)
        intervalIntegrable_const fun y _ ↦ abs_le_normOne hv₀_cont.continuousOn hv₀_supp hsT
    rw [intervalIntegral.integral_const, smul_eq_mul] at hinner
    have hlen : (x + t - s) - (x - t + s) ≤ 2 * t := by linarith [hs.1]
    calc
      ∫ y in (x - t + s)..(x + t - s), |v₀ (y, s)|
          ≤ ((x + t - s) - (x - t + s)) * normOne T v₀ := hinner
      _ ≤ (2 * t) * normOne T v₀ := mul_le_mul_of_nonneg_right hlen hN_nonneg
      _ = normOne T v₀ * (2 * t) := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  have ht_le : t ≤ T + R := by linarith [ht.2]
  have hsq : t ^ 2 ≤ (T + R) ^ 2 := by nlinarith [ht.1]
  calc
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), |v₀ (y, s)|
        ≤ (1 / 2 : ℝ) * (t * (normOne T v₀ * (2 * t))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = normOne T v₀ * t ^ 2 := by ring
    _ ≤ 1 * normOne T v₀ * (T + R) ^ 2 := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hsq hN_nonneg

/-- Fifth weighted Duhamel estimate: `‖L'(|v|)‖₂ ≤ C ‖v‖₁ (T + R)^2`. -/
theorem duhamelDt_normTwo_le_normOne {R : ℝ} (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ {v : ℝ × ℝ → ℝ},
      ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normTwo R T (fun q ↦ duhamelDt (fun r ↦ |v r|) q.1 q.2) ≤
        C * normOne T v * (T + R) ^ 2 := by
  refine ⟨2, by positivity, ?_⟩
  intro T hT v hv_cont hv_supp
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  obtain ⟨hv₀_cont, hv₀_supp, hN_nonneg⟩ :=
    clampTime_normOne_props (le_of_lt hT) hv_cont hv_supp
  rw [← normTwo_congr_Icc (w₁ := fun q ↦ duhamelDt (fun r ↦ |v₀ r|) q.1 q.2)
    (fun x t ht ↦ duhamelDt_clampTime (fun r ↦ |v r|) x ht),
    ← normOne_clampTime v]
  refine normTwo_le_of_forall (by positivity) fun x t ht ↦ ?_
  have hsupp_dt := duhamelDt_inLightConeOn (abs_inLightConeOn hv₀_supp)
  by_cases hcone : t + R < |x|
  · rw [inLightConeOn_iff.mp hsupp_dt x t ht hcone, abs_zero, mul_zero]
    positivity
  · push Not at hcone
    have hdt_nn : 0 ≤ duhamelDt (fun r ↦ |v₀ r|) x t :=
      duhamelDt_nonneg ht.1 fun _ _ _ ↦ abs_nonneg _
    rw [abs_of_nonneg hdt_nn, duhamelDt_apply]
    rw [duhamelDt_apply] at hdt_nn
    have hi : IntervalIntegrable
        (fun s ↦ |v₀ (x + t - s, s)| + |v₀ (x - t + s, s)|) volume 0 t :=
      ((hv₀_cont.abs.comp (by fun_prop)).add
        (hv₀_cont.abs.comp (by fun_prop))).intervalIntegrable 0 t
    have hmono : ∫ s in (0 : ℝ)..t, (|v₀ (x + t - s, s)| + |v₀ (x - t + s, s)|) ≤
        ∫ _ in (0 : ℝ)..t, 2 * normOne T v₀ := by
      refine intervalIntegral.integral_mono_on ht.1 hi intervalIntegrable_const fun s hs ↦ ?_
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
      linarith [abs_le_normOne hv₀_cont.continuousOn hv₀_supp (x := x + t - s) hsT,
        abs_le_normOne hv₀_cont.continuousOn hv₀_supp (x := x - t + s) hsT]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hdt_le : (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (|v₀ (x + t - s, s)| + |v₀ (x - t + s, s)|) ≤
        normOne T v₀ * (T + R) := by
      have ht_le : t ≤ T + R := by linarith [ht.2]
      calc
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (|v₀ (x + t - s, s)| + |v₀ (x - t + s, s)|)
            ≤ (1 / 2 : ℝ) * (t * (2 * normOne T v₀)) :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = normOne T v₀ * t := by ring
        _ ≤ normOne T v₀ * (T + R) := mul_le_mul_of_nonneg_left ht_le hN_nonneg
    have hw_pos : 0 ≤ t - |x| + 2 * R := by linarith
    have hw_le : t - |x| + 2 * R ≤ 2 * (T + R) := by linarith [abs_nonneg x, ht.2]
    have h2TR : 0 ≤ 2 * (T + R) := by linarith
    calc
      (t - |x| + 2 * R) *
          ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (|v₀ (x + t - s, s)| + |v₀ (x - t + s, s)|))
          ≤ (2 * (T + R)) * (normOne T v₀ * (T + R)) :=
            mul_le_mul hw_le hdt_le hdt_nn h2TR
      _ = 2 * normOne T v₀ * (T + R) ^ 2 := by ring

/-- Sixth weighted Duhamel estimate: `‖L'(|v|)‖₁ ≤ C ‖v‖₁ (T + R)^2`. -/
theorem duhamelDt_normOne_le_normOne {R : ℝ} (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ {v : ℝ × ℝ → ℝ},
      ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun q ↦ duhamelDt (fun r ↦ |v r|) q.1 q.2) ≤
        C * normOne T v * (T + R) ^ 2 := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro T hT v hv_cont hv_supp
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  obtain ⟨hv₀_cont, hv₀_supp, hN_nonneg⟩ :=
    clampTime_normOne_props (le_of_lt hT) hv_cont hv_supp
  rw [← normOne_congr_Icc (u₁ := fun q ↦ duhamelDt (fun r ↦ |v₀ r|) q.1 q.2)
    (fun x t ht ↦ duhamelDt_clampTime (fun r ↦ |v r|) x ht),
    ← normOne_clampTime v]
  refine normOne_le_of_forall (by positivity) fun x t ht ↦ ?_
  rw [abs_of_nonneg (duhamelDt_nonneg ht.1 fun _ _ _ ↦ abs_nonneg _), duhamelDt_apply]
  have hi : IntervalIntegrable
      (fun s ↦ |v₀ (x + t - s, s)| + |v₀ (x - t + s, s)|) volume 0 t :=
    ((hv₀_cont.abs.comp (by fun_prop)).add
      (hv₀_cont.abs.comp (by fun_prop))).intervalIntegrable 0 t
  have hmono : ∫ s in (0 : ℝ)..t, (|v₀ (x + t - s, s)| + |v₀ (x - t + s, s)|) ≤
      ∫ _ in (0 : ℝ)..t, 2 * normOne T v₀ := by
    refine intervalIntegral.integral_mono_on ht.1 hi intervalIntegrable_const fun s hs ↦ ?_
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
    linarith [abs_le_normOne hv₀_cont.continuousOn hv₀_supp (x := x + t - s) hsT,
      abs_le_normOne hv₀_cont.continuousOn hv₀_supp (x := x - t + s) hsT]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  have ht_le : t ≤ T + R := by linarith [ht.2]
  have hTR_ge_one : 1 ≤ T + R := by linarith
  have hlin_sq : T + R ≤ (T + R) ^ 2 := by nlinarith
  calc
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (|v₀ (x + t - s, s)| + |v₀ (x - t + s, s)|)
        ≤ (1 / 2 : ℝ) * (t * (2 * normOne T v₀)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = normOne T v₀ * t := by ring
    _ ≤ normOne T v₀ * (T + R) := mul_le_mul_of_nonneg_left ht_le hN_nonneg
    _ ≤ 1 * normOne T v₀ * (T + R) ^ 2 := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hlin_sq hN_nonneg

/-- **Proposition `prop:apriori`** (equation (3.3) in `arXiv:2205.07198v4`): for `1 < p`, `1 < q`,
`1 ≤ R`, there exists a positive constant `C` independent of `T, u, w` such that for all `0 < T`
and `(u, w) ∈ (C(ℝ × [0, T]))²` supported in `|x| ≤ t + R` on `ℝ × [0, T]`, all six weighted a
priori Duhamel bounds hold simultaneously. -/
theorem prop_apriori {p q R : ℝ} (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ {u w : ℝ × ℝ → ℝ},
      ContinuousOn u (univ ×ˢ Icc (0 : ℝ) T) →
      ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T) →
      InLightConeOn R T u → InLightConeOn R T w →
      normOne T (fun r ↦ duhamelOp (fun z ↦ |w z| ^ p) r.1 r.2) ≤
        C * (normTwo R T w) ^ p * (T + R) ∧
      normOne T (fun r ↦ duhamelOp (fun z ↦ |u z| ^ q) r.1 r.2) ≤
        C * (normOne T u) ^ q * (T + R) ^ 2 ∧
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |w z| ^ p) r.1 r.2) ≤
        C * (normTwo R T w) ^ p * (T + R) ∧
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |u z| ^ q) r.1 r.2) ≤
        C * (normOne T u) ^ q * (T + R) ^ 2 ∧
      normOne T (fun r ↦ duhamelDt (fun z ↦ |w z| ^ p) r.1 r.2) ≤
        C * (normTwo R T w) ^ p * (T + R) ∧
      normOne T (fun r ↦ duhamelDt (fun z ↦ |u z| ^ q) r.1 r.2) ≤
        C * (normOne T u) ^ q * (T + R) ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  obtain ⟨C₁, hC₁_pos, h₁⟩ := duhamelOp_normOne_le_normTwoPow (p := p) hp hR
  obtain ⟨C₂, hC₂_pos, h₂⟩ := duhamelOp_normOne_le_normOne hR
  obtain ⟨C₃, hC₃_pos, h₃⟩ := duhamelDt_normTwo_le_normTwoPow (p := p) hp hR
  obtain ⟨C₄, hC₄_pos, h₄⟩ := duhamelDt_normTwo_le_normOne hR
  obtain ⟨C₅, hC₅_pos, h₅⟩ := duhamelDt_normOne_le_normTwoPow (p := p) hp hR
  obtain ⟨C₆, hC₆_pos, h₆⟩ := duhamelDt_normOne_le_normOne hR
  let C : ℝ := max (max C₁ C₂) (max C₃ (max C₄ (max C₅ C₆)))
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC₁_le : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂_le : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC₃_le : C₃ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₄_le : C₄ ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC₅_le : C₅ ≤ C :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC₆_le : C₆ ≤ C :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨C, hC_pos, ?_⟩
  intro T hT u w hu_cont hw_cont hu_supp hw_supp
  have hwp_cont : ContinuousOn (fun z ↦ |w z| ^ p) (univ ×ˢ Icc (0 : ℝ) T) :=
    hw_cont.norm.rpow_const fun _ _ ↦ Or.inr (le_of_lt hp_pos)
  have huq_cont : ContinuousOn (fun z ↦ |u z| ^ q) (univ ×ˢ Icc (0 : ℝ) T) :=
    hu_cont.norm.rpow_const fun _ _ ↦ Or.inr (le_of_lt hq_pos)
  have hwp_supp : InLightConeOn R T (fun z ↦ |w z| ^ p) := by
    rw [inLightConeOn_iff] at hw_supp ⊢
    intro x t ht hgt
    simp [hw_supp x t ht hgt, Real.zero_rpow (ne_of_gt hp_pos)]
  have huq_supp : InLightConeOn R T (fun z ↦ |u z| ^ q) := by
    rw [inLightConeOn_iff] at hu_supp ⊢
    intro x t ht hgt
    simp [hu_supp x t ht hgt, Real.zero_rpow (ne_of_gt hq_pos)]
  have hwp_abs : (fun z ↦ |(|w z| ^ p)|) = (fun z ↦ |w z| ^ p) := by
    ext z; exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
  have huq_abs : (fun z ↦ |(|u z| ^ q)|) = (fun z ↦ |u z| ^ q) := by
    ext z; exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)
  have h₁' := h₁ hT hwp_cont hwp_supp
  have h₂' := h₂ hT huq_cont huq_supp
  have h₃' := h₃ hT hwp_cont hwp_supp
  have h₄' := h₄ hT huq_cont huq_supp
  have h₅' := h₅ hT hwp_cont hwp_supp
  have h₆' := h₆ hT huq_cont huq_supp
  rw [hwp_abs, normTwoPow_rpow_eq hRpos (le_of_lt hT) hp_pos hw_cont hw_supp] at h₁' h₃' h₅'
  rw [huq_abs, normOne_rpow_eq hq_pos hu_cont hu_supp] at h₂' h₄' h₆'
  have hw2_nonneg : 0 ≤ normTwo R T w :=
    normTwo_nonneg (le_of_lt hRpos) (le_of_lt hT) hw_cont hw_supp
  have hu1_nonneg : 0 ≤ normOne T u := normOne_nonneg T u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans h₁' (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁_le (Real.rpow_nonneg hw2_nonneg p)) (by positivity))
  · exact le_trans h₂' (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂_le (Real.rpow_nonneg hu1_nonneg q)) (by positivity))
  · exact le_trans h₃' (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₃_le (Real.rpow_nonneg hw2_nonneg p)) (by positivity))
  · exact le_trans h₄' (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₄_le (Real.rpow_nonneg hu1_nonneg q)) (by positivity))
  · exact le_trans h₅' (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₅_le (Real.rpow_nonneg hw2_nonneg p)) (by positivity))
  · exact le_trans h₆' (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₆_le (Real.rpow_nonneg hu1_nonneg q)) (by positivity))

end

end Papers.arxiv_2205_07198

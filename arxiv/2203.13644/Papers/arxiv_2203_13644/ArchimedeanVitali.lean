module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Hickman, James Wright, "A
   non-archimedean variant of Littlewood--Paley theory for curves", arXiv:2203.13644v1,
   https://arxiv.org/abs/2203.13644v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Archimedean Vitali Covering Variant and Strong Separation

This module formalizes Appendix A.2 (`\label{sec: Vitali}`) of Hickman–Wright
(`arXiv:2203.13644`):
1. `strong_separation_vitali` (`\label{lem: strong sep}`): strong separation Vitali lemma in
   pseudometric spaces.
2. `vitaliVariantBound`, `vitaliVariantBound_def`, `one_le_vitaliVariantBound`.
3. `vitali_variant` (`\label{lem: Vitali variant}`): matched strong-separated, Vitali-covering,
   and comparable subfamilies of two mutually covering finite ball families in `E`.
-/

public section

namespace Papers.arxiv_2203_13644

noncomputable section

/-! ### 1. Basic closed-ball inclusion and disjointness lemmas -/

/-- In a nontrivial real normed space, if `0 ≤ r₁` and `closedBall c₁ r₁ ⊆ closedBall c₂ r₂`,
then `r₁ ≤ r₂` and `dist c₁ c₂ ≤ r₂`. -/
theorem le_and_dist_le_of_closedBall_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {c₁ c₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hsub : Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂) :
    r₁ ≤ r₂ ∧ dist c₁ c₂ ≤ r₂ := by
  have hle : r₁ + dist c₁ c₂ ≤ r₂ := (TauCeti.closedBall_subset_closedBall_iff hr₁).mp hsub
  exact ⟨by linarith [dist_nonneg (x := c₁) (y := c₂)], by linarith⟩

/-- In a real normed space, if `0 ≤ a`, `0 ≤ b`, and `closedBall c₁ a` is disjoint from
`closedBall c₂ b`, then `a + b < dist c₁ c₂`. -/
theorem add_lt_dist_of_disjoint_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c₁ c₂ : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdisj : Disjoint (Metric.closedBall c₁ a) (Metric.closedBall c₂ b)) :
    a + b < dist c₁ c₂ :=
  (disjoint_closedBall_closedBall_iff ha hb).mp hdisj

/-! ### 2. Strong-separation Vitali covering lemma (`\label{lem: strong sep}`) -/

/-- Given a finite collection of closed balls `B` of cardinality at most `n` with nonnegative
radii in a pseudometric space and `R ≥ 1`, there exist a subcollection `B' ⊆ B` and a constant
`1 ≤ lam ≤ (4 * R) ^ n` such that the `(R * lam)`-dilates of `B'` are pairwise disjoint and
the `lam`-dilates of `B'` cover every ball in `B`. -/
theorem strong_separation_vitali {α ι : Type*} [PseudoMetricSpace α]
    (B : Finset ι) (c : ι → α) (r : ι → ℝ) (hr : ∀ i ∈ B, 0 ≤ r i)
    {n : ℕ} (hcard : B.card ≤ n) {R : ℝ} (hR : 1 ≤ R) :
    ∃ B' ⊆ B, ∃ lam : ℝ, 1 ≤ lam ∧ lam ≤ (4 * R) ^ n ∧
      (B' : Set ι).PairwiseDisjoint (fun i ↦ Metric.closedBall (c i) (R * lam * r i)) ∧
      ∀ i ∈ B, ∃ j ∈ B', Metric.closedBall (c i) (r i) ⊆ Metric.closedBall (c j) (lam * r j) := by
  classical
  have h4R : 1 ≤ 4 * R := by linarith
  have hstep : ∀ k step : ℕ, ∀ Bcur : Finset ι, Bcur.card ≤ k → k + step ≤ n → Bcur ⊆ B →
      (∀ i ∈ B, ∃ j ∈ Bcur,
        Metric.closedBall (c i) (r i) ⊆ Metric.closedBall (c j) ((4 * R) ^ step * r j)) →
      ∃ B' ⊆ B, ∃ lam : ℝ, 1 ≤ lam ∧ lam ≤ (4 * R) ^ n ∧
        (B' : Set ι).PairwiseDisjoint (fun i ↦ Metric.closedBall (c i) (R * lam * r i)) ∧
        ∀ i ∈ B, ∃ j ∈ B',
          Metric.closedBall (c i) (r i) ⊆ Metric.closedBall (c j) (lam * r j) := by
    intro k; induction k with
    | zero =>
      intro step Bcur hk _ hsub hcov
      refine ⟨Bcur, hsub, (4 * R) ^ step, one_le_pow₀ h4R,
        pow_le_pow_right₀ h4R (by omega), ?_, hcov⟩
      simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hk)]
    | succ k ih =>
      intro step Bcur hk hkn hsub hcov
      rcases Bcur.eq_empty_or_nonempty with rfl | hne
      · exact ih step ∅ (by simp) (by omega) hsub hcov
      obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (Bcur : Set ι) c
          (fun j ↦ R * (4 * R) ^ step * r j) (Bcur.sup' hne fun j ↦ R * (4 * R) ^ step * r j)
          (fun j hj ↦ Finset.le_sup' (fun j ↦ R * (4 * R) ^ step * r j) hj) 4 (by norm_num)
      let Bnext := Bcur.filter (· ∈ u)
      have hcoe : (Bnext : Set ι) = u := Set.ext fun j ↦
        ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun hj ↦ Finset.mem_filter.mpr ⟨hu_sub hj, hj⟩⟩
      by_cases heq : Bnext = Bcur
      · refine ⟨Bcur, hsub, (4 * R) ^ step, one_le_pow₀ h4R,
          pow_le_pow_right₀ h4R (by omega), by rw [← heq, hcoe]; exact hu_disj, hcov⟩
      · refine ih (step + 1) Bnext (Nat.lt_succ_iff.mp ((Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, heq⟩)).trans_le hk))
          (by omega) ((Finset.filter_subset _ _).trans hsub) fun i hi ↦ ?_
        obtain ⟨j, hj_cur, hij⟩ := hcov i hi
        obtain ⟨j', hj'_u, hjj'⟩ := hu_cov j hj_cur
        refine ⟨j', by simpa [Bnext] using ⟨hu_sub hj'_u, hj'_u⟩, hij.trans ?_⟩
        have hdil : (4 * R) ^ step * r j ≤ R * (4 * R) ^ step * r j :=
          (le_mul_of_one_le_left (mul_nonneg (pow_nonneg (by positivity) step)
            (hr j (hsub hj_cur))) hR).trans_eq (by ring)
        exact (Metric.closedBall_subset_closedBall hdil).trans
          (by simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hjj')
  exact hstep n 0 B hcard (by omega) Finset.Subset.rfl (fun i hi ↦ ⟨i, hi, by simp⟩)

/-! ### 3. Explicit bound and Archimedean Vitali covering lemma (`\label{lem: Vitali variant}`) -/

/-- Explicit upper bound on the dilation parameter `R` produced by `vitali_variant`, depending
only on the ambient real dimension `d`, the collection cardinality bound `n`, and the mutual
covering parameter `lam`. -/
def vitaliVariantBound (d n : ℕ) (lam : ℝ) : ℝ :=
  let C := lam * (max (n : ℝ) 1) ^ ((d : ℝ)⁻¹)
  let Cbar := 3 * C
  let ρ := ((lam + 1) * C + 2) * Cbar
  let R₀ := 2 * C + ρ ^ (2 * n ^ 2)
  let R₂ := C + ((lam + 1) * R₀ + 1) * Cbar
  let S := 9 * Cbar ^ 3
  (((R₂ + 1) * Cbar + R₂) * Cbar + Cbar) * (4 * S) ^ n

/-- Unfolding identity for `vitaliVariantBound`. -/
theorem vitaliVariantBound_def (d n : ℕ) (lam : ℝ) :
    vitaliVariantBound d n lam =
      let C := lam * (max (n : ℝ) 1) ^ ((d : ℝ)⁻¹)
      let Cbar := 3 * C
      let ρ := ((lam + 1) * C + 2) * Cbar
      let R₀ := 2 * C + ρ ^ (2 * n ^ 2)
      let R₂ := C + ((lam + 1) * R₀ + 1) * Cbar
      let S := 9 * Cbar ^ 3
      (((R₂ + 1) * Cbar + R₂) * Cbar + Cbar) * (4 * S) ^ n := by
  rw [vitaliVariantBound]

/-- For every `d n : ℕ` and `lam ≥ 1`, `vitaliVariantBound d n lam ≥ 1`. -/
theorem one_le_vitaliVariantBound (d n : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) :
    1 ≤ vitaliVariantBound d n lam := by
  rw [vitaliVariantBound_def]
  set C := lam * (max (n : ℝ) 1) ^ ((d : ℝ)⁻¹); set Cbar := 3 * C
  set ρ := ((lam + 1) * C + 2) * Cbar; set R₀ := 2 * C + ρ ^ (2 * n ^ 2)
  set R₂ := C + ((lam + 1) * R₀ + 1) * Cbar; set S := 9 * Cbar ^ 3
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hlam
    (Real.one_le_rpow (le_max_right (n : ℝ) 1) (inv_nonneg.mpr (Nat.cast_nonneg d)))
  have hCbar : 1 ≤ Cbar := by dsimp [Cbar]; linarith
  have hρ : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le (by nlinarith) hCbar
  have hR₀ : 1 ≤ R₀ := by have h := one_le_pow₀ hρ (n := 2 * n ^ 2); dsimp [R₀]; linarith
  have hR₂ : 1 ≤ R₂ := by
    have := one_le_mul_of_one_le_of_one_le (by nlinarith : 1 ≤ (lam + 1) * R₀ + 1) hCbar
    dsimp [R₂]; linarith
  have hS : 1 ≤ 4 * S := by have := one_le_pow₀ hCbar (n := 3); dsimp [S]; linarith
  refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ hS)
  have := one_le_mul_of_one_le_of_one_le (by nlinarith : 1 ≤ (R₂ + 1) * Cbar + R₂) hCbar
  linarith

section VitaliVariantHelpers

open MeasureTheory Metric

private abbrev Step1Inv {E ι : Type*} [NormedAddCommGroup E] (B : Finset ι) (c : ι → E)
    (r : ι → ℝ) {L : ℕ} (f : Fin L → ι) (cSeq : Fin L → ℝ) (ρ : ℝ) : Prop :=
  ∀ i ∈ B, (∀ k : Fin L, Disjoint (closedBall (c i) (r i))
      (closedBall (c (f k)) (cSeq k * r (f k)))) →
    ∀ k : Fin L, Disjoint (closedBall (c i) (r i))
      (closedBall (c (f k)) (ρ * cSeq k * r (f k)))

private abbrev Step2Inv {E ι : Type*} [NormedAddCommGroup E] (B : Finset ι) (c : ι → E)
    (r : ι → ℝ) {L : ℕ} (f : Fin L → ι) (cSeq : Fin L → ℝ) (C : ℝ) : Prop :=
  ∀ k : Fin L, ∀ i ∈ B, (∀ k' < k, Disjoint (closedBall (c i) (r i))
    (closedBall (c (f k')) (cSeq k' * r (f k')))) → r i ≤ C * r (f k)

private abbrev Step3Inv {E ιX ιY : Type*} [NormedAddCommGroup E]
    (cX : ιX → E) (rX : ιX → ℝ) (cY : ιY → E) (rY : ιY → ℝ)
    {L : ℕ} (fX : Fin L → ιX) (fY : Fin L → ιY) (Cbar : ℝ) : Prop :=
  ∀ k : Fin L,
    closedBall (cX (fX k)) (rX (fX k)) ⊆ closedBall (cY (fY k)) (Cbar * rY (fY k)) ∧
    closedBall (cY (fY k)) (rY (fY k)) ⊆ closedBall (cX (fX k)) (Cbar * rX (fX k))

private abbrev MissCov {E ι : Type*} [NormedAddCommGroup E] (B : Finset ι) (c : ι → E)
    (r : ι → ℝ) {L : ℕ} (f : Fin L → ι) (cSeq : Fin L → ℝ) : Prop :=
  ∀ i ∈ B, ∃ k : Fin L, ¬ Disjoint (closedBall (c i) (r i))
    (closedBall (c (f k)) (cSeq k * r (f k)))

private lemma dist_le_add_of_not_disjoint {E : Type*} [NormedAddCommGroup E] {c₁ c₂ : E}
    {r₁ r₂ : ℝ} (h : ¬ Disjoint (closedBall c₁ r₁) (closedBall c₂ r₂)) :
    dist c₁ c₂ ≤ r₁ + r₂ := by
  obtain ⟨w, hw1, hw2⟩ := Set.not_disjoint_iff.mp h
  exact (dist_triangle c₁ w c₂).trans
    (add_le_add (by simpa [dist_comm] using hw1) (by simpa using hw2))

private lemma injective_snoc_of_notMem {ι : Type*} {L : ℕ} {f : Fin L → ι} {x : ι}
    (hf : Function.Injective f) (hx : ∀ k : Fin L, x ≠ f k) :
    Function.Injective (Fin.snoc f x : Fin (L + 1) → ι) := by
  intro a b hab
  induction a using Fin.lastCases <;> induction b using Fin.lastCases
  · rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab (hx _)
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (hx _)
  · simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hf hab)

private lemma ne_of_disjoint_closedBall {E ι : Type*} [NormedAddCommGroup E]
    {c : ι → E} {r : ι → ℝ} {i j : ι} {t : ℝ} (hrj : 0 ≤ r j) (ht : 0 ≤ t)
    (hdisj : Disjoint (closedBall (c i) (r i)) (closedBall (c j) (t * r j))) : i ≠ j := by
  rintro rfl
  exact Set.not_disjoint_iff.mpr ⟨c i, mem_closedBall_self hrj,
    mem_closedBall_self (mul_nonneg ht hrj)⟩ hdisj

private lemma min_not_disjoint_idx {E ι : Type*} [NormedAddCommGroup E]
    {L : ℕ} (c : ι → E) (r : ι → ℝ) (f : Fin L → ι) (cSeq : Fin L → ℝ) {i : ι}
    (hmiss : ∃ k : Fin L, ¬ Disjoint (closedBall (c i) (r i))
        (closedBall (c (f k)) (cSeq k * r (f k)))) :
    ∃ k₀ : Fin L, ¬ Disjoint (closedBall (c i) (r i))
        (closedBall (c (f k₀)) (cSeq k₀ * r (f k₀))) ∧
      ∀ k' < k₀, Disjoint (closedBall (c i) (r i))
        (closedBall (c (f k')) (cSeq k' * r (f k'))) := by
  classical
  let S := Finset.univ.filter fun k ↦ ¬ Disjoint (closedBall (c i) (r i))
    (closedBall (c (f k)) (cSeq k * r (f k)))
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hmiss; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun k' hk' ↦ ?_⟩
  by_contra hcon; exact absurd
    (Finset.min'_le S k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)) (not_le_of_gt hk')

private lemma radius_le_of_closedBall_subset_biUnion {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (x₀ : E) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (S : Finset ι) (c : ι → E) (r : ι → ℝ)
    (hr : ∀ j ∈ S, 0 ≤ r j) {n : ℕ} (hS : S.card ≤ n) {lam r₁ : ℝ} (hlam : 0 ≤ lam)
    (hr₁ : 0 ≤ r₁) (hrmax : ∀ j ∈ S, r j ≤ r₁)
    (hcov : closedBall x₀ r₀ ⊆ ⋃ j ∈ S, closedBall (c j) (lam * r j)) :
    r₀ ≤ lam * (max (n : ℝ) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) * r₁ := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hμ_ne : ∀ j ∈ S, μ (closedBall (c j) (lam * r j)) ≠ ⊤ := fun j _ ↦
    (isCompact_closedBall (c j) (lam * r j)).measure_lt_top.ne
  have hlt : μ (ball (0 : E) 1) < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : E) 1).measure_lt_top
  have hpos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' hlt.ne
  have hμ_real : r₀ ^ Module.finrank ℝ E * μ.real (ball (0 : E) 1) ≤
      ∑ j ∈ S, μ.real (closedBall (c j) (lam * r j)) := by
    have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hμ_ne)
      ((measure_mono hcov).trans (measure_biUnion_finset_le S _))
    rw [ENNReal.toReal_sum hμ_ne] at h1
    change μ.real (closedBall x₀ r₀) ≤ _ at h1
    rwa [Measure.addHaar_real_closedBall μ x₀ hr₀] at h1
  have hsum : (∑ j ∈ S, μ.real (closedBall (c j) (lam * r j))) ≤
      (S.card : ℝ) * (lam * r₁) ^ Module.finrank ℝ E * μ.real (ball (0 : E) 1) := by
    rw [Finset.sum_congr rfl fun j hj ↦
      Measure.addHaar_real_closedBall μ (c j) (mul_nonneg hlam (hr j hj))]
    refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg hlam (hr j hj)) (mul_le_mul_of_nonneg_left (hrmax j hj) hlam) _)
      hpos.le).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hpow : r₀ ^ Module.finrank ℝ E ≤ max (n : ℝ) 1 * (lam * r₁) ^ Module.finrank ℝ E :=
    (le_of_mul_le_mul_right (hμ_real.trans hsum) hpos).trans (mul_le_mul_of_nonneg_right
      (le_trans (Nat.cast_le.mpr hS) (le_max_left (n : ℝ) 1))
      (pow_nonneg (mul_nonneg hlam hr₁) _))
  have hrpow := Real.rpow_le_rpow (pow_nonneg hr₀ _) hpow
    (inv_nonneg.mpr (Nat.cast_nonneg (Module.finrank ℝ E)))
  have hlhs : (r₀ ^ Module.finrank ℝ E) ^ ((Module.finrank ℝ E : ℝ)⁻¹) = r₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀, mul_inv_cancel₀ hd_ne, Real.rpow_one]
  have hrhs : ((max (n : ℝ) 1) * (lam * r₁) ^ Module.finrank ℝ E) ^
      ((Module.finrank ℝ E : ℝ)⁻¹) =
      lam * (max (n : ℝ) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) * r₁ := by
    rw [Real.mul_rpow (by positivity) (pow_nonneg (mul_nonneg hlam hr₁) _), ← Real.rpow_natCast,
      ← Real.rpow_mul (mul_nonneg hlam hr₁), mul_inv_cancel₀ hd_ne, Real.rpow_one]; ring
  rwa [hlhs, hrhs] at hrpow

private lemma vitali_pigeonhole_step {E ιX ιY : Type*} [NormedAddCommGroup E]
    (AX : Finset ιX) (cX : ιX → E) (rX : ιX → ℝ) (AY : Finset ιY) (cY : ιY → E) (rY : ιY → ℝ)
    {n : ℕ} (hAX : AX.card ≤ n) (hAY : AY.card ≤ n) (x₀ y₀ : E) {rx₀ ry₀ cTop ρ : ℝ}
    (hrx₀ : 0 ≤ rx₀) (hry₀ : 0 ≤ ry₀) (hcTop : 0 ≤ cTop) (hρ : 1 ≤ ρ) :
    ∃ m ≤ 2 * n,
      (∀ i ∈ AX, Disjoint (closedBall (cX i) (rX i)) (closedBall x₀ (cTop * ρ ^ m * rx₀)) →
        Disjoint (closedBall (cX i) (rX i)) (closedBall x₀ (cTop * ρ ^ (m + 1) * rx₀))) ∧
      (∀ j ∈ AY, Disjoint (closedBall (cY j) (rY j)) (closedBall y₀ (cTop * ρ ^ m * ry₀)) →
        Disjoint (closedBall (cY j) (rY j)) (closedBall y₀ (cTop * ρ ^ (m + 1) * ry₀))) := by
  classical
  let SX : ℕ → Finset ιX := fun m ↦ AX.filter fun i ↦
    Disjoint (closedBall (cX i) (rX i)) (closedBall x₀ (cTop * ρ ^ m * rx₀))
  let SY : ℕ → Finset ιY := fun m ↦ AY.filter fun j ↦
    Disjoint (closedBall (cY j) (rY j)) (closedBall y₀ (cTop * ρ ^ m * ry₀))
  have hpow : ∀ m rz, 0 ≤ rz → cTop * ρ ^ m * rz ≤ cTop * ρ ^ (m + 1) * rz := fun m rz hrz ↦ by
    rw [mul_assoc cTop, mul_assoc cTop]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hρ) hrz) hcTop
  by_contra hno; push Not at hno
  have hdrop : ∀ m ≤ 2 * n + 1, (SX m).card + (SY m).card + m ≤ 2 * n := by
    intro m; induction m with
    | zero =>
      intro _; have h1 : (SX 0).card ≤ AX.card := Finset.card_filter_le _ _
      have h2 : (SY 0).card ≤ AY.card := Finset.card_filter_le _ _; omega
    | succ m ih =>
      intro hm; have hIH := ih (by omega)
      have hSXm : SX (m + 1) ⊆ SX m := fun i hi ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.mono_right
          (closedBall_subset_closedBall (hpow m rx₀ hrx₀))⟩
      have hSYm : SY (m + 1) ⊆ SY m := fun j hj ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.mono_right
          (closedBall_subset_closedBall (hpow m ry₀ hry₀))⟩
      have hne : (SX (m + 1)).card + (SY (m + 1)).card < (SX m).card + (SY m).card := by
        by_contra hle
        have h1c := Finset.card_le_card hSXm; have h2c := Finset.card_le_card hSYm
        have h1eq := Finset.eq_of_subset_of_card_le hSXm (by omega)
        have h2eq := Finset.eq_of_subset_of_card_le hSYm (by omega)
        rcases hno m (by omega) fun i hi hd ↦ by
            have hm : i ∈ SX m := Finset.mem_filter.mpr ⟨hi, hd⟩
            rw [← h1eq] at hm; exact (Finset.mem_filter.mp hm).2 with ⟨j, hj, h1, h2⟩
        have hm : j ∈ SY m := Finset.mem_filter.mpr ⟨hj, h1⟩
        rw [← h2eq] at hm; exact h2 (Finset.mem_filter.mp hm).2
      omega
  have := hdrop (2 * n + 1) le_rfl; omega

private lemma vitali_recursive_step_dir {E ιX ιY : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (BX : Finset ιX) (cX : ιX → E) (rX : ιX → ℝ) (hrX : ∀ i ∈ BX, 0 ≤ rX i)
    (BY : Finset ιY) (cY : ιY → E) (rY : ιY → ℝ) (hrY : ∀ j ∈ BY, 0 ≤ rY j)
    {n : ℕ} (hcardY : BY.card ≤ n) {lam C Cbar ρ : ℝ} (hlam : 1 ≤ lam)
    (hC_eq : C = lam * (max (n : ℝ) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹))
    (hCbar_eq : Cbar = 3 * C) (hρ_eq : ρ = ((lam + 1) * C + 2) * Cbar)
    (hcovXY : (⋃ i ∈ BX, closedBall (cX i) (rX i)) ⊆ ⋃ j ∈ BY, closedBall (cY j) (lam * rY j))
    (AX : Finset ιX) (AY : Finset ιY) (hAX : AX ⊆ BX) (hAY : AY ⊆ BY) {L : ℕ} (fX : Fin L → ιX)
    (fY : Fin L → ιY) (cSeq : Fin L → ℝ) (hfX : ∀ k, fX k ∈ BX) (hfY : ∀ k, fY k ∈ BY)
    (hcSeq : ∀ k, 1 ≤ cSeq k) {i_star : ιX} (hi_star : i_star ∈ AX)
    (hmaxX : ∀ i ∈ AX, rX i ≤ rX i_star) {j_star : ιY} (_hj_star : j_star ∈ AY)
    (hmaxY : ∀ j ∈ AY, rY j ≤ rY j_star) (hXY_le : rY j_star ≤ rX i_star)
    (h1X : ∀ i ∈ AX, ∀ k : Fin L, Disjoint (closedBall (cX i) (rX i))
      (closedBall (cX (fX k)) (ρ * cSeq k * rX (fX k)))) (h2Y : Step2Inv BY cY rY fY cSeq C)
    (h3Y : ∀ k : Fin L, closedBall (cY (fY k)) (rY (fY k)) ⊆
      closedBall (cX (fX k)) (Cbar * rX (fX k)))
    (hAY_miss : ∀ j ∈ BY, j ∉ AY → ∃ k : Fin L, ¬ Disjoint (closedBall (cY j) (rY j))
      (closedBall (cY (fY k)) (cSeq k * rY (fY k)))) :
    ∃ i_new ∈ AX, ∃ j_new ∈ AY,
      (∀ i ∈ AX, rX i ≤ C * rX i_new) ∧ (∀ j ∈ AY, rY j ≤ C * rY j_new) ∧
      closedBall (cX i_new) (rX i_new) ⊆ closedBall (cY j_new) (Cbar * rY j_new) ∧
      closedBall (cY j_new) (rY j_new) ⊆ closedBall (cX i_new) (Cbar * rX i_new) := by
  classical
  have hlamC : lam ≤ C := by
    rw [hC_eq]; exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (le_max_right (n : ℝ) 1) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hC1 : 1 ≤ C := hlam.trans hlamC
  have hcov_rem : closedBall (cX i_star) (rX i_star) ⊆
      ⋃ j ∈ AY, closedBall (cY j) (lam * rY j) := by
    intro x hx
    obtain ⟨j, hjBY, hxj⟩ := Set.mem_iUnion₂.mp (hcovXY (Set.mem_biUnion (hAX hi_star) hx))
    refine Set.mem_iUnion₂.mpr ⟨j, ?_, hxj⟩
    by_contra hj_nmem
    obtain ⟨k₀, hk₀_ndisj, hk₀_min⟩ :=
      min_not_disjoint_idx cY rY fY cSeq (hAY_miss j hjBY hj_nmem)
    have hrYj_le := h2Y k₀ j hjBY hk₀_min; have hdist_Y := dist_le_add_of_not_disjoint hk₀_ndisj
    have hrY_k₀ := hrY (fY k₀) (hfY k₀); have hrX_k₀ := hrX (fX k₀) (hfX k₀)
    obtain ⟨hYk₀_le, hdist_YX⟩ := le_and_dist_le_of_closedBall_subset_closedBall hrY_k₀ (h3Y k₀)
    have hxj' : dist x (cY j) ≤ lam * rY j := by simpa using hxj
    have hc_k₀ := hcSeq k₀; have hCbar_nn : 0 ≤ Cbar := by rw [hCbar_eq]; linarith
    have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hrY_k₀ hc_k₀)
      (by positivity : 0 ≤ (lam + 1) * C)
    have hdist_x_Y : dist x (cY (fY k₀)) ≤ ((lam + 1) * C + 1) * cSeq k₀ * rY (fY k₀) := by
      linarith [dist_triangle x (cY j) (cY (fY k₀)),
        mul_le_mul_of_nonneg_left hrYj_le (by positivity : 0 ≤ lam + 1)]
    have := mul_le_mul_of_nonneg_left hYk₀_le (by positivity : 0 ≤ ((lam + 1) * C + 1) * cSeq k₀)
    have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hrX_k₀ hc_k₀) hCbar_nn
    have hdist_x_X : dist x (cX (fX k₀)) ≤ ρ * cSeq k₀ * rX (fX k₀) := by
      linarith [dist_triangle x (cY (fY k₀)) (cX (fX k₀)),
        show ((lam + 1) * C + 1) * cSeq k₀ * (Cbar * rX (fX k₀)) +
          Cbar * (cSeq k₀ * rX (fX k₀)) = ρ * cSeq k₀ * rX (fX k₀) by rw [hρ_eq]; ring]
    exact Set.disjoint_left.mp (h1X i_star hi_star k₀) hx (by simpa using hdist_x_X)
  let S : Finset ιY := AY.filter fun j ↦
    ¬ Disjoint (closedBall (cX i_star) (rX i_star)) (closedBall (cY j) (lam * rY j))
  have hrXi_nn := hrX i_star (hAX hi_star)
  have hS_ne : S.Nonempty := by
    have hc := mem_closedBall_self hrXi_nn (x := cX i_star)
    obtain ⟨j, hjAY, hcj⟩ := Set.mem_iUnion₂.mp (hcov_rem hc)
    exact ⟨j, Finset.mem_filter.mpr ⟨hjAY, Set.not_disjoint_iff.mpr ⟨cX i_star, hc, hcj⟩⟩⟩
  obtain ⟨j_new, hj_new_S, hrmax⟩ := Finset.exists_max_image S rY hS_ne
  have hj_new_AY : j_new ∈ AY := (Finset.filter_subset _ _) hj_new_S
  have hcov_S : closedBall (cX i_star) (rX i_star) ⊆ ⋃ j ∈ S, closedBall (cY j) (lam * rY j) :=
    fun x hx ↦ let ⟨j, hjAY, hxj⟩ := Set.mem_iUnion₂.mp (hcov_rem hx)
      Set.mem_iUnion₂.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hjAY, Set.not_disjoint_iff.mpr ⟨x, hx, hxj⟩⟩, hxj⟩
  have hrYj_nn := hrY j_new (hAY hj_new_AY)
  have hXY_C : rX i_star ≤ C * rY j_new := by
    rw [hC_eq]
    exact radius_le_of_closedBall_subset_biUnion (cX i_star) hrXi_nn S cY rY
      (fun j hj ↦ hrY j (hAY ((Finset.filter_subset _ _) hj)))
      ((Finset.card_le_card ((Finset.filter_subset _ _).trans hAY)).trans hcardY)
      (by positivity) hrYj_nn hrmax hcov_S
  have hrYj_le_X := (hmaxY j_new hj_new_AY).trans hXY_le
  have hdist_XY := dist_le_add_of_not_disjoint (Finset.mem_filter.mp hj_new_S).2
  refine ⟨i_star, hi_star, j_new, hj_new_AY,
    fun i hi ↦ (hmaxX i hi).trans (le_mul_of_one_le_left hrXi_nn hC1),
    fun j hj ↦ (hmaxY j hj).trans (hXY_le.trans hXY_C), ?_, ?_⟩
  · apply closedBall_subset_closedBall'
    have := mul_le_mul_of_nonneg_right hlamC hrYj_nn; rw [hCbar_eq]; linarith
  · apply closedBall_subset_closedBall'
    have := mul_le_mul_of_nonneg_left hrYj_le_X (by positivity : 0 ≤ lam)
    have := mul_le_mul_of_nonneg_right hlamC hrXi_nn
    have := le_mul_of_one_le_left hrXi_nn hC1; rw [dist_comm, hCbar_eq]; linarith

private lemma vitali_cov_of_not_rem {E ι : Type*} [NormedAddCommGroup E]
    (B : Finset ι) (c : ι → E) (r : ι → ℝ) {L : ℕ} (f : Fin L → ι) (cSeq : Fin L → ℝ)
    {C Cmax : ℝ} (hcSeq : ∀ k : Fin L, 1 ≤ cSeq k ∧ cSeq k ≤ Cmax) (h2 : Step2Inv B c r f cSeq C)
    {i : ι} (hi : i ∈ B) (hmiss : ∃ k : Fin L, ¬ Disjoint (closedBall (c i) (r i))
      (closedBall (c (f k)) (cSeq k * r (f k)))) :
    ∃ k : Fin L, closedBall (c i) (r i) ⊆ closedBall (c (f k)) ((2 * C + Cmax) * r (f k)) := by
  obtain ⟨k₀, hk₀_ndisj, hk₀_min⟩ := min_not_disjoint_idx c r f cSeq hmiss
  have hri := h2 k₀ i hi hk₀_min; have hdist := dist_le_add_of_not_disjoint hk₀_ndisj
  obtain ⟨w, _, hw2⟩ := Set.not_disjoint_iff.mp hk₀_ndisj
  have hrk₀ : 0 ≤ r (f k₀) := by nlinarith [(hcSeq k₀).1,
    (dist_nonneg (x := c (f k₀)) (y := w)).trans (by simpa [dist_comm] using hw2)]
  refine ⟨k₀, closedBall_subset_closedBall' ?_⟩
  have := mul_le_mul_of_nonneg_right (hcSeq k₀).2 hrk₀; linarith

private lemma vitali_cov_of_rem_empty {E ιX ιY : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (BX : Finset ιX) (cX : ιX → E) (rX : ιX → ℝ) (hrX : ∀ i ∈ BX, 0 ≤ rX i)
    (BY : Finset ιY) (cY : ιY → E) (rY : ιY → ℝ) (hrY : ∀ j ∈ BY, 0 ≤ rY j)
    {L : ℕ} (fX : Fin L → ιX) (fY : Fin L → ιY) (cSeq : Fin L → ℝ) (hfX : ∀ k, fX k ∈ BX)
    (hfY : ∀ k, fY k ∈ BY) {lam C Cbar Cmax : ℝ} (hlam : 1 ≤ lam) (hC : 1 ≤ C)
    (hCbar : 3 * C = Cbar) (hCmax : 1 ≤ Cmax) (hcSeq : ∀ k, 1 ≤ cSeq k ∧ cSeq k ≤ Cmax)
    (hcovYX : (⋃ j ∈ BY, closedBall (cY j) (rY j)) ⊆ ⋃ i ∈ BX, closedBall (cX i) (lam * rX i))
    (h2X : Step2Inv BX cX rX fX cSeq C) (h2Y : Step2Inv BY cY rY fY cSeq C)
    (h3X : ∀ k : Fin L, closedBall (cX (fX k)) (rX (fX k)) ⊆
      closedBall (cY (fY k)) (Cbar * rY (fY k))) (hX_empty : MissCov BX cX rX fX cSeq) :
    let R₀ := 2 * C + Cmax; let R₂ := C + ((lam + 1) * R₀ + 1) * Cbar
    (∀ i ∈ BX, ∃ k : Fin L, closedBall (cX i) (rX i) ⊆ closedBall (cX (fX k)) (R₂ * rX (fX k))) ∧
    (∀ j ∈ BY, ∃ k : Fin L,
      closedBall (cY j) (rY j) ⊆ closedBall (cY (fY k)) (R₂ * rY (fY k))) := by
  intro R₀ R₂
  have hR₀_nn : 0 ≤ R₀ := by dsimp [R₀]; linarith
  have hR₀_le_R₂ : R₀ ≤ R₂ := by
    have : R₀ * 3 ≤ ((lam + 1) * R₀ + 1) * Cbar :=
      mul_le_mul (by nlinarith) (by linarith) (by norm_num) (by nlinarith)
    dsimp [R₀, R₂] at *; linarith
  have hcovX : ∀ i ∈ BX, ∃ k : Fin L,
      closedBall (cX i) (rX i) ⊆ closedBall (cX (fX k)) (R₀ * rX (fX k)) :=
    fun i hi ↦ vitali_cov_of_not_rem BX cX rX fX cSeq hcSeq h2X hi (hX_empty i hi)
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hcovX i hi; exact ⟨k, hk.trans (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right hR₀_le_R₂ (hrX (fX k) (hfX k))))⟩
  · by_cases hrem : ∀ k : Fin L, Disjoint (closedBall (cY j) (rY j))
        (closedBall (cY (fY k)) (cSeq k * rY (fY k)))
    · obtain ⟨i, hiBX, hci⟩ := Set.mem_iUnion₂.mp
        (hcovYX (Set.mem_biUnion hj (mem_closedBall_self (hrY j hj))))
      obtain ⟨k, hki⟩ := hcovX i hiBX
      obtain ⟨hri_le, hdist_i⟩ := le_and_dist_le_of_closedBall_subset_closedBall (hrX i hiBX) hki
      have hrj_le := h2Y k j hj (fun k' _ ↦ hrem k')
      obtain ⟨hXk_le, hdist_Xk⟩ :=
        le_and_dist_le_of_closedBall_subset_closedBall (hrX (fX k) (hfX k)) (h3X k)
      have hdist_cY_i : dist (cY j) (cX i) ≤ lam * rX i := by simpa using hci
      refine ⟨k, closedBall_subset_closedBall' ?_⟩
      have := mul_le_mul_of_nonneg_left hri_le (by positivity : 0 ≤ lam)
      have := mul_le_mul_of_nonneg_left hXk_le (by positivity : 0 ≤ (lam + 1) * R₀)
      dsimp [R₂]; linarith [dist_triangle (cY j) (cX i) (cY (fY k)),
        dist_triangle (cX i) (cX (fX k)) (cY (fY k))]
    · push Not at hrem; obtain ⟨k, hk⟩ := vitali_cov_of_not_rem BY cY rY fY cSeq hcSeq h2Y hj hrem
      exact ⟨k, hk.trans (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hR₀_le_R₂ (hrY (fY k) (hfY k))))⟩

private lemma h1_snoc_step {E ι : Type*} [NormedAddCommGroup E]
    (B : Finset ι) (c : ι → E) (r : ι → ℝ) {ℓ : ℕ} {f : Fin ℓ → ι} {cSeq : Fin ℓ → ℝ}
    {i_new : ι} (cTop : ℝ) {cNew ρ : ℝ} {m : ℕ}
    (hcNew_m : cNew = cTop * ρ ^ m) (hcNew : ρ * cNew = cTop * ρ ^ (m + 1))
    (h1 : Step1Inv B c r f cSeq ρ)
    (hm : ∀ i ∈ B, (∀ k : Fin ℓ, Disjoint (closedBall (c i) (r i))
        (closedBall (c (f k)) (cSeq k * r (f k)))) →
      Disjoint (closedBall (c i) (r i)) (closedBall (c i_new) (cTop * ρ ^ m * r i_new)) →
      Disjoint (closedBall (c i) (r i)) (closedBall (c i_new) (cTop * ρ ^ (m + 1) * r i_new))) :
    Step1Inv B c r (Fin.snoc f i_new : Fin (ℓ + 1) → ι)
      (Fin.snoc cSeq cNew : Fin (ℓ + 1) → ℝ) ρ := by
  intro i hi hdisj
  have hprev : ∀ k : Fin ℓ, Disjoint (closedBall (c i) (r i))
      (closedBall (c (f k)) (cSeq k * r (f k))) := fun k ↦ by simpa using hdisj k.castSucc
  refine Fin.lastCases ?_ (fun k ↦ by simpa using h1 i hi hprev k)
  simpa [hcNew] using hm i hi hprev (by simpa [hcNew_m] using hdisj (Fin.last ℓ))

private lemma h2_snoc_step {E ι : Type*} [NormedAddCommGroup E]
    (B : Finset ι) (c : ι → E) (r : ι → ℝ) {ℓ : ℕ} {f : Fin ℓ → ι} {cSeq : Fin ℓ → ℝ}
    {i_new : ι} {cNew C : ℝ} (h2 : Step2Inv B c r f cSeq C)
    (h2_new : ∀ i ∈ B, (∀ k : Fin ℓ, Disjoint (closedBall (c i) (r i))
      (closedBall (c (f k)) (cSeq k * r (f k)))) → r i ≤ C * r i_new) :
    Step2Inv B c r (Fin.snoc f i_new : Fin (ℓ + 1) → ι)
      (Fin.snoc cSeq cNew : Fin (ℓ + 1) → ℝ) C :=
  Fin.lastCases (fun i hi hdisj ↦ by
      simpa using h2_new i hi fun k' ↦ by simpa using hdisj k'.castSucc (Fin.castSucc_lt_last k'))
    (fun k₀ i hi hdisj ↦ (h2 k₀ i hi fun k' hk' ↦ by
      simpa using hdisj k'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hk')).trans_eq (by simp))

private lemma vitali_recursive_loop {E ιX ιY : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (BX : Finset ιX) (cX : ιX → E) (rX : ιX → ℝ) (hrX : ∀ i ∈ BX, 0 ≤ rX i)
    (BY : Finset ιY) (cY : ιY → E) (rY : ιY → ℝ) (hrY : ∀ j ∈ BY, 0 ≤ rY j)
    {n : ℕ} (hcardX : BX.card ≤ n) (hcardY : BY.card ≤ n) {lam C Cbar ρ : ℝ} (hlam : 1 ≤ lam)
    (hC_eq : C = lam * (max (n : ℝ) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹))
    (hCbar_eq : Cbar = 3 * C) (hρ_eq : ρ = ((lam + 1) * C + 2) * Cbar)
    (hcovXY : (⋃ i ∈ BX, closedBall (cX i) (rX i)) ⊆ ⋃ j ∈ BY, closedBall (cY j) (lam * rY j))
    (hcovYX : (⋃ j ∈ BY, closedBall (cY j) (rY j)) ⊆ ⋃ i ∈ BX, closedBall (cX i) (lam * rX i))
    (rem ℓ : ℕ) (hrem : ℓ + rem = n) (fX : Fin ℓ → ιX) (fY : Fin ℓ → ιY) (cSeq : Fin ℓ → ℝ)
    (cTop : ℝ) (hfX_inj : Function.Injective fX) (hfY_inj : Function.Injective fY)
    (hfX_mem : ∀ k, fX k ∈ BX) (hfY_mem : ∀ k, fY k ∈ BY) (hcTop1 : 1 ≤ cTop)
    (hcTop_pow : cTop ≤ ρ ^ (2 * n * ℓ)) (hcSeq : ∀ k, 1 ≤ cSeq k ∧ cSeq k ≤ cTop)
    (h1X : Step1Inv BX cX rX fX cSeq ρ) (h1Y : Step1Inv BY cY rY fY cSeq ρ)
    (h2X : Step2Inv BX cX rX fX cSeq C) (h2Y : Step2Inv BY cY rY fY cSeq C)
    (h3 : Step3Inv cX rX cY rY fX fY Cbar) :
    ∃ (L₀ : ℕ) (fX₀ : Fin L₀ → ιX) (fY₀ : Fin L₀ → ιY) (cSeq₀ : Fin L₀ → ℝ),
      L₀ ≤ n ∧ Function.Injective fX₀ ∧ Function.Injective fY₀ ∧
      (∀ k, fX₀ k ∈ BX) ∧ (∀ k, fY₀ k ∈ BY) ∧
      (∀ k, 1 ≤ cSeq₀ k ∧ cSeq₀ k ≤ ρ ^ (2 * n ^ 2)) ∧
      (MissCov BX cX rX fX₀ cSeq₀ ∨ MissCov BY cY rY fY₀ cSeq₀) ∧
      Step2Inv BX cX rX fX₀ cSeq₀ C ∧ Step2Inv BY cY rY fY₀ cSeq₀ C ∧
      Step3Inv cX rX cY rY fX₀ fY₀ Cbar := by
  classical
  have hC1 : 1 ≤ C := by
    rw [hC_eq]; exact hlam.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (le_max_right (n : ℝ) 1) (inv_nonneg.mpr (Nat.cast_nonneg _))))
  have hCbar1 : 1 ≤ Cbar := by rw [hCbar_eq]; linarith
  have hρ1 : 1 ≤ ρ := by rw [hρ_eq]; exact one_le_mul_of_one_le_of_one_le (by nlinarith) hCbar1
  induction rem generalizing ℓ fX fY cSeq cTop with
  | zero =>
    have hmiss : MissCov BX cX rX fX cSeq := fun i hi ↦ by
      by_contra hc; push Not at hc
      have hsnoc := injective_snoc_of_notMem hfX_inj fun k ↦
        ne_of_disjoint_closedBall (hrX (fX k) (hfX_mem k)) (by linarith [(hcSeq k).1]) (hc k)
      have hsub : Finset.univ.image (Fin.snoc fX i : Fin (ℓ + 1) → ιX) ⊆ BX := fun x hx ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact Fin.lastCases (by simpa using hi) (fun a₀ ↦ by simpa using hfX_mem a₀) a
      have himg : (Finset.univ.image (Fin.snoc fX i : Fin (ℓ + 1) → ιX)).card = ℓ + 1 := by
        rw [Finset.card_image_of_injective _ hsnoc, Finset.card_fin]
      have := himg.symm.trans_le ((Finset.card_le_card hsub).trans hcardX); omega
    have hpow : ρ ^ (2 * n * ℓ) ≤ ρ ^ (2 * n ^ 2) :=
      pow_le_pow_right₀ hρ1 (by rw [show ℓ = n by omega]; ring_nf; exact le_rfl)
    exact ⟨ℓ, fX, fY, cSeq, by omega, hfX_inj, hfY_inj, hfX_mem, hfY_mem,
      fun k ↦ ⟨(hcSeq k).1, (hcSeq k).2.trans (hcTop_pow.trans hpow)⟩,
      Or.inl hmiss, h2X, h2Y, h3⟩
  | succ rem ih =>
    let AX := BX.filter fun i ↦ ∀ k : Fin ℓ, Disjoint (closedBall (cX i) (rX i))
      (closedBall (cX (fX k)) (cSeq k * rX (fX k)))
    let AY := BY.filter fun j ↦ ∀ k : Fin ℓ, Disjoint (closedBall (cY j) (rY j))
      (closedBall (cY (fY k)) (cSeq k * rY (fY k)))
    by_cases hterm : AX = ∅ ∨ AY = ∅
    · have hℓn : ℓ ≤ n := by omega
      have h2nℓ : 2 * n * ℓ ≤ 2 * n ^ 2 := (Nat.mul_le_mul_left (2 * n) hℓn).trans_eq (by ring)
      refine ⟨ℓ, fX, fY, cSeq, hℓn, hfX_inj, hfY_inj, hfX_mem, hfY_mem,
        fun k ↦ ⟨(hcSeq k).1, (hcSeq k).2.trans (hcTop_pow.trans (pow_le_pow_right₀ hρ1 h2nℓ))⟩,
        ?_, h2X, h2Y, h3⟩
      rcases hterm with hE | hE
      · refine Or.inl fun i hi ↦ by_contra fun hc ↦ ?_
        push Not at hc; have hm : i ∈ AX := Finset.mem_filter.mpr ⟨hi, hc⟩
        rw [hE] at hm; exact absurd hm (Finset.notMem_empty _)
      · refine Or.inr fun j hj ↦ by_contra fun hc ↦ ?_
        push Not at hc; have hm : j ∈ AY := Finset.mem_filter.mpr ⟨hj, hc⟩
        rw [hE] at hm; exact absurd hm (Finset.notMem_empty _)
    · rw [not_or] at hterm
      obtain ⟨i_star, hi_star, hmaxX⟩ := Finset.exists_max_image _ rX
        (Finset.nonempty_iff_ne_empty.mpr hterm.1)
      obtain ⟨j_star, hj_star, hmaxY⟩ := Finset.exists_max_image _ rY
        (Finset.nonempty_iff_ne_empty.mpr hterm.2)
      obtain ⟨i_new, hi_new, j_new, hj_new, h2x_new, h2y_new, h3_new⟩ :
          ∃ i_new ∈ AX, ∃ j_new ∈ AY,
            (∀ i ∈ AX, rX i ≤ C * rX i_new) ∧ (∀ j ∈ AY, rY j ≤ C * rY j_new) ∧
            closedBall (cX i_new) (rX i_new) ⊆ closedBall (cY j_new) (Cbar * rY j_new) ∧
            closedBall (cY j_new) (rY j_new) ⊆ closedBall (cX i_new) (Cbar * rX i_new) := by
        rcases le_or_gt (rY j_star) (rX i_star) with hle | hlt
        · exact vitali_recursive_step_dir BX cX rX hrX BY cY rY hrY hcardY hlam hC_eq hCbar_eq
            hρ_eq hcovXY AX AY (Finset.filter_subset _ _) (Finset.filter_subset _ _) fX fY cSeq
            hfX_mem hfY_mem (fun k ↦ (hcSeq k).1) hi_star hmaxX hj_star hmaxY hle (fun i hi ↦
              h1X i (Finset.filter_subset _ _ hi) (Finset.mem_filter.mp hi).2) h2Y
            (fun k ↦ (h3 k).2) fun j hj hnj ↦ by
              simp only [AY, Finset.mem_filter, not_and, not_forall] at hnj; exact hnj hj
        · obtain ⟨j_new, hj_new, i_new, hi_new, h2y, h2x, h3yx, h3xy⟩ :=
            vitali_recursive_step_dir BY cY rY hrY BX cX rX hrX hcardX hlam hC_eq hCbar_eq hρ_eq
              hcovYX AY AX (Finset.filter_subset _ _) (Finset.filter_subset _ _) fY fX cSeq
              hfY_mem hfX_mem (fun k ↦ (hcSeq k).1) hj_star hmaxY hi_star hmaxX hlt.le (fun j hj ↦
                h1Y j (Finset.filter_subset _ _ hj) (Finset.mem_filter.mp hj).2) h2X
              (fun k ↦ (h3 k).1) fun i hi hni ↦ by
                simp only [AX, Finset.mem_filter, not_and, not_forall] at hni; exact hni hi
          exact ⟨i_new, hi_new, j_new, hj_new, h2x, h2y, h3xy, h3yx⟩
      have hi_BX := (Finset.filter_subset _ _) hi_new
      have hj_BY := (Finset.filter_subset _ _) hj_new
      obtain ⟨m, hm, hmX, hmY⟩ := vitali_pigeonhole_step AX cX rX AY cY rY
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans hcardX)
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans hcardY)
        (cX i_new) (cY j_new) (hrX i_new hi_BX) (hrY j_new hj_BY) (by linarith : 0 ≤ cTop) hρ1
      let cNew : ℝ := cTop * ρ ^ m
      let fX' : Fin (ℓ + 1) → ιX := Fin.snoc fX i_new
      let fY' : Fin (ℓ + 1) → ιY := Fin.snoc fY j_new
      let cSeq' : Fin (ℓ + 1) → ℝ := Fin.snoc cSeq cNew
      have hcNew1 : 1 ≤ cNew := one_le_mul_of_one_le_of_one_le hcTop1 (one_le_pow₀ hρ1)
      have hcNew_pow : cNew ≤ ρ ^ (2 * n * (ℓ + 1)) :=
        (mul_le_mul hcTop_pow (pow_le_pow_right₀ hρ1 hm) (by positivity) (by positivity)).trans_eq
          (by rw [← pow_add]; ring_nf)
      have hcNew_eq : ρ * cNew = cTop * ρ ^ (m + 1) := by dsimp [cNew]; rw [pow_succ]; ring
      refine ih (ℓ + 1) (by omega) fX' fY' cSeq' cNew
        (injective_snoc_of_notMem hfX_inj fun k ↦ ne_of_disjoint_closedBall (hrX _ (hfX_mem k))
          (by linarith [(hcSeq k).1]) ((Finset.mem_filter.mp hi_new).2 k))
        (injective_snoc_of_notMem hfY_inj fun k ↦ ne_of_disjoint_closedBall (hrY _ (hfY_mem k))
          (by linarith [(hcSeq k).1]) ((Finset.mem_filter.mp hj_new).2 k))
        (Fin.lastCases (by simpa [fX'] using hi_BX) fun k₀ ↦ by simpa [fX'] using hfX_mem k₀)
        (Fin.lastCases (by simpa [fY'] using hj_BY) fun k₀ ↦ by simpa [fY'] using hfY_mem k₀)
        hcNew1 hcNew_pow (Fin.lastCases (by simp [cSeq', hcNew1]) fun k₀ ↦ by
          simpa [cSeq'] using ⟨(hcSeq k₀).1, (hcSeq k₀).2.trans (le_mul_of_one_le_right
            (by linarith) (one_le_pow₀ hρ1))⟩)
        (h1_snoc_step BX cX rX cTop rfl hcNew_eq h1X fun i hi hpr ↦
          hmX i (Finset.mem_filter.mpr ⟨hi, hpr⟩))
        (h1_snoc_step BY cY rY cTop rfl hcNew_eq h1Y fun j hj hpr ↦
          hmY j (Finset.mem_filter.mpr ⟨hj, hpr⟩))
        (h2_snoc_step BX cX rX h2X fun i hi hpr ↦ h2x_new i (Finset.mem_filter.mpr ⟨hi, hpr⟩))
        (h2_snoc_step BY cY rY h2Y fun j hj hpr ↦ h2y_new j (Finset.mem_filter.mpr ⟨hj, hpr⟩))
        (Fin.lastCases (by simpa [fX', fY'] using h3_new) fun k ↦ by simpa [fX', fY'] using h3 k)

end VitaliVariantHelpers

/-- **Archimedean Vitali covering lemma** (`\label{lem: Vitali variant}`):
given two finite collections of closed balls in a nontrivial finite-dimensional real normed space
`E` of cardinalities at most `n` that mutually cover each other under `lam`-dilation (`lam ≥ 1`),
there exist matched `L`-element injective subfamilies (`L ≤ n`) and a constant
`1 ≤ R ≤ vitaliVariantBound (Module.finrank ℝ E) n lam` satisfying `2R`-strong separation,
`R`-Vitali covering, and `R`-comparability. -/
theorem vitali_variant {E ιX ιY : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (BX : Finset ιX) (cX : ιX → E) (rX : ιX → ℝ) (hrX : ∀ i ∈ BX, 0 ≤ rX i)
    (BY : Finset ιY) (cY : ιY → E) (rY : ιY → ℝ) (hrY : ∀ j ∈ BY, 0 ≤ rY j)
    {n : ℕ} (hcardX : BX.card ≤ n) (hcardY : BY.card ≤ n) {lam : ℝ} (hlam : 1 ≤ lam)
    (hcovXY : (⋃ i ∈ BX, Metric.closedBall (cX i) (rX i)) ⊆
      ⋃ j ∈ BY, Metric.closedBall (cY j) (lam * rY j))
    (hcovYX : (⋃ j ∈ BY, Metric.closedBall (cY j) (rY j)) ⊆
      ⋃ i ∈ BX, Metric.closedBall (cX i) (lam * rX i)) :
    ∃ (L : ℕ) (fX : Fin L → ιX) (fY : Fin L → ιY) (R : ℝ),
      L ≤ n ∧ Function.Injective fX ∧ Function.Injective fY ∧
      (∀ l : Fin L, fX l ∈ BX) ∧ (∀ l : Fin L, fY l ∈ BY) ∧
      1 ≤ R ∧ R ≤ vitaliVariantBound (Module.finrank ℝ E) n lam ∧
      (Set.univ : Set (Fin L)).PairwiseDisjoint
        (fun l ↦ Metric.closedBall (cX (fX l)) (2 * R * rX (fX l))) ∧
      (Set.univ : Set (Fin L)).PairwiseDisjoint
        (fun l ↦ Metric.closedBall (cY (fY l)) (2 * R * rY (fY l))) ∧
      (∀ i ∈ BX, ∃ l : Fin L,
        Metric.closedBall (cX i) (rX i) ⊆ Metric.closedBall (cX (fX l)) (R * rX (fX l))) ∧
      (∀ j ∈ BY, ∃ l : Fin L,
        Metric.closedBall (cY j) (rY j) ⊆ Metric.closedBall (cY (fY l)) (R * rY (fY l))) ∧
      (∀ l : Fin L,
        Metric.closedBall (cX (fX l)) (rX (fX l)) ⊆
          Metric.closedBall (cY (fY l)) (R * rY (fY l)) ∧
        Metric.closedBall (cY (fY l)) (rY (fY l)) ⊆
          Metric.closedBall (cX (fX l)) (R * rX (fX l))) := by
  classical
  rcases BX.eq_empty_or_nonempty with rfl | hBX_ne
  · have hBY_empty : BY = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      simpa using hcovYX (Set.mem_biUnion hj (Metric.mem_closedBall_self (hrY j hj)))
    subst hBY_empty
    exact ⟨0, Fin.elim0, Fin.elim0, 1, Nat.zero_le n, fun l ↦ l.elim0, fun l ↦ l.elim0,
      fun l ↦ l.elim0, fun l ↦ l.elim0, le_rfl, one_le_vitaliVariantBound _ n hlam,
      fun l ↦ l.elim0, fun l ↦ l.elim0, by simp, by simp, fun l ↦ l.elim0⟩
  set C : ℝ := lam * (max (n : ℝ) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹)
  set Cbar : ℝ := 3 * C; set ρ : ℝ := ((lam + 1) * C + 2) * Cbar
  have hC1 : 1 ≤ C := hlam.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (le_max_right (n : ℝ) 1) (inv_nonneg.mpr (Nat.cast_nonneg _))))
  have hCbar1 : 1 ≤ Cbar := by dsimp [Cbar]; linarith
  have hρ1 : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le (by nlinarith) hCbar1
  obtain ⟨L₀, fX₀, fY₀, cSeq₀, hL₀, hfX₀_inj, hfY₀_inj, hfX₀_mem, hfY₀_mem, hcSeq₀, hterm,
    h2X, h2Y, h3⟩ := vitali_recursive_loop BX cX rX hrX BY cY rY hrY hcardX hcardY hlam
      rfl rfl rfl hcovXY hcovYX n 0 (zero_add n) Fin.elim0 Fin.elim0 Fin.elim0 1
      (fun k ↦ k.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0)
      le_rfl (by simp) (fun k ↦ k.elim0) (fun _ _ _ k ↦ k.elim0) (fun _ _ _ k ↦ k.elim0)
      (fun k ↦ k.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0)
  set Cmax : ℝ := ρ ^ (2 * n ^ 2); set R₀ : ℝ := 2 * C + Cmax
  set R₂ : ℝ := C + ((lam + 1) * R₀ + 1) * Cbar; set S : ℝ := 9 * Cbar ^ 3
  have hCmax1 : 1 ≤ Cmax := one_le_pow₀ hρ1; have hR₀1 : 1 ≤ R₀ := by dsimp [R₀]; linarith
  have hR₂1 : 1 ≤ R₂ := by
    have := one_le_mul_of_one_le_of_one_le (by nlinarith : 1 ≤ (lam + 1) * R₀ + 1) hCbar1
    dsimp [R₂]; linarith
  have hcov2 := hterm.elim
    (vitali_cov_of_rem_empty BX cX rX hrX BY cY rY hrY fX₀ fY₀ cSeq₀ hfX₀_mem hfY₀_mem
      hlam hC1 rfl hCmax1 hcSeq₀ hcovYX h2X h2Y (fun k ↦ (h3 k).1))
    fun h ↦ (vitali_cov_of_rem_empty BY cY rY hrY BX cX rX hrX fY₀ fX₀ cSeq₀ hfY₀_mem
      hfX₀_mem hlam hC1 rfl hCmax1 hcSeq₀ hcovXY h2Y h2X (fun k ↦ (h3 k).2) h).symm
  have hS1 : 1 ≤ S := by have h := one_le_pow₀ hCbar1 (n := 3); dsimp [S]; linarith
  obtain ⟨U, _, mu, hmu1, hmu_bd, hU_disj, hU_cov⟩ :=
    strong_separation_vitali (Finset.univ : Finset (Fin L₀)) (fun l ↦ cX (fX₀ l))
      (fun l ↦ R₂ * rX (fX₀ l)) (fun l _ ↦ mul_nonneg (by linarith) (hrX (fX₀ l) (hfX₀_mem l)))
      (by simpa using hL₀) hS1
  let e := U.equivFin.symm
  let fX : Fin U.card → ιX := fun l ↦ fX₀ (e l).1
  let fY : Fin U.card → ιY := fun l ↦ fY₀ (e l).1
  set R_cov : ℝ := (((R₂ + 1) * Cbar + R₂) * Cbar + Cbar) * mu
  have hCbar_le_Rcov : Cbar ≤ R_cov :=
    (le_add_of_nonneg_of_le (by positivity) le_rfl).trans
      (le_mul_of_one_le_right (by positivity) hmu1)
  have hR₂_le_Rcov : R₂ * mu ≤ R_cov := mul_le_mul_of_nonneg_right (by
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (R₂ + 1) * Cbar + R₂) hCbar1,
      show 0 ≤ (R₂ + 1) * Cbar + Cbar by positivity]) (by linarith)
  have h2Rcov_Y : 2 * R_cov * Cbar + Cbar ≤ S * mu * R₂ := by
    have h13 : Cbar ≤ Cbar ^ 3 := le_self_pow₀ hCbar1 (by decide)
    have h23 : Cbar ^ 2 ≤ Cbar ^ 3 := pow_le_pow_right₀ hCbar1 (by decide : 2 ≤ 3)
    have hsum : 2 * (((R₂ + 1) * Cbar + R₂) * Cbar + Cbar) * Cbar ≤ 8 * R₂ * Cbar ^ 3 := by
      have := le_mul_of_one_le_left (by positivity : 0 ≤ Cbar ^ 3) hR₂1
      have := mul_le_mul_of_nonneg_left h23 (by positivity : 0 ≤ R₂)
      linarith [show 2 * (((R₂ + 1) * Cbar + R₂) * Cbar + Cbar) * Cbar =
        2 * (R₂ * Cbar ^ 3) + 2 * Cbar ^ 3 + 2 * (R₂ * Cbar ^ 2) + 2 * Cbar ^ 2 by ring]
    have hmul : 2 * R_cov * Cbar ≤ 8 * R₂ * Cbar ^ 3 * mu :=
      (mul_le_mul_of_nonneg_right hsum (by linarith : 0 ≤ mu)).trans_eq' (by dsimp [R_cov]; ring)
    have hCmu : Cbar ≤ R₂ * Cbar ^ 3 * mu := h13.trans ((le_mul_of_one_le_left (by positivity)
      hR₂1).trans (le_mul_of_one_le_right (by positivity) hmu1))
    linarith [show 8 * R₂ * Cbar ^ 3 * mu + R₂ * Cbar ^ 3 * mu = S * mu * R₂ by dsimp [S]; ring]
  have h2Rcov_X : 2 * R_cov ≤ S * mu * R₂ :=
    by linarith [le_mul_of_one_le_right (by linarith [hCbar_le_Rcov] : 0 ≤ 2 * R_cov) hCbar1]
  have hY_sub_big : ∀ l : Fin U.card,
      Metric.closedBall (cY (fY l)) (2 * R_cov * rY (fY l)) ⊆
        Metric.closedBall (cX (fX l)) (S * mu * (R₂ * rX (fX l))) := fun l ↦ by
    obtain ⟨hY_le, hdist_Y⟩ := le_and_dist_le_of_closedBall_subset_closedBall
      (hrY (fY l) (hfY₀_mem (e l).1)) (h3 (e l).1).2
    apply Metric.closedBall_subset_closedBall'
    have := mul_le_mul_of_nonneg_left hY_le (by linarith [hCbar_le_Rcov] : 0 ≤ 2 * R_cov)
    have := mul_le_mul_of_nonneg_right h2Rcov_Y (hrX (fX l) (hfX₀_mem (e l).1)); linarith
  refine ⟨U.card, fX, fY, R_cov,
    ((Finset.card_le_univ U).trans_eq (Fintype.card_fin L₀)).trans hL₀,
    hfX₀_inj.comp (Subtype.val_injective.comp e.injective),
    hfY₀_inj.comp (Subtype.val_injective.comp e.injective),
    fun l ↦ hfX₀_mem (e l).1, fun l ↦ hfY₀_mem (e l).1,
    hCbar1.trans hCbar_le_Rcov, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vitaliVariantBound_def]; dsimp [R_cov, S, R₂, R₀, Cmax, ρ, Cbar, C]
    exact mul_le_mul_of_nonneg_left hmu_bd (by positivity)
  · intro l₁ _ l₂ _ hne
    have hr_le : ∀ l : Fin U.card, 2 * R_cov * rX (fX l) ≤ S * mu * (R₂ * rX (fX l)) := fun l ↦
      (mul_le_mul_of_nonneg_right h2Rcov_X (hrX (fX l) (hfX₀_mem (e l).1))).trans_eq
        (mul_assoc _ _ _)
    exact (hU_disj (e l₁).2 (e l₂).2 (fun heq ↦ hne (e.injective (Subtype.ext heq)))).mono
      (Metric.closedBall_subset_closedBall (hr_le l₁))
      (Metric.closedBall_subset_closedBall (hr_le l₂))
  · exact fun l₁ _ l₂ _ hne ↦ (hU_disj (e l₁).2 (e l₂).2
      (fun heq ↦ hne (e.injective (Subtype.ext heq)))).mono (hY_sub_big l₁) (hY_sub_big l₂)
  · intro i hi
    obtain ⟨l₀, hl₀⟩ := hcov2.1 i hi; obtain ⟨l', hl'U, hl'⟩ := hU_cov l₀ (Finset.mem_univ l₀)
    refine ⟨e.symm ⟨l', hl'U⟩, hl₀.trans ?_⟩
    rw [show fX (e.symm ⟨l', hl'U⟩) = fX₀ l' by simp [fX]]
    refine hl'.trans (Metric.closedBall_subset_closedBall ((mul_le_mul_of_nonneg_right
      hR₂_le_Rcov (hrX (fX₀ l') (hfX₀_mem l'))).trans_eq' (by ring)))
  · intro j hj
    obtain ⟨l₀, hl₀⟩ := hcov2.2 j hj; obtain ⟨l', hl'U, hl'⟩ := hU_cov l₀ (Finset.mem_univ l₀)
    refine ⟨e.symm ⟨l', hl'U⟩, hl₀.trans ?_⟩
    rw [show fY (e.symm ⟨l', hl'U⟩) = fY₀ l' by simp [fY]]
    obtain ⟨hY₀, hdY₀⟩ :=
      le_and_dist_le_of_closedBall_subset_closedBall (hrY (fY₀ l₀) (hfY₀_mem l₀)) (h3 l₀).2
    obtain ⟨hR2X₀, hdXX⟩ := le_and_dist_le_of_closedBall_subset_closedBall
      (mul_nonneg (by linarith) (hrX (fX₀ l₀) (hfX₀_mem l₀))) hl'
    have hX_le : rX (fX₀ l₀) ≤ mu * rX (fX₀ l') :=
      le_of_mul_le_mul_left (hR2X₀.trans_eq (by ring)) (by linarith)
    obtain ⟨hX', hdX'⟩ :=
      le_and_dist_le_of_closedBall_subset_closedBall (hrX (fX₀ l') (hfX₀_mem l')) (h3 l').1
    apply Metric.closedBall_subset_closedBall'
    have h1 : R₂ * rY (fY₀ l₀) ≤ R₂ * Cbar * rX (fX₀ l₀) :=
      (mul_le_mul_of_nonneg_left hY₀ (by linarith)).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left hX_le (by positivity : 0 ≤ (R₂ + 1) * Cbar)
    have h3s : ((R₂ + 1) * Cbar + R₂) * (mu * rX (fX₀ l')) ≤
        ((R₂ + 1) * Cbar + R₂) * mu * (Cbar * rY (fY₀ l')) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX' (by linarith))
        (by positivity)).trans_eq (by ring)
    have h4 : Cbar * rY (fY₀ l') ≤ Cbar * mu * rY (fY₀ l') :=
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hrY (fY₀ l') (hfY₀_mem l')) hmu1)
        (by linarith)).trans_eq (by ring)
    linarith [dist_triangle (cY (fY₀ l₀)) (cX (fX₀ l₀)) (cY (fY₀ l')),
      dist_triangle (cX (fX₀ l₀)) (cX (fX₀ l')) (cY (fY₀ l')),
      show R₂ * Cbar * rX (fX₀ l₀) + Cbar * rX (fX₀ l₀) = (R₂ + 1) * Cbar * rX (fX₀ l₀) by ring,
      show (R₂ + 1) * Cbar * (mu * rX (fX₀ l')) + mu * (R₂ * rX (fX₀ l')) =
        ((R₂ + 1) * Cbar + R₂) * (mu * rX (fX₀ l')) by ring,
      show ((R₂ + 1) * Cbar + R₂) * mu * (Cbar * rY (fY₀ l')) + Cbar * mu * rY (fY₀ l') =
        R_cov * rY (fY₀ l') by dsimp [R_cov]; ring]
  · intro l; exact ⟨(h3 (e l).1).1.trans (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hCbar_le_Rcov (hrY (fY l) (hfY₀_mem (e l).1)))),
      (h3 (e l).1).2.trans (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hCbar_le_Rcov (hrX (fX l) (hfX₀_mem (e l).1))))⟩

end

end Papers.arxiv_2203_13644

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Stoneham, "Constructing Well-bounded
   Operators not of type (B) on a Class of Inductive Limits", arXiv:2208.08633 (v1),
   https://arxiv.org/abs/2208.08633. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.WellBounded
public import Papers.arxiv_2208_08633.ProjectionSeries

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology

/-!
# Type (B) Characterization of Projection-Series Operators

This module formalizes the characterization of when a projection-series well-bounded operator
`projSeriesOp lam P` is of type (B), under standard Lean axioms.

## Main declarations

- `isWellBoundedTypeB_projSeriesOp_iff`: for a strictly increasing convergent sequence `lam` and a
  uniformly bounded increasing sequence of projections `P`, `projSeriesOp lam P` is well-bounded
  of type (B) if and only if `P` converges in the strong operator topology to a bounded linear
  operator `P_lim`.
- `isWellBoundedTypeB_projSeriesOp_iff_forall_exists_tendsto`: pointwise-convergence formulation
  asserting equivalence with `∀ x, ∃ y, Tendsto (fun n ↦ P n x) atTop (𝓝 y)`.

## Source correspondence

- `main.tex` (`arXiv:2208.08633v1`), Section 2.1, Theorem 2.3
  Part 2.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2208_08633

section TypeB

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma comp_finset_sum {ι : Type*} (A : X →L[𝕜] X) (s : Finset ι)
    (f : ι → X →L[𝕜] X) :
    A.comp (∑ i ∈ s, f i) = ∑ i ∈ s, A.comp (f i) := by
  ext x
  simp [map_sum]

private lemma finset_sum_comp {ι : Type*} (s : Finset ι) (f : ι → X →L[𝕜] X)
    (A : X →L[𝕜] X) :
    (∑ i ∈ s, f i).comp A = ∑ i ∈ s, (f i).comp A := by
  ext x
  simp

private lemma exists_clm_of_forall_exists_tendsto {P : ℕ → X →L[𝕜] X}
    (hbdd : BddAbove (Set.range fun n ↦ ‖P n‖))
    (h : ∀ x : X, ∃ y : X, Tendsto (fun n ↦ P n x) atTop (𝓝 y)) :
    ∃ P_lim : X →L[𝕜] X, ∀ x : X, Tendsto (fun n ↦ P n x) atTop (𝓝 (P_lim x)) := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ n : ℕ, ‖P n‖ ≤ M := fun n ↦ (hM₀ (Set.mem_range_self n)).trans (le_max_left _ _)
  let f : X → X := fun x ↦ (h x).choose
  have hf : ∀ x : X, Tendsto (fun n ↦ P n x) atTop (𝓝 (f x)) := fun x ↦ (h x).choose_spec
  let L_lin : X →ₗ[𝕜] X :=
    { toFun := f
      map_add' := fun x y ↦ tendsto_nhds_unique (hf (x + y))
        (by simpa only [map_add] using (hf x).add (hf y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hf (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul c) }
  refine ⟨L_lin.mkContinuous M fun x ↦ ?_, fun x ↦ hf x⟩
  refine le_of_tendsto (hf x).norm (Eventually.of_forall fun n ↦ ?_)
  exact (ContinuousLinearMap.le_opNorm (P n) x).trans
    (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg x))

private lemma exists_gt_of_tendsto_one {μ : ℕ → ℝ} (hlim : Tendsto μ atTop (𝓝 1))
    {s : ℝ} (hs1 : s < 1) :
    ∃ k : ℕ, s < μ (k + 1) :=
  ((hlim.comp (tendsto_add_atTop_nat 1)).eventually (Ioi_mem_nhds hs1)).exists

private noncomputable def stepIdx {μ : ℕ → ℝ} (hlim : Tendsto μ atTop (𝓝 1))
    {s : ℝ} (hs1 : s < 1) : ℕ :=
  by classical exact Nat.find (exists_gt_of_tendsto_one hlim hs1)

private lemma stepIdx_spec {μ : ℕ → ℝ} (hlim : Tendsto μ atTop (𝓝 1))
    {s : ℝ} (hs0 : μ 0 ≤ s) (hs1 : s < 1) :
    μ (stepIdx hlim hs1) ≤ s ∧ s < μ (stepIdx hlim hs1 + 1) := by
  classical
  refine ⟨?_, Nat.find_spec (exists_gt_of_tendsto_one hlim hs1)⟩
  rcases eq_or_ne (stepIdx hlim hs1) 0 with h0 | hne
  · rwa [h0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hlt : m < Nat.find (exists_gt_of_tendsto_one hlim hs1) := by
      change m < stepIdx hlim hs1; omega
    have hle := not_lt.mp (Nat.find_min (exists_gt_of_tendsto_one hlim hs1) hlt)
    rwa [hm]

private lemma stepIdx_eq_iff {μ : ℕ → ℝ} (hmono : StrictMono μ) (hlim : Tendsto μ atTop (𝓝 1))
    {s : ℝ} (hs0 : μ 0 ≤ s) (hs1 : s < 1) (n : ℕ) :
    stepIdx hlim hs1 = n ↔ μ n ≤ s ∧ s < μ (n + 1) := by
  constructor
  · rintro rfl; exact stepIdx_spec hlim hs0 hs1
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := stepIdx_spec hlim hs0 hs1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hmono.monotone (Nat.succ_le_of_lt hlt)]
    · linarith [hmono.monotone (Nat.succ_le_of_lt hgt)]

private noncomputable def projStepFamily {μ : ℕ → ℝ} (hlim : Tendsto μ atTop (𝓝 1))
    (P : ℕ → X →L[𝕜] X) (s : ℝ) : X →L[𝕜] X :=
  if s < μ 0 then 0
  else if hs1 : s < 1 then P (stepIdx hlim hs1)
  else 1

private lemma projStepFamily_of_lt_zero {μ : ℕ → ℝ} (hlim : Tendsto μ atTop (𝓝 1))
    (P : ℕ → X →L[𝕜] X) {s : ℝ} (hs : s < μ 0) :
    projStepFamily hlim P s = 0 := by
  simp [projStepFamily, hs]

private lemma projStepFamily_of_one_le {μ : ℕ → ℝ} (hmono : StrictMono μ)
    (hlim : Tendsto μ atTop (𝓝 1)) (P : ℕ → X →L[𝕜] X) {s : ℝ} (hs : 1 ≤ s) :
    projStepFamily hlim P s = 1 := by
  simp [projStepFamily, not_lt.mpr ((strictMono_lt_lim hmono hlim 0).le.trans hs), not_lt.mpr hs]

private lemma projStepFamily_of_Ico {μ : ℕ → ℝ} (hmono : StrictMono μ)
    (hlim : Tendsto μ atTop (𝓝 1)) (P : ℕ → X →L[𝕜] X) {n : ℕ} {s : ℝ}
    (hns : μ n ≤ s) (hsn : s < μ (n + 1)) :
    projStepFamily hlim P s = P n := by
  have hs0 : ¬ s < μ 0 := not_lt.mpr ((hmono.monotone (Nat.zero_le n)).trans hns)
  have hs1 : s < 1 := hsn.trans (strictMono_lt_lim hmono hlim (n + 1))
  have hidx : stepIdx hlim hs1 = n :=
    (stepIdx_eq_iff hmono hlim (not_lt.mp hs0) hs1 n).mpr ⟨hns, hsn⟩
  simp [projStepFamily, hs0, hs1, hidx]

private lemma isConcentratedOn_projStepFamily {μ : ℕ → ℝ} (hmono : StrictMono μ)
    (hlim : Tendsto μ atTop (𝓝 1)) (P : ℕ → X →L[𝕜] X) :
    ContinuousLinearMap.IsConcentratedOn (projStepFamily hlim P) (μ 0 - 1) 1 := by
  rw [ContinuousLinearMap.isConcentratedOn_iff]
  have hμ0 : μ 0 < 1 := strictMono_lt_lim hmono hlim 0
  exact ⟨by linarith, fun s hs ↦ projStepFamily_of_lt_zero hlim P (by linarith),
    fun s hs ↦ projStepFamily_of_one_le hmono hlim P hs,
    projStepFamily_of_lt_zero hlim P (by linarith),
    projStepFamily_of_one_le hmono hlim P le_rfl⟩

private lemma isSpectralFamily_projStepFamily {μ : ℕ → ℝ} (hmono : StrictMono μ)
    (hlim : Tendsto μ atTop (𝓝 1)) {P : ℕ → X →L[𝕜] X}
    (hP : ContinuousLinearMap.IsIncreasingProjSeq P)
    (hbdd : BddAbove (Set.range fun n ↦ ‖P n‖))
    (hsot : ∀ x : X, ∃ y : X, Tendsto (fun n ↦ P n x) atTop (𝓝 y)) :
    ContinuousLinearMap.IsSpectralFamily (projStepFamily hlim P) := by
  rw [ContinuousLinearMap.isSpectralFamily_iff]
  let E := projStepFamily hlim P
  have hc := isConcentratedOn_projStepFamily hmono hlim P
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ n : ℕ, ‖P n‖ ≤ M := fun n ↦ (hM₀ (Set.mem_range_self n)).trans (le_max_left _ _)
  have hcomp_one : ∀ A : X →L[𝕜] X, A.comp 1 = A := fun A ↦ by
    rw [← ContinuousLinearMap.mul_def, mul_one]
  have hcomm : ∀ s t : ℝ, (E s).comp (E t) = (E t).comp (E s) := fun s t ↦ by
    dsimp only [E, projStepFamily]
    split_ifs
    all_goals first
      | simp
      | rfl
      | (rw [hP.comp_eq_min, hP.comp_eq_min, min_comm])
  have hmin_le : ∀ s t : ℝ, s ≤ t → (E s).comp (E t) = E s := fun s t hst ↦ by
    by_cases hs0 : s < μ 0
    · simp [E, projStepFamily, hs0]
    · by_cases hs1 : s < 1
      · have ht0 : ¬ t < μ 0 := fun h ↦ hs0 (h.trans_le' hst)
        by_cases ht1 : t < 1
        · simp only [E, projStepFamily, hs0, hs1, ht0, ht1, ↓reduceIte, ↓reduceDIte,
            hP.comp_eq_min]
          congr 1
          rw [min_eq_left]
          obtain ⟨hlo, _⟩ := stepIdx_spec hlim (not_lt.mp hs0) hs1
          obtain ⟨_, hhi⟩ := stepIdx_spec hlim (not_lt.mp ht0) ht1
          by_contra hgt
          linarith [hmono.monotone (Nat.succ_le_of_lt (not_le.mp hgt))]
        · simp only [E, projStepFamily, hs0, hs1, ht0, ht1, ↓reduceIte, ↓reduceDIte]
          exact hcomp_one _
      · have ht0 : ¬ t < μ 0 := fun h ↦ hs0 (h.trans_le' hst)
        have ht1 : ¬ t < 1 := fun h ↦ hs1 (h.trans_le' hst)
        simp only [E, projStepFamily, hs0, hs1, ht0, ht1, ↓reduceIte, ↓reduceDIte]
        exact hcomp_one _
  refine ⟨fun s ↦ ?_, ⟨μ 0 - 1, 1, hc⟩, ⟨M + ‖(1 : X →L[𝕜] X)‖, ?_⟩, fun s t ↦ ?_,
    fun u x ↦ ⟨?_, ?_⟩⟩
  · dsimp only [E, projStepFamily]
    split_ifs
    · exact IsIdempotentElem.zero
    · exact hP.isIdempotentElem _
    · exact IsIdempotentElem.one
  · rintro _ ⟨s, rfl⟩
    dsimp only [E, projStepFamily]
    split_ifs
    · simp only [norm_zero]; linarith [le_max_right M₀ 0, norm_nonneg (1 : X →L[𝕜] X)]
    · linarith [hM (stepIdx hlim ‹_›), norm_nonneg (1 : X →L[𝕜] X)]
    · linarith [le_max_right M₀ 0]
  · rcases le_total s t with hst | hts
    · rw [min_eq_left hst]; exact hmin_le s t hst
    · rw [min_eq_right hts, hcomm]; exact hmin_le t s hts
  · by_cases hu0 : u < μ 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu0)] with s (hs : s < μ 0)
      rw [projStepFamily_of_lt_zero hlim P hu0, projStepFamily_of_lt_zero hlim P hs]
    · by_cases hu1 : u < 1
      · obtain ⟨h1, h2⟩ := stepIdx_spec hlim (not_lt.mp hu0) hu1
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds h2)] with s (hus : u < s) (hs_hi : s < μ (_ + 1))
        rw [projStepFamily_of_Ico hmono hlim P h1 h2,
          projStepFamily_of_Ico hmono hlim P (h1.trans hus.le) hs_hi]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hus : u < s)
        rw [projStepFamily_of_one_le hmono hlim P (not_lt.mp hu1),
          projStepFamily_of_one_le hmono hlim P ((not_lt.mp hu1).trans hus.le)]
  · by_cases hu0 : u ≤ μ 0
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hsu : s < u)
      rw [projStepFamily_of_lt_zero hlim P (hsu.trans_le hu0), zero_apply]
    · by_cases hu1 : u < 1
      · obtain ⟨h1, h2⟩ := stepIdx_spec hlim (not_le.mp hu0).le hu1
        set n := stepIdx hlim hu1
        rcases lt_or_eq_of_le h1 with hlt_n | heq_n
        · refine ⟨P n x, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioi_mem_nhds hlt_n)] with s (hsu : s < u) (hns : μ n < s)
          rw [projStepFamily_of_Ico hmono hlim P hns.le (hsu.trans h2)]
        · have hn_pos : 0 < n := by
            by_contra hn0; rw [Nat.eq_zero_of_not_pos hn0] at heq_n; linarith [not_le.mp hu0]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
          have hμm : μ m < u := by rw [← heq_n, hm]; exact hmono (Nat.lt_succ_self m)
          refine ⟨P m x, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioi_mem_nhds hμm)] with s (hsu : s < u) (hms : μ m < s)
          have hsn : s < μ (m + 1) := by rwa [← heq_n, hm] at hsu
          rw [projStepFamily_of_Ico hmono hlim P hms.le hsn]
      · rcases eq_or_lt_of_le (not_lt.mp hu1) with rfl | hgt1
        · obtain ⟨y, hy⟩ := hsot x
          refine ⟨y, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hy) ε hε
          filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioi_mem_nhds (strictMono_lt_lim hmono hlim N))] with s
              (hs1 : s < 1) (hNs : μ N < s)
          obtain ⟨hlo, hhi⟩ :=
            stepIdx_spec hlim ((hmono.monotone (Nat.zero_le N)).trans hNs.le) hs1
          have hN_le : N ≤ stepIdx hlim hs1 := by
            by_contra hlt; linarith [hmono.monotone (Nat.succ_le_of_lt (not_le.mp hlt))]
          rw [projStepFamily_of_Ico hmono hlim P hlo hhi]
          exact hN _ hN_le
        · refine ⟨x, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt1)] with s (hs1 : 1 < s)
          rw [projStepFamily_of_one_le hmono hlim P hs1.le, one_apply_eq_self]

private noncomputable def insertNodes {a b : ℝ} (P₀ : ContinuousLinearMap.IntervalPartition a b)
    (μ : ℕ → ℝ) (hμ : ∀ k, μ k ∈ Set.Icc a b) :
    ℕ → ContinuousLinearMap.IntervalPartition a b
  | 0 => P₀.insertPt (hμ 0)
  | n + 1 => (insertNodes P₀ μ hμ n).insertPt (hμ (n + 1))

private lemma mem_pts_insertNodes {a b : ℝ} (P₀ : ContinuousLinearMap.IntervalPartition a b)
    (μ : ℕ → ℝ) (hμ : ∀ k, μ k ∈ Set.Icc a b) {N k : ℕ} (hk : k ≤ N) :
    μ k ∈ (insertNodes P₀ μ hμ N).pts := by
  induction N with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp [insertNodes]
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp [insertNodes]
    · simp only [insertNodes, ContinuousLinearMap.IntervalPartition.pts_insertPt]
      exact Finset.mem_insert_of_mem (ih (Nat.lt_succ_iff.mp hlt))

private lemma sum_sub_filter_Ico {m : ℕ} (t : Fin (m + 1) → ℝ) {i₁ i₂ : Fin (m + 1)}
    (h : i₁ ≤ i₂) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i₁.val ≤ j.val ∧ j.val < i₂.val),
      (t j.succ - t j.castSucc) = t i₂ - t i₁ := by
  let g : ℕ → ℝ := fun r ↦ if hr : r < m + 1 then t ⟨r, hr⟩ else 0
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i₁.val ≤ j.val ∧ j.val < i₂.val),
      (t j.succ - t j.castSucc) =
      ∑ r ∈ Finset.Ico i₁.val i₂.val, (g (r + 1) - g r) := by
    refine Finset.sum_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
      (fun i _ j _ hij ↦ Fin.ext hij)
      (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 (Nat.le_of_lt_succ i₂.isLt)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hr⟩, rfl⟩)
      (fun j _ ↦ ?_)
    have h1 : j.val + 1 < m + 1 := Nat.succ_lt_succ j.isLt
    have h0 : j.val < m + 1 := Nat.lt_succ_of_lt j.isLt
    simp only [g, dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h0)]
    rfl
  rw [hbij, Finset.sum_Ico_sub g h]
  simp only [g, dite_eq_left_of_eq_true (eq_true i₂.isLt),
    dite_eq_left_of_eq_true (eq_true i₁.isLt), Fin.eta]

private lemma hasRiemannStieltjesIntegral_projStepFamily [CompleteSpace X]
    {lam : ℕ → ℝ} {L : ℝ} (hmono : StrictMono lam) (hlim : Tendsto lam atTop (𝓝 L))
    {P : ℕ → X →L[𝕜] X} (hbdd : BddAbove (Set.range fun n ↦ ‖P n‖)) :
    let μ : ℕ → ℝ := fun k ↦ 1 - L + lam k
    have hμ_lim : Tendsto μ atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := 1 - L)).add hlim
    ContinuousLinearMap.HasRiemannStieltjesIntegral (algebraMap ℝ 𝕜)
      (projStepFamily hμ_lim P) (μ 0 - 1) 1 (projSeriesOp lam P) := by
  intro μ hμ_lim
  have hμ_mono : StrictMono μ := fun i j hij ↦ by dsimp only [μ]; linarith [hmono hij]
  let a : ℝ := μ 0 - 1
  have hab : a ≤ 1 := by linarith [strictMono_lt_lim hμ_mono hμ_lim 0]
  rw [ContinuousLinearMap.hasRiemannStieltjesIntegral_iff]
  refine ⟨hab, fun x ↦ ?_⟩
  rcases hbdd with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ k : ℕ, ‖P k‖ ≤ M := fun k ↦ (hM₀ (Set.mem_range_self k)).trans (le_max_left _ _)
  have hbdd' : BddAbove (Set.range fun n ↦ ‖P n‖) := ⟨M, fun _ ⟨k, hk⟩ ↦ hk ▸ hM k⟩
  let E := projStepFamily hμ_lim P
  have hc := isConcentratedOn_projStepFamily hμ_mono hμ_lim P
  have hEa : E a = 0 := hc.eq_zero_left
  have hEb : E 1 = 1 := hc.eq_one_right
  have hE_norm : ∀ s : ℝ, ‖E s‖ ≤ M + 1 := fun s ↦ by
    dsimp only [E, projStepFamily]
    split_ifs
    · simp only [norm_zero]; linarith
    · linarith [hM (stepIdx hμ_lim ‹_›)]
    · linarith [show ‖(1 : X →L[𝕜] X)‖ ≤ 1 from ContinuousLinearMap.norm_id_le]
  have hpt : Tendsto (fun N ↦ projPartialSum lam P N x) atTop (𝓝 (projSeriesOp lam P x)) :=
    (ContinuousLinearMap.apply 𝕜 X x).continuous.continuousAt.tendsto.comp
      (tendsto_projPartialSum hmono.monotone hlim hbdd')
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h1 := (Metric.tendsto_nhds.mp hpt) (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ N in atTop, (1 - μ N) * ((M + 1) * ‖x‖) < ε / 2 := by
    have ht0 : Tendsto (fun N ↦ (1 - μ N) * ((M + 1) * ‖x‖)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hμ_lim).mul_const ((M + 1) * ‖x‖)
    exact (tendsto_order.mp ht0).2 (ε / 2) (half_pos hε)
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  have hμ_Icc : ∀ k : ℕ, μ k ∈ Set.Icc a 1 := fun k ↦
    ⟨by linarith [hμ_mono.monotone (Nat.zero_le k)], (strictMono_lt_lim hμ_mono hμ_lim k).le⟩
  let R₀ := insertNodes (ContinuousLinearMap.IntervalPartition.twoPoint hab) μ hμ_Icc N
  filter_upwards [Filter.mem_atTop R₀] with R hR
  set m : ℕ := R.pts.card - 1
  have hm : R.pts.card = m + 1 :=
    (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨a, R.a_mem⟩)).symm
  set t : Fin (m + 1) ↪o ℝ := R.pts.orderEmbOfFin hm
  have hRS_abel : ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R x =
      x - ∑ j : Fin m, algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x := by
    have heq_op : ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R =
      (1 : X →L[𝕜] X) -
        ∑ j : Fin m, algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) := by
      rw [ContinuousLinearMap.riemannStieltjesSum_def]
      change algebraMap ℝ 𝕜 a • E a +
          ∑ j : Fin m, algebraMap ℝ 𝕜 (t j.succ) • (E (t j.succ) - E (t j.castSucc)) = _
      rw [hEa, smul_zero, zero_add,
        ContinuousLinearMap.sum_smul_sub_eq (fun k ↦ algebraMap ℝ 𝕜 (t k)) (fun k ↦ E (t k)),
        R.orderEmbOfFin_zero_eq_a hm, R.orderEmbOfFin_last_eq_b hm, hEa, hEb,
        smul_zero, sub_zero, map_one, one_smul]
      simp_rw [map_sub]
    simpa [sub_apply, one_apply_eq_self, FunLike.coe_sum, Finset.sum_apply, smul_apply] using
      DFunLike.congr_fun heq_op x
  rw [hRS_abel]
  have hmem_μ : ∀ k ≤ N, μ k ∈ R.pts := fun k hk ↦ hR (mem_pts_insertNodes _ μ hμ_Icc hk)
  have hsum_split :
      ∑ j : Fin m, algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x =
        (∑ k ∈ Finset.range N, algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • P k x) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
            algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ t j.castSucc < μ N)]
    congr 1
    · have hdrop0 :
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ t j.castSucc < μ N),
            algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ 0 ≤ t j.castSucc ∧ t j.castSucc < μ N),
            algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x := by
        symm
        refine Finset.sum_subset
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩)
          fun j hj hnot ↦ ?_
        have hlt0 : t j.castSucc < μ 0 := lt_of_not_ge fun hge ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge, (Finset.mem_filter.mp hj).2⟩)
        rw [show E (t j.castSucc) = 0 from projStepFamily_of_lt_zero hμ_lim P hlt0,
          zero_apply, smul_zero]
      rw [hdrop0]
      have hpart_fib :
          (Finset.univ.filter (fun j : Fin m ↦ μ 0 ≤ t j.castSucc ∧ t j.castSucc < μ N)) =
            (Finset.range N).biUnion (fun k ↦
              Finset.univ.filter
                (fun j : Fin m ↦ μ k ≤ t j.castSucc ∧ t j.castSucc < μ (k + 1))) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        constructor
        · rintro ⟨h0, hN_lt⟩
          have hs1 : t j.castSucc < 1 := hN_lt.trans (strictMono_lt_lim hμ_mono hμ_lim N)
          obtain ⟨hlo, hhi⟩ := stepIdx_spec hμ_lim h0 hs1
          refine ⟨stepIdx hμ_lim hs1, ?_, hlo, hhi⟩
          by_contra hge; linarith [hμ_mono.monotone (not_lt.mp hge)]
        · rintro ⟨k, hkN, hlo, hhi⟩
          exact ⟨(hμ_mono.monotone (Nat.zero_le k)).trans hlo,
            hhi.trans_le (hμ_mono.monotone (Nat.succ_le_of_lt hkN))⟩
      have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint
          (fun k ↦ Finset.univ.filter
            (fun j : Fin m ↦ μ k ≤ t j.castSucc ∧ t j.castSucc < μ (k + 1))) := by
        intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro j hj1 hj2
        obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hj1).2
        obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hj2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hμ_mono.monotone (Nat.succ_le_of_lt hlt)]
        · linarith [hμ_mono.monotone (Nat.succ_le_of_lt hgt)]
      rw [hpart_fib, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.mp hk
      have hEk : ∀ j ∈ Finset.univ.filter
          (fun j : Fin m ↦ μ k ≤ t j.castSucc ∧ t j.castSucc < μ (k + 1)),
          algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x =
            algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • P k x := fun j hj ↦ by
        obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hj).2
        rw [show E (t j.castSucc) = P k from projStepFamily_of_Ico hμ_mono hμ_lim P hlo hhi]
      rw [Finset.sum_congr rfl hEk, ← Finset.sum_smul, ← map_sum]
      refine congrArg (fun r : ℝ ↦ algebraMap ℝ 𝕜 r • P k x) ?_
      obtain ⟨ik, hik⟩ : μ k ∈ Set.range t := by
        rw [Finset.range_orderEmbOfFin]; exact hmem_μ k hkN.le
      obtain ⟨ik1, hik1⟩ : μ (k + 1) ∈ Set.range t := by
        rw [Finset.range_orderEmbOfFin]; exact hmem_μ (k + 1) (Nat.succ_le_of_lt hkN)
      have hik_le : ik ≤ ik1 :=
        t.le_iff_le.mp (by rw [hik, hik1]; exact (hμ_mono (Nat.lt_succ_self k)).le)
      have hfilter_eq :
          Finset.univ.filter (fun j : Fin m ↦ μ k ≤ t j.castSucc ∧ t j.castSucc < μ (k + 1)) =
            Finset.univ.filter (fun j : Fin m ↦ ik.val ≤ j.val ∧ j.val < ik1.val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hik, ← hik1,
          t.le_iff_le, t.lt_iff_lt, Fin.le_def, Fin.lt_def, Fin.val_castSucc]
      rw [hfilter_eq, sum_sub_filter_Ico t hik_le, hik1, hik]
      dsimp only [μ]; ring
    · congr 1; ext j; simp [not_lt]
  rw [hsum_split]
  have hexpr :
      x - ((∑ k ∈ Finset.range N, algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • P k x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
          algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x) =
      projPartialSum lam P N x -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
          algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x := by
    rw [projPartialSum_apply]
    abel
  rw [hexpr]
  have htail_le :
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
          algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x‖ ≤
        (1 - μ N) * ((M + 1) * ‖x‖) := by
    obtain ⟨iN, hiN⟩ : μ N ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]; exact hmem_μ N le_rfl
    have hlen_sum :
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
          (t j.succ - t j.castSucc) = 1 - μ N := by
      have hfil : Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc) =
          Finset.univ.filter (fun j : Fin m ↦ iN.val ≤ j.val ∧ j.val < (Fin.last m).val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hiN, t.le_iff_le,
          Fin.le_def, Fin.val_castSucc, Fin.val_last, j.isLt, and_true]
      rw [hfil, sum_sub_filter_Ico t (Fin.le_last iN), R.orderEmbOfFin_last_eq_b hm, hiN]
    calc ‖∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
            algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x‖
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
            ‖algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
            (t j.succ - t j.castSucc) * ((M + 1) * ‖x‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hdiff : 0 ≤ t j.succ - t j.castSucc :=
            sub_nonneg.mpr (t.monotone (Fin.castSucc_le_succ j))
          rw [norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, abs_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm (E (t j.castSucc)) x).trans
              (mul_le_mul_of_nonneg_right (hE_norm _) (norm_nonneg x))) hdiff
      _ = (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
            (t j.succ - t j.castSucc)) * ((M + 1) * ‖x‖) := by rw [← Finset.sum_mul]
      _ = (1 - μ N) * ((M + 1) * ‖x‖) := by rw [hlen_sum]
  rw [dist_eq_norm]
  calc ‖projPartialSum lam P N x -
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
            algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x -
          projSeriesOp lam P x‖
      = ‖(projPartialSum lam P N x - projSeriesOp lam P x) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
            algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x‖ := by abel_nf
    _ ≤ ‖projPartialSum lam P N x - projSeriesOp lam P x‖ +
          ‖∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ μ N ≤ t j.castSucc),
            algebraMap ℝ 𝕜 (t j.succ - t j.castSucc) • E (t j.castSucc) x‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := by rw [← dist_eq_norm]; linarith
    _ = ε := add_halves ε

private lemma norm_sum_real_smul_sub_le_of_antitone {m : ℕ} {φ : Fin (m + 1) → ℝ}
    {F : Fin (m + 1) → X →L[𝕜] X} {M : ℝ} (hanti : Antitone φ) (hφ0 : ∀ k, 0 ≤ φ k)
    (hF0 : F 0 = 0) (hFl : F (Fin.last m) = 1) (hM : ∀ k, ‖F k‖ ≤ M) :
    ‖∑ j : Fin m, algebraMap ℝ 𝕜 (φ j.succ) • (F j.succ - F j.castSucc)‖ ≤
      (1 + M) * φ 0 := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (F 0)) (hM 0)
  rw [ContinuousLinearMap.sum_smul_sub_eq (fun k ↦ algebraMap ℝ 𝕜 (φ k)) F,
    hF0, hFl, smul_zero, sub_zero]
  have h1 : ‖algebraMap ℝ 𝕜 (φ (Fin.last m)) • (1 : X →L[𝕜] X)‖ ≤ φ (Fin.last m) := by
    rw [norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, abs_of_nonneg (hφ0 _)]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (hφ0 _)).trans_eq (mul_one _)
  have h2 : ‖∑ j : Fin m, (algebraMap ℝ 𝕜 (φ j.succ) - algebraMap ℝ 𝕜 (φ j.castSucc)) •
      F j.castSucc‖ ≤ M * (φ 0 - φ (Fin.last m)) := by
    calc ‖∑ j : Fin m, (algebraMap ℝ 𝕜 (φ j.succ) - algebraMap ℝ 𝕜 (φ j.castSucc)) •
            F j.castSucc‖
        ≤ ∑ j : Fin m, ‖(algebraMap ℝ 𝕜 (φ j.succ) - algebraMap ℝ 𝕜 (φ j.castSucc)) •
            F j.castSucc‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, (φ j.castSucc - φ j.succ) * M := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle : φ j.succ ≤ φ j.castSucc := hanti (Fin.castSucc_le_succ j)
          rw [← map_sub, norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
            abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact mul_le_mul_of_nonneg_left (hM _) (sub_nonneg.mpr hle)
      _ = M * ∑ j : Fin m, (φ j.castSucc - φ j.succ) := by rw [← Finset.sum_mul, mul_comm]
      _ = M * (φ 0 - φ (Fin.last m)) := by
          congr 1
          have htel := sum_sub_filter_Ico (fun k ↦ -φ k) (Fin.zero_le (Fin.last m))
          have hfil : Finset.univ.filter
              (fun j : Fin m ↦ (0 : Fin (m + 1)).val ≤ j.val ∧ j.val < (Fin.last m).val) =
              Finset.univ := by ext j; simp
          rw [hfil] at htel
          simpa only [sub_neg_eq_add, neg_add_eq_sub] using htel
  have hle0 : φ (Fin.last m) ≤ φ 0 := hanti (Fin.zero_le _)
  calc ‖algebraMap ℝ 𝕜 (φ (Fin.last m)) • (1 : X →L[𝕜] X) -
          ∑ j : Fin m, (algebraMap ℝ 𝕜 (φ j.succ) - algebraMap ℝ 𝕜 (φ j.castSucc)) •
            F j.castSucc‖
      ≤ ‖algebraMap ℝ 𝕜 (φ (Fin.last m)) • (1 : X →L[𝕜] X)‖ +
          ‖∑ j : Fin m, (algebraMap ℝ 𝕜 (φ j.succ) - algebraMap ℝ 𝕜 (φ j.castSucc)) •
            F j.castSucc‖ := norm_sub_le _ _
    _ ≤ φ (Fin.last m) + M * (φ 0 - φ (Fin.last m)) := add_le_add h1 h2
    _ ≤ (1 + M) * φ 0 := by nlinarith [hφ0 (Fin.last m)]

private lemma norm_sum_real_smul_sub_le_of_monotone {m : ℕ} {ψ : Fin (m + 1) → ℝ}
    {F : Fin (m + 1) → X →L[𝕜] X} {M : ℝ} (hmono : Monotone ψ) (hψ0 : ∀ k, 0 ≤ ψ k)
    (hF0 : F 0 = 0) (hFl : F (Fin.last m) = 1) (hM : ∀ k, ‖F k‖ ≤ M) :
    ‖∑ j : Fin m, algebraMap ℝ 𝕜 (ψ j.succ) • (F j.succ - F j.castSucc)‖ ≤
      (1 + M) * ψ (Fin.last m) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (F 0)) (hM 0)
  rw [ContinuousLinearMap.sum_smul_sub_eq (fun k ↦ algebraMap ℝ 𝕜 (ψ k)) F,
    hF0, hFl, smul_zero, sub_zero]
  have h1 : ‖algebraMap ℝ 𝕜 (ψ (Fin.last m)) • (1 : X →L[𝕜] X)‖ ≤ ψ (Fin.last m) := by
    rw [norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, abs_of_nonneg (hψ0 _)]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (hψ0 _)).trans_eq (mul_one _)
  have h2 : ‖∑ j : Fin m, (algebraMap ℝ 𝕜 (ψ j.succ) - algebraMap ℝ 𝕜 (ψ j.castSucc)) •
      F j.castSucc‖ ≤ M * (ψ (Fin.last m) - ψ 0) := by
    calc ‖∑ j : Fin m, (algebraMap ℝ 𝕜 (ψ j.succ) - algebraMap ℝ 𝕜 (ψ j.castSucc)) •
            F j.castSucc‖
        ≤ ∑ j : Fin m, ‖(algebraMap ℝ 𝕜 (ψ j.succ) - algebraMap ℝ 𝕜 (ψ j.castSucc)) •
            F j.castSucc‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, (ψ j.succ - ψ j.castSucc) * M := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle : ψ j.castSucc ≤ ψ j.succ := hmono (Fin.castSucc_le_succ j)
          rw [← map_sub, norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg (sub_nonneg.mpr hle)]
          exact mul_le_mul_of_nonneg_left (hM _) (sub_nonneg.mpr hle)
      _ = M * ∑ j : Fin m, (ψ j.succ - ψ j.castSucc) := by rw [← Finset.sum_mul, mul_comm]
      _ = M * (ψ (Fin.last m) - ψ 0) := by
          congr 1
          have htel := sum_sub_filter_Ico ψ (Fin.zero_le (Fin.last m))
          have hfil : Finset.univ.filter
              (fun j : Fin m ↦ (0 : Fin (m + 1)).val ≤ j.val ∧ j.val < (Fin.last m).val) =
              Finset.univ := by ext j; simp
          rwa [hfil] at htel
  calc ‖algebraMap ℝ 𝕜 (ψ (Fin.last m)) • (1 : X →L[𝕜] X) -
          ∑ j : Fin m, (algebraMap ℝ 𝕜 (ψ j.succ) - algebraMap ℝ 𝕜 (ψ j.castSucc)) •
            F j.castSucc‖
      ≤ ‖algebraMap ℝ 𝕜 (ψ (Fin.last m)) • (1 : X →L[𝕜] X)‖ +
          ‖∑ j : Fin m, (algebraMap ℝ 𝕜 (ψ j.succ) - algebraMap ℝ 𝕜 (ψ j.castSucc)) •
            F j.castSucc‖ := norm_sub_le _ _
    _ ≤ ψ (Fin.last m) + M * (ψ (Fin.last m) - ψ 0) := add_le_add h1 h2
    _ ≤ (1 + M) * ψ (Fin.last m) := by nlinarith [hψ0 0]

private lemma spectral_eq_proj_at_midpoint [CompleteSpace X]
    {lam : ℕ → ℝ} {L : ℝ} (hmono : StrictMono lam) (hlim : Tendsto lam atTop (𝓝 L))
    {P : ℕ → X →L[𝕜] X} (hP : ContinuousLinearMap.IsIncreasingProjSeq P)
    (hbdd : BddAbove (Set.range fun n ↦ ‖P n‖))
    {E : ℝ → X →L[𝕜] X} {a b : ℝ} (hE : ContinuousLinearMap.IsSpectralFamily E)
    (hc : ContinuousLinearMap.IsConcentratedOn E a b)
    (hint : ContinuousLinearMap.HasRiemannStieltjesIntegral (algebraMap ℝ 𝕜) E a b
      (projSeriesOp lam P)) (n : ℕ) :
    E ((1 - L + lam n + (1 - L + lam (n + 1))) / 2) = P n := by
  let μ : ℕ → ℝ := fun k ↦ 1 - L + lam k
  let ν : ℝ := (μ n + μ (n + 1)) / 2
  let Q : X →L[𝕜] X := E ν
  let T : X →L[𝕜] X := projSeriesOp lam P
  have hint_lim : ∀ x : X,
      Tendsto (fun R : ContinuousLinearMap.IntervalPartition a b ↦
        ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R x) atTop (𝓝 (T x)) :=
    (ContinuousLinearMap.hasRiemannStieltjesIntegral_iff.mp hint).2
  have hμ_mono : StrictMono μ := fun i j hij ↦ by dsimp only [μ]; linarith [hmono hij]
  have hμ_lt1 : ∀ k, μ k < 1 := fun k ↦ by
    dsimp only [μ]; linarith [strictMono_lt_lim hmono hlim k]
  have hμn_lt_ν : μ n < ν := by dsimp only [ν]; linarith [hμ_mono (Nat.lt_succ_self n)]
  have hν_lt_μn1 : ν < μ (n + 1) := by dsimp only [ν]; linarith [hμ_mono (Nat.lt_succ_self n)]
  have hν_lt1 : ν < 1 := hν_lt_μn1.trans (hμ_lt1 (n + 1))
  have _ : (Filter.atTop : Filter (ContinuousLinearMap.IntervalPartition a b)).NeBot :=
    ContinuousLinearMap.IntervalPartition.atTop_neBot hc.le
  have _ : Nonempty (ContinuousLinearMap.IntervalPartition a b) :=
    ⟨ContinuousLinearMap.IntervalPartition.twoPoint hc.le⟩
  obtain ⟨ME₀, hME₀⟩ := hE.bddAbove_norm
  let ME : ℝ := max ME₀ 0
  have hME0 : 0 ≤ ME := le_max_right _ _
  have hME : ∀ s, ‖E s‖ ≤ ME := fun s ↦ (hME₀ (Set.mem_range_self s)).trans (le_max_left _ _)
  rcases hbdd with ⟨MP₀, hMP₀⟩
  let MP : ℝ := max MP₀ 0
  have hMP0 : 0 ≤ MP := le_max_right _ _
  have hMP : ∀ k, ‖P k‖ ≤ MP := fun k ↦ (hMP₀ (Set.mem_range_self k)).trans (le_max_left _ _)
  have hbdd' : BddAbove (Set.range fun k ↦ ‖P k‖) := ⟨MP, fun _ ⟨k, hk⟩ ↦ hk ▸ hMP k⟩
  -- Step 1: Q commutes with T
  have hQT : ∀ x : X, Q (T x) = T (Q x) := fun x ↦ by
    have hcomm_RS : ∀ R : ContinuousLinearMap.IntervalPartition a b,
        Q (ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R x) =
          ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R (Q x) := fun R ↦ by
      rw [ContinuousLinearMap.riemannStieltjesSum_def]
      set m : ℕ := R.pts.card - 1
      have hm : R.pts.card = m + 1 :=
        (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨a, R.a_mem⟩)).symm
      set t : Fin (m + 1) ↪o ℝ := R.pts.orderEmbOfFin hm
      have hcomm_op : Q.comp (algebraMap ℝ 𝕜 a • E a +
          ∑ j : Fin m, algebraMap ℝ 𝕜 (t j.succ) • (E (t j.succ) - E (t j.castSucc))) =
        (algebraMap ℝ 𝕜 a • E a +
          ∑ j : Fin m, algebraMap ℝ 𝕜 (t j.succ) • (E (t j.succ) - E (t j.castSucc))).comp Q := by
        rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
          comp_finset_sum, finset_sum_comp]
        have hcE : ∀ s, Q.comp (E s) = (E s).comp Q := fun s ↦ hE.commute ν s
        simp_rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hcE]
      exact DFunLike.congr_fun hcomm_op x
    have h1 := Q.continuous.continuousAt.tendsto.comp (hint_lim x)
    have h2 := hint_lim (Q x)
    exact tendsto_nhds_unique (by simpa only [Function.comp_def, hcomm_RS] using h1) h2
  -- Partition R₀ containing ν if ν ∈ [a, b]
  let R₀ : ContinuousLinearMap.IntervalPartition a b :=
    if hν : ν ∈ Set.Icc a b then
      (ContinuousLinearMap.IntervalPartition.twoPoint hc.le).insertPt hν
    else ContinuousLinearMap.IntervalPartition.twoPoint hc.le
  have hsplit_R : ∀ R : ContinuousLinearMap.IntervalPartition a b, R₀ ≤ R →
      let m : ℕ := R.pts.card - 1
      let hm : R.pts.card = m + 1 :=
        (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨a, R.a_mem⟩)).symm
      let t : Fin (m + 1) ↪o ℝ := R.pts.orderEmbOfFin hm
      ∀ i : Fin m, t i.succ ≤ ν ∨ ν ≤ t i.castSucc := by
    intro R hR m hm t i
    by_cases hν_lt : ν < a
    · right; exact hν_lt.le.trans ((R.orderEmbOfFin_zero_eq_a hm) ▸ t.monotone (Fin.zero_le _))
    · by_cases hν_gt : b < ν
      · left
        exact ((R.orderEmbOfFin_last_eq_b hm) ▸ t.monotone (Fin.le_last i.succ)).trans hν_gt.le
      · have hν_Icc : ν ∈ Set.Icc a b := ⟨not_lt.mp hν_lt, not_lt.mp hν_gt⟩
        have hν_mem : ν ∈ R.pts := hR (by
          simp only [R₀, dite_eq_left_of_eq_true (eq_true hν_Icc),
            ContinuousLinearMap.IntervalPartition.pts_insertPt, Finset.mem_insert, true_or])
        obtain ⟨k, hk⟩ : ν ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact hν_mem
        rcases le_or_gt i.succ k with hle | hgt
        · left; exact (t.monotone hle).trans_eq hk
        · right; exact hk.symm.trans_le (t.monotone (Fin.le_castSucc_iff.mpr hgt))
  -- Step 2: Q (P n x) = P n x
  have hQP : ∀ x : X, Q (P n x) = P n x := by
    let D : ℕ → X →L[𝕜] X := fun j ↦ if j = 0 then P 0 else P j - P (j - 1)
    have hD_sum : ∑ j ∈ Finset.range (n + 1), D j = P n := by
      have hD_all : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), D j = P k := by
        intro k
        induction k with
        | zero => simp [D]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          simp [D]
      exact hD_all n
    have hQD : ∀ j ≤ n, ∀ x : X, Q (D j x) = D j x := by
      intro j hj x
      let y := D j x
      have hPky : ∀ k : ℕ, P k y = if j ≤ k then y else 0 := fun k ↦ by
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [y, D, show P k (P 0 x) = ((P k).comp (P 0)) x from rfl, hP.comp_eq_min]
        · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 :=
            ⟨j - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)).symm⟩
          simp only [y, D, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, sub_apply, map_sub]
          have h1 : P k (P (m + 1) x) = P (min k (m + 1)) x :=
            DFunLike.congr_fun (hP.comp_eq_min k (m + 1)) x
          have h2 : P k (P m x) = P (min k m) x := DFunLike.congr_fun (hP.comp_eq_min k m) x
          rw [h1, h2]
          split_ifs with hmk
          · rw [min_eq_right hmk, min_eq_right (Nat.le_of_succ_le hmk)]
          · have hkm : k ≤ m := by omega
            rw [min_eq_left (Nat.le_succ_of_le hkm), min_eq_left hkm, sub_self]
      have hTy : T y = algebraMap ℝ 𝕜 (μ j) • y := by
        have hpart : ∀ N ≥ j,
            projPartialSum lam P N y = algebraMap ℝ 𝕜 (1 - lam N + lam j) • y := by
          intro N hN
          simp only [projPartialSum_apply, hPky]
          have hfil : ∑ k ∈ Finset.range N,
              algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • (if j ≤ k then y else 0) =
              ∑ k ∈ Finset.Ico j N, algebraMap ℝ 𝕜 (lam (k + 1) - lam k) • y := by
            simp_rw [smul_ite, smul_zero, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext k; simp [Finset.mem_Ico, Finset.mem_range]; omega
          rw [hfil, ← Finset.sum_smul, ← map_sum, Finset.sum_Ico_sub lam hN]
          have : (1 : 𝕜) • y - algebraMap ℝ 𝕜 (lam N - lam j) • y =
              algebraMap ℝ 𝕜 (1 - lam N + lam j) • y := by
            rw [← sub_smul,
              show (1 : 𝕜) = algebraMap ℝ 𝕜 1 from (map_one (algebraMap ℝ 𝕜)).symm, ← map_sub]
            congr 2; ring
          simpa using this
        have ht1 : Tendsto (fun N ↦ projPartialSum lam P N y) atTop (𝓝 (T y)) :=
          (ContinuousLinearMap.apply 𝕜 X y).continuous.continuousAt.tendsto.comp
            (tendsto_projPartialSum hmono.monotone hlim hbdd')
        have ht2 : Tendsto (fun N ↦ algebraMap ℝ 𝕜 (1 - lam N + lam j) • y) atTop
            (𝓝 (algebraMap ℝ 𝕜 (μ j) • y)) := by
          have hreal : Tendsto (fun N ↦ 1 - lam N + lam j) atTop (𝓝 (μ j)) := by
            have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).add_const (lam j)
            simpa only [μ, show 1 - L + lam j = 1 - L + lam j from rfl] using this
          exact (RCLike.continuous_ofReal.continuousAt.tendsto.comp hreal).smul_const y
        exact tendsto_nhds_unique ht1
          (ht2.congr' (eventually_atTop.mpr ⟨j, fun N hN ↦ (hpart N hN).symm⟩))
      let w : X := y - Q y
      have hQw : Q w = 0 := by
        have hQQ : Q (Q y) = Q y := DFunLike.congr_fun (hE.isIdempotentElem ν).eq y
        simp [w, map_sub, hQQ]
      have hTw : T w = algebraMap ℝ 𝕜 (μ j) • w := by
        simp only [w, map_sub, hTy, ← hQT y, map_smul, ← smul_sub]
      have hμj_lt_ν : μ j < ν := (hμ_mono.monotone hj).trans_lt hμn_lt_ν
      have hgap : 0 < ν - μ j := sub_pos.mpr hμj_lt_ν
      have hw_le : ∀ R : ContinuousLinearMap.IntervalPartition a b, R₀ ≤ R →
          ‖w‖ ≤ (1 + ME) * (ν - μ j)⁻¹ *
            ‖ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R w -
              algebraMap ℝ 𝕜 (μ j) • w‖ := by
        intro R hR
        set m : ℕ := R.pts.card - 1
        have hm : R.pts.card = m + 1 :=
          (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨a, R.a_mem⟩)).symm
        set t : Fin (m + 1) ↪o ℝ := R.pts.orderEmbOfFin hm
        let Δ : Fin m → X →L[𝕜] X := fun i ↦ E (t i.succ) - E (t i.castSucc)
        let φ : Fin (m + 1) → ℝ := fun k ↦ (max ν (t k) - μ j)⁻¹
        have hφ_pos : ∀ k, 0 ≤ φ k := fun k ↦
          inv_nonneg.mpr (by linarith [le_max_left ν (t k)])
        have hφ_anti : Antitone φ := fun i₁ i₂ hle ↦
          inv_anti₀ (by linarith [le_max_left ν (t i₁)])
            (sub_le_sub_right (max_le_max_left ν (t.monotone hle)) (μ j))
        let B : X →L[𝕜] X := ∑ i : Fin m, algebraMap ℝ 𝕜 (φ i.succ) • Δ i
        have hB_norm : ‖B‖ ≤ (1 + ME) * (ν - μ j)⁻¹ := by
          have hle := norm_sum_real_smul_sub_le_of_antitone hφ_anti hφ_pos
            (by rw [R.orderEmbOfFin_zero_eq_a hm]; exact hc.eq_zero_left)
            (by rw [R.orderEmbOfFin_last_eq_b hm]; exact hc.eq_one_right)
            (fun k ↦ hME (t k))
          exact hle.trans (mul_le_mul_of_nonneg_left
            (inv_anti₀ hgap (sub_le_sub_right (le_max_left ν (t 0)) (μ j))) (by linarith))
        have hB_inv : B (ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R w -
            algebraMap ℝ 𝕜 (μ j) • w) = w := by
          have hS_sub : ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R -
              algebraMap ℝ 𝕜 (μ j) • (1 : X →L[𝕜] X) =
              ∑ i : Fin m, algebraMap ℝ 𝕜 (t i.succ - μ j) • Δ i := by
            have h1 := ContinuousLinearMap.aeval_riemannStieltjesSum hc.eq_zero_left
              hc.eq_one_right hE.comp_eq_min R
              (Polynomial.X - Polynomial.C (algebraMap ℝ 𝕜 (μ j)))
            simpa [Algebra.algebraMap_eq_smul_one, map_sub] using h1
          have hcomp : B.comp (∑ i : Fin m, algebraMap ℝ 𝕜 (t i.succ - μ j) • Δ i) =
              ∑ i : Fin m, algebraMap ℝ 𝕜 (φ i.succ * (t i.succ - μ j)) • Δ i := by
            simp only [B, finset_sum_comp, comp_finset_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hinner : ∀ k : Fin m,
                (algebraMap ℝ 𝕜 (φ k.succ) • Δ k).comp
                  (algebraMap ℝ 𝕜 (t i.succ - μ j) • Δ i) =
                if k = i then algebraMap ℝ 𝕜 (φ i.succ * (t i.succ - μ j)) • Δ i else 0 := by
              intro k
              rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
                ← map_mul, ContinuousLinearMap.comp_sub_orderEmbOfFin hE.comp_eq_min t]
              split_ifs with hik
              · subst hik; rfl
              · rw [smul_zero]
            simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hBw : B (ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R w -
              algebraMap ℝ 𝕜 (μ j) • w) =
              ∑ i : Fin m, algebraMap ℝ 𝕜 (φ i.succ * (t i.succ - μ j)) • Δ i w := by
            have harg : ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R w -
                algebraMap ℝ 𝕜 (μ j) • w =
                (∑ i : Fin m, algebraMap ℝ 𝕜 (t i.succ - μ j) • Δ i) w := by
              simpa [sub_apply, smul_apply, one_apply_eq_self] using DFunLike.congr_fun hS_sub w
            rw [harg]
            simpa [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
              smul_apply] using DFunLike.congr_fun hcomp w
          rw [hBw]
          have hterm : ∀ i : Fin m,
              algebraMap ℝ 𝕜 (φ i.succ * (t i.succ - μ j)) • Δ i w = Δ i w := fun i ↦ by
            rcases hsplit_R R hR i with hle_ν | hge_ν
            · have hΔw : Δ i w = 0 := by
                have h1 : E (t i.succ) w = 0 := by
                  have := DFunLike.congr_fun (hE.comp_eq_min (t i.succ) ν) w
                  rw [min_eq_left hle_ν] at this
                  simpa [ContinuousLinearMap.comp_apply, Q, hQw] using this.symm
                have h2 : E (t i.castSucc) w = 0 := by
                  have hle2 : t i.castSucc ≤ ν :=
                    (t.monotone (Fin.castSucc_le_succ i)).trans hle_ν
                  have := DFunLike.congr_fun (hE.comp_eq_min (t i.castSucc) ν) w
                  rw [min_eq_left hle2] at this
                  simpa [ContinuousLinearMap.comp_apply, Q, hQw] using this.symm
                simp [Δ, h1, h2]
              rw [hΔw, smul_zero]
            · have hlt_ν : ν < t i.succ := hge_ν.trans_lt (t.strictMono Fin.castSucc_lt_succ)
              have hφi : φ i.succ = (t i.succ - μ j)⁻¹ := by
                dsimp only [φ]
                rw [max_eq_right hlt_ν.le]
              have hne : t i.succ - μ j ≠ 0 := by linarith
              rw [hφi, inv_mul_cancel₀ hne, map_one, one_smul]
          simp_rw [hterm]
          have hsumΔ : ∑ i : Fin m, Δ i = 1 := by
            have := ContinuousLinearMap.aeval_riemannStieltjesSum hc.eq_zero_left
              hc.eq_one_right hE.comp_eq_min R 1
            simpa [Δ] using this.symm
          simpa [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self] using
            DFunLike.congr_fun hsumΔ w
        calc ‖w‖ = ‖B (ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R w -
                algebraMap ℝ 𝕜 (μ j) • w)‖ := by rw [hB_inv]
          _ ≤ ‖B‖ * ‖ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R w -
                algebraMap ℝ 𝕜 (μ j) • w‖ := B.le_opNorm _
          _ ≤ (1 + ME) * (ν - μ j)⁻¹ *
                ‖ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R w -
                  algebraMap ℝ 𝕜 (μ j) • w‖ := mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _)
      have htend0 : Tendsto (fun R : ContinuousLinearMap.IntervalPartition a b ↦
          (1 + ME) * (ν - μ j)⁻¹ *
            ‖ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R w -
              algebraMap ℝ 𝕜 (μ j) • w‖) atTop (𝓝 0) := by
        have hsub : Tendsto (fun R : ContinuousLinearMap.IntervalPartition a b ↦
            ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R w -
              algebraMap ℝ 𝕜 (μ j) • w) atTop (𝓝 0) := by
          simpa [hTw] using (hint_lim w).sub_const (algebraMap ℝ 𝕜 (μ j) • w)
        simpa using hsub.norm.const_mul ((1 + ME) * (ν - μ j)⁻¹)
      have hw0 : w = 0 := norm_eq_zero.mp (le_antisymm
        (ge_of_tendsto htend0 (eventually_atTop.mpr ⟨R₀, hw_le⟩)) (norm_nonneg w))
      exact (sub_eq_zero.mp hw0).symm
    intro x
    have hsum_apply : P n x = ∑ j ∈ Finset.range (n + 1), D j x := by
      simpa [FunLike.coe_sum, Finset.sum_apply] using DFunLike.congr_fun hD_sum.symm x
    rw [hsum_apply, map_sum]
    exact Finset.sum_congr rfl fun j hj ↦ hQD j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x
  -- Step 3: Q (x - P n x) = 0
  have hQker : ∀ z : X, P n z = 0 → Q z = 0 := by
    intro z hz
    have hPkz : ∀ k ≤ n, P k z = 0 := fun k hk ↦ by
      have := DFunLike.congr_fun (hP.comp_eq_min k n) z
      rw [min_eq_left hk] at this
      simpa [ContinuousLinearMap.comp_apply, hz] using this.symm
    -- Bound ‖((1 - T) ^ d) z‖ ≤ MP * (1 - μ (n + 1)) ^ d * ‖z‖ for all d ≥ 1
    have hpow_T : ∀ d : ℕ, 0 < d →
        ‖((1 - T) ^ d) z‖ ≤ MP * (1 - μ (n + 1)) ^ d * ‖z‖ := by
      intro d hd
      have hpart_d : ∀ N : ℕ, n + 1 ≤ N →
          ‖((1 - projPartialSum lam P (N + 1)) ^ d) z‖ ≤
            MP * (1 - μ (n + 1)) ^ d * ‖z‖ := by
        intro N hN
        have haeval : (1 - projPartialSum lam P (N + 1)) ^ d =
            Polynomial.aeval (projPartialSum lam P (N + 1))
              (((1 : Polynomial 𝕜) - Polynomial.X) ^ d) := by
          simp
        rw [haeval,
          aeval_projPartialSum lam L hP.comp_eq_min N (((1 : Polynomial 𝕜) - Polynomial.X) ^ d)]
        let c : Fin (N + 3) → ℝ := fun k ↦ (1 - finiteChainNodes lam L N k) ^ d
        let F : Fin (N + 3) → X := fun k ↦ finiteChainProj P N k z
        have heq_sum : (∑ j : Fin (N + 2),
            Polynomial.aeval (algebraMap ℝ 𝕜 (finiteChainNodes lam L N j.succ))
              (((1 : Polynomial 𝕜) - Polynomial.X) ^ d) •
              (finiteChainProj P N j.succ - finiteChainProj P N j.castSucc)) z =
            ∑ j : Fin (N + 2), algebraMap ℝ 𝕜 (c j.succ) • (F j.succ - F j.castSucc) := by
          simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, sub_apply, map_pow, map_sub,
            map_one, Polynomial.aeval_X, c, F]
        rw [heq_sum, ContinuousLinearMap.sum_smul_sub_eq (fun k ↦ algebraMap ℝ 𝕜 (c k)) F]
        have hcl : c (Fin.last (N + 2)) = 0 := by
          dsimp only [c]
          rw [finiteChainNodes_last, sub_self, zero_pow (Nat.ne_of_gt hd)]
        have hF0 : F 0 = 0 := by simp [F, finiteChainProj_zero]
        rw [hcl, map_zero, zero_smul, hF0, smul_zero, sub_zero, zero_sub, norm_neg]
        have hzero_lo : ∀ j : Fin (N + 2), j.val ≤ n + 1 → F j.castSucc = 0 := fun j hj ↦ by
          dsimp only [F]
          rw [finiteChainProj_castSucc]
          split_ifs with h0
          · rfl
          · exact hPkz (j.val - 1) (by omega)
        let i0 : Fin (N + 3) := ⟨n + 2, by omega⟩
        have hsum_drop :
            ∑ j : Fin (N + 2), (algebraMap ℝ 𝕜 (c j.succ) - algebraMap ℝ 𝕜 (c j.castSucc)) •
              F j.castSucc =
            ∑ j ∈ Finset.univ.filter
              (fun j : Fin (N + 2) ↦ i0.val ≤ j.val ∧ j.val < (Fin.last (N + 2)).val),
              (algebraMap ℝ 𝕜 (c j.succ) - algebraMap ℝ 𝕜 (c j.castSucc)) • F j.castSucc := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
          have hj_le : j.val ≤ n + 1 := by
            by_contra hgt
            exact hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, show i0.val ≤ j.val from by dsimp only [i0]; omega, j.isLt⟩)
          rw [hzero_lo j hj_le, smul_zero]
        rw [hsum_drop]
        have hd_le1 : ∀ k : Fin (N + 3), finiteChainNodes lam L N k ≤ 1 :=
          finiteChainNodes_le_one hmono.monotone hlim N
        have hc_anti : Antitone c := fun k₁ k₂ hk ↦
          pow_le_pow_left₀ (sub_nonneg.mpr (hd_le1 k₂))
            (sub_le_sub_left (finiteChainNodes_monotone hmono.monotone hlim N hk) 1) d
        calc ‖∑ j ∈ Finset.univ.filter
                (fun j : Fin (N + 2) ↦ i0.val ≤ j.val ∧ j.val < (Fin.last (N + 2)).val),
                (algebraMap ℝ 𝕜 (c j.succ) - algebraMap ℝ 𝕜 (c j.castSucc)) • F j.castSucc‖
            ≤ ∑ j ∈ Finset.univ.filter
                (fun j : Fin (N + 2) ↦ i0.val ≤ j.val ∧ j.val < (Fin.last (N + 2)).val),
                ‖(algebraMap ℝ 𝕜 (c j.succ) - algebraMap ℝ 𝕜 (c j.castSucc)) • F j.castSucc‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.univ.filter
                (fun j : Fin (N + 2) ↦ i0.val ≤ j.val ∧ j.val < (Fin.last (N + 2)).val),
                (c j.castSucc - c j.succ) * (MP * ‖z‖) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hle : c j.succ ≤ c j.castSucc := hc_anti (Fin.castSucc_le_succ j)
              rw [← map_sub, norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
                abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
              refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hle)
              dsimp only [F]
              rw [finiteChainProj_castSucc]
              split_ifs
              · rw [zero_apply, norm_zero]; positivity
              · exact (ContinuousLinearMap.le_opNorm _ z).trans
                  (mul_le_mul_of_nonneg_right (hMP _) (norm_nonneg z))
          _ = (∑ j ∈ Finset.univ.filter
                (fun j : Fin (N + 2) ↦ i0.val ≤ j.val ∧ j.val < (Fin.last (N + 2)).val),
                (c j.castSucc - c j.succ)) * (MP * ‖z‖) := by rw [← Finset.sum_mul]
          _ = (c i0 - c (Fin.last (N + 2))) * (MP * ‖z‖) := by
              congr 1
              have htel := sum_sub_filter_Ico (fun k ↦ -c k) (Fin.le_last i0)
              simpa only [sub_neg_eq_add, neg_add_eq_sub] using htel
          _ = MP * c i0 * ‖z‖ := by rw [hcl, sub_zero]; ring
          _ ≤ MP * (1 - μ (n + 1)) ^ d * ‖z‖ := by
              have hci0 : 1 - finiteChainNodes lam L N i0 ≤ 1 - μ (n + 1) := by
                have hi0_eq : finiteChainNodes lam L N i0 = 1 - lam (N + 1) + lam (n + 1) :=
                  finiteChainNodes_mid lam L N hN
                rw [hi0_eq]
                dsimp only [μ]
                linarith [monotone_le_lim hmono.monotone hlim (N + 1)]
              have hci0_nonneg : 0 ≤ 1 - finiteChainNodes lam L N i0 :=
                sub_nonneg.mpr (hd_le1 i0)
              have hpow_le : c i0 ≤ (1 - μ (n + 1)) ^ d :=
                pow_le_pow_left₀ hci0_nonneg hci0 d
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le hMP0) (norm_nonneg z)
      have htend_d : Tendsto (fun N ↦ ‖((1 - projPartialSum lam P (N + 1)) ^ d) z‖) atTop
          (𝓝 ‖((1 - T) ^ d) z‖) := by
        have h1 : Tendsto (fun N ↦ (1 - projPartialSum lam P (N + 1)) ^ d) atTop
            (𝓝 ((1 - T) ^ d)) :=
          ((tendsto_const_nhds.sub
            ((tendsto_projPartialSum hmono.monotone hlim hbdd').comp
              (tendsto_add_atTop_nat 1))).pow d)
        exact ((ContinuousLinearMap.apply 𝕜 X z).continuous.continuousAt.tendsto.comp h1).norm
      exact le_of_tendsto htend_d (eventually_atTop.mpr ⟨n + 1, hpart_d⟩)
    -- Uniform operator norm bound on A_R := 1 - S_R
    let A : ContinuousLinearMap.IntervalPartition a b → X →L[𝕜] X :=
      fun R ↦ 1 - ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R
    have hA_bdd : ∃ K : ℝ, ∀ R : ContinuousLinearMap.IntervalPartition a b, ‖A R‖ ≤ K := by
      refine ⟨1 + (|b| + ME * (b - a)), fun R ↦ ?_⟩
      set m : ℕ := R.pts.card - 1
      have hm : R.pts.card = m + 1 :=
        (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨a, R.a_mem⟩)).symm
      set t : Fin (m + 1) ↪o ℝ := R.pts.orderEmbOfFin hm
      have hS_norm : ‖ContinuousLinearMap.riemannStieltjesSum (algebraMap ℝ 𝕜) E R‖ ≤
          |b| + ME * (b - a) := by
        rw [ContinuousLinearMap.riemannStieltjesSum_def]
        change ‖algebraMap ℝ 𝕜 a • E a +
          ∑ j : Fin m, algebraMap ℝ 𝕜 (t j.succ) • (E (t j.succ) - E (t j.castSucc))‖ ≤ _
        rw [hc.eq_zero_left, smul_zero, zero_add,
          ContinuousLinearMap.sum_smul_sub_eq (fun k ↦ algebraMap ℝ 𝕜 (t k)) (fun k ↦ E (t k)),
          R.orderEmbOfFin_zero_eq_a hm, R.orderEmbOfFin_last_eq_b hm, hc.eq_zero_left,
          hc.eq_one_right, smul_zero, sub_zero]
        have h1 : ‖algebraMap ℝ 𝕜 b • (1 : X →L[𝕜] X)‖ ≤ |b| := by
          rw [norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal]
          exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg b)).trans_eq
            (mul_one _)
        have h2 : ‖∑ j : Fin m, (algebraMap ℝ 𝕜 (t j.succ) - algebraMap ℝ 𝕜 (t j.castSucc)) •
            E (t j.castSucc)‖ ≤ ME * (b - a) := by
          calc ‖∑ j : Fin m, (algebraMap ℝ 𝕜 (t j.succ) - algebraMap ℝ 𝕜 (t j.castSucc)) •
                  E (t j.castSucc)‖
              ≤ ∑ j : Fin m, ‖(algebraMap ℝ 𝕜 (t j.succ) - algebraMap ℝ 𝕜 (t j.castSucc)) •
                  E (t j.castSucc)‖ := norm_sum_le _ _
            _ ≤ ∑ j : Fin m, (t j.succ - t j.castSucc) * ME := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hle : t j.castSucc ≤ t j.succ := t.monotone (Fin.castSucc_le_succ j)
                rw [← map_sub, norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
                  abs_of_nonneg (sub_nonneg.mpr hle)]
                exact mul_le_mul_of_nonneg_left (hME _) (sub_nonneg.mpr hle)
            _ = ME * ∑ j : Fin m, (t j.succ - t j.castSucc) := by rw [← Finset.sum_mul, mul_comm]
            _ = ME * (b - a) := by
                congr 1
                have htel := sum_sub_filter_Ico t (Fin.zero_le (Fin.last m))
                have hfil : Finset.univ.filter
                    (fun j : Fin m ↦ (0 : Fin (m + 1)).val ≤ j.val ∧ j.val < (Fin.last m).val) =
                    Finset.univ := by ext j; simp
                rw [hfil, R.orderEmbOfFin_last_eq_b hm, R.orderEmbOfFin_zero_eq_a hm] at htel
                exact htel
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hS_norm)
    obtain ⟨KA, hKA⟩ := hA_bdd
    have hKA0 : 0 ≤ KA :=
      le_trans (norm_nonneg _) (hKA (ContinuousLinearMap.IntervalPartition.twoPoint hc.le))
    have hApow_tend : ∀ d : ℕ, ∀ x : X,
        Tendsto (fun R : ContinuousLinearMap.IntervalPartition a b ↦ ((A R) ^ d) x) atTop
          (𝓝 (((1 - T) ^ d) x)) := by
      intro d
      induction d with
      | zero => intro x; simp [one_apply_eq_self]
      | succ k ih =>
        intro x
        have hA_tend : ∀ y : X, Tendsto (fun R ↦ A R y) atTop (𝓝 ((1 - T) y)) := fun y ↦ by
          simpa [A, sub_apply, one_apply_eq_self] using tendsto_const_nhds.sub (hint_lim y)
        have hstep : ∀ S : X →L[𝕜] X, (S ^ (k + 1)) x = S ((S ^ k) x) := fun S ↦ by
          rw [pow_succ']
          rfl
        simp_rw [hstep]
        exact ContinuousLinearMap.tendsto_comp_apply_of_eventually_norm_le hA_tend ih
          (Eventually.of_forall hKA) x
    -- Now bound ‖Q z‖ using C_{R, d}
    let u : X := Q z
    have hQu : Q u = u := DFunLike.congr_fun (hE.isIdempotentElem ν).eq z
    have hQT_pow : ∀ d : ℕ, ((1 - T) ^ d) u = Q (((1 - T) ^ d) z) := by
      intro d
      induction d with
      | zero => simp [u, one_apply_eq_self]
      | succ k ih =>
        have h1T_comm : ∀ x : X, Q ((1 - T) x) = (1 - T) (Q x) := fun x ↦ by
          simp [sub_apply, one_apply_eq_self, map_sub, hQT]
        have : ((1 - T) ^ (k + 1)) u = (1 - T) (((1 - T) ^ k) u) := by rw [pow_succ']; rfl
        have h2 : ((1 - T) ^ (k + 1)) z = (1 - T) (((1 - T) ^ k) z) := by rw [pow_succ']; rfl
        rw [this, ih, ← h1T_comm, ← h2]
    have hu_bound : ∀ d : ℕ, 0 < d →
        ‖u‖ ≤ (1 + ME) * ‖Q‖ * MP * ‖z‖ * ((1 - μ (n + 1)) / (1 - ν)) ^ d := by
      intro d hd
      have h1ν_pos : 0 < 1 - ν := sub_pos.mpr hν_lt1
      have hR_le : ∀ R : ContinuousLinearMap.IntervalPartition a b, R₀ ≤ R →
          ‖u‖ ≤ (1 + ME) * ((1 - ν) ^ d)⁻¹ * ‖((A R) ^ d) u‖ := by
        intro R hR
        set m : ℕ := R.pts.card - 1
        have hm : R.pts.card = m + 1 :=
          (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨a, R.a_mem⟩)).symm
        set t : Fin (m + 1) ↪o ℝ := R.pts.orderEmbOfFin hm
        let Δ : Fin m → X →L[𝕜] X := fun i ↦ E (t i.succ) - E (t i.castSucc)
        let ψ : Fin (m + 1) → ℝ := fun k ↦ ((1 - min ν (t k)) ^ d)⁻¹
        have h1min_pos : ∀ k, 0 < 1 - min ν (t k) := fun k ↦ by
          linarith [min_le_left ν (t k)]
        have hψ_pos : ∀ k, 0 ≤ ψ k := fun k ↦ inv_nonneg.mpr (pow_nonneg (h1min_pos k).le d)
        have hψ_mono : Monotone ψ := fun i₁ i₂ hle ↦
          inv_anti₀ (pow_pos (h1min_pos i₂) d)
            (pow_le_pow_left₀ (h1min_pos i₂).le
              (sub_le_sub_left (min_le_min_left ν (t.monotone hle)) 1) d)
        let C_op : X →L[𝕜] X := ∑ i : Fin m, algebraMap ℝ 𝕜 (ψ i.succ) • Δ i
        have hC_norm : ‖C_op‖ ≤ (1 + ME) * ((1 - ν) ^ d)⁻¹ := by
          have hle := norm_sum_real_smul_sub_le_of_monotone hψ_mono hψ_pos
            (by rw [R.orderEmbOfFin_zero_eq_a hm]; exact hc.eq_zero_left)
            (by rw [R.orderEmbOfFin_last_eq_b hm]; exact hc.eq_one_right)
            (fun k ↦ hME (t k))
          have hlast_le : ψ (Fin.last m) ≤ ((1 - ν) ^ d)⁻¹ :=
            inv_anti₀ (pow_pos h1ν_pos d)
              (pow_le_pow_left₀ h1ν_pos.le (sub_le_sub_left (min_le_left ν _) 1) d)
          exact hle.trans (mul_le_mul_of_nonneg_left hlast_le (by linarith))
        have hC_inv : C_op (((A R) ^ d) u) = u := by
          have hApow : (A R) ^ d =
              ∑ i : Fin m, algebraMap ℝ 𝕜 ((1 - t i.succ) ^ d) • Δ i := by
            have h1 := ContinuousLinearMap.aeval_riemannStieltjesSum hc.eq_zero_left
              hc.eq_one_right hE.comp_eq_min R (((1 : Polynomial 𝕜) - Polynomial.X) ^ d)
            simpa [A, Δ, map_pow, map_sub, map_one] using h1
          have hcomp : C_op.comp ((A R) ^ d) =
              ∑ i : Fin m, algebraMap ℝ 𝕜 (ψ i.succ * (1 - t i.succ) ^ d) • Δ i := by
            rw [hApow]
            simp only [C_op, finset_sum_comp, comp_finset_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hinner : ∀ k : Fin m,
                (algebraMap ℝ 𝕜 (ψ k.succ) • Δ k).comp
                  (algebraMap ℝ 𝕜 ((1 - t i.succ) ^ d) • Δ i) =
                if k = i then algebraMap ℝ 𝕜 (ψ i.succ * (1 - t i.succ) ^ d) • Δ i else 0 := by
              intro k
              rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
                ← map_mul, ContinuousLinearMap.comp_sub_orderEmbOfFin hE.comp_eq_min t]
              split_ifs with hik
              · subst hik; rfl
              · rw [smul_zero]
            simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hCu : C_op (((A R) ^ d) u) =
              ∑ i : Fin m, algebraMap ℝ 𝕜 (ψ i.succ * (1 - t i.succ) ^ d) • Δ i u := by
            simpa [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
              smul_apply] using DFunLike.congr_fun hcomp u
          rw [hCu]
          have hterm : ∀ i : Fin m,
              algebraMap ℝ 𝕜 (ψ i.succ * (1 - t i.succ) ^ d) • Δ i u = Δ i u := fun i ↦ by
            rcases hsplit_R R hR i with hle_ν | hge_ν
            · have hψi : ψ i.succ = ((1 - t i.succ) ^ d)⁻¹ := by
                dsimp only [ψ]
                rw [min_eq_right hle_ν]
              have hne : (1 - t i.succ) ^ d ≠ 0 := pow_ne_zero d (by linarith)
              rw [hψi, inv_mul_cancel₀ hne, map_one, one_smul]
            · have hΔu : Δ i u = 0 := by
                have h1 : E (t i.succ) u = u := by
                  have hle1 : ν ≤ t i.succ := hge_ν.trans (t.monotone (Fin.castSucc_le_succ i))
                  have := DFunLike.congr_fun (hE.comp_eq_min (t i.succ) ν) u
                  rw [min_eq_right hle1] at this
                  simpa [ContinuousLinearMap.comp_apply, Q, hQu] using this
                have h2 : E (t i.castSucc) u = u := by
                  have := DFunLike.congr_fun (hE.comp_eq_min (t i.castSucc) ν) u
                  rw [min_eq_right hge_ν] at this
                  simpa [ContinuousLinearMap.comp_apply, Q, hQu] using this
                simp [Δ, h1, h2]
              rw [hΔu, smul_zero]
          simp_rw [hterm]
          have hsumΔ : ∑ i : Fin m, Δ i = 1 := by
            have := ContinuousLinearMap.aeval_riemannStieltjesSum hc.eq_zero_left
              hc.eq_one_right hE.comp_eq_min R 1
            simpa [Δ] using this.symm
          simpa [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self] using
            DFunLike.congr_fun hsumΔ u
        calc ‖u‖ = ‖C_op (((A R) ^ d) u)‖ := by rw [hC_inv]
          _ ≤ ‖C_op‖ * ‖((A R) ^ d) u‖ := C_op.le_opNorm _
          _ ≤ (1 + ME) * ((1 - ν) ^ d)⁻¹ * ‖((A R) ^ d) u‖ :=
              mul_le_mul_of_nonneg_right hC_norm (norm_nonneg _)
      have hlim_le : ‖u‖ ≤ (1 + ME) * ((1 - ν) ^ d)⁻¹ * ‖((1 - T) ^ d) u‖ :=
        ge_of_tendsto ((hApow_tend d u).norm.const_mul ((1 + ME) * ((1 - ν) ^ d)⁻¹))
          (eventually_atTop.mpr ⟨R₀, hR_le⟩)
      have hQu_norm : ‖((1 - T) ^ d) u‖ ≤ ‖Q‖ * (MP * (1 - μ (n + 1)) ^ d * ‖z‖) := by
        rw [hQT_pow d]
        exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hpow_T d hd) (norm_nonneg Q))
      calc ‖u‖ ≤ (1 + ME) * ((1 - ν) ^ d)⁻¹ * ‖((1 - T) ^ d) u‖ := hlim_le
        _ ≤ (1 + ME) * ((1 - ν) ^ d)⁻¹ * (‖Q‖ * (MP * (1 - μ (n + 1)) ^ d * ‖z‖)) :=
            mul_le_mul_of_nonneg_left hQu_norm (by positivity)
        _ = (1 + ME) * ‖Q‖ * MP * ‖z‖ * ((1 - μ (n + 1)) / (1 - ν)) ^ d := by
            rw [div_pow, div_eq_mul_inv]; ring
    have hr0 : 0 ≤ (1 - μ (n + 1)) / (1 - ν) :=
      div_nonneg (sub_nonneg.mpr (hμ_lt1 (n + 1)).le) (sub_nonneg.mpr hν_lt1.le)
    have hr1 : (1 - μ (n + 1)) / (1 - ν) < 1 :=
      (div_lt_one (sub_pos.mpr hν_lt1)).mpr (by linarith)
    have ht0 : Tendsto (fun d : ℕ ↦ (1 + ME) * ‖Q‖ * MP * ‖z‖ *
        ((1 - μ (n + 1)) / (1 - ν)) ^ d) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
        ((1 + ME) * ‖Q‖ * MP * ‖z‖)
    exact norm_eq_zero.mp (le_antisymm
      (ge_of_tendsto ht0 (eventually_atTop.mpr ⟨1, fun d hd ↦ hu_bound d (by omega)⟩))
      (norm_nonneg u))
  -- Combine Step 2 and Step 3
  ext x
  have hker : P n (x - P n x) = 0 := by
    have hPP : P n (P n x) = P n x := DFunLike.congr_fun (hP.isIdempotentElem n).eq x
    simp [map_sub, hPP]
  have hQdiff : Q (x - P n x) = 0 := hQker (x - P n x) hker
  rw [map_sub, sub_eq_zero] at hQdiff
  rw [hQdiff, hQP x]

/-- For a strictly increasing convergent real sequence `lam` and a uniformly bounded increasing
sequence of projections `P`, `projSeriesOp lam P` is well-bounded of type (B) if and only if
`P` converges in the strong operator topology to a bounded linear operator `P_lim`. -/
theorem isWellBoundedTypeB_projSeriesOp_iff [CompleteSpace X]
    {lam : ℕ → ℝ} {L : ℝ} (hmono : StrictMono lam) (hlim : Tendsto lam atTop (𝓝 L))
    {P : ℕ → X →L[𝕜] X} (hP : ContinuousLinearMap.IsIncreasingProjSeq P)
    (hbdd : BddAbove (Set.range fun n ↦ ‖P n‖)) :
    (projSeriesOp lam P).IsWellBoundedTypeB ↔
      ∃ P_lim : X →L[𝕜] X, ∀ x : X, Tendsto (fun n ↦ P n x) atTop (𝓝 (P_lim x)) := by
  constructor
  · intro hB
    rw [ContinuousLinearMap.isWellBoundedTypeB_iff] at hB
    obtain ⟨_, E, a, b, hE, hc, hint⟩ := hB
    refine exists_clm_of_forall_exists_tendsto hbdd fun x ↦ ?_
    obtain ⟨y, hy⟩ := hE.exists_tendsto_nhdsWithin_Iio 1 x
    refine ⟨y, ?_⟩
    let ν : ℕ → ℝ := fun n ↦ (1 - L + lam n + (1 - L + lam (n + 1))) / 2
    have hν_tend : Tendsto ν atTop (𝓝[<] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n ↦ 1 - L + lam n) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := 1 - L)).add hlim
        have h2 : Tendsto (fun n ↦ 1 - L + lam (n + 1)) atTop (𝓝 1) :=
          h1.comp (tendsto_add_atTop_nat 1)
        simpa [ν] using (h1.add h2).div_const 2
      · change ν n < 1
        dsimp only [ν]
        linarith [strictMono_lt_lim hmono hlim n, strictMono_lt_lim hmono hlim (n + 1)]
    have hEq : ∀ n, E (ν n) x = P n x := fun n ↦
      DFunLike.congr_fun (spectral_eq_proj_at_midpoint hmono hlim hP hbdd hE hc hint n) x
    simpa only [Function.comp_def, hEq] using hy.comp hν_tend
  · rintro ⟨P_lim, hlimP⟩
    let μ : ℕ → ℝ := fun k ↦ 1 - L + lam k
    have hμ_mono : StrictMono μ := fun i j hij ↦ by dsimp only [μ]; linarith [hmono hij]
    have hμ_lim : Tendsto μ atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := 1 - L)).add hlim
    exact ContinuousLinearMap.isWellBoundedTypeB_of_hasRiemannStieltjesIntegral_id
      (isSpectralFamily_projStepFamily hμ_mono hμ_lim hP hbdd fun x ↦ ⟨P_lim x, hlimP x⟩)
      (isConcentratedOn_projStepFamily hμ_mono hμ_lim P)
      (hasRiemannStieltjesIntegral_projStepFamily hmono hlim hbdd)

/-- Pointwise-limit formulation of the type (B) characterization: `projSeriesOp lam P` is
well-bounded of type (B) if and only if `n ↦ P n x` converges for every `x : X`. -/
theorem isWellBoundedTypeB_projSeriesOp_iff_forall_exists_tendsto [CompleteSpace X]
    {lam : ℕ → ℝ} {L : ℝ} (hmono : StrictMono lam) (hlim : Tendsto lam atTop (𝓝 L))
    {P : ℕ → X →L[𝕜] X} (hP : ContinuousLinearMap.IsIncreasingProjSeq P)
    (hbdd : BddAbove (Set.range fun n ↦ ‖P n‖)) :
    (projSeriesOp lam P).IsWellBoundedTypeB ↔
      ∀ x : X, ∃ y : X, Tendsto (fun n ↦ P n x) atTop (𝓝 y) := by
  rw [isWellBoundedTypeB_projSeriesOp_iff hmono hlim hP hbdd]
  exact ⟨fun ⟨P_lim, h⟩ x ↦ ⟨P_lim x, h x⟩, exists_clm_of_forall_exists_tendsto hbdd⟩

end TypeB

end Papers.arxiv_2208_08633

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Ghosh, Soumen Mondal, "Integration
   of Bicomplex Valued Function along Hyperbolic Curve", arXiv:2207.08354,
   https://arxiv.org/abs/2207.08354v1, DOI: https://doi.org/10.11568/kjm.2023.31.3.323. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08354.RealPartition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Order.Interval.Finite

/-!
# One-Dimensional Complex Riemann–Stieltjes Integration

This module formalizes the classical one-dimensional complex Riemann–Stieltjes integral
`∫_a^b f(t) dγ(t)` for functions `f, γ : ℝ → ℂ` on `[a, b]`, following John B. Conway,
*Functions of One Complex Variable I* (2nd ed., 1978, Chapter IV, §1, Theorem 1.4, Propositions
1.5 and 1.8, and Theorem 1.9). These results serve as the idempotent-component bridge for the
bicomplex Riemann–Stieltjes integral in Chinmay Ghosh and Soumen Mondal, *Integration of Bicomplex
Valued Function along Hyperbolic Curve* (`arXiv:2207.08354v1`).

## Main declarations

* `Papers.arxiv_2207_08354.realStieltjesSum`, `Papers.arxiv_2207_08354.IsValidTag`,
  `Papers.arxiv_2207_08354.HasComplexStieltjesIntegral`,
  `Papers.arxiv_2207_08354.ComplexStieltjesIntegrable`, and
  `Papers.arxiv_2207_08354.complexStieltjesIntegral`: tagged Riemann–Stieltjes sums and the
  `ε`-`δ` mesh-limit integral over `[a, b]` (with degenerate value `0` when `b ≤ a`).
* `Papers.arxiv_2207_08354.complexStieltjesIntegrable_of_continuousOn_boundedVariationOn`:
  existence of the complex Riemann–Stieltjes integral for any continuous integrand against any
  integrator of bounded variation, together with bilinearity, interval additivity, and
  piecewise-`C¹` reduction to `∫ t in a..b, f t * deriv γ t`.

## Source correspondence

* Conway (1978), Chapter IV, §1, Theorem 1.4, Propositions 1.5 and 1.8, Theorem 1.9 (cited in
  `arXiv:2207.08354v1`, §3):
  `complexStieltjesIntegrable_of_continuousOn_boundedVariationOn`,
  `HasComplexStieltjesIntegral.linear_left`, `HasComplexStieltjesIntegral.linear_right`,
  `complexStieltjesIntegral_add_adjacent`, `complexStieltjesIntegral_sum_chain`,
  `complexStieltjesIntegral_eq_intervalIntegral_deriv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08354

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

/-- Tagged Riemann–Stieltjes sum `∑ k, f(τ_k) * (γ(t_{k+1}) - γ(t_k))` over `P` and tags `τ`. -/
@[expose] def realStieltjesSum (f γ : ℝ → ℂ) {a b : ℝ} (P : RealPartition a b)
    (τ : Fin P.n → ℝ) : ℂ :=
  ∑ k : Fin P.n, f (τ k) * (γ (P.pts k.succ) - γ (P.pts k.castSucc))

/-- Unfolding formula for `realStieltjesSum`. -/
theorem realStieltjesSum_def (f γ : ℝ → ℂ) {a b : ℝ} (P : RealPartition a b)
    (τ : Fin P.n → ℝ) :
    realStieltjesSum f γ P τ =
      ∑ k : Fin P.n, f (τ k) * (γ (P.pts k.succ) - γ (P.pts k.castSucc)) := rfl

/-- Validity of a tag tuple `τ` for a partition `P`: `t_k ≤ τ_k ≤ t_{k+1}` for all `k`. -/
def IsValidTag {a b : ℝ} (P : RealPartition a b) (τ : Fin P.n → ℝ) : Prop :=
  ∀ k : Fin P.n, τ k ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ)

/-- Unfolding equivalence for `IsValidTag`. -/
@[simp, grind =]
theorem isValidTag_iff {a b : ℝ} (P : RealPartition a b) (τ : Fin P.n → ℝ) :
    IsValidTag P τ ↔ ∀ k : Fin P.n, τ k ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ) := by
  refine ⟨fun h (k : Fin P.n) ↦ h k, fun h (k : Fin P.n) ↦ h k⟩

/-- Left-endpoint tag `τ_k = t_k` is valid for any partition `P`. -/
theorem isValidTag_castSucc {a b : ℝ} (P : RealPartition a b) :
    IsValidTag P (fun k ↦ P.pts k.castSucc) :=
  fun k ↦ ⟨le_rfl, (P.pts_castSucc_lt_succ k).le⟩

/-- Every valid tag `τ k` belongs to `[a, b]`. -/
theorem IsValidTag.mem_Icc {a b : ℝ} {P : RealPartition a b} {τ : Fin P.n → ℝ}
    (hτ : IsValidTag P τ) (k : Fin P.n) : τ k ∈ Set.Icc a b :=
  ⟨(P.pts_mem_Icc k.castSucc).1.trans (hτ k).1, (hτ k).2.trans (P.pts_mem_Icc k.succ).2⟩

/-- Predicate asserting that `I : ℂ` is the Riemann–Stieltjes integral `∫_a^b f dγ`
(`0` if `b ≤ a`). -/
@[expose] def HasComplexStieltjesIntegral (f γ : ℝ → ℂ) (a b : ℝ) (I : ℂ) : Prop :=
  if a < b then
    ∀ ε > 0, ∃ δ > 0, ∀ (P : RealPartition a b) (τ : Fin P.n → ℝ),
      P.mesh < δ → IsValidTag P τ → ‖I - realStieltjesSum f γ P τ‖ < ε
  else I = 0

/-- Unfolding formula for `HasComplexStieltjesIntegral`. -/
theorem hasComplexStieltjesIntegral_def (f γ : ℝ → ℂ) (a b : ℝ) (I : ℂ) :
    HasComplexStieltjesIntegral f γ a b I =
      if a < b then
        ∀ ε > 0, ∃ δ > 0, ∀ (P : RealPartition a b) (τ : Fin P.n → ℝ),
          P.mesh < δ → IsValidTag P τ → ‖I - realStieltjesSum f γ P τ‖ < ε
      else I = 0 := rfl

/-- Characterization of `HasComplexStieltjesIntegral` when `a < b`. -/
theorem hasComplexStieltjesIntegral_iff_of_lt {f γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) {I : ℂ} :
    HasComplexStieltjesIntegral f γ a b I ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (P : RealPartition a b) (τ : Fin P.n → ℝ),
        P.mesh < δ → IsValidTag P τ → ‖I - realStieltjesSum f γ P τ‖ < ε := by
  simp [HasComplexStieltjesIntegral, hab]

/-- On a degenerate interval `b ≤ a`, `0` is the complex Riemann–Stieltjes integral. -/
theorem hasComplexStieltjesIntegral_of_le (f γ : ℝ → ℂ) {a b : ℝ} (hba : b ≤ a) :
    HasComplexStieltjesIntegral f γ a b 0 := by simp [HasComplexStieltjesIntegral, not_lt.mpr hba]

/-- Characterization of `HasComplexStieltjesIntegral` when `b ≤ a`. -/
theorem hasComplexStieltjesIntegral_iff_of_le {f γ : ℝ → ℂ} {a b : ℝ} (hba : b ≤ a) {I : ℂ} :
    HasComplexStieltjesIntegral f γ a b I ↔ I = 0 := by
  simp [HasComplexStieltjesIntegral, not_lt.mpr hba]

/-- Uniqueness of the complex Riemann–Stieltjes integral. -/
theorem HasComplexStieltjesIntegral.unique {f γ : ℝ → ℂ} {a b : ℝ} {I₁ I₂ : ℂ}
    (h₁ : HasComplexStieltjesIntegral f γ a b I₁)
    (h₂ : HasComplexStieltjesIntegral f γ a b I₂) : I₁ = I₂ := by
  rcases lt_or_ge a b with hab | hba
  · rw [hasComplexStieltjesIntegral_iff_of_lt hab] at h₁ h₂
    by_contra hne
    have hpos : 0 < ‖I₁ - I₂‖ / 2 := half_pos (norm_sub_pos_iff.mpr hne)
    obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ _ hpos
    obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ _ hpos
    obtain ⟨N, hN, hmesh⟩ := RealPartition.exists_uniform_mesh_lt hab (lt_min hδ₁ hδ₂)
    let P := RealPartition.uniform hab N hN
    let τ : Fin P.n → ℝ := fun k ↦ P.pts k.castSucc
    have b₁ := H₁ P τ (lt_of_lt_of_le hmesh (min_le_left _ _)) (isValidTag_castSucc P)
    have b₂ := H₂ P τ (lt_of_lt_of_le hmesh (min_le_right _ _)) (isValidTag_castSucc P)
    have htri : ‖I₁ - I₂‖ ≤ ‖I₁ - realStieltjesSum f γ P τ‖ + ‖I₂ - realStieltjesSum f γ P τ‖ := by
      simpa using norm_sub_le (I₁ - realStieltjesSum f γ P τ) (I₂ - realStieltjesSum f γ P τ)
    linarith
  · rw [hasComplexStieltjesIntegral_iff_of_le hba] at h₁ h₂; rw [h₁, h₂]

/-- Integrability predicate for the complex Riemann–Stieltjes integral on `[a, b]`. -/
@[expose] def ComplexStieltjesIntegrable (f γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∃ I : ℂ, HasComplexStieltjesIntegral f γ a b I

/-- Unfolding formula for `ComplexStieltjesIntegrable`. -/
theorem complexStieltjesIntegrable_def (f γ : ℝ → ℂ) (a b : ℝ) :
    ComplexStieltjesIntegrable f γ a b ↔ ∃ I : ℂ, HasComplexStieltjesIntegral f γ a b I := Iff.rfl

/-- Every pair `(f, γ)` is Riemann–Stieltjes integrable when `b ≤ a`. -/
theorem complexStieltjesIntegrable_of_le (f γ : ℝ → ℂ) {a b : ℝ} (hba : b ≤ a) :
    ComplexStieltjesIntegrable f γ a b := ⟨0, hasComplexStieltjesIntegral_of_le f γ hba⟩

/-- Value of the complex Riemann–Stieltjes integral `∫_a^b f dγ` (`0` if not integrable). -/
@[expose] def complexStieltjesIntegral (f γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  @dite _ (ComplexStieltjesIntegrable f γ a b) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Unfolding formula for `complexStieltjesIntegral`. -/
theorem complexStieltjesIntegral_def (f γ : ℝ → ℂ) (a b : ℝ) :
    complexStieltjesIntegral f γ a b =
      @dite _ (ComplexStieltjesIntegrable f γ a b) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- If `ComplexStieltjesIntegrable f γ a b` holds, `complexStieltjesIntegral` satisfies
`HasComplexStieltjesIntegral`. -/
theorem ComplexStieltjesIntegrable.hasComplexStieltjesIntegral {f γ : ℝ → ℂ} {a b : ℝ}
    (h : ComplexStieltjesIntegrable f γ a b) :
    HasComplexStieltjesIntegral f γ a b (complexStieltjesIntegral f γ a b) := by
  unfold complexStieltjesIntegral; rw [dite_eq_left h]; exact h.choose_spec

/-- If `HasComplexStieltjesIntegral f γ a b I` holds, then
`complexStieltjesIntegral f γ a b = I`. -/
theorem HasComplexStieltjesIntegral.complexStieltjesIntegral_eq {f γ : ℝ → ℂ} {a b : ℝ} {I : ℂ}
    (h : HasComplexStieltjesIntegral f γ a b I) :
    complexStieltjesIntegral f γ a b = I :=
  (ComplexStieltjesIntegrable.hasComplexStieltjesIntegral ⟨I, h⟩).unique h

/-- On a degenerate interval `b ≤ a`, `complexStieltjesIntegral f γ a b = 0`. -/
@[simp]
theorem complexStieltjesIntegral_of_le (f γ : ℝ → ℂ) {a b : ℝ} (hba : b ≤ a) :
    complexStieltjesIntegral f γ a b = 0 :=
  (hasComplexStieltjesIntegral_of_le f γ hba).complexStieltjesIntegral_eq

private theorem norm_realStieltjesSum_sub_of_subset (f γ : ℝ → ℂ) {a b η : ℝ}
    {P Q : RealPartition a b} (hsub : P.support ⊆ Q.support)
    {τ : Fin P.n → ℝ} (hτ : IsValidTag P τ) {σ : Fin Q.n → ℝ} (hσ : IsValidTag Q σ)
    (hosc : ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, |t' - t| ≤ P.mesh → ‖f t' - f t‖ ≤ η) :
    ‖realStieltjesSum f γ Q σ - realStieltjesSum f γ P τ‖ ≤ η * realPartVar γ Q := by
  have hQ_split := RealPartition.sum_fin_split_of_subset hsub
    (fun j : Fin Q.n ↦ f (σ j) * (γ (Q.pts j.succ) - γ (Q.pts j.castSucc)))
  have hP_split : realStieltjesSum f γ P τ =
      ∑ k : Fin P.n, ∑ m ∈ Finset.Ico (RealPartition.embedIdx hsub k.castSucc).1
          (RealPartition.embedIdx hsub k.succ).1,
        if hm : m < Q.n then f (τ k) *
          (γ (Q.pts (⟨m, hm⟩ : Fin Q.n).succ) - γ (Q.pts (⟨m, hm⟩ : Fin Q.n).castSucc)) else 0 := by
    rw [realStieltjesSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← RealPartition.sum_Ico_sub_embedIdx hsub γ k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp
  have hvar_split : η * realPartVar γ Q =
      ∑ k : Fin P.n, ∑ m ∈ Finset.Ico (RealPartition.embedIdx hsub k.castSucc).1
          (RealPartition.embedIdx hsub k.succ).1,
        if hm : m < Q.n then η *
          ‖γ (Q.pts (⟨m, hm⟩ : Fin Q.n).succ) - γ (Q.pts (⟨m, hm⟩ : Fin Q.n).castSucc)‖ else 0 := by
    rw [realPartVar_def, RealPartition.sum_fin_split_of_subset hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp
  rw [realStieltjesSum_def, hQ_split, hP_split, ← Finset.sum_sub_distrib, hvar_split]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm_mem ↦ ?_)
  rcases Finset.mem_Ico.mp hm_mem with ⟨hm_lo, hm_hi⟩
  have hmQ : m < Q.n := lt_of_lt_of_le hm_hi
    (Nat.le_of_lt_succ (RealPartition.embedIdx hsub k.succ).2)
  rw [dite_eq_left hmQ, dite_eq_left hmQ, dite_eq_left hmQ, ← sub_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply hosc (τ k) (hτ.mem_Icc k) (σ ⟨m, hmQ⟩) (hσ.mem_Icc ⟨m, hmQ⟩)
  have hlo : P.pts k.castSucc ≤ Q.pts (⟨m, hmQ⟩ : Fin Q.n).castSucc := by
    rw [← RealPartition.pts_embedIdx hsub k.castSucc]
    exact Q.strictMono.monotone (Fin.mk_le_of_le_val hm_lo)
  have hhi : Q.pts (⟨m, hmQ⟩ : Fin Q.n).succ ≤ P.pts k.succ := by
    rw [← RealPartition.pts_embedIdx hsub k.succ]
    exact Q.strictMono.monotone (Fin.mk_le_of_le_val (Nat.succ_le_of_lt hm_hi))
  rw [abs_le]
  exact ⟨by linarith [(hτ k).1, (hτ k).2, (hσ ⟨m, hmQ⟩).1, (hσ ⟨m, hmQ⟩).2, P.sub_pts_le_mesh k],
    by linarith [(hτ k).1, (hτ k).2, (hσ ⟨m, hmQ⟩).1, (hσ ⟨m, hmQ⟩).2, P.sub_pts_le_mesh k]⟩

/-- Every continuous function `f : ℝ → ℂ` on `[a, b]` is Riemann–Stieltjes integrable on `[a, b]`
with respect to any `γ : ℝ → ℂ` of bounded variation on `[a, b]`. -/
theorem complexStieltjesIntegrable_of_continuousOn_boundedVariationOn {f γ : ℝ → ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hγ : BoundedVariationOn γ (Set.Icc a b)) :
    ComplexStieltjesIntegrable f γ a b := by
  rcases lt_or_ge a b with hab | hba
  · have huc : UniformContinuousOn f (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf
    let V : ℝ := (eVariationOn γ (Set.Icc a b)).toReal
    have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
    have hcauchy_mesh : ∀ ε > 0, ∃ δ > 0,
        ∀ (P₁ P₂ : RealPartition a b) (τ₁ : Fin P₁.n → ℝ) (τ₂ : Fin P₂.n → ℝ),
          P₁.mesh < δ → P₂.mesh < δ → IsValidTag P₁ τ₁ → IsValidTag P₂ τ₂ →
            ‖realStieltjesSum f γ P₁ τ₁ - realStieltjesSum f γ P₂ τ₂‖ < ε := by
      intro ε hε
      have hη : 0 < ε / (2 * (V + 1)) := div_pos hε (by linarith)
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (V + 1))) hη
      refine ⟨δ, hδ, fun P₁ P₂ τ₁ τ₂ hP₁ hP₂ hτ₁ hτ₂ ↦ ?_⟩
      let Q := P₁.union P₂
      let σ : Fin Q.n → ℝ := fun j ↦ Q.pts j.castSucc
      have hb₁ := norm_realStieltjesSum_sub_of_subset f γ (P₁.subset_support_union_left P₂)
        hτ₁ (isValidTag_castSucc Q) fun t ht t' ht' hle ↦ le_of_lt (by
          simpa [dist_eq_norm] using hδ_uc t' ht' t ht (by rw [Real.dist_eq]; linarith))
      have hb₂ := norm_realStieltjesSum_sub_of_subset f γ (P₁.subset_support_union_right P₂)
        hτ₂ (isValidTag_castSucc Q) fun t ht t' ht' hle ↦ le_of_lt (by
          simpa [dist_eq_norm] using hδ_uc t' ht' t ht (by rw [Real.dist_eq]; linarith))
      have hprod : ε / (2 * (V + 1)) * realPartVar γ Q < ε / 2 := by
        have hltV : realPartVar γ Q < V + 1 := by
          linarith [realPartVar_le_toReal_eVariationOn hγ Q]
        calc
          ε / (2 * (V + 1)) * realPartVar γ Q < ε / (2 * (V + 1)) * (V + 1) :=
            mul_lt_mul_of_pos_left hltV hη
          _ = ε / 2 := by field_simp
      calc
        ‖realStieltjesSum f γ P₁ τ₁ - realStieltjesSum f γ P₂ τ₂‖ =
            ‖(realStieltjesSum f γ Q σ - realStieltjesSum f γ P₂ τ₂) -
              (realStieltjesSum f γ Q σ - realStieltjesSum f γ P₁ τ₁)‖ := by ring_nf
        _ ≤ ‖realStieltjesSum f γ Q σ - realStieltjesSum f γ P₂ τ₂‖ +
              ‖realStieltjesSum f γ Q σ - realStieltjesSum f γ P₁ τ₁‖ := norm_sub_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hb₂ hprod) (lt_of_le_of_lt hb₁ hprod)
        _ = ε := add_halves ε
    let seq : ℕ → ℂ := fun m ↦
      let U := RealPartition.uniform hab (m + 1) (Nat.succ_pos m)
      realStieltjesSum f γ U (fun k ↦ U.pts k.castSucc)
    have hunif_le : ∀ {N m : ℕ} (hN : 1 ≤ N) (hm : N ≤ m + 1),
        (RealPartition.uniform hab (m + 1) (Nat.succ_pos m)).mesh ≤
          (RealPartition.uniform hab N hN).mesh := fun {N m} hN hm ↦ by
      rw [RealPartition.mesh_uniform, RealPartition.mesh_uniform]
      exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le
        (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm)
    have hseq_cauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨δ, hδ, H⟩ := hcauchy_mesh ε hε
      obtain ⟨N, hN, hmeshN⟩ := RealPartition.exists_uniform_mesh_lt hab hδ
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      rw [dist_eq_norm]
      exact H _ _ _ _ ((hunif_le hN (by omega)).trans_lt hmeshN)
        ((hunif_le hN (by omega)).trans_lt hmeshN)
        (isValidTag_castSucc _) (isValidTag_castSucc _)
    obtain ⟨I, hI_lim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
    refine ⟨I, (hasComplexStieltjesIntegral_iff_of_lt hab).mpr fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, H⟩ := hcauchy_mesh (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hI_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂, hmesh₂⟩ := RealPartition.exists_uniform_mesh_lt hab hδ
    let M := max N₁ N₂
    have hM_lim : ‖I - seq M‖ < ε / 2 := by
      simpa [dist_comm, dist_eq_norm] using hN₁ M (le_max_left N₁ N₂)
    let UM := RealPartition.uniform hab (M + 1) (Nat.succ_pos M)
    have hUM_mesh : UM.mesh < δ :=
      (hunif_le hN₂ ((le_max_right N₁ N₂).trans (Nat.le_succ M))).trans_lt hmesh₂
    refine ⟨δ, hδ, fun P τ hP hτ ↦ ?_⟩
    have hdiff := H UM P _ τ hUM_mesh hP (isValidTag_castSucc UM) hτ
    calc
      ‖I - realStieltjesSum f γ P τ‖ =
          ‖(I - seq M) + (seq M - realStieltjesSum f γ P τ)‖ := by ring_nf
      _ ≤ ‖I - seq M‖ + ‖seq M - realStieltjesSum f γ P τ‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hM_lim hdiff
      _ = ε := add_halves ε
  · exact complexStieltjesIntegrable_of_le f γ hba

/-- If `f` is continuous on `[a, b]` and `γ` has bounded variation on `[a, b]`, then
`complexStieltjesIntegral f γ a b` satisfies `HasComplexStieltjesIntegral`. -/
theorem hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn {f γ : ℝ → ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hγ : BoundedVariationOn γ (Set.Icc a b)) :
    HasComplexStieltjesIntegral f γ a b (complexStieltjesIntegral f γ a b) :=
  (complexStieltjesIntegrable_of_continuousOn_boundedVariationOn hf hγ).hasComplexStieltjesIntegral

private theorem linear_bound {c I S : ℂ} {ε : ℝ}
    (hb : ‖I - S‖ < ε / (2 * (‖c‖ + 1))) : ‖c‖ * ‖I - S‖ < ε / 2 :=
  (mul_le_mul_of_nonneg_right (by linarith : ‖c‖ ≤ ‖c‖ + 1) (norm_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left hb (by positivity)).trans_eq (by field_simp))

/-- Linearity of `HasComplexStieltjesIntegral` in the integrand `f`. -/
theorem HasComplexStieltjesIntegral.linear_left {f g γ : ℝ → ℂ} {a b : ℝ} {I₁ I₂ : ℂ}
    (hf : HasComplexStieltjesIntegral f γ a b I₁)
    (hg : HasComplexStieltjesIntegral g γ a b I₂) (c₁ c₂ : ℂ) :
    HasComplexStieltjesIntegral (fun t ↦ c₁ * f t + c₂ * g t) γ a b (c₁ * I₁ + c₂ * I₂) := by
  rcases lt_or_ge a b with hab | hba
  · rw [hasComplexStieltjesIntegral_iff_of_lt hab] at hf hg ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, H₁⟩ := hf (ε / (2 * (‖c₁‖ + 1))) (div_pos hε (by positivity))
    obtain ⟨δ₂, hδ₂, H₂⟩ := hg (ε / (2 * (‖c₂‖ + 1))) (div_pos hε (by positivity))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P τ hP hτ ↦ ?_⟩
    have hsum : realStieltjesSum (fun t ↦ c₁ * f t + c₂ * g t) γ P τ =
        c₁ * realStieltjesSum f γ P τ + c₂ * realStieltjesSum g γ P τ := by
      simp only [realStieltjesSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hc₁ := linear_bound (c := c₁) (H₁ P τ (lt_of_lt_of_le hP (min_le_left _ _)) hτ)
    have hc₂ := linear_bound (c := c₂) (H₂ P τ (lt_of_lt_of_le hP (min_le_right _ _)) hτ)
    rw [hsum]
    calc
      ‖c₁ * I₁ + c₂ * I₂ - (c₁ * realStieltjesSum f γ P τ + c₂ * realStieltjesSum g γ P τ)‖ =
          ‖c₁ * (I₁ - realStieltjesSum f γ P τ) + c₂ * (I₂ - realStieltjesSum g γ P τ)‖ := by
        ring_nf
      _ ≤ ‖c₁‖ * ‖I₁ - realStieltjesSum f γ P τ‖ + ‖c₂‖ * ‖I₂ - realStieltjesSum g γ P τ‖ := by
        simpa [norm_mul] using norm_add_le
          (c₁ * (I₁ - realStieltjesSum f γ P τ)) (c₂ * (I₂ - realStieltjesSum g γ P τ))
      _ < ε := (add_lt_add hc₁ hc₂).trans_eq (add_halves ε)
  · rw [hasComplexStieltjesIntegral_iff_of_le hba] at hf hg ⊢; simp [hf, hg]

/-- Linearity of `complexStieltjesIntegral` in the integrand `f`. -/
theorem complexStieltjesIntegral_linear_left {f g γ : ℝ → ℂ} {a b : ℝ}
    (hf : ComplexStieltjesIntegrable f γ a b) (hg : ComplexStieltjesIntegrable g γ a b)
    (c₁ c₂ : ℂ) :
    complexStieltjesIntegral (fun t ↦ c₁ * f t + c₂ * g t) γ a b =
      c₁ * complexStieltjesIntegral f γ a b + c₂ * complexStieltjesIntegral g γ a b :=
  (hf.hasComplexStieltjesIntegral.linear_left hg.hasComplexStieltjesIntegral c₁ c₂
    ).complexStieltjesIntegral_eq

/-- Linearity of `HasComplexStieltjesIntegral` in the integrator `γ`. -/
theorem HasComplexStieltjesIntegral.linear_right {f γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} {I₁ I₂ : ℂ}
    (h₁ : HasComplexStieltjesIntegral f γ₁ a b I₁)
    (h₂ : HasComplexStieltjesIntegral f γ₂ a b I₂) (c₁ c₂ : ℂ) :
    HasComplexStieltjesIntegral f (fun t ↦ c₁ * γ₁ t + c₂ * γ₂ t) a b (c₁ * I₁ + c₂ * I₂) := by
  rcases lt_or_ge a b with hab | hba
  · rw [hasComplexStieltjesIntegral_iff_of_lt hab] at h₁ h₂ ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ (ε / (2 * (‖c₁‖ + 1))) (div_pos hε (by positivity))
    obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ (ε / (2 * (‖c₂‖ + 1))) (div_pos hε (by positivity))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P τ hP hτ ↦ ?_⟩
    have hsum : realStieltjesSum f (fun t ↦ c₁ * γ₁ t + c₂ * γ₂ t) P τ =
        c₁ * realStieltjesSum f γ₁ P τ + c₂ * realStieltjesSum f γ₂ P τ := by
      simp only [realStieltjesSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hc₁ := linear_bound (c := c₁) (H₁ P τ (lt_of_lt_of_le hP (min_le_left _ _)) hτ)
    have hc₂ := linear_bound (c := c₂) (H₂ P τ (lt_of_lt_of_le hP (min_le_right _ _)) hτ)
    rw [hsum]
    calc
      ‖c₁ * I₁ + c₂ * I₂ - (c₁ * realStieltjesSum f γ₁ P τ + c₂ * realStieltjesSum f γ₂ P τ)‖ =
          ‖c₁ * (I₁ - realStieltjesSum f γ₁ P τ) + c₂ * (I₂ - realStieltjesSum f γ₂ P τ)‖ := by
        ring_nf
      _ ≤ ‖c₁‖ * ‖I₁ - realStieltjesSum f γ₁ P τ‖ + ‖c₂‖ * ‖I₂ - realStieltjesSum f γ₂ P τ‖ := by
        simpa [norm_mul] using norm_add_le
          (c₁ * (I₁ - realStieltjesSum f γ₁ P τ)) (c₂ * (I₂ - realStieltjesSum f γ₂ P τ))
      _ < ε := (add_lt_add hc₁ hc₂).trans_eq (add_halves ε)
  · rw [hasComplexStieltjesIntegral_iff_of_le hba] at h₁ h₂ ⊢; simp [h₁, h₂]

/-- Linearity of `complexStieltjesIntegral` in the integrator `γ`. -/
theorem complexStieltjesIntegral_linear_right {f γ₁ γ₂ : ℝ → ℂ} {a b : ℝ}
    (h₁ : ComplexStieltjesIntegrable f γ₁ a b) (h₂ : ComplexStieltjesIntegrable f γ₂ a b)
    (c₁ c₂ : ℂ) :
    complexStieltjesIntegral f (fun t ↦ c₁ * γ₁ t + c₂ * γ₂ t) a b =
      c₁ * complexStieltjesIntegral f γ₁ a b + c₂ * complexStieltjesIntegral f γ₂ a b :=
  (h₁.hasComplexStieltjesIntegral.linear_right h₂.hasComplexStieltjesIntegral c₁ c₂
    ).complexStieltjesIntegral_eq

private def concatPartition {a c b : ℝ} (P₁ : RealPartition a c) (P₂ : RealPartition c b) :
    RealPartition a b where
  n := P₁.n + P₂.n
  hn := by have := P₁.hn; omega
  pts i := if hi : i.1 ≤ P₁.n then P₁.pts ⟨i.1, Nat.lt_succ_of_le hi⟩
           else P₂.pts ⟨i.1 - P₁.n, by omega⟩
  pts_zero := by simp [P₁.pts_zero]
  pts_last := by
    have hnot : ¬ (P₁.n + P₂.n ≤ P₁.n) := by have := P₂.hn; omega
    simp only [Fin.last, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact P₂.pts_last
  strictMono i j hij := by
    change i.1 < j.1 at hij
    by_cases h1 : j.1 ≤ P₁.n
    · have hi1 : i.1 ≤ P₁.n := le_of_lt (lt_of_lt_of_le hij h1)
      simp only [hi1, h1, ↓reduceDIte]; exact P₁.strictMono (by change i.1 < j.1; exact hij)
    · push Not at h1
      by_cases hi1 : i.1 ≤ P₁.n
      · simp only [hi1, not_le.mpr h1, ↓reduceDIte]
        calc
          P₁.pts ⟨i.1, Nat.lt_succ_of_le hi1⟩ ≤ P₁.pts (Fin.last P₁.n) :=
            P₁.strictMono.monotone (Fin.le_last _)
          _ = P₂.pts 0 := P₁.pts_last.trans P₂.pts_zero.symm
          _ < P₂.pts ⟨j.1 - P₁.n, by omega⟩ :=
            P₂.strictMono (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by dsimp; omega)))
      · simp only [hi1, not_le.mpr h1, ↓reduceDIte]
        exact P₂.strictMono (by change i.1 - P₁.n < j.1 - P₁.n; omega)

private theorem concatPartition_pts_castAdd_castSucc {a c b : ℝ}
    (P₁ : RealPartition a c) (P₂ : RealPartition c b) (k : Fin P₁.n) :
    (concatPartition P₁ P₂).pts (Fin.castAdd P₂.n k).castSucc = P₁.pts k.castSucc :=
  (dite_eq_left (le_of_lt k.2)).trans (congrArg P₁.pts (Fin.ext rfl))

private theorem concatPartition_pts_castAdd_succ {a c b : ℝ}
    (P₁ : RealPartition a c) (P₂ : RealPartition c b) (k : Fin P₁.n) :
    (concatPartition P₁ P₂).pts (Fin.castAdd P₂.n k).succ = P₁.pts k.succ :=
  (dite_eq_left k.2).trans (congrArg P₁.pts (Fin.ext rfl))

private theorem concatPartition_pts_natAdd_castSucc {a c b : ℝ}
    (P₁ : RealPartition a c) (P₂ : RealPartition c b) (j : Fin P₂.n) :
    (concatPartition P₁ P₂).pts (Fin.natAdd P₁.n j).castSucc = P₂.pts j.castSucc := by
  change (if hi : P₁.n + j.1 ≤ P₁.n then P₁.pts ⟨P₁.n + j.1, Nat.lt_succ_of_le hi⟩
    else P₂.pts ⟨P₁.n + j.1 - P₁.n, _⟩) = P₂.pts j.castSucc
  rcases eq_or_ne j.1 0 with hj0 | hj0
  · have hle : P₁.n + j.1 ≤ P₁.n := by omega
    rw [dite_eq_left hle]
    have hl : (⟨P₁.n + j.1, Nat.lt_succ_of_le hle⟩ : Fin (P₁.n + 1)) = Fin.last P₁.n :=
      Fin.ext (by dsimp; omega)
    have hz : j.castSucc = 0 := Fin.ext hj0
    rw [hl, hz, P₁.pts_last, P₂.pts_zero]
  · have hnot : ¬ (P₁.n + j.1 ≤ P₁.n) := by omega
    rw [dite_eq_right hnot]; exact congrArg P₂.pts (Fin.ext (by dsimp; omega))

private theorem concatPartition_pts_natAdd_succ {a c b : ℝ}
    (P₁ : RealPartition a c) (P₂ : RealPartition c b) (j : Fin P₂.n) :
    (concatPartition P₁ P₂).pts (Fin.natAdd P₁.n j).succ = P₂.pts j.succ := by
  change (if hi : P₁.n + j.1 + 1 ≤ P₁.n then P₁.pts ⟨P₁.n + j.1 + 1, Nat.lt_succ_of_le hi⟩
    else P₂.pts ⟨P₁.n + j.1 + 1 - P₁.n, _⟩) = P₂.pts j.succ
  have hnot : ¬ (P₁.n + j.1 + 1 ≤ P₁.n) := by omega
  rw [dite_eq_right hnot]; exact congrArg P₂.pts (Fin.ext (by dsimp; omega))

private theorem concatPartition_mesh_le {a c b δ : ℝ}
    (P₁ : RealPartition a c) (P₂ : RealPartition c b)
    (h₁ : P₁.mesh ≤ δ) (h₂ : P₂.mesh ≤ δ) :
    (concatPartition P₁ P₂).mesh ≤ δ := by
  rw [RealPartition.mesh_le_iff]
  change ∀ k : Fin (P₁.n + P₂.n),
    (concatPartition P₁ P₂).pts k.succ - (concatPartition P₁ P₂).pts k.castSucc ≤ δ
  intro k
  by_cases hk : k.1 < P₁.n
  · have hkeq : k = Fin.castAdd P₂.n ⟨k.1, hk⟩ := Fin.ext rfl
    rw [hkeq, concatPartition_pts_castAdd_castSucc, concatPartition_pts_castAdd_succ]
    exact (P₁.sub_pts_le_mesh ⟨k.1, hk⟩).trans h₁
  · push Not at hk
    have hm : k.1 - P₁.n < P₂.n := by omega
    have hkeq : k = Fin.natAdd P₁.n ⟨k.1 - P₁.n, hm⟩ := Fin.ext (by dsimp; omega)
    rw [hkeq, concatPartition_pts_natAdd_castSucc, concatPartition_pts_natAdd_succ]
    exact (P₂.sub_pts_le_mesh ⟨k.1 - P₁.n, hm⟩).trans h₂

private theorem realStieltjesSum_concatPartition_castSucc (f γ : ℝ → ℂ) {a c b : ℝ}
    (P₁ : RealPartition a c) (P₂ : RealPartition c b) :
    realStieltjesSum f γ (concatPartition P₁ P₂) (fun k ↦ (concatPartition P₁ P₂).pts k.castSucc) =
      realStieltjesSum f γ P₁ (fun k ↦ P₁.pts k.castSucc) +
        realStieltjesSum f γ P₂ (fun k ↦ P₂.pts k.castSucc) := by
  change (∑ k : Fin (P₁.n + P₂.n),
    f ((concatPartition P₁ P₂).pts k.castSucc) *
      (γ ((concatPartition P₁ P₂).pts k.succ) - γ ((concatPartition P₁ P₂).pts k.castSucc))) = _
  rw [Fin.sum_univ_add, realStieltjesSum_def, realStieltjesSum_def]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [concatPartition_pts_castAdd_castSucc, concatPartition_pts_castAdd_succ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [concatPartition_pts_natAdd_castSucc, concatPartition_pts_natAdd_succ]

/-- Interval additivity of the complex Riemann–Stieltjes integral on adjacent subintervals
`[a, c]` and `[c, b]` (`a ≤ c ≤ b`). -/
theorem complexStieltjesIntegral_add_adjacent {f γ : ℝ → ℂ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hγ : BoundedVariationOn γ (Set.Icc a b)) :
    complexStieltjesIntegral f γ a b =
      complexStieltjesIntegral f γ a c + complexStieltjesIntegral f γ c b := by
  rcases eq_or_lt_of_le hac with rfl | hac_lt
  · rw [complexStieltjesIntegral_of_le f γ le_rfl, zero_add]
  rcases eq_or_lt_of_le hcb with rfl | hcb_lt
  · rw [complexStieltjesIntegral_of_le f γ le_rfl, add_zero]
  have hab_lt : a < b := hac_lt.trans hcb_lt
  have H := (hasComplexStieltjesIntegral_iff_of_lt hab_lt).mp
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hf hγ)
  have H₁ := (hasComplexStieltjesIntegral_iff_of_lt hac_lt).mp
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn
      (hf.mono (Set.Icc_subset_Icc_right hcb)) (hγ.mono (Set.Icc_subset_Icc_right hcb)))
  have H₂ := (hasComplexStieltjesIntegral_iff_of_lt hcb_lt).mp
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn
      (hf.mono (Set.Icc_subset_Icc_left hac)) (hγ.mono (Set.Icc_subset_Icc_left hac)))
  by_contra hne
  let D := complexStieltjesIntegral f γ a b -
    (complexStieltjesIntegral f γ a c + complexStieltjesIntegral f γ c b)
  have hD : 0 < ‖D‖ / 3 := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨δ₀, hδ₀, B₀⟩ := H _ hD
  obtain ⟨δ₁, hδ₁, B₁⟩ := H₁ _ hD
  obtain ⟨δ₂, hδ₂, B₂⟩ := H₂ _ hD
  let δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  obtain ⟨N₁, hN₁, hm₁⟩ := RealPartition.exists_uniform_mesh_lt hac_lt (half_pos hδ)
  obtain ⟨N₂, hN₂, hm₂⟩ := RealPartition.exists_uniform_mesh_lt hcb_lt (half_pos hδ)
  let P₁ := RealPartition.uniform hac_lt N₁ hN₁
  let P₂ := RealPartition.uniform hcb_lt N₂ hN₂
  let P := concatPartition P₁ P₂
  have hP_mesh : P.mesh < δ := by
    linarith [concatPartition_mesh_le P₁ P₂ hm₁.le hm₂.le]
  have b₀ := B₀ P _ (lt_of_lt_of_le hP_mesh (min_le_left _ _)) (isValidTag_castSucc P)
  have b₁ := B₁ P₁ _ (lt_of_lt_of_le (by linarith : P₁.mesh < δ)
    ((min_le_right _ _).trans (min_le_left _ _))) (isValidTag_castSucc P₁)
  have b₂ := B₂ P₂ _ (lt_of_lt_of_le (by linarith : P₂.mesh < δ)
    ((min_le_right _ _).trans (min_le_right _ _))) (isValidTag_castSucc P₂)
  have hsplit := realStieltjesSum_concatPartition_castSucc f γ P₁ P₂
  let E₀ := complexStieltjesIntegral f γ a b - realStieltjesSum f γ P (fun k ↦ P.pts k.castSucc)
  let E₁ := complexStieltjesIntegral f γ a c - realStieltjesSum f γ P₁ (fun k ↦ P₁.pts k.castSucc)
  let E₂ := complexStieltjesIntegral f γ c b - realStieltjesSum f γ P₂ (fun k ↦ P₂.pts k.castSucc)
  have heqD : D = (E₀ - E₁) - E₂ := by dsimp [D, E₀, E₁, E₂, P]; rw [hsplit]; ring
  have htri : ‖D‖ ≤ ‖E₀‖ + ‖E₁‖ + ‖E₂‖ := by
    rw [heqD]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

/-- Chain additivity of `complexStieltjesIntegral` along any monotone sequence
`a = t₀ ≤ t₁ ≤ ⋯ ≤ tₙ = b`. -/
theorem complexStieltjesIntegral_sum_chain {f γ : ℝ → ℂ} {a b : ℝ} {n : ℕ}
    (t : Fin (n + 1) → ℝ) (ht : Monotone t) (ht0 : t 0 = a) (htn : t (Fin.last n) = b)
    (hf : ContinuousOn f (Set.Icc a b)) (hγ : BoundedVariationOn γ (Set.Icc a b)) :
    complexStieltjesIntegral f γ a b =
      ∑ k : Fin n, complexStieltjesIntegral f γ (t k.castSucc) (t k.succ) := by
  induction n generalizing b with
  | zero =>
    have hab : a = b := ht0.symm.trans htn
    subst hab; simp
  | succ m ih =>
    let t' : Fin (m + 1) → ℝ := fun i ↦ t i.castSucc
    have ht' : Monotone t' := fun _ _ hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    let c := t (Fin.castSucc (Fin.last m))
    have hac : a ≤ c := ht0 ▸ ht (Fin.zero_le _)
    have hcb : c ≤ b := htn ▸ ht (Fin.le_last _)
    rw [complexStieltjesIntegral_add_adjacent hac hcb hf hγ,
      ih t' ht' ht0 rfl (hf.mono (Set.Icc_subset_Icc_right hcb))
        (hγ.mono (Set.Icc_subset_Icc_right hcb)), Fin.sum_univ_castSucc]
    congr 1
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hsucc, htn]

private theorem complexStieltjesIntegral_eq_intervalIntegral_of_contDiffOn
    {f γ : ℝ → ℂ} {c d : ℝ} (hcd : c < d)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc c d)) (hf : ContinuousOn f (Set.Icc c d)) :
    complexStieltjesIntegral f γ c d = ∫ t in c..d, f t * deriv γ t := by
  have hγ_pw : TauCeti.IsPiecewiseC1On γ c d :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by simpa only [Set.uIcc_of_le hcd.le] using hγ)
  obtain ⟨S, hS_count, hS_diff⟩ := hγ_pw.exists_countable_differentiableAt
  have hγ_ac : AbsolutelyContinuousOnInterval γ c d :=
    hγ_pw.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hS_count
      (fun t ht ↦ (hS_diff t ht).hasDerivAt) hγ_pw.intervalIntegrable_deriv
  have hderiv_int : IntervalIntegrable (deriv γ) volume c d := hγ_pw.intervalIntegrable_deriv
  have hf_prod_int : IntervalIntegrable (fun t ↦ f t * deriv γ t) volume c d :=
    hderiv_int.continuousOn_mul (by simpa only [Set.uIcc_of_le hcd.le] using hf)
  obtain ⟨M, hM_pos, hM_le⟩ := hγ_pw.isBounded_image_deriv.exists_pos_norm_le
  have hM_bound : ∀ t ∈ Set.Icc c d, ‖deriv γ t‖ ≤ M := fun t ht ↦
    hM_le _ (Set.uIcc_of_le hcd.le ▸ ⟨t, ht, rfl⟩)
  have huc : UniformContinuousOn f (Set.Icc c d) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  suffices HasComplexStieltjesIntegral f γ c d (∫ t in c..d, f t * deriv γ t) from
    this.complexStieltjesIntegral_eq
  rw [hasComplexStieltjesIntegral_iff_of_lt hcd]
  intro ε hε
  have hη : 0 < ε / (2 * M * (d - c)) := div_pos hε (by nlinarith [sub_pos.mpr hcd])
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * M * (d - c))) hη
  refine ⟨δ, hδ, fun P τ hP hτ ↦ ?_⟩
  let u : ℕ → ℝ := fun m ↦ if hm : m < P.n + 1 then P.pts ⟨m, hm⟩ else d
  have hu_sub : ∀ m < P.n, Set.uIcc (u m) (u (m + 1)) ⊆ Set.uIcc c d := fun m hm ↦ by
    have e0 : u m = P.pts (⟨m, hm⟩ : Fin P.n).castSucc :=
      (dite_eq_left (Nat.lt_succ_of_lt hm)).trans (congrArg P.pts (Fin.ext rfl))
    have e1 : u (m + 1) = P.pts (⟨m, hm⟩ : Fin P.n).succ := dite_eq_left (Nat.succ_lt_succ hm)
    rw [e0, e1, Set.uIcc_of_le (P.pts_castSucc_lt_succ ⟨m, hm⟩).le, Set.uIcc_of_le hcd.le]
    exact Set.Icc_subset_Icc (P.pts_mem_Icc _).1 (P.pts_mem_Icc _).2
  have hint_split : ∫ t in c..d, f t * deriv γ t =
      ∑ k : Fin P.n, ∫ t in P.pts k.castSucc..P.pts k.succ, f t * deriv γ t := by
    have h0 : u 0 = c := (dite_eq_left (Nat.succ_pos P.n)).trans P.pts_zero
    have hn : u P.n = d := (dite_eq_left (Nat.lt_succ_self P.n)).trans P.pts_last
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t ↦ f t * deriv γ t) (μ := volume) (a := u) (n := P.n)
      (fun m hm ↦ hf_prod_int.mono_set (hu_sub m hm))
    rw [h0, hn] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have e0 : u k.1 = P.pts k.castSucc :=
      (dite_eq_left (Nat.lt_succ_of_lt k.2)).trans (congrArg P.pts (Fin.ext rfl))
    have e1 : u (k.1 + 1) = P.pts k.succ := dite_eq_left (Nat.succ_lt_succ k.2)
    rw [e0, e1]
  have hsum_eq : realStieltjesSum f γ P τ =
      ∑ k : Fin P.n, ∫ t in P.pts k.castSucc..P.pts k.succ, f (τ k) * deriv γ t := by
    rw [realStieltjesSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub_k : Set.uIcc (P.pts k.castSucc) (P.pts k.succ) ⊆ Set.uIcc c d := by
      rw [Set.uIcc_of_le (P.pts_castSucc_lt_succ k).le, Set.uIcc_of_le hcd.le]
      exact Set.Icc_subset_Icc (P.pts_mem_Icc k.castSucc).1 (P.pts_mem_Icc k.succ).2
    rw [intervalIntegral.integral_const_mul,
      (hγ_ac.mono hsub_k).integral_deriv_eq_sub_of_finiteDimensional]
  rw [hint_split, hsum_eq, ← Finset.sum_sub_distrib]
  have hk_bound : ∀ k : Fin P.n,
      ‖(∫ t in P.pts k.castSucc..P.pts k.succ, f t * deriv γ t) -
          (∫ t in P.pts k.castSucc..P.pts k.succ, f (τ k) * deriv γ t)‖ ≤
        (ε / (2 * M * (d - c)) * M) * (P.pts k.succ - P.pts k.castSucc) := by
    intro k
    have hsub_k : Set.uIcc (P.pts k.castSucc) (P.pts k.succ) ⊆ Set.uIcc c d := by
      rw [Set.uIcc_of_le (P.pts_castSucc_lt_succ k).le, Set.uIcc_of_le hcd.le]
      exact Set.Icc_subset_Icc (P.pts_mem_Icc k.castSucc).1 (P.pts_mem_Icc k.succ).2
    rw [← intervalIntegral.integral_sub (hf_prod_int.mono_set hsub_k)
      ((hderiv_int.mono_set hsub_k).const_mul (f (τ k)))]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := P.pts k.castSucc) (b := P.pts k.succ) (C := ε / (2 * M * (d - c)) * M)
      (f := fun t ↦ f t * deriv γ t - f (τ k) * deriv γ t) ?_
    · rwa [abs_of_pos (P.sub_pts_pos k)] at hnorm
    · intro t ht
      rw [Set.uIoc_of_le (P.pts_castSucc_lt_succ k).le] at ht
      have ht_cd : t ∈ Set.Icc c d :=
        ⟨(P.pts_mem_Icc k.castSucc).1.trans ht.1.le, ht.2.trans (P.pts_mem_Icc k.succ).2⟩
      have hdist : dist t (τ k) < δ := by
        rw [Real.dist_eq, abs_lt]
        have hk_mesh := P.mesh_lt_iff.mp hP k
        exact ⟨by linarith [ht.1, ht.2, (hτ k).1, (hτ k).2],
          by linarith [ht.1, ht.2, (hτ k).1, (hτ k).2]⟩
      have hf_le : ‖f t - f (τ k)‖ ≤ ε / (2 * M * (d - c)) :=
        le_of_lt (by simpa [dist_eq_norm] using hδ_uc t ht_cd (τ k) (hτ.mem_Icc k) hdist)
      calc
        ‖f t * deriv γ t - f (τ k) * deriv γ t‖ = ‖f t - f (τ k)‖ * ‖deriv γ t‖ := by
          rw [← sub_mul, norm_mul]
        _ ≤ (ε / (2 * M * (d - c))) * M :=
          mul_le_mul hf_le (hM_bound t ht_cd) (norm_nonneg _) (by positivity)
  have htot : ∑ k : Fin P.n, (P.pts k.succ - P.pts k.castSucc) = d - c := P.sum_sub_pts id
  calc
    ‖∑ k : Fin P.n, ((∫ t in P.pts k.castSucc..P.pts k.succ, f t * deriv γ t) -
        (∫ t in P.pts k.castSucc..P.pts k.succ, f (τ k) * deriv γ t))‖ ≤
        ∑ k : Fin P.n, (ε / (2 * M * (d - c)) * M) * (P.pts k.succ - P.pts k.castSucc) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hk_bound k)
    _ = (ε / (2 * M * (d - c)) * M) * (d - c) := by rw [← Finset.mul_sum, htot]
    _ = ε / 2 := by
        have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.ne'
        have hM0 : M ≠ 0 := hM_pos.ne'
        field_simp
    _ < ε := half_lt_self hε

/-- For any piecewise-`C¹` integrator `γ : ℝ → ℂ` on `[a, b]` (`a ≤ b`) and continuous integrand
`f : ℝ → ℂ` on `[a, b]`, `complexStieltjesIntegral f γ a b = ∫ t in a..b, f t * deriv γ t`. -/
theorem complexStieltjesIntegral_eq_intervalIntegral_deriv {f γ : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf : ContinuousOn f (Set.Icc a b)) :
    complexStieltjesIntegral f γ a b = ∫ t in a..b, f t * deriv γ t := by
  obtain ⟨p, _, hC1⟩ := hγ.exists_breakpoints
  have hγ_bv : BoundedVariationOn γ (Set.Icc a b) := isPiecewiseC1On_boundedVariationOn hab hγ
  have hint_prod : IntervalIntegrable (fun t ↦ f t * deriv γ t) volume a b :=
    hγ.intervalIntegrable_deriv.continuousOn_mul (by simpa only [Set.uIcc_of_le hab] using hf)
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := Set.Icc a b)
    (Q := fun c d ↦ complexStieltjesIntegral f γ c d = ∫ t in c..d, f t * deriv γ t)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h₁ h₂ ↦ ?_) hab Subset.rfl
  · rcases eq_or_lt_of_le hcd with rfl | hcd_lt
    · simp
    · exact complexStieltjesIntegral_eq_intervalIntegral_of_contDiffOn hcd_lt
        (hC1 c d (by simpa only [Set.uIcc_of_le hab] using hsub) hdisj) (hf.mono hsub)
  · have hsub_cm : Set.uIcc c m ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hcm, Set.uIcc_of_le hab]; exact (Set.Icc_subset_Icc_right hmd).trans hsub
    have hsub_md : Set.uIcc m d ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hmd, Set.uIcc_of_le hab]; exact (Set.Icc_subset_Icc_left hcm).trans hsub
    rw [complexStieltjesIntegral_add_adjacent hcm hmd (hf.mono hsub) (hγ_bv.mono hsub),
      h₁, h₂, intervalIntegral.integral_add_adjacent_intervals
        (hint_prod.mono_set hsub_cm) (hint_prod.mono_set hsub_md)]

attribute [nolint defsWithUnderscore] realStieltjesSum IsValidTag HasComplexStieltjesIntegral
  ComplexStieltjesIntegrable complexStieltjesIntegral

end Papers.arxiv_2207_08354

end

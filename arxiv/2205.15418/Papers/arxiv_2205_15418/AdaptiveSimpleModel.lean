module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15418.ConvergenceInProb
public import Papers.arxiv_2205_15418.BostonMechanisms
public import Papers.arxiv_2205_15418.UrnDistributions

/-!
# Simple Bidding Model Conditioning and Urn Law for Adaptive Boston

This module formalizes the simple-bidding-model conditioning (`abSimpleModel`) under
`icMeasure n` for Adaptive Boston in Pritchard and Wilson (`arXiv:2205.15418v1`, Section 4):
conditioning on the full state and bid trajectory partitions `Profile n` into Cartesian-product
fibers across agents. Within each fiber, round-$r$ preference ranks `abAgentBidRank n π r a` are
conditionally independent with law `urnProb (abUrnParams n r π)`,
yielding conditional binomial bounds for `abBiddingCount` and `abUnmatchedBiddingCount` and
single-agent rank identities.

## Main declarations

- `Papers.arxiv_2205_15418.abRoundBidOpt`, `Papers.arxiv_2205_15418.abSimpleModel`,
  `Papers.arxiv_2205_15418.abUrnParams`.
- `Papers.arxiv_2205_15418.condProb_abAgentBidRank_forall_eq`,
  `condProb_abAgentBidRank_eq_urnProb`, `condMean_filter_abAgentBidRank_eq`,
  `condVar_filter_abAgentBidRank_le_condMean`.
- `Papers.arxiv_2205_15418.condMean_abBiddingCount_eq`, `condVar_abBiddingCount_le_condMean`,
  `condMean_abUnmatchedBiddingCount_eq`, `condVar_abUnmatchedBiddingCount_le_condMean`.
- `Papers.arxiv_2205_15418.integral_mul_indicator_abAgentBidRank_eq`,
  `prob_abAgentBidRank_eq`, `prob_abIndivBidRank_eq`,
  `prob_abExitRound_eq_and_abAgentBidRank_eq`, `prob_abIndivExitRound_eq_and_abIndivBidRank_eq`.

## Source correspondence

- `arxiv.tex`, Section 4:
  lines 795–804, 941–960, and 1086–1108.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

/-! ### Finite uniform conditioning and permutation helpers -/

private lemma measureReal_eq_integral_indicator_one {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) (S : Set Ω) :
    μ.real S = ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  rw [integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_one]

private lemma uniformOn_univ_real_singleton {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (ω : Ω) :
    (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).real {ω} = (Fintype.card Ω : ℝ)⁻¹ := by
  change (ProbabilityTheory.uniformOn (Set.univ : Set Ω) {ω}).toReal = _
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]

private lemma integral_finset_sum_finite {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → Ω → ℝ) : ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma integral_cond_icMeasure_of_inj_range {n : ℕ} {γ : Type*} [Fintype γ] [Nonempty γ]
    {F : Set (Profile n)} {Φ : γ → Profile n} (hΦ_inj : Function.Injective Φ)
    (hΦ_range : Set.range Φ = F) (X : Profile n → ℝ) :
    ∫ π, X π ∂(ProbabilityTheory.cond (icMeasure n) F) =
      (Fintype.card γ : ℝ)⁻¹ * ∑ g : γ, X (Φ g) := by
  classical
  let F_fin : Finset (Profile n) := Finset.univ.image Φ
  have h_mem : ∀ π : Profile n, π ∈ F_fin ↔ π ∈ F := fun π ↦ by
    rw [Finset.mem_image]; simp [← hΦ_range]
  have h_set_int : ∀ Y : Profile n → ℝ,
      ∫ π in F, Y π ∂(icMeasure n) = (Fintype.card (Profile n) : ℝ)⁻¹ * ∑ g : γ, Y (Φ g) := by
    intro Y
    rw [← integral_indicator (MeasurableSet.of_discrete), integral_fintype Integrable.of_finite]
    have h_ic : icMeasure n = ProbabilityTheory.uniformOn Set.univ := rfl
    simp_rw [smul_eq_mul, h_ic, uniformOn_univ_real_singleton, ← Finset.mul_sum]; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ F_fin)
      fun x _ hx ↦ Set.indicator_of_notMem (fun hxF ↦ hx ((h_mem x).mpr hxF)) Y,
      Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem ((h_mem x).mp hx) Y,
      Finset.sum_image fun _ _ _ _ h ↦ hΦ_inj h]
  have h_prob : (icMeasure n).real F = (Fintype.card (Profile n) : ℝ)⁻¹ * (Fintype.card γ : ℝ) := by
    simpa [setIntegral_const] using h_set_int (fun _ ↦ 1)
  have h_pne : (Fintype.card (Profile n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h_gne : (Fintype.card γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change ∫ π, X π ∂(((icMeasure n F)⁻¹) • (icMeasure n).restrict F) = _
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← Measure.real, h_prob, h_set_int X,
    mul_inv, inv_inv]
  field_simp [h_pne, h_gne]

private lemma isProbabilityMeasure_cond_icMeasure {n : ℕ} {F : Set (Profile n)} (hF : F.Nonempty) :
    IsProbabilityMeasure (ProbabilityTheory.cond (icMeasure n) F) := by
  rcases hF with ⟨π₀, hπ₀⟩
  refine ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ ?_
  have h_le := measureReal_mono (μ := icMeasure n) (Set.singleton_subset_iff.mpr hπ₀)
  have h_zero : (icMeasure n).real F = 0 := by simp [Measure.real, h0]
  linarith [icMeasure_singleton_pos n π₀]

private lemma sum_comp_of_const_fiber {γ δ : Type*} [Fintype γ] [Fintype δ] [DecidableEq δ]
    (Ψ : γ → δ) (K : ℕ) (hK : ∀ d : δ, (Finset.univ.filter (fun g ↦ Ψ g = d)).card = K)
    (Y : δ → ℝ) : ∑ g : γ, Y (Ψ g) = (K : ℝ) * ∑ d : δ, Y d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Ψ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2],
      Finset.sum_const, hK d, nsmul_eq_mul]

private lemma card_eq_mul_of_const_fiber {γ δ : Type*} [Fintype γ] [Fintype δ] [DecidableEq δ]
    (Ψ : γ → δ) (K : ℕ) (hK : ∀ d : δ, (Finset.univ.filter (fun g ↦ Ψ g = d)).card = K) :
    Fintype.card γ = K * Fintype.card δ := by
  have h := sum_comp_of_const_fiber Ψ K hK (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h; exact_mod_cast h

private lemma card_filter_mul_card_of_perm_action {α G : Type*} [Fintype α] [Fintype G]
    (act : G → Equiv.Perm α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ g x, P (act g x) ↔ P x) (r : ℝ)
    (hQ : ∀ x, P x → ((Finset.univ.filter (fun g ↦ Q (act g x))).card : ℝ) = r) :
    (Fintype.card G : ℝ) * ((Finset.univ.filter (fun x ↦ P x ∧ Q x)).card : ℝ) =
      r * ((Finset.univ.filter P).card : ℝ) := by
  have h₁ : (∑ g : G, ∑ x : α, if P x ∧ Q (act g x) then (1 : ℝ) else 0) =
      (Fintype.card G : ℝ) * ((Finset.univ.filter (fun x ↦ P x ∧ Q x)).card : ℝ) := by
    trans ∑ _g : G, ((Finset.univ.filter (fun x ↦ P x ∧ Q x)).card : ℝ)
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_bij (fun x _ ↦ act g x) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ (act g).injective h)
        (fun y _ ↦ ⟨(act g).symm y, Finset.mem_univ _, (act g).apply_symm_apply y⟩)
        fun x _ ↦ by simp only [hP g x]; split_ifs <;> simp
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h₂ : (∑ g : G, ∑ x : α, if P x ∧ Q (act g x) then (1 : ℝ) else 0) =
      r * ((Finset.univ.filter P).card : ℝ) := by
    rw [Finset.sum_comm]
    trans ∑ x : α, if P x then r else 0
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : P x
      · rw [ite_eq_left hx, ← hQ x hx, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by simp only [hx, true_and]; split_ifs <;> simp
      · rw [ite_eq_right hx]; exact Finset.sum_eq_zero fun g _ ↦ by simp [hx]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact h₁.symm.trans h₂

private lemma ratio_eq_of_perm_action {α G : Type*} [Fintype α] [Fintype G] [Nonempty G]
    (act : G → Equiv.Perm α) (P Q R : α → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (hP : ∀ g x, P (act g x) ↔ P x) (hR : ∀ g x, R (act g x) ↔ R x)
    {r : ℝ} (hr : r ≠ 0)
    (hQ : ∀ x, P x → ((Finset.univ.filter (fun g ↦ Q (act g x))).card : ℝ) = r)
    (hPQ_ne : (Finset.univ.filter (fun x ↦ P x ∧ Q x)).Nonempty) :
    ((Finset.univ.filter (fun x ↦ (P x ∧ Q x) ∧ R x)).card : ℝ) /
      ((Finset.univ.filter (fun x ↦ P x ∧ Q x)).card : ℝ) =
    ((Finset.univ.filter (fun x ↦ P x ∧ R x)).card : ℝ) /
      ((Finset.univ.filter P).card : ℝ) := by
  have h_den := card_filter_mul_card_of_perm_action act P Q hP r hQ
  have h_num := card_filter_mul_card_of_perm_action act (fun x ↦ P x ∧ R x) Q
    (fun g x ↦ and_congr (hP g x) (hR g x)) r (fun x hx ↦ hQ x hx.1)
  have h_sw : (Finset.univ.filter (fun x ↦ (P x ∧ Q x) ∧ R x)).card =
      (Finset.univ.filter (fun x ↦ (P x ∧ R x) ∧ Q x)).card := by
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : ((Finset.univ.filter (fun x ↦ P x ∧ Q x)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hPQ_ne).ne'
  have hd : ((Finset.univ.filter P).card : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h_den; exact mul_ne_zero hG hb h_den
  rw [h_sw, div_eq_div_iff hb hd]
  refine mul_left_cancel₀ (mul_ne_zero hG hr) ?_
  calc (Fintype.card G : ℝ) * r *
        (((Finset.univ.filter (fun x ↦ (P x ∧ R x) ∧ Q x)).card : ℝ) *
          ((Finset.univ.filter P).card : ℝ))
      = r * ((Fintype.card G : ℝ) *
          ((Finset.univ.filter (fun x ↦ (P x ∧ R x) ∧ Q x)).card : ℝ)) *
          ((Finset.univ.filter P).card : ℝ) := by ring
    _ = r * (r * ((Finset.univ.filter (fun x ↦ P x ∧ R x)).card : ℝ)) *
          ((Finset.univ.filter P).card : ℝ) := by rw [h_num]
    _ = ((Finset.univ.filter (fun x ↦ P x ∧ R x)).card : ℝ) * r *
          (r * ((Finset.univ.filter P).card : ℝ)) := by ring
    _ = ((Finset.univ.filter (fun x ↦ P x ∧ R x)).card : ℝ) * r *
          ((Fintype.card G : ℝ) * ((Finset.univ.filter (fun x ↦ P x ∧ Q x)).card : ℝ)) := by
          rw [← h_den]
    _ = (Fintype.card G : ℝ) * r *
        (((Finset.univ.filter (fun x ↦ P x ∧ R x)).card : ℝ) *
          ((Finset.univ.filter (fun x ↦ P x ∧ Q x)).card : ℝ)) := by ring

private lemma card_fin_ge_eq_sub (n t : ℕ) :
    (Finset.univ.filter (fun i : Fin n ↦ t ≤ (i : ℕ))).card = n - t := by
  rw [← Nat.card_Ico t n]
  exact Finset.card_bij (fun i _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩

private lemma bestItem_congr_set {n : ℕ} {A₁ A₂ : Finset (Fin n)} (h : A₁ = A₂)
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (σ : Equiv.Perm (Fin n)) :
    bestItem σ A₁ h₁ = bestItem σ A₂ h₂ := by subst h; rfl

private lemma bestItem_ofSubtype_mul_of_notMem {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hB : B.Nonempty) (σ : Equiv.Perm (Fin n)) (hx : bestItem σ B hB ∉ A) (τ : Equiv.Perm A) :
    bestItem (Equiv.Perm.ofSubtype τ * σ) B hB = bestItem σ B hB := by
  set x := bestItem σ B hB
  rw [bestItem_eq_iff]; refine ⟨bestItem_mem σ B hB, fun j hj ↦ ?_⟩
  change σ.symm ((Equiv.Perm.ofSubtype τ.symm) x) ≤ σ.symm ((Equiv.Perm.ofSubtype τ.symm) j)
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ.symm hx]
  have hj' : (Equiv.Perm.ofSubtype τ.symm) j ∈ B := by
    by_cases hjA : j ∈ A
    · rw [Equiv.Perm.ofSubtype_apply_of_mem τ.symm hjA]; exact hAB (τ.symm ⟨j, hjA⟩).2
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ.symm hjA]; exact hj
  exact ((bestItem_eq_iff σ B hB x).mp rfl).2 _ hj'

private lemma bestItem_ofSubtype_mul_self {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm A) :
    bestItem (Equiv.Perm.ofSubtype τ * σ) A hA = (τ ⟨bestItem σ A hA, bestItem_mem σ A hA⟩).1 := by
  set x : A := ⟨bestItem σ A hA, bestItem_mem σ A hA⟩
  rw [bestItem_eq_iff]; refine ⟨(τ x).2, fun j hj ↦ ?_⟩
  change σ.symm ((Equiv.Perm.ofSubtype τ.symm) (τ x).1) ≤ σ.symm ((Equiv.Perm.ofSubtype τ.symm) j)
  rw [Equiv.Perm.ofSubtype_apply_of_mem τ.symm (τ x).2, Equiv.Perm.ofSubtype_apply_of_mem τ.symm hj,
    show (⟨(τ x).1, (τ x).2⟩ : A) = τ x from rfl, τ.symm_apply_apply]
  exact ((bestItem_eq_iff σ A hA x.1).mp rfl).2 _ (τ.symm ⟨j, hj⟩).2

private lemma bestRankIdx_ofSubtype_mul_self {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm A) :
    bestRankIdx (Equiv.Perm.ofSubtype τ * σ) A hA = bestRankIdx σ A hA := by
  rw [← symm_bestItem_eq_bestRankIdx, bestItem_ofSubtype_mul_self hA σ τ]
  change σ.symm ((Equiv.Perm.ofSubtype τ.symm) (τ ⟨bestItem σ A hA, bestItem_mem σ A hA⟩).1) = _
  rw [Equiv.Perm.ofSubtype_apply_of_mem τ.symm (τ _).2]; simp

private lemma abState_eq_of_bids_eq {n m : ℕ} {π π₀ : Profile n}
    (h_bids : ∀ k < m, 1 ≤ k → ∀ hA : (abAvail n π₀ k).Nonempty, ∀ b ∈ abUnmatched n π₀ k,
      bestItem (π b) (abAvail n π₀ k) hA = bestItem (π₀ b) (abAvail n π₀ k) hA) :
    ∀ k ≤ m, abUnmatched n π k = abUnmatched n π₀ k ∧ abAvail n π k = abAvail n π₀ k := by
  intro k hk
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨by simp, by simp⟩
    · obtain ⟨ihU, ihA⟩ := ih (Nat.le_of_succ_le hk)
      rcases (abAvail n π₀ k).eq_empty_or_nonempty with h_emp | hA_k
      · have hA₀ := Finset.subset_empty.mp (h_emp ▸ abAvail_subset_of_le n π₀ (Nat.le_succ k))
        have hA' := Finset.subset_empty.mp
          ((ihA.trans h_emp) ▸ abAvail_subset_of_le n π (Nat.le_succ k))
        have hU₀ : abUnmatched n π₀ (k + 1) = ∅ := by
          rw [← Finset.card_eq_zero, card_abUnmatched_eq_card_abAvail, hA₀, Finset.card_empty]
        have hU' : abUnmatched n π (k + 1) = ∅ := by
          rw [← Finset.card_eq_zero, card_abUnmatched_eq_card_abAvail, hA', Finset.card_empty]
        exact ⟨hU'.trans hU₀.symm, hA'.trans hA₀.symm⟩
      · have hA'_k : (abAvail n π k).Nonempty := ihA ▸ hA_k
        have h_bid : ∀ b ∈ abUnmatched n π₀ k,
            bestItem (π b) (abAvail n π k) hA'_k = bestItem (π₀ b) (abAvail n π₀ k) hA_k :=
          fun b hb ↦ (bestItem_congr_set ihA hA'_k hA_k _).trans (h_bids k hk hk_pos hA_k b hb)
        have hM : abMatchedAt n π k = abMatchedAt n π₀ k := by
          ext a
          rw [mem_abMatchedAt_iff_of_nonempty n π hk_pos hA'_k,
            mem_abMatchedAt_iff_of_nonempty n π₀ hk_pos hA_k, ihU]
          exact and_congr_right fun ha ↦ forall₂_congr fun b hb ↦ by rw [h_bid a ha, h_bid b hb]
        have h_img : (abMatchedAt n π k).image (fun a ↦ bestItem (π a) (abAvail n π k) hA'_k) =
            (abMatchedAt n π₀ k).image (fun a ↦ bestItem (π₀ a) (abAvail n π₀ k) hA_k) := by
          rw [hM]
          exact Finset.image_congr fun b hb ↦ h_bid b (abMatchedAt_subset_abUnmatched n π₀ k hb)
        exact ⟨by rw [abUnmatched_succ, abUnmatched_succ, ihU, hM],
          by rw [abAvail_succ_of_nonempty n π hk_pos hA'_k,
            abAvail_succ_of_nonempty n π₀ hk_pos hA_k, h_img, ihA]⟩

/-! ### Part B: Simple-bidding-model conditioning (`abSimpleModel`) and urn law -/

/-- Optional round-`r` bid item of agent `a` (`some (bestItem ...)` if nonempty, else `none`). -/
noncomputable def abRoundBidOpt (n : ℕ) (π : Profile n) (r : ℕ) (a : Fin n) : Option (Fin n) :=
  if h : (abAvail n π r).Nonempty then some (bestItem (π a) (abAvail n π r) h) else none

/-- Unfolding lemma for `abRoundBidOpt`. -/
theorem abRoundBidOpt_def (n : ℕ) (π : Profile n) (r : ℕ) (a : Fin n) :
    abRoundBidOpt n π r a =
      if h : (abAvail n π r).Nonempty then some (bestItem (π a) (abAvail n π r) h) else none := by
  unfold abRoundBidOpt; rfl

/-- History map `\mathcal{M}` of the Adaptive Boston simple bidding model across `0 ≤ k ≤ n`. -/
noncomputable def abSimpleModel (n : ℕ) (π : Profile n) :
    (Fin (n + 1) → Finset (Fin n) × Finset (Fin n)) ×
      (Fin n → Fin (n + 1) → Option (Fin n)) :=
  (fun k : Fin (n + 1) ↦ abState n π (k : ℕ),
    fun a (k : Fin (n + 1)) ↦ abRoundBidOpt n π (k : ℕ) a)

/-- Unfolding lemma for `abSimpleModel`. -/
theorem abSimpleModel_def (n : ℕ) (π : Profile n) :
    abSimpleModel n π =
      (fun k : Fin (n + 1) ↦ abState n π (k : ℕ),
        fun a (k : Fin (n + 1)) ↦ abRoundBidOpt n π (k : ℕ) a) := by
  unfold abSimpleModel; rfl

/-- Stage-size parameter list `[N_n(1), N_n(2), ..., N_n(r)]` of the auxiliary urn distribution. -/
def abUrnParams (n r : ℕ) (π : Profile n) : List ℕ :=
  List.ofFn (fun i : Fin r ↦ (abAvail n π ((i : ℕ) + 1)).card)

/-- Unfolding lemma for `abUrnParams`. -/
theorem abUrnParams_def (n r : ℕ) (π : Profile n) :
    abUrnParams n r π = List.ofFn (fun i : Fin r ↦ (abAvail n π ((i : ℕ) + 1)).card) := by
  unfold abUrnParams; rfl

/-- Length of `abUrnParams n r π`. -/
@[simp]
theorem length_abUrnParams (n r : ℕ) (π : Profile n) :
    (abUrnParams n r π).length = r := by rw [abUrnParams_def, List.length_ofFn]

/-- `abUrnParams n 0 π` is empty. -/
@[simp]
theorem abUrnParams_zero (n : ℕ) (π : Profile n) :
    abUrnParams n 0 π = [] := by rw [abUrnParams_def, List.ofFn_zero]

/-- `abUrnParams n 1 π` is `[n]`. -/
@[simp]
theorem abUrnParams_one (n : ℕ) (π : Profile n) :
    abUrnParams n 1 π = [n] := by rw [abUrnParams_def, List.ofFn_succ, List.ofFn_zero]; simp

/-- Dropping the last stage parameter from `abUrnParams n (r + 1) π` yields `abUrnParams n r π`. -/
theorem dropLast_abUrnParams (n r : ℕ) (π : Profile n) :
    (abUrnParams n (r + 1) π).dropLast = abUrnParams n r π := by
  rw [abUrnParams_def, abUrnParams_def]
  exact List.ext_getElem (by simp) fun i _ _ ↦ by
    rw [List.getElem_dropLast, List.getElem_ofFn, List.getElem_ofFn]

/-- For `1 ≤ r`, the first element of `abUrnParams n r π` is `n`. -/
theorem headD_abUrnParams {n r : ℕ} (hr : 1 ≤ r) (π : Profile n) (d : ℕ) :
    (abUrnParams n r π).headD d = n := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [abUrnParams_def, List.ofFn_succ]; simp

/-- For `1 ≤ r`, the last element of `abUrnParams n r π` is `(abAvail n π r).card`. -/
theorem getLastD_abUrnParams {n r : ℕ} (hr : 1 ≤ r) (π : Profile n) (d : ℕ) :
    (abUrnParams n r π).getLastD d = (abAvail n π r).card := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [abUrnParams_def]
  have hne : List.ofFn (fun i : Fin (k + 1) ↦ (abAvail n π ((i : ℕ) + 1)).card) ≠ [] :=
    List.ne_nil_of_length_pos (by simp)
  have h_ld : ∀ (l : List ℕ) (h : l ≠ []), l.getLastD d = l.getLast h :=
    fun l h ↦ by cases l with | nil => contradiction | cons _ _ => rfl
  rw [h_ld _ hne, List.getLast_eq_getElem, List.getElem_ofFn]; simp

/-- Profiles in the same fiber of `abSimpleModel n` share `abState n · k` for all `k`. -/
theorem abState_eq_of_abSimpleModel_eq {n : ℕ} {π₁ π₂ : Profile n}
    (h : abSimpleModel n π₁ = abSimpleModel n π₂) (k : ℕ) :
    abState n π₁ k = abState n π₂ k := by
  by_cases hk : k ≤ n
  · exact congr_fun (congr_arg Prod.fst h) ⟨k, by omega⟩
  · have h_emp : ∀ π : Profile n, abState n π k = (∅, ∅) := fun π ↦ by
      have hU : abUnmatched n π k = ∅ := Finset.subset_empty.mp
        (abUnmatched_add_one_eq_empty n π ▸ abUnmatched_subset_of_le n π (by omega))
      have hA : abAvail n π k = ∅ := by
        rw [← Finset.card_eq_zero, ← card_abUnmatched_eq_card_abAvail, hU, Finset.card_empty]
      exact Prod.ext hU hA
    rw [h_emp π₁, h_emp π₂]

/-- Profiles in the same fiber of `abSimpleModel n` share `abUnmatched n · k` for all `k`. -/
theorem abUnmatched_eq_of_abSimpleModel_eq {n : ℕ} {π₁ π₂ : Profile n}
    (h : abSimpleModel n π₁ = abSimpleModel n π₂) (k : ℕ) :
    abUnmatched n π₁ k = abUnmatched n π₂ k :=
  congr_arg Prod.fst (abState_eq_of_abSimpleModel_eq h k)

/-- Profiles in the same fiber of `abSimpleModel n` share `abAvail n · k` for all `k`. -/
theorem abAvail_eq_of_abSimpleModel_eq {n : ℕ} {π₁ π₂ : Profile n}
    (h : abSimpleModel n π₁ = abSimpleModel n π₂) (k : ℕ) :
    abAvail n π₁ k = abAvail n π₂ k :=
  congr_arg Prod.snd (abState_eq_of_abSimpleModel_eq h k)

/-- Profiles in the same fiber of `abSimpleModel n` share `abMatchedAt n · k` for all `k`. -/
theorem abMatchedAt_eq_of_abSimpleModel_eq {n : ℕ} {π₁ π₂ : Profile n}
    (h : abSimpleModel n π₁ = abSimpleModel n π₂) (k : ℕ) :
    abMatchedAt n π₁ k = abMatchedAt n π₂ k := by
  ext a
  rw [mem_abMatchedAt_iff, mem_abMatchedAt_iff, abUnmatched_eq_of_abSimpleModel_eq h k,
    abUnmatched_eq_of_abSimpleModel_eq h (k + 1)]

/-- Profiles in the same fiber of `abSimpleModel n` assign every agent the same `abExitRound`. -/
theorem abExitRound_eq_of_abSimpleModel_eq {n : ℕ} {π₁ π₂ : Profile n}
    (h : abSimpleModel n π₁ = abSimpleModel n π₂) (a : Fin n) :
    abExitRound n π₁ a = abExitRound n π₂ a := by
  symm
  rw [← mem_abMatchedAt_iff_abExitRound_eq, ← abMatchedAt_eq_of_abSimpleModel_eq h,
    mem_abMatchedAt_iff_abExitRound_eq]

/-- Profiles in the same fiber of `abSimpleModel n` assign `lastAgent n θ` the same exit round. -/
theorem abIndivExitRound_eq_of_abSimpleModel_eq {n : ℕ} [NeZero n] (θ : ℝ) {π₁ π₂ : Profile n}
    (h : abSimpleModel n π₁ = abSimpleModel n π₂) :
    abIndivExitRound n θ π₁ = abIndivExitRound n θ π₂ := by
  rw [abIndivExitRound_def, abIndivExitRound_def, abExitRound_eq_of_abSimpleModel_eq h]

/-- Profiles in the same fiber of `abSimpleModel n` share `abUrnParams n r`. -/
theorem abUrnParams_eq_of_abSimpleModel_eq {n r : ℕ} {π₁ π₂ : Profile n}
    (h : abSimpleModel n π₁ = abSimpleModel n π₂) :
    abUrnParams n r π₁ = abUrnParams n r π₂ := by
  rw [abUrnParams_def, abUrnParams_def]; congr 1; ext i; rw [abAvail_eq_of_abSimpleModel_eq h]

private def abAgentFiber (n : ℕ) (π₀ : Profile n) (a : Fin n) : Set (Equiv.Perm (Fin n)) :=
  {σ | ∀ k : Fin (n + 1), ∀ h : (abAvail n π₀ k).Nonempty,
    bestItem σ (abAvail n π₀ k) h = bestItem (π₀ a) (abAvail n π₀ k) h}

private lemma abSimpleModel_eq_iff_forall_mem_fiber {n : ℕ} (π π₀ : Profile n) :
    abSimpleModel n π = abSimpleModel n π₀ ↔ ∀ a : Fin n, π a ∈ abAgentFiber n π₀ a := by
  constructor
  · intro h a k hk
    have hA : abAvail n π k = abAvail n π₀ k := abAvail_eq_of_abSimpleModel_eq h k
    have hk' : (abAvail n π k).Nonempty := hA ▸ hk
    have h_opt : abRoundBidOpt n π k a = abRoundBidOpt n π₀ k a :=
      congr_fun (congr_fun (congr_arg Prod.snd h) a) k
    rw [abRoundBidOpt_def, abRoundBidOpt_def, dite_eq_left hk', dite_eq_left hk,
      Option.some.injEq, bestItem_congr_set hA hk' hk] at h_opt
    exact h_opt
  · intro h_mem
    have h_state := abState_eq_of_bids_eq (m := n) (π := π) (π₀ := π₀)
      fun k hk _ hA_k b _ ↦ h_mem b ⟨k, by omega⟩ hA_k
    rw [abSimpleModel_def, abSimpleModel_def]
    refine Prod.ext (funext fun k ↦ Prod.ext (h_state k (Nat.lt_succ_iff.mp k.isLt)).1
      (h_state k (Nat.lt_succ_iff.mp k.isLt)).2) (funext fun a ↦ funext fun k ↦ ?_)
    have hA_eq := (h_state k (Nat.lt_succ_iff.mp k.isLt)).2
    change abRoundBidOpt n π k a = abRoundBidOpt n π₀ k a
    rw [abRoundBidOpt_def, abRoundBidOpt_def]
    by_cases hA_ne : (abAvail n π₀ k).Nonempty
    · have hA'_ne : (abAvail n π k).Nonempty := hA_eq ▸ hA_ne
      rw [dite_eq_left hA'_ne, dite_eq_left hA_ne, Option.some.injEq,
        bestItem_congr_set hA_eq hA'_ne hA_ne]
      exact h_mem a k hA_ne
    · rw [dite_eq_right (hA_eq ▸ hA_ne), dite_eq_right hA_ne]

private def abPrefLt (n : ℕ) (π₀ : Profile n) (a : Fin n) (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    Prop :=
  ∀ j, 1 ≤ j → j < m → ∀ h : (abAvail n π₀ j).Nonempty,
    bestItem σ (abAvail n π₀ j) h = bestItem (π₀ a) (abAvail n π₀ j) h

private def abPrefGe (n : ℕ) (π₀ : Profile n) (a : Fin n) (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    Prop :=
  ∀ k, m ≤ k → k ≤ n → ∀ h : (abAvail n π₀ k).Nonempty,
    bestItem σ (abAvail n π₀ k) h = bestItem (π₀ a) (abAvail n π₀ k) h

private lemma mem_abAgentFiber_iff_prefLt_and_prefGe {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (π₀ : Profile n) (a : Fin n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ abAgentFiber n π₀ a ↔ abPrefLt n π₀ a r σ ∧ abPrefGe n π₀ a r σ := by
  refine ⟨fun h ↦ ⟨fun j _ hj hk ↦ h ⟨j, by omega⟩ hk, fun k _ hk hne ↦ h ⟨k, by omega⟩ hne⟩,
    fun ⟨hlt, hge⟩ ⟨k, hk⟩ hne ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hA01 : abAvail n π₀ (⟨0, hk⟩ : Fin (n + 1)) = abAvail n π₀ 1 := by simp
    have hne1 : (abAvail n π₀ 1).Nonempty := hA01 ▸ hne
    rw [bestItem_congr_set hA01 hne hne1, bestItem_congr_set hA01 hne hne1]
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · exact hge 1 le_rfl hrn hne1
    · exact hlt 1 le_rfl hr2 hne1
  · exact (lt_or_ge k r).elim (fun h ↦ hlt k hk_pos h hne) (fun h ↦ hge k h (by omega) hne)

private noncomputable def permRelOrder {n : ℕ} (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    Fin A.card ≃ A := by
  let S : Finset (Fin n) := A.image σ.symm
  let hS : S.card = A.card := Finset.card_image_of_injective A σ.symm.injective
  let emb : Fin A.card ↪o Fin n := S.orderEmbOfFin hS
  have h_mem : ∀ i : Fin A.card, σ (emb i) ∈ A := fun i ↦ by
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS i) with ⟨x, hxA, hx_eq⟩
    rwa [← hx_eq, σ.apply_symm_apply]
  refine Equiv.ofBijective (fun i ↦ ⟨σ (emb i), h_mem i⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun _ _ h ↦ emb.injective (σ.injective (Subtype.ext_iff.mp h)), by simp⟩

private lemma symm_le_symm_iff_permRelOrder {n : ℕ} (A : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) {x y : Fin n} (hx : x ∈ A) (hy : y ∈ A) :
    σ.symm x ≤ σ.symm y ↔
      (permRelOrder A σ).symm ⟨x, hx⟩ ≤ (permRelOrder A σ).symm ⟨y, hy⟩ := by
  let emb : Fin A.card ↪o Fin n :=
    (A.image σ.symm).orderEmbOfFin (Finset.card_image_of_injective A σ.symm.injective)
  have h_eq : ∀ z : A, emb ((permRelOrder A σ).symm z) = σ.symm z.1 := fun z ↦ by
    have h_val : σ (emb ((permRelOrder A σ).symm z)) = z.1 :=
      Subtype.ext_iff.mp ((permRelOrder A σ).apply_symm_apply z)
    rw [← h_val, σ.symm_apply_apply]
  rw [← emb.le_iff_le, h_eq ⟨x, hx⟩, h_eq ⟨y, hy⟩]

private lemma card_abPrefGe_orbit_eq {n r : ℕ} (π₀ : Profile n) (a : Fin n)
    [DecidablePred (abPrefGe n π₀ a r)] (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    let A := abAvail n π₀ r
    (Finset.univ.filter (fun τ : Equiv.Perm A ↦
      abPrefGe n π₀ a r (Equiv.Perm.ofSubtype τ * σ₁))).card =
    (Finset.univ.filter (fun τ : Equiv.Perm A ↦
      abPrefGe n π₀ a r (Equiv.Perm.ofSubtype τ * σ₂))).card := by
  intro A
  let ω : Equiv.Perm A := (permRelOrder A σ₂).symm.trans (permRelOrder A σ₁)
  have h_equiv : ∀ (τ : Equiv.Perm A) {k : ℕ} (_ : r ≤ k) (h : (abAvail n π₀ k).Nonempty),
      bestItem (Equiv.Perm.ofSubtype (τ * ω) * σ₂) (abAvail n π₀ k) h =
        bestItem (Equiv.Perm.ofSubtype τ * σ₁) (abAvail n π₀ k) h := by
    intro τ k hkr hk
    have h_sub : abAvail n π₀ k ⊆ A := abAvail_subset_of_le n π₀ hkr
    set x := bestItem (Equiv.Perm.ofSubtype τ * σ₁) (abAvail n π₀ k) hk
    have hx_k : x ∈ abAvail n π₀ k := bestItem_mem _ _ hk
    rw [bestItem_eq_iff]; refine ⟨hx_k, fun y hy_k ↦ ?_⟩
    have hxA : x ∈ A := h_sub hx_k; have hyA : y ∈ A := h_sub hy_k
    change σ₂.symm ((Equiv.Perm.ofSubtype (τ * ω).symm) x) ≤
      σ₂.symm ((Equiv.Perm.ofSubtype (τ * ω).symm) y)
    rw [Equiv.Perm.ofSubtype_apply_of_mem (τ * ω).symm hxA,
      Equiv.Perm.ofSubtype_apply_of_mem (τ * ω).symm hyA,
      symm_le_symm_iff_permRelOrder A σ₂ ((τ * ω).symm ⟨x, hxA⟩).2 ((τ * ω).symm ⟨y, hyA⟩).2]
    have h_simp : ∀ z : A, (permRelOrder A σ₂).symm ⟨((τ * ω).symm z).1, ((τ * ω).symm z).2⟩ =
        (permRelOrder A σ₁).symm (τ.symm z) := fun z ↦ by
      rw [show (⟨((τ * ω).symm z).1, ((τ * ω).symm z).2⟩ : A) = ω.symm (τ.symm z) from rfl]
      dsimp only [ω, Equiv.symm_trans_apply, Equiv.symm_symm]
      exact (permRelOrder A σ₂).symm_apply_apply _
    rw [h_simp ⟨x, hxA⟩, h_simp ⟨y, hyA⟩,
      ← symm_le_symm_iff_permRelOrder A σ₁ (τ.symm ⟨x, hxA⟩).2 (τ.symm ⟨y, hyA⟩).2]
    have h_le₁ := ((bestItem_eq_iff (Equiv.Perm.ofSubtype τ * σ₁) (abAvail n π₀ k) hk x).mp
      rfl).2 y hy_k
    change σ₁.symm ((Equiv.Perm.ofSubtype τ.symm) x) ≤
      σ₁.symm ((Equiv.Perm.ofSubtype τ.symm) y) at h_le₁
    rwa [Equiv.Perm.ofSubtype_apply_of_mem τ.symm hxA,
      Equiv.Perm.ofSubtype_apply_of_mem τ.symm hyA] at h_le₁
  refine Finset.card_bij (fun τ _ ↦ τ * ω)
    (fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hkr hkn hk ↦ by
      rw [h_equiv τ hkr hk]; exact (Finset.mem_filter.mp hτ).2 k hkr hkn hk⟩)
    (fun _ _ _ _ h ↦ mul_right_cancel h) fun τ' hτ' ↦
      ⟨τ' * ω⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hkr hkn hk ↦ by
        have h_eq := h_equiv (τ' * ω⁻¹) hkr hk; rw [inv_mul_cancel_right] at h_eq
        rw [← h_eq]; exact (Finset.mem_filter.mp hτ').2 k hkr hkn hk⟩, inv_mul_cancel_right τ' ω⟩

private lemma perm_map_powersetCard {α : Type*} [DecidableEq α] {m : ℕ}
    {S Q₁ Q₂ : Finset α} (h₁ : Q₁ ∈ Finset.powersetCard m S) (h₂ : Q₂ ∈ Finset.powersetCard m S) :
    ∃ μ : Equiv.Perm S, Q₁.image (Equiv.Perm.ofSubtype μ) = Q₂ := by
  rcases Finset.mem_powersetCard.mp h₁ with ⟨hQ₁S, hQ₁c⟩
  rcases Finset.mem_powersetCard.mp h₂ with ⟨hQ₂S, hQ₂c⟩
  let p₁ : S → Prop := fun x ↦ x.1 ∈ Q₁; let p₂ : S → Prop := fun x ↦ x.1 ∈ Q₂
  have hp_card : ∀ (Q : Finset α) (hQS : Q ⊆ S), Fintype.card {x : S // x.1 ∈ Q} = Q.card :=
    fun Q hQS ↦ by
      rw [← Fintype.card_coe Q]
      exact Fintype.card_of_bijective (f := fun x : {x : S // x.1 ∈ Q} ↦ (⟨x.1.1, x.2⟩ : Q))
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congr_arg Subtype.val h)),
          fun y ↦ ⟨⟨⟨y.1, hQS y.2⟩, y.2⟩, rfl⟩⟩
  have hp₁ : Fintype.card {x : S // p₁ x} = m := (hp_card Q₁ hQ₁S).trans hQ₁c
  have hp₂ : Fintype.card {x : S // p₂ x} = m := (hp_card Q₂ hQ₂S).trans hQ₂c
  have hc_sub : ∀ (p : S → Prop) [DecidablePred p],
      Fintype.card {x : S // p x} = m → Fintype.card {x : S // ¬ p x} = Fintype.card S - m := by
    intro p _ hp
    have := Fintype.card_sum (α := {x : S // p x}) (β := {x : S // ¬ p x})
    have := Fintype.card_congr (Equiv.sumCompl p); omega
  let e₁ := Fintype.equivOfCardEq (hp₁.trans hp₂.symm)
  let e₂ := Fintype.equivOfCardEq ((hc_sub p₁ hp₁).trans (hc_sub p₂ hp₂).symm)
  let μ : Equiv.Perm S :=
    (Equiv.sumCompl p₁).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p₂))
  refine ⟨μ, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [Finset.card_image_of_injective _ (Equiv.Perm.ofSubtype μ).injective, hQ₁c, hQ₂c])⟩
  rcases Finset.mem_image.mp hy with ⟨x, hxQ₁, rfl⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem μ (hQ₁S hxQ₁)]
  have h_sc : (Equiv.sumCompl p₁).symm ⟨x, hQ₁S hxQ₁⟩ = Sum.inl ⟨⟨x, hQ₁S hxQ₁⟩, hxQ₁⟩ :=
    (Equiv.sumCompl p₁).symm_apply_eq.mpr rfl
  change (Equiv.sumCompl p₂ ((Equiv.sumCongr e₁ e₂)
    ((Equiv.sumCompl p₁).symm ⟨x, hQ₁S hxQ₁⟩))).1 ∈ Q₂
  rw [h_sc]; exact (e₁ ⟨⟨x, hQ₁S hxQ₁⟩, hxQ₁⟩).2

private lemma card_powersetCard_min_eq_choose {n t s m : ℕ} (hm : 1 ≤ m) (hts : t < s)
    (hsn : s + m ≤ n + 1) :
    let T_fin : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ t ≤ (i : ℕ))
    let idx_s : Fin n := ⟨s - 1, by omega⟩
    ((Finset.powersetCard m T_fin).filter (fun Q ↦ idx_s ∈ Q ∧ ∀ j ∈ Q, idx_s ≤ j)).card =
      Nat.choose (n - s) (m - 1) := by
  intro T_fin idx_s
  let S_fin : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ s ≤ (i : ℕ))
  rw [← card_fin_ge_eq_sub n s, ← Finset.card_powersetCard (m - 1) S_fin]; symm
  have h_not_S : ∀ Q' ⊆ S_fin, idx_s ∉ Q' := fun Q' hQ'S h_in ↦ by
    have : s ≤ s - 1 := (Finset.mem_filter.mp (hQ'S h_in)).2; omega
  refine Finset.card_bij (fun Q' _ ↦ insert idx_s Q') (fun Q' hQ' ↦ ?_)
    (fun Q₁ hQ₁ Q₂ hQ₂ h_ins ↦ by
      simpa [Finset.erase_insert (h_not_S Q₁ (Finset.mem_powersetCard.mp hQ₁).1),
        Finset.erase_insert (h_not_S Q₂ (Finset.mem_powersetCard.mp hQ₂).1)] using
        congr_arg (fun X ↦ X.erase idx_s) h_ins) fun Q hQ ↦ ?_
  · rcases Finset.mem_powersetCard.mp hQ' with ⟨hQ'S, hQ'c⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun j hj ↦ ?_,
      by rw [Finset.card_insert_of_notMem (h_not_S Q' hQ'S), hQ'c]; omega⟩,
      Finset.mem_insert_self _ _, fun j hj ↦ ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjQ'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change t ≤ s - 1; omega⟩
      · have := (Finset.mem_filter.mp (hQ'S hjQ')).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjQ'
      · exact le_rfl
      · have := (Finset.mem_filter.mp (hQ'S hjQ')).2
        rw [Fin.le_iff_val_le_val]; change s - 1 ≤ (j : ℕ); omega
  · rcases Finset.mem_filter.mp hQ with ⟨hQT, h_in, h_min⟩
    refine ⟨Q.erase idx_s, Finset.mem_powersetCard.mpr ⟨fun j hj ↦ ?_,
      by rw [Finset.card_erase_of_mem h_in, (Finset.mem_powersetCard.mp hQT).2]⟩,
      Finset.insert_erase h_in⟩
    rcases Finset.mem_erase.mp hj with ⟨hne, hjQ⟩
    have hlt : s - 1 < (j : ℕ) := Fin.lt_def.mp (lt_of_le_of_ne (h_min j hjQ) hne.symm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

private lemma card_right_ofSubtype_bestRankIdx {n t s : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty)
    (hts : t < s) (hsn : s + A.card ≤ n + 1) (σ : Equiv.Perm (Fin n))
    (hP_sub : A.image σ.symm ⊆ Finset.univ.filter (fun i : Fin n ↦ t ≤ (i : ℕ))) :
    let T_fin : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ t ≤ (i : ℕ))
    (((Finset.univ.filter (fun ρ : Equiv.Perm T_fin ↦
      (bestRankIdx (σ * Equiv.Perm.ofSubtype ρ) A hA : ℕ) + 1 = s)).card : ℝ)) =
      (Fintype.card (Equiv.Perm T_fin) : ℝ) * urnTransition n A.card t s := by
  classical
  intro T_fin
  have hm1 : 1 ≤ A.card := Finset.card_pos.mpr hA
  let idx_s : Fin n := ⟨s - 1, by omega⟩; let P_σ : Finset (Fin n) := A.image σ.symm
  have hP_mem : P_σ ∈ Finset.powersetCard A.card T_fin :=
    Finset.mem_powersetCard.mpr ⟨hP_sub, Finset.card_image_of_injective _ σ.symm.injective⟩
  let φ : Equiv.Perm T_fin → {Q // Q ∈ Finset.powersetCard A.card T_fin} := fun ρ ↦
    ⟨P_σ.image (Equiv.Perm.ofSubtype ρ.symm), Finset.mem_powersetCard.mpr ⟨fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨i, hiP, rfl⟩
      rw [Equiv.Perm.ofSubtype_apply_of_mem ρ.symm (hP_sub hiP)]; exact (ρ.symm ⟨i, hP_sub hiP⟩).2,
      by rw [Finset.card_image_of_injective _ (Equiv.Perm.ofSubtype ρ.symm).injective,
           Finset.card_image_of_injective _ σ.symm.injective]⟩⟩
  let K_q := (Finset.univ.filter (fun ρ : Equiv.Perm T_fin ↦ φ ρ = ⟨P_σ, hP_mem⟩)).card
  have hK_q : ∀ q : {Q // Q ∈ Finset.powersetCard A.card T_fin},
      (Finset.univ.filter (fun ρ : Equiv.Perm T_fin ↦ φ ρ = q)).card = K_q := fun q ↦ by
    rcases perm_map_powersetCard q.2 hP_mem with ⟨μ, hμ⟩
    have h_act : ∀ (ρ η : Equiv.Perm T_fin),
        (φ (ρ * η)).1 = (φ ρ).1.image (Equiv.Perm.ofSubtype η⁻¹) := fun ρ η ↦ by
      have h_ms : Equiv.Perm.ofSubtype (ρ * η).symm =
          Equiv.Perm.ofSubtype η⁻¹ * Equiv.Perm.ofSubtype ρ.symm := by
        change Equiv.Perm.ofSubtype ((ρ * η)⁻¹) = _; rw [mul_inv_rev, map_mul]; rfl
      change P_σ.image (Equiv.Perm.ofSubtype (ρ * η).symm) = _
      rw [h_ms, Equiv.Perm.coe_mul, ← Finset.image_image]
    refine Finset.card_bij (fun ρ _ ↦ ρ * μ⁻¹)
      (fun ρ hρ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext <| by
        rw [h_act, inv_inv, (Finset.mem_filter.mp hρ).2, hμ]⟩)
      (fun _ _ _ _ h ↦ mul_right_cancel h) fun ρ' hρ' ↦
        ⟨ρ' * μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext <| by
          rw [h_act, show (φ ρ').1 = P_σ from congr_arg Subtype.val (Finset.mem_filter.mp hρ').2,
            ← hμ, Finset.image_image,
            show ((Equiv.Perm.ofSubtype μ⁻¹ : Equiv.Perm (Fin n)) ∘ Equiv.Perm.ofSubtype μ) = id
              from funext fun x ↦ by
                change (Equiv.Perm.ofSubtype μ⁻¹ * Equiv.Perm.ofSubtype μ) x = x
                rw [← map_mul, inv_mul_cancel, map_one]; rfl, Finset.image_id]⟩,
          mul_inv_cancel_right ρ' μ⟩
  have h_ind_eq : ∀ ρ : Equiv.Perm T_fin,
      ((bestRankIdx (σ * Equiv.Perm.ofSubtype ρ) A hA : ℕ) + 1 = s) ↔
        (idx_s ∈ (φ ρ).1 ∧ ∀ j ∈ (φ ρ).1, idx_s ≤ j) := fun ρ ↦ by
    have h_img : A.image (σ * Equiv.Perm.ofSubtype ρ).symm = (φ ρ).1 := by
      change A.image ((Equiv.Perm.ofSubtype ρ)⁻¹ * σ⁻¹) = _
      rw [Equiv.Perm.coe_mul, ← Finset.image_image]; rfl
    rw [show ((bestRankIdx (σ * Equiv.Perm.ofSubtype ρ) A hA : ℕ) + 1 = s) ↔
          bestRankIdx (σ * Equiv.Perm.ofSubtype ρ) A hA = idx_s from
        ⟨fun h ↦ Fin.ext (by dsimp [idx_s]; omega),
         fun h ↦ by have := congr_arg Fin.val h; dsimp [idx_s] at this; omega⟩]
    change (A.image (σ * Equiv.Perm.ofSubtype ρ).symm).min' _ = idx_s ↔ _
    rw [Finset.min'_eq_iff, h_img]
  let indQ : {Q // Q ∈ Finset.powersetCard A.card T_fin} → ℝ :=
    fun q ↦ if idx_s ∈ q.1 ∧ ∀ j ∈ q.1, idx_s ≤ j then 1 else 0
  have h_lhs_sum : (((Finset.univ.filter (fun ρ : Equiv.Perm T_fin ↦
      (bestRankIdx (σ * Equiv.Perm.ofSubtype ρ) A hA : ℕ) + 1 = s)).card : ℝ)) =
      ∑ ρ : Equiv.Perm T_fin, indQ (φ ρ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by
      dsimp only [indQ]; simp only [h_ind_eq ρ]; split_ifs <;> simp
  have h_rhs_sum : (∑ q : {Q // Q ∈ Finset.powersetCard A.card T_fin}, indQ q) =
      (Nat.choose (n - s) (A.card - 1) : ℝ) := by
    rw [← card_powersetCard_min_eq_choose hm1 hts hsn, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_attach (Finset.powersetCard A.card T_fin)]
    exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [indQ]; split_ifs <;> simp
  have h_pow_card : Fintype.card {Q // Q ∈ Finset.powersetCard A.card T_fin} =
      Nat.choose (n - t) A.card := by
    rw [Fintype.card_coe, Finset.card_powersetCard, card_fin_ge_eq_sub]
  have h_cne : (Nat.choose (n - t) A.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [h_lhs_sum, sum_comp_of_const_fiber φ K_q hK_q indQ, h_rhs_sum,
    card_eq_mul_of_const_fiber φ K_q hK_q, h_pow_card, Nat.cast_mul,
    urnTransition_eq_choose_div hm1 hts hsn]
  field_simp [h_cne]

private lemma abPrefLt_inv_ofSubtype {n m : ℕ} (π₀ : Profile n) {a : Fin n}
    (ha : a ∈ abUnmatched n π₀ m) (τ : Equiv.Perm (abAvail n π₀ m)) (σ : Equiv.Perm (Fin n)) :
    abPrefLt n π₀ a m (Equiv.Perm.ofSubtype τ * σ) ↔ abPrefLt n π₀ a m σ := by
  have h_one : ∀ (τ : Equiv.Perm (abAvail n π₀ m)) (σ : Equiv.Perm (Fin n)),
      abPrefLt n π₀ a m σ → abPrefLt n π₀ a m (Equiv.Perm.ofSubtype τ * σ) :=
    fun τ σ hσ j hj1 hjm hjne ↦ by
      have h_not : bestItem σ (abAvail n π₀ j) hjne ∉ abAvail n π₀ m := by
        rw [hσ j hj1 hjm hjne]
        exact fun h_in ↦ not_mem_abAvail_succ_of_mem_abUnmatched n π₀ hj1
          (abUnmatched_subset_of_le n π₀ hjm.le ha) hjne (abAvail_subset_of_le n π₀ hjm h_in)
      rw [bestItem_ofSubtype_mul_of_notMem (abAvail_subset_of_le n π₀ hjm.le) hjne σ h_not τ]
      exact hσ j hj1 hjm hjne
  exact ⟨fun h ↦ by simpa using h_one τ⁻¹ _ h, h_one τ σ⟩

private lemma card_abPrefLt_rank_div {n r : ℕ} (hr : 1 ≤ r) (π₀ : Profile n) {a : Fin n}
    (ha : a ∈ abUnmatched n π₀ r) (s : ℕ) [DecidablePred (abPrefLt n π₀ a r)] :
    let hA_r := abAvail_nonempty_of_mem_abUnmatched n π₀ ha
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
      abPrefLt n π₀ a r σ ∧ (bestRankIdx σ (abAvail n π₀ r) hA_r : ℕ) + 1 = s)).card : ℝ) /
      ((Finset.univ.filter (abPrefLt n π₀ a r)).card : ℝ) =
      urnProb (abUrnParams n r π₀) s := by
  classical
  have ha_le : ∀ k ≤ r, a ∈ abUnmatched n π₀ k := fun k hk ↦ abUnmatched_subset_of_le n π₀ hk ha
  have hA_le : ∀ k ≤ r, (abAvail n π₀ k).Nonempty :=
    fun k hk ↦ abAvail_nonempty_of_mem_abUnmatched n π₀ (ha_le k hk)
  suffices h_ind : ∀ k, 1 ≤ k → ∀ hk : k ≤ r, ∀ s : ℕ,
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        abPrefLt n π₀ a k σ ∧
          (bestRankIdx σ (abAvail n π₀ k) (hA_le k hk) : ℕ) + 1 = s)).card : ℝ) /
        ((Finset.univ.filter (abPrefLt n π₀ a k)).card : ℝ) =
        urnProb (abUrnParams n k π₀) s by
    convert h_ind r hr le_rfl s
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro hk1_r s
    have h_pos_n : 0 < n := by have := a.isLt; omega
    have : NeZero n := ⟨by omega⟩
    have h_lt1 : ∀ σ : Equiv.Perm (Fin n), abPrefLt n π₀ a 1 σ :=
      fun _ j hj1 hjlt ↦ absurd hjlt (not_lt_of_ge hj1)
    have h_rank1 : ∀ σ : Equiv.Perm (Fin n),
        (bestRankIdx σ (abAvail n π₀ 1) (hA_le 1 hk1_r) : ℕ) + 1 = 1 := fun σ ↦ by
      have h_le0 := bestRankIdx_le_symm_of_mem σ (abAvail n π₀ 1) (hA_le 1 hk1_r)
        (by simp : σ ⟨0, h_pos_n⟩ ∈ abAvail n π₀ 1)
      rw [σ.symm_apply_apply] at h_le0; rw [le_antisymm h_le0 (Fin.zero_le _)]
    rw [abUrnParams_one, urnProb_singleton]
    have h_denom_ne : ((Finset.univ.filter (abPrefLt n π₀ a 1)).card : ℝ) ≠ 0 := by
      rw [Finset.filter_true_of_mem (fun σ _ ↦ h_lt1 σ), Finset.card_univ]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    by_cases hs1 : s = 1
    · subst hs1
      have h_eq1 : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ abPrefLt n π₀ a 1 σ ∧
          (bestRankIdx σ (abAvail n π₀ 1) (hA_le 1 hk1_r) : ℕ) + 1 = 1) =
          Finset.univ.filter (abPrefLt n π₀ a 1) := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, h_lt1 σ, h_rank1 σ, and_self]
      rw [h_eq1, div_self h_denom_ne, ite_eq_left rfl]
    · rw [show (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ abPrefLt n π₀ a 1 σ ∧
          (bestRankIdx σ (abAvail n π₀ 1) (hA_le 1 hk1_r) : ℕ) + 1 = s)).card = 0 from
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun σ _ ⟨_, h⟩ ↦
          hs1 ((h_rank1 σ).symm.trans h).symm), Nat.cast_zero, zero_div, ite_eq_right hs1]
  | succ k hk1 ih =>
    intro hkr s
    have hkr_prev : k ≤ r := Nat.le_of_succ_le hkr
    let A_k := abAvail n π₀ k; let A_k1 := abAvail n π₀ (k + 1)
    let hAk := hA_le k hkr_prev; let hAk1 := hA_le (k + 1) hkr
    let b_k := bestItem (π₀ a) A_k hAk
    have hb_k_not : b_k ∉ A_k1 :=
      not_mem_abAvail_succ_of_mem_abUnmatched n π₀ hk1 (ha_le k hkr_prev) hAk
    have h_step_iff : ∀ σ : Equiv.Perm (Fin n),
        abPrefLt n π₀ a (k + 1) σ ↔ abPrefLt n π₀ a k σ ∧ bestItem σ A_k hAk = b_k := fun σ ↦
      ⟨fun h ↦ ⟨fun j hj1 hjk hjne ↦ h j hj1 (Nat.lt_succ_of_lt hjk) hjne,
        h k hk1 (Nat.lt_succ_self k) hAk⟩,
       fun ⟨h1, h2⟩ j hj1 hjk1 hjne ↦ (lt_or_eq_of_le (Nat.le_of_lt_succ hjk1)).elim
         (fun hlt ↦ h1 j hj1 hlt hjne) (fun h_eq ↦ h_eq ▸ h2)⟩
    have h_inv_Ak := abPrefLt_inv_ofSubtype π₀ (ha_le k hkr_prev)
    have h_orbit_bk : ∀ σ : Equiv.Perm (Fin n),
        A_k.card * (Finset.univ.filter (fun τ : Equiv.Perm A_k ↦
          bestItem (Equiv.Perm.ofSubtype τ * σ) A_k hAk = b_k)).card =
          Fintype.card (Equiv.Perm A_k) := fun σ ↦ by
      let ψ : Equiv.Perm A_k → A_k := fun τ ↦ τ ⟨bestItem σ A_k hAk, bestItem_mem σ A_k hAk⟩
      let y₀ : A_k := ⟨b_k, bestItem_mem (π₀ a) A_k hAk⟩
      have h_fib : ∀ y : A_k, (Finset.univ.filter (fun τ : Equiv.Perm A_k ↦ ψ τ = y)).card =
          (Finset.univ.filter (fun τ : Equiv.Perm A_k ↦ ψ τ = y₀)).card := fun y ↦
        Finset.card_bij (fun τ _ ↦ Equiv.swap y y₀ * τ)
          (fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change (Equiv.swap y y₀) (ψ τ) = y₀
            rw [(Finset.mem_filter.mp hτ).2, Equiv.swap_apply_left]⟩)
          (fun _ _ _ _ h ↦ mul_left_cancel h) fun τ hτ ↦
            ⟨Equiv.swap y y₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change (Equiv.swap y y₀) (ψ τ) = y
              rw [(Finset.mem_filter.mp hτ).2, Equiv.swap_apply_right]⟩, by simp⟩
      have h_mul := card_eq_mul_of_const_fiber ψ _ h_fib
      rw [Fintype.card_coe, mul_comm] at h_mul
      rw [h_mul]; congr 2; ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bestItem_ofSubtype_mul_self]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ Subtype.ext_iff.mp h⟩
    have h_ratio_prev : ∀ t : ℕ, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          abPrefLt n π₀ a (k + 1) σ ∧ (bestRankIdx σ A_k hAk : ℕ) + 1 = t)).card : ℝ) /
          ((Finset.univ.filter (abPrefLt n π₀ a (k + 1))).card : ℝ) =
          urnProb (abUrnParams n k π₀) t := fun t ↦ by
      let K_bk := (Finset.univ.filter (fun τ : Equiv.Perm A_k ↦
        bestItem (Equiv.Perm.ofSubtype τ * (π₀ a)) A_k hAk = b_k)).card
      have hK_const : ∀ σ : Equiv.Perm (Fin n), ((Finset.univ.filter (fun τ : Equiv.Perm A_k ↦
          bestItem (Equiv.Perm.ofSubtype τ * σ) A_k hAk = b_k)).card : ℝ) = (K_bk : ℝ) := fun σ ↦
        congr_arg Nat.cast <| Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr hAk)
          ((h_orbit_bk σ).trans (h_orbit_bk (π₀ a)).symm)
      have hK_ne : (K_bk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [b_k]⟩⟩).ne'
      have h_f1 : Finset.univ.filter (fun σ ↦ abPrefLt n π₀ a (k + 1) σ ∧
          (bestRankIdx σ A_k hAk : ℕ) + 1 = t) = Finset.univ.filter (fun σ ↦
            (abPrefLt n π₀ a k σ ∧ bestItem σ A_k hAk = b_k) ∧
            (bestRankIdx σ A_k hAk : ℕ) + 1 = t) := by ext σ; simp [h_step_iff σ]
      have h_f2 : Finset.univ.filter (abPrefLt n π₀ a (k + 1)) =
          Finset.univ.filter (fun σ ↦ abPrefLt n π₀ a k σ ∧ bestItem σ A_k hAk = b_k) := by
        ext σ; simp [h_step_iff σ]
      rw [h_f1, h_f2, ← ih hkr_prev t]
      exact ratio_eq_of_perm_action
        (fun τ : Equiv.Perm A_k ↦ Equiv.mulLeft (Equiv.Perm.ofSubtype τ))
        (abPrefLt n π₀ a k) (fun σ ↦ bestItem σ A_k hAk = b_k)
        (fun σ ↦ (bestRankIdx σ A_k hAk : ℕ) + 1 = t) h_inv_Ak
        (fun τ σ ↦ by change ((bestRankIdx (Equiv.Perm.ofSubtype τ * σ) A_k hAk : ℕ) + 1 = t) ↔ _
                      rw [bestRankIdx_ofSubtype_mul_self hAk σ τ]) hK_ne (fun σ _ ↦ hK_const σ)
        ⟨π₀ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ _ _ _ ↦ rfl, rfl⟩⟩⟩
    have h_rank_step : ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (σ : Equiv.Perm (Fin n)),
        abPrefLt n π₀ a (k + 1) σ →
          (bestRankIdx σ (abAvail n π₀ j) (hA_le j (hjk.trans hkr_prev)) : ℕ) <
            (bestRankIdx σ (abAvail n π₀ (j + 1))
              (hA_le (j + 1) ((Nat.succ_le_succ hjk).trans hkr)) : ℕ) := by
      intro j hj1 hjk σ hσ
      let hAj := hA_le j (hjk.trans hkr_prev)
      let hAj1 := hA_le (j + 1) ((Nat.succ_le_succ hjk).trans hkr)
      have h_le : bestRankIdx σ (abAvail n π₀ j) hAj ≤
          bestRankIdx σ (abAvail n π₀ (j + 1)) hAj1 := by
        simpa using bestRankIdx_le_symm_of_mem σ (abAvail n π₀ j) hAj
          (abAvail_subset_of_le n π₀ (Nat.le_succ j) (bestItem_mem σ _ hAj1))
      have h_ne : bestRankIdx σ (abAvail n π₀ j) hAj ≠
          bestRankIdx σ (abAvail n π₀ (j + 1)) hAj1 := fun h_eq ↦ by
        have h_item : bestItem σ (abAvail n π₀ j) hAj =
            bestItem σ (abAvail n π₀ (j + 1)) hAj1 := by rw [bestItem_def, bestItem_def, h_eq]
        rw [hσ j hj1 (Nat.lt_succ_of_le hjk) hAj] at h_item
        exact not_mem_abAvail_succ_of_mem_abUnmatched n π₀ hj1
          (ha_le j (hjk.trans hkr_prev)) hAj (h_item ▸ bestItem_mem _ _ hAj1)
      exact lt_of_le_of_ne h_le (Fin.val_ne_of_ne h_ne)
    have h_rank_ge : ∀ σ : Equiv.Perm (Fin n), abPrefLt n π₀ a (k + 1) σ →
        k ≤ (bestRankIdx σ A_k hAk : ℕ) + 1 ∧
          (bestRankIdx σ A_k hAk : ℕ) + 1 < (bestRankIdx σ A_k1 hAk1 : ℕ) + 1 := fun σ hσ ↦ by
      have h_mono : ∀ m, 1 ≤ m → ∀ hm : m ≤ k,
          m ≤ (bestRankIdx σ (abAvail n π₀ m) (hA_le m (hm.trans hkr_prev)) : ℕ) + 1 := by
        intro m hm1
        induction m, hm1 using Nat.le_induction with
        | base => intro _; omega
        | succ j hj1 ihj =>
          intro hjk; have := ihj (Nat.le_of_succ_le hjk)
          have := h_rank_step hj1 (Nat.le_of_succ_le hjk) σ hσ; omega
      exact ⟨h_mono k hk1 le_rfl, Nat.add_lt_add_right (h_rank_step hk1 le_rfl σ hσ) 1⟩
    have h_rank_ub : ∀ σ : Equiv.Perm (Fin n),
        ((bestRankIdx σ A_k1 hAk1 : ℕ) + 1) + A_k1.card ≤ n + 1 := fun σ ↦ by
      set idx := bestRankIdx σ A_k1 hAk1
      have h_card := Finset.card_le_card (s := A_k1.image σ.symm)
        (t := Finset.univ.filter (fun i : Fin n ↦ (idx : ℕ) ≤ (i : ℕ))) fun i hi ↦ by
          rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, bestRankIdx_le_symm_of_mem σ A_k1 hAk1 hx⟩
      rw [Finset.card_image_of_injective _ σ.symm.injective, card_fin_ge_eq_sub] at h_card
      have := idx.isLt; omega
    have hAk1_le_n : A_k1.card ≤ n := by simpa using Finset.card_le_univ A_k1
    by_cases hs_lt : s < k + 1
    · rw [show (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          abPrefLt n π₀ a (k + 1) σ ∧ (bestRankIdx σ A_k1 hAk1 : ℕ) + 1 = s)).card = 0 from
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun σ _ ⟨hσ, hs_eq⟩ ↦ by
          have := h_rank_ge σ hσ; omega), Nat.cast_zero, zero_div,
        urnProb_eq_zero_of_lt_length (by rw [length_abUrnParams]; exact hs_lt)]
    · push Not at hs_lt
      by_cases hs_gt : n - A_k1.card + 1 < s
      · have hne_p : abUrnParams n (k + 1) π₀ ≠ [] := List.ne_nil_of_length_pos (by simp)
        have h_hd : ∀ (l : List ℕ) (h : l ≠ []), l.head h = l.headD 0 :=
          fun l h ↦ by cases l with | nil => contradiction | cons _ _ => rfl
        have h_ld : ∀ (l : List ℕ) (h : l ≠ []), l.getLast h = l.getLastD 0 :=
          fun l h ↦ by cases l with | nil => contradiction | cons _ _ => rfl
        rw [show (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
            abPrefLt n π₀ a (k + 1) σ ∧ (bestRankIdx σ A_k1 hAk1 : ℕ) + 1 = s)).card = 0 from
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun σ _ ⟨_, hs_eq⟩ ↦ by
            have := h_rank_ub σ; omega), Nat.cast_zero, zero_div,
          urnProb_eq_zero_of_gt hne_p (by
            rw [h_hd _ hne_p, h_ld _ hne_p, headD_abUrnParams (by omega) π₀ 0,
              getLastD_abUrnParams (by omega) π₀ 0]; exact hs_gt)]
      · push Not at hs_gt
        have h_sn : s + A_k1.card ≤ n + 1 := by omega
        have h_headD := headD_abUrnParams (by omega : 1 ≤ k + 1) π₀ 0
        have h_lastD := getLastD_abUrnParams (by omega : 1 ≤ k + 1) π₀ 0
        rw [urnProb_recurrence (by rw [length_abUrnParams]; omega)
          (by rw [length_abUrnParams]; exact hs_lt) (by rw [h_headD, h_lastD]; exact hs_gt),
          length_abUrnParams, Nat.add_sub_cancel, dropLast_abUrnParams, h_headD, h_lastD]
        have h_part : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
            abPrefLt n π₀ a (k + 1) σ ∧ (bestRankIdx σ A_k1 hAk1 : ℕ) + 1 = s)).card =
            ∑ t ∈ Finset.Ico k s, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
              (abPrefLt n π₀ a (k + 1) σ ∧ (bestRankIdx σ A_k hAk : ℕ) + 1 = t) ∧
                (bestRankIdx σ A_k1 hAk1 : ℕ) + 1 = s)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext σ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_Ico]
            exact ⟨fun ⟨hσ, hs_eq⟩ ↦ ⟨(bestRankIdx σ A_k hAk : ℕ) + 1,
              ⟨(h_rank_ge σ hσ).1, hs_eq ▸ (h_rank_ge σ hσ).2⟩, ⟨hσ, rfl⟩, hs_eq⟩,
              fun ⟨_, _, ⟨hσ, _⟩, hs_eq⟩ ↦ ⟨hσ, hs_eq⟩⟩
          · exact fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦
              hne (h₁.1.2.symm.trans h₂.1.2)
        rw [h_part, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        rw [← h_ratio_prev t, div_mul_eq_mul_div]; congr 1
        let T_fin : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ t ≤ (i : ℕ))
        let S_pred : Equiv.Perm (Fin n) → Prop := fun σ ↦
          abPrefLt n π₀ a (k + 1) σ ∧ (bestRankIdx σ A_k hAk : ℕ) + 1 = t
        have h_inv_right : ∀ (ρ : Equiv.Perm T_fin) (σ : Equiv.Perm (Fin n)),
            S_pred (σ * Equiv.Perm.ofSubtype ρ) ↔ S_pred σ := by
          have h_dir : ∀ (ρ : Equiv.Perm T_fin) (σ : Equiv.Perm (Fin n)),
              S_pred σ → S_pred (σ * Equiv.Perm.ofSubtype ρ) := fun ρ σ ⟨hσ, ht_eq⟩ ↦ by
            have h_keep : ∀ i : Fin n, (i : ℕ) < t → (σ * Equiv.Perm.ofSubtype ρ) i = σ i :=
              fun i hi ↦ by
                change σ ((Equiv.Perm.ofSubtype ρ) i) = σ i
                rw [Equiv.Perm.ofSubtype_apply_of_not_mem ρ (by simp [T_fin, not_le.mpr hi])]
            have h_best_le : ∀ {j : ℕ} (_ : 1 ≤ j) (hjk : j ≤ k),
                let hAj := hA_le j (hjk.trans hkr_prev)
                bestRankIdx (σ * Equiv.Perm.ofSubtype ρ) (abAvail n π₀ j) hAj =
                  bestRankIdx σ (abAvail n π₀ j) hAj ∧
                bestItem (σ * Equiv.Perm.ofSubtype ρ) (abAvail n π₀ j) hAj =
                  bestItem σ (abAvail n π₀ j) hAj := by
              intro j _ hjk hAj
              set idx_j := bestRankIdx σ (abAvail n π₀ j) hAj
              have h_idx_le : idx_j ≤ bestRankIdx σ A_k hAk := by
                simpa using bestRankIdx_le_symm_of_mem σ (abAvail n π₀ j) hAj
                  (abAvail_subset_of_le n π₀ hjk (bestItem_mem σ A_k hAk))
              have h_idx_lt_t : (idx_j : ℕ) < t := by
                have : (idx_j : ℕ) ≤ (bestRankIdx σ A_k hAk : ℕ) := h_idx_le; omega
              have h_at_idx := h_keep idx_j h_idx_lt_t
              have h_mem_j : (σ * Equiv.Perm.ofSubtype ρ) idx_j ∈ abAvail n π₀ j := by
                rw [h_at_idx, ← bestItem_def]; exact bestItem_mem σ _ hAj
              have h_le1 : bestRankIdx (σ * Equiv.Perm.ofSubtype ρ) (abAvail n π₀ j) hAj ≤
                  idx_j := by
                have h_raw := bestRankIdx_le_symm_of_mem (σ * Equiv.Perm.ofSubtype ρ)
                  (abAvail n π₀ j) hAj h_mem_j
                rwa [Equiv.symm_apply_apply] at h_raw
              have h_ge1 : idx_j ≤
                  bestRankIdx (σ * Equiv.Perm.ofSubtype ρ) (abAvail n π₀ j) hAj := by
                by_contra h_lt; push Not at h_lt
                have h_mem' := bestItem_mem (σ * Equiv.Perm.ofSubtype ρ) (abAvail n π₀ j) hAj
                rw [bestItem_def, h_keep _ (lt_trans h_lt h_idx_lt_t)] at h_mem'
                exact not_mem_of_lt_bestRankIdx σ (abAvail n π₀ j) hAj h_lt h_mem'
              have h_eq_idx := le_antisymm h_le1 h_ge1
              exact ⟨h_eq_idx, by rw [bestItem_def, h_eq_idx, h_at_idx, ← bestItem_def]⟩
            exact ⟨fun j hj1 hjk1 hjne ↦ (h_best_le hj1 (Nat.le_of_lt_succ hjk1)).2.trans
              (hσ j hj1 hjk1 hjne), by rw [(h_best_le hk1 le_rfl).1, ht_eq]⟩
          exact fun ρ σ ↦ ⟨fun h ↦ by simpa using h_dir ρ⁻¹ _ h, h_dir ρ σ⟩
        have h_act := card_filter_mul_card_of_perm_action
          (fun ρ : Equiv.Perm T_fin ↦ Equiv.mulRight (Equiv.Perm.ofSubtype ρ)) S_pred
          (fun σ ↦ (bestRankIdx σ A_k1 hAk1 : ℕ) + 1 = s) h_inv_right
          ((Fintype.card (Equiv.Perm T_fin) : ℝ) * urnTransition n A_k1.card t s)
          fun σ ⟨hσ, ht_eq⟩ ↦ card_right_ofSubtype_bestRankIdx hAk1 ht.2 h_sn σ fun i hi ↦ by
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            have h_le_k := bestRankIdx_le_symm_of_mem σ A_k hAk
              (abAvail_subset_of_le n π₀ (Nat.le_succ k) hx)
            have h_ne_k : bestRankIdx σ A_k hAk ≠ σ.symm x := fun h_eq ↦ by
              have h_app : σ (bestRankIdx σ A_k hAk) = x := by rw [h_eq, σ.apply_symm_apply]
              rw [← bestItem_def, ((h_step_iff σ).mp hσ).2] at h_app; exact hb_k_not (h_app ▸ hx)
            have : (bestRankIdx σ A_k hAk : ℕ) < (σ.symm x : ℕ) :=
              lt_of_le_of_ne h_le_k (Fin.val_ne_of_ne h_ne_k)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hG : (Fintype.card (Equiv.Perm T_fin) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        exact mul_left_cancel₀ hG (by rw [h_act]; ring)

private lemma card_abAgentFiber_abAgentBidRank_div {n r : ℕ} (hr : 1 ≤ r) (π₀ : Profile n)
    {a : Fin n} (ha : a ∈ abUnmatched n π₀ r) (s : ℕ) [DecidablePred (· ∈ abAgentFiber n π₀ a)] :
    let hA_r := abAvail_nonempty_of_mem_abUnmatched n π₀ ha
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
      σ ∈ abAgentFiber n π₀ a ∧ (bestRankIdx σ (abAvail n π₀ r) hA_r : ℕ) + 1 = s)).card : ℝ) /
      ((Finset.univ.filter (· ∈ abAgentFiber n π₀ a)).card : ℝ) =
      urnProb (abUrnParams n r π₀) s := by
  classical
  intro hA_r
  have hr_le_n : r ≤ n := by
    by_contra h_gt
    exact Finset.notMem_empty a
      (abUnmatched_add_one_eq_empty n π₀ ▸ abUnmatched_subset_of_le n π₀ (by omega) ha)
  let A_r := abAvail n π₀ r
  let K_ge := (Finset.univ.filter (fun τ : Equiv.Perm A_r ↦
    abPrefGe n π₀ a r (Equiv.Perm.ofSubtype τ * (π₀ a)))).card
  have hK_ne : (K_ge : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ _ ↦ by simp⟩⟩).ne'
  have h_f1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
      σ ∈ abAgentFiber n π₀ a ∧ (bestRankIdx σ A_r hA_r : ℕ) + 1 = s)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        (abPrefLt n π₀ a r σ ∧ abPrefGe n π₀ a r σ) ∧
        (bestRankIdx σ A_r hA_r : ℕ) + 1 = s)).card := by
    congr 1; ext σ; simp [mem_abAgentFiber_iff_prefLt_and_prefGe hr hr_le_n]
  have h_f2 : (Finset.univ.filter (· ∈ abAgentFiber n π₀ a)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        abPrefLt n π₀ a r σ ∧ abPrefGe n π₀ a r σ)).card := by
    congr 1; ext σ; simp [mem_abAgentFiber_iff_prefLt_and_prefGe hr hr_le_n]
  rw [h_f1, h_f2, ← card_abPrefLt_rank_div hr π₀ ha s]
  exact ratio_eq_of_perm_action (fun τ : Equiv.Perm A_r ↦ Equiv.mulLeft (Equiv.Perm.ofSubtype τ))
    (abPrefLt n π₀ a r) (abPrefGe n π₀ a r) (fun σ ↦ (bestRankIdx σ A_r hA_r : ℕ) + 1 = s)
    (abPrefLt_inv_ofSubtype π₀ ha)
    (fun τ σ ↦ by change ((bestRankIdx (Equiv.Perm.ofSubtype τ * σ) A_r hA_r : ℕ) + 1 = s) ↔ _
                  rw [bestRankIdx_ofSubtype_mul_self hA_r σ τ])
    hK_ne (fun σ _ ↦ congr_arg Nat.cast (card_abPrefGe_orbit_eq π₀ a σ (π₀ a)))
    ⟨π₀ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_abAgentFiber_iff_prefLt_and_prefGe hr hr_le_n π₀ a (π₀ a)).mp fun _ _ ↦ rfl⟩⟩

/-- Conditional joint independence and exact without-replacement urn distribution of round-`r`
preference ranks `(abAgentBidRank n π r a)_{a ∈ S₀}` given `abSimpleModel n` (Equation
). -/
theorem condProb_abAgentBidRank_forall_eq {n r : ℕ} (hr : 1 ≤ r) (π₀ : Profile n)
    {S₀ : Finset (Fin n)} (hS₀ : S₀ ⊆ abUnmatched n π₀ r) (f : Fin n → ℕ) :
    (ProbabilityTheory.cond (icMeasure n) (abSimpleModel n ⁻¹' {abSimpleModel n π₀})).real
        {π | ∀ a ∈ S₀, abAgentBidRank n π r a = f a} =
      ∏ a ∈ S₀, urnProb (abUrnParams n r π₀) (f a) := by
  classical
  let μ := ProbabilityTheory.cond (icMeasure n) (abSimpleModel n ⁻¹' {abSimpleModel n π₀})
  have : IsProbabilityMeasure μ := isProbabilityMeasure_cond_icMeasure ⟨π₀, rfl⟩
  let g : Fin n → Equiv.Perm (Fin n) → ℝ := fun a σ ↦
    if ha : a ∈ S₀ then
      if (bestRankIdx σ (abAvail n π₀ r)
        (abAvail_nonempty_of_mem_abUnmatched n π₀ (hS₀ ha)) : ℕ) + 1 = f a then 1 else 0
    else 1
  have h_ae : ({π | ∀ a ∈ S₀, abAgentBidRank n π r a = f a}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[μ]
      fun π ↦ ∏ a : Fin n, g a (π a) := by
    filter_upwards [ae_cond_mem (@MeasurableSet.of_discrete (Profile n) _ _ _)] with π hπ
    have hU := abUnmatched_eq_of_abSimpleModel_eq hπ r
    have hA := abAvail_eq_of_abSimpleModel_eq hπ r
    have h_rank : ∀ (a : Fin n) (ha : a ∈ S₀), abAgentBidRank n π r a =
        (bestRankIdx (π a) (abAvail n π₀ r)
          (abAvail_nonempty_of_mem_abUnmatched n π₀ (hS₀ ha)) : ℕ) + 1 := fun a ha ↦ by
      have haU : a ∈ abUnmatched n π r := hU ▸ hS₀ ha
      have hAne := abAvail_nonempty_of_mem_abUnmatched n π haU
      rw [abAgentBidRank_def, dite_eq_left ⟨haU, hAne⟩]; congr 2
      rw [← symm_bestItem_eq_bestRankIdx, ← symm_bestItem_eq_bestRankIdx,
        bestItem_congr_set hA hAne (hA ▸ hAne)]
    rw [← Finset.prod_subset (Finset.subset_univ S₀)
      (fun a _ ha ↦ by dsimp only [g]; rw [dite_eq_right ha])]
    by_cases hall : ∀ a ∈ S₀, abAgentBidRank n π r a = f a
    · rw [Set.indicator_of_mem hall]
      symm; exact Finset.prod_eq_one fun a ha ↦ by
        dsimp only [g]; rw [dite_eq_left ha, ite_eq_left (by rw [← h_rank a ha]; exact hall a ha)]
    · rw [Set.indicator_of_notMem hall]; push Not at hall
      rcases hall with ⟨a, ha, hne⟩
      symm; exact Finset.prod_eq_zero ha (by
        dsimp only [g]; rw [dite_eq_left ha, ite_eq_right (by rw [← h_rank a ha]; exact hne)])
  let F_fin : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun a ↦ Finset.univ.filter (fun σ ↦ σ ∈ abAgentFiber n π₀ a)
  let γ := ∀ a : Fin n, F_fin a
  have : Nonempty γ :=
    ⟨fun a ↦ ⟨π₀ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩⟩⟩
  let Φ : γ → Profile n := fun h a ↦ (h a).1
  have hΦ_inj : Function.Injective Φ := fun _ _ h ↦ funext fun a ↦ Subtype.ext (congr_fun h a)
  have hΦ_range : Set.range Φ = abSimpleModel n ⁻¹' {abSimpleModel n π₀} := by
    ext π; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff,
      abSimpleModel_eq_iff_forall_mem_fiber]
    exact ⟨fun ⟨h, hh⟩ a ↦ hh ▸ (Finset.mem_filter.mp (h a).2).2,
      fun h ↦ ⟨fun a ↦ ⟨π a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a⟩⟩, rfl⟩⟩
  have h_ps : (∑ h : γ, ∏ a : Fin n, g a (h a).1) = ∏ a : Fin n, ∑ σ : F_fin a, g a σ.1 :=
    (Fintype.prod_sum (fun a (σ : F_fin a) ↦ g a σ.1)).symm
  rw [measureReal_eq_integral_indicator_one, integral_congr_ae h_ae,
    integral_cond_icMeasure_of_inj_range hΦ_inj hΦ_range, Fintype.card_pi, Nat.cast_prod,
    ← Finset.prod_inv_distrib]
  dsimp only [Φ]
  rw [h_ps, ← Finset.prod_mul_distrib, ← Finset.prod_subset (Finset.subset_univ S₀)]
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [Fintype.card_coe, Finset.sum_coe_sort (F_fin a) (g a),
      ← card_abAgentFiber_abAgentBidRank_div hr π₀ (hS₀ ha) (f a), div_eq_inv_mul]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter (p := fun σ ↦ σ ∈ abAgentFiber n π₀ a)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp only [g]; rw [dite_eq_left ha]
    by_cases h1 : σ ∈ abAgentFiber n π₀ a <;>
      by_cases h2 : (bestRankIdx σ (abAvail n π₀ r)
        (abAvail_nonempty_of_mem_abUnmatched n π₀ (hS₀ ha)) : ℕ) + 1 = f a <;>
      simp [h1, h2]
  · intro a _ ha
    rw [Fintype.card_coe, Finset.sum_coe_sort (F_fin a) (g a)]
    have h_ne : ((F_fin a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨π₀ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩⟩).ne'
    simp only [g, dite_eq_right ha, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ h_ne

/-- Exact conditional urn law given `abSimpleModel n` (Equation ). -/
theorem condProb_abAgentBidRank_eq_urnProb {n r : ℕ} (hr : 1 ≤ r) (π₀ : Profile n)
    {a : Fin n} (ha : a ∈ abUnmatched n π₀ r) (s : ℕ) :
    (ProbabilityTheory.cond (icMeasure n) (abSimpleModel n ⁻¹' {abSimpleModel n π₀})).real
        {π | abAgentBidRank n π r a = s} = urnProb (abUrnParams n r π₀) s := by
  simpa using condProb_abAgentBidRank_forall_eq hr π₀ (Finset.singleton_subset_iff.mpr ha)
    (fun _ ↦ s)

/-- Indicator-form conditional expectation of `abAgentBidRank n π r a = s` given
`abSimpleModel n` (Equation ). -/
theorem condMean_indicator_abAgentBidRank_eq_urnProb {n r : ℕ} (hr : 1 ≤ r) (π₀ : Profile n)
    {a : Fin n} (ha : a ∈ abUnmatched n π₀ r) (s : ℕ) :
    condMean (icMeasure n) (abSimpleModel n)
        ({π | abAgentBidRank n π r a = s}.indicator (fun _ ↦ (1 : ℝ))) π₀ =
      urnProb (abUrnParams n r π₀) s := by
  let μ := ProbabilityTheory.cond (icMeasure n) (abSimpleModel n ⁻¹' {abSimpleModel n π₀})
  have : IsProbabilityMeasure μ := isProbabilityMeasure_cond_icMeasure ⟨π₀, rfl⟩
  change ∫ π, _ ∂μ = _
  rw [← measureReal_eq_integral_indicator_one]
  exact condProb_abAgentBidRank_eq_urnProb hr π₀ ha s

private lemma ae_card_filter_abAgentBidRank_eq_sum {n r s : ℕ} (S : Profile n → Finset (Fin n))
    (hS_meas : ∀ π₁ π₂, abSimpleModel n π₁ = abSimpleModel n π₂ → S π₁ = S π₂) (π₀ : Profile n) :
    (fun π ↦ (((S π).filter (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ)) =ᵐ[
      ProbabilityTheory.cond (icMeasure n) (abSimpleModel n ⁻¹' {abSimpleModel n π₀})]
      fun π ↦ ∑ a ∈ S π₀, ({π' | abAgentBidRank n π' r a = s}.indicator (fun _ ↦ (1 : ℝ))) π := by
  filter_upwards [ae_cond_mem (@MeasurableSet.of_discrete (Profile n) _ _ _)] with π hπ
  rw [hS_meas π π₀ hπ, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    by_cases h_eq : abAgentBidRank n π r a = s <;> simp [h_eq]

/-- Conditional expectation of the count of agents in any `abSimpleModel n`-measurable subset
`S π ⊆ abUnmatched n π r` whose round-`r` bid rank equals `s`. -/
theorem condMean_filter_abAgentBidRank_eq {n r s : ℕ} (hr : 1 ≤ r)
    (S : Profile n → Finset (Fin n))
    (hS_meas : ∀ π₁ π₂, abSimpleModel n π₁ = abSimpleModel n π₂ → S π₁ = S π₂)
    (hS_sub : ∀ π, S π ⊆ abUnmatched n π r) (π₀ : Profile n) :
    condMean (icMeasure n) (abSimpleModel n)
        (fun π ↦ (((S π).filter (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ)) π₀ =
      ((S π₀).card : ℝ) * urnProb (abUrnParams n r π₀) s := by
  let μ := ProbabilityTheory.cond (icMeasure n) (abSimpleModel n ⁻¹' {abSimpleModel n π₀})
  have : IsProbabilityMeasure μ := isProbabilityMeasure_cond_icMeasure ⟨π₀, rfl⟩
  change ∫ π, _ ∂μ = _
  rw [integral_congr_ae (ae_card_filter_abAgentBidRank_eq_sum S hS_meas π₀),
    integral_finset_sum_finite]
  trans ∑ _a ∈ S π₀, urnProb (abUrnParams n r π₀) s
  · exact Finset.sum_congr rfl fun a ha ↦
      condMean_indicator_abAgentBidRank_eq_urnProb hr π₀ (hS_sub π₀ ha) s
  · rw [Finset.sum_const, nsmul_eq_mul]

/-- Conditional variance-to-mean bound for the count of agents in any `abSimpleModel n`-measurable
subset `S π ⊆ abUnmatched n π r` whose round-`r` bid rank equals `s`. -/
theorem condVar_filter_abAgentBidRank_le_condMean {n r s : ℕ} (hr : 1 ≤ r)
    (S : Profile n → Finset (Fin n))
    (hS_meas : ∀ π₁ π₂, abSimpleModel n π₁ = abSimpleModel n π₂ → S π₁ = S π₂)
    (hS_sub : ∀ π, S π ⊆ abUnmatched n π r) (π₀ : Profile n) :
    condVar (icMeasure n) (abSimpleModel n)
        (fun π ↦ (((S π).filter (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ)) π₀ ≤
      condMean (icMeasure n) (abSimpleModel n)
        (fun π ↦ (((S π).filter (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ)) π₀ := by
  let μ := ProbabilityTheory.cond (icMeasure n) (abSimpleModel n ⁻¹' {abSimpleModel n π₀})
  have : IsProbabilityMeasure μ := isProbabilityMeasure_cond_icMeasure ⟨π₀, rfl⟩
  let X : Profile n → ℝ :=
    fun π ↦ (((S π).filter (fun a ↦ abAgentBidRank n π r a = s)).card : ℝ)
  let I : Fin n → Profile n → ℝ :=
    fun a ↦ {π | abAgentBidRank n π r a = s}.indicator (fun _ ↦ (1 : ℝ))
  let p : ℝ := urnProb (abUrnParams n r π₀) s
  have h_ae : X =ᵐ[μ] fun π ↦ ∑ a ∈ S π₀, I a π :=
    ae_card_filter_abAgentBidRank_eq_sum S hS_meas π₀
  have h_mean : ∫ π, X π ∂μ = ((S π₀).card : ℝ) * p :=
    condMean_filter_abAgentBidRank_eq hr S hS_meas hS_sub π₀
  have h_pair : ∀ a ∈ S π₀, ∀ b ∈ S π₀, ∫ π, I a π * I b π ∂μ = if a = b then p else p * p := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl]
      rw [show (fun π ↦ I a π * I a π) = I a from funext fun π ↦ by
        dsimp only [I]; by_cases h : abAgentBidRank n π r a = s <;> simp [h],
        ← measureReal_eq_integral_indicator_one]
      exact condProb_abAgentBidRank_eq_urnProb hr π₀ (hS_sub π₀ ha) s
    · rw [ite_eq_right hab,
        show (fun π ↦ I a π * I b π) =
            {π | ∀ c ∈ ({a, b} : Finset (Fin n)), abAgentBidRank n π r c = s}.indicator
              (fun _ ↦ (1 : ℝ)) from funext fun π ↦ by
          dsimp only [I]
          by_cases h1 : abAgentBidRank n π r a = s <;>
            by_cases h2 : abAgentBidRank n π r b = s <;> simp [h1, h2],
        ← measureReal_eq_integral_indicator_one]
      have h_sub_pair : ({a, b} : Finset (Fin n)) ⊆ abUnmatched n π₀ r := fun c hc ↦
        (Finset.mem_insert.mp hc).elim (fun h ↦ h ▸ hS_sub π₀ ha)
          (fun h ↦ Finset.mem_singleton.mp h ▸ hS_sub π₀ hb)
      have h_prod := condProb_abAgentBidRank_forall_eq hr π₀ h_sub_pair (fun _ ↦ s)
      rwa [Finset.prod_pair hab] at h_prod
  have h_sq_int : ∫ π, (X ^ 2) π ∂μ =
      ((S π₀).card : ℝ) * p + ((S π₀).card : ℝ) * (((S π₀).card : ℝ) - 1) * (p * p) := by
    have h_ae_sq : (fun π ↦ (X ^ 2) π) =ᵐ[μ] fun π ↦ ∑ a ∈ S π₀, ∑ b ∈ S π₀, I a π * I b π := by
      filter_upwards [h_ae] with π hπ; change (X π) ^ 2 = _; rw [hπ, sq, Finset.sum_mul_sum]
    rw [integral_congr_ae h_ae_sq, integral_finset_sum_finite]
    trans ∑ a ∈ S π₀, ∑ b ∈ S π₀, if a = b then p else p * p
    · exact Finset.sum_congr rfl fun a ha ↦ by
        rw [integral_finset_sum_finite]; exact Finset.sum_congr rfl fun b hb ↦ h_pair a ha b hb
    · have h_inner : ∀ a ∈ S π₀, (∑ b ∈ S π₀, if a = b then p else p * p) =
          p + (((S π₀).card : ℝ) - 1) * (p * p) := fun a ha ↦ by
        rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl]; congr 1
        rw [Finset.sum_congr rfl fun b hb ↦ ite_eq_right (Finset.ne_of_mem_erase hb).symm,
          Finset.sum_const, Finset.card_erase_of_mem ha, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_pos.mpr ⟨a, ha⟩), Nat.cast_one]
      rw [Finset.sum_congr rfl h_inner, Finset.sum_const, nsmul_eq_mul]; ring
  change ProbabilityTheory.variance X μ ≤ ∫ π, X π ∂μ
  rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete, h_sq_int, h_mean]
  have h_nonneg : 0 ≤ ((S π₀).card : ℝ) * p ^ 2 := by positivity
  nlinarith

/-- Conditional expectation of `abBiddingCount n r s θ` (`N_n(r, s, θ)`) given `abSimpleModel n`. -/
theorem condMean_abBiddingCount_eq (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (s : ℕ) (θ : ℝ) (π : Profile n) :
    condMean (icMeasure n) (abSimpleModel n) (abBiddingCount n r s θ) π =
      abAgentCount n r θ π * urnProb (abUrnParams n r π) s := by
  rw [show abBiddingCount n r s θ = _ from funext (abBiddingCount_def n r s θ), abAgentCount_def]
  exact condMean_filter_abAgentBidRank_eq hr (s := s)
    (fun π' ↦ abUnmatched n π' r ∩ initialAgents n θ)
    (fun _ _ h_eq ↦ by rw [abUnmatched_eq_of_abSimpleModel_eq h_eq r])
    (fun _ ↦ Finset.inter_subset_left) π

/-- Conditional variance-to-mean bound for `abBiddingCount n r s θ` given `abSimpleModel n`. -/
theorem condVar_abBiddingCount_le_condMean (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (s : ℕ) (θ : ℝ)
    (π : Profile n) :
    condVar (icMeasure n) (abSimpleModel n) (abBiddingCount n r s θ) π ≤
      condMean (icMeasure n) (abSimpleModel n) (abBiddingCount n r s θ) π := by
  rw [show abBiddingCount n r s θ = _ from funext (abBiddingCount_def n r s θ)]
  exact condVar_filter_abAgentBidRank_le_condMean hr (s := s)
    (fun π' ↦ abUnmatched n π' r ∩ initialAgents n θ)
    (fun _ _ h_eq ↦ by rw [abUnmatched_eq_of_abSimpleModel_eq h_eq r])
    (fun _ ↦ Finset.inter_subset_left) π

/-- Conditional expectation of `abUnmatchedBiddingCount n r s θ` (`U_n(r, s, θ)`) given
`abSimpleModel n`. -/
theorem condMean_abUnmatchedBiddingCount_eq (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (s : ℕ) (θ : ℝ)
    (π : Profile n) :
    condMean (icMeasure n) (abSimpleModel n) (abUnmatchedBiddingCount n r s θ) π =
      abAgentCount n (r + 1) θ π * urnProb (abUrnParams n r π) s := by
  rw [show abUnmatchedBiddingCount n r s θ = _ from funext (abUnmatchedBiddingCount_def n r s θ),
    abAgentCount_def]
  exact condMean_filter_abAgentBidRank_eq hr (s := s)
    (fun π' ↦ abUnmatched n π' (r + 1) ∩ initialAgents n θ)
    (fun _ _ h_eq ↦ by rw [abUnmatched_eq_of_abSimpleModel_eq h_eq (r + 1)])
    (fun π' ↦ Finset.inter_subset_left.trans (abUnmatched_subset_of_le n π' (Nat.le_succ r))) π

/-- Conditional variance-to-mean bound for `abUnmatchedBiddingCount n r s θ` given
`abSimpleModel n`. -/
theorem condVar_abUnmatchedBiddingCount_le_condMean (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (s : ℕ) (θ : ℝ)
    (π : Profile n) :
    condVar (icMeasure n) (abSimpleModel n) (abUnmatchedBiddingCount n r s θ) π ≤
      condMean (icMeasure n) (abSimpleModel n) (abUnmatchedBiddingCount n r s θ) π := by
  rw [show abUnmatchedBiddingCount n r s θ = _ from funext (abUnmatchedBiddingCount_def n r s θ)]
  exact condVar_filter_abAgentBidRank_le_condMean hr (s := s)
    (fun π' ↦ abUnmatched n π' (r + 1) ∩ initialAgents n θ)
    (fun _ _ h_eq ↦ by rw [abUnmatched_eq_of_abSimpleModel_eq h_eq (r + 1)])
    (fun π' ↦ Finset.inter_subset_left.trans (abUnmatched_subset_of_le n π' (Nat.le_succ r))) π

/-- Single-agent expectation identity against any `abSimpleModel n`-measurable weight `Z` supported
on `{π | a ∈ abUnmatched n π r}`. -/
theorem integral_mul_indicator_abAgentBidRank_eq {n r s : ℕ} (hr : 1 ≤ r) (a : Fin n)
    (Z : Profile n → ℝ)
    (hZ_meas : ∀ π₁ π₂, abSimpleModel n π₁ = abSimpleModel n π₂ → Z π₁ = Z π₂)
    (hZ_supp : ∀ π, Z π ≠ 0 → a ∈ abUnmatched n π r) :
    ∫ π, Z π * ({π' | abAgentBidRank n π' r a = s}.indicator (fun _ ↦ (1 : ℝ))) π ∂(icMeasure n) =
      ∫ π, Z π * urnProb (abUrnParams n r π) s ∂(icMeasure n) := by
  rw [← integral_condMean (icMeasure n) (abSimpleModel n)]
  refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
  let μ := ProbabilityTheory.cond (icMeasure n) (abSimpleModel n ⁻¹' {abSimpleModel n π})
  have : IsProbabilityMeasure μ := isProbabilityMeasure_cond_icMeasure ⟨π, rfl⟩
  let ind := {π'' | abAgentBidRank n π'' r a = s}.indicator (fun _ ↦ (1 : ℝ))
  have h_ae : (fun π' ↦ Z π' * ind π') =ᵐ[μ] fun π' ↦ Z π * ind π' := by
    filter_upwards [ae_cond_mem (@MeasurableSet.of_discrete (Profile n) _ _ _)] with π' hπ'
    rw [hZ_meas π' π hπ']
  change ∫ π', Z π' * ind π' ∂μ = _
  rw [integral_congr_ae h_ae, integral_const_mul]
  by_cases hZ0 : Z π = 0
  · simp [hZ0]
  · exact congr_arg (Z π * ·) (condMean_indicator_abAgentBidRank_eq_urnProb hr π (hZ_supp π hZ0) s)

private lemma prob_exitPred_and_abAgentBidRank_eq {n r s : ℕ} (hr : 1 ≤ r) (a : Fin n)
    (Q : ℕ → Prop) (hQ : ∀ m, Q m → r ≤ m) :
    (icMeasure n).real {π | Q (abExitRound n π a) ∧ abAgentBidRank n π r a = s} =
      ∫ π, ({π' | Q (abExitRound n π' a)}.indicator
        (fun π' ↦ urnProb (abUrnParams n r π') s)) π ∂(icMeasure n) := by
  rw [measureReal_eq_integral_indicator_one]
  let Z : Profile n → ℝ := {π' | Q (abExitRound n π' a)}.indicator (fun _ ↦ (1 : ℝ))
  have h_lhs : (fun π ↦ ({π' | Q (abExitRound n π' a) ∧ abAgentBidRank n π' r a = s}).indicator
      (fun _ ↦ (1 : ℝ)) π) =
      fun π ↦ Z π * ({π' | abAgentBidRank n π' r a = s}.indicator (fun _ ↦ (1 : ℝ)) π) :=
    funext fun π ↦ by
      dsimp only [Z]
      by_cases h1 : Q (abExitRound n π a) <;>
        by_cases h2 : abAgentBidRank n π r a = s <;> simp [h1, h2]
  rw [h_lhs, integral_mul_indicator_abAgentBidRank_eq hr a Z]
  · refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
    dsimp only [Z]; by_cases h1 : Q (abExitRound n π a) <;> simp [h1]
  · intro π₁ π₂ h_eq; dsimp only [Z]
    have h_ex := abExitRound_eq_of_abSimpleModel_eq h_eq a
    by_cases h1 : Q (abExitRound n π₁ a) <;> simp [h1, ← h_ex]
  · intro π hZ
    rw [mem_abUnmatched_iff_le_abExitRound n π a hr]
    by_contra h_not
    have hq : ¬ Q (abExitRound n π a) := fun h ↦ h_not (hQ _ h)
    exact hZ (by simp [Z, hq])

/-- Integrated probability formula for a single agent's round-`r` bid rank (`1 ≤ r`, `1 ≤ s`). -/
theorem prob_abAgentBidRank_eq {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (a : Fin n) :
    (icMeasure n).real {π | abAgentBidRank n π r a = s} =
      ∫ π, ({π' | r ≤ abExitRound n π' a}.indicator
        (fun π' ↦ urnProb (abUrnParams n r π') s)) π ∂(icMeasure n) := by
  have h_eq_set : {π : Profile n | abAgentBidRank n π r a = s} =
      {π : Profile n | r ≤ abExitRound n π a ∧ abAgentBidRank n π r a = s} := by
    ext π; simp only [Set.mem_ofPred_eq, iff_and_self]
    intro h_rank; rw [← mem_abUnmatched_iff_le_abExitRound n π a hr]
    by_contra h_not
    have h0 : abAgentBidRank n π r a = 0 := by
      rw [abAgentBidRank_def, dite_eq_right fun h ↦ h_not h.1]
    omega
  rw [h_eq_set]
  exact prob_exitPred_and_abAgentBidRank_eq hr a (fun m ↦ r ≤ m) fun _ h ↦ h

/-- Integrated probability formula for `lastAgent n θ`'s round-`r` bid rank (`1 ≤ r`, `1 ≤ s`,
Equation ). -/
theorem prob_abIndivBidRank_eq (n : ℕ) [NeZero n] {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (θ : ℝ) :
    (icMeasure n).real {π | abIndivBidRank n r θ π = s} =
      ∫ π, ({π' | r ≤ abIndivExitRound n θ π'}.indicator
        (fun π' ↦ urnProb (abUrnParams n r π') s)) π ∂(icMeasure n) := by
  simpa only [abIndivBidRank_def, abIndivExitRound_def] using
    prob_abAgentBidRank_eq hr hs (lastAgent n θ)

/-- Integrated joint probability formula for a single agent exiting at round `r` with bid rank `s`
(`1 ≤ r`, all `s : ℕ`). -/
theorem prob_abExitRound_eq_and_abAgentBidRank_eq {n r : ℕ} (hr : 1 ≤ r) (s : ℕ) (a : Fin n) :
    (icMeasure n).real {π | abExitRound n π a = r ∧ abAgentBidRank n π r a = s} =
      ∫ π, ({π' | abExitRound n π' a = r}.indicator
        (fun π' ↦ urnProb (abUrnParams n r π') s)) π ∂(icMeasure n) :=
  prob_exitPred_and_abAgentBidRank_eq hr a (fun m ↦ m = r) fun _ h ↦ h.ge

/-- Integrated joint probability formula for `lastAgent n θ` exiting at round `r` with bid rank `s`
(`1 ≤ r`, all `s : ℕ`). -/
theorem prob_abIndivExitRound_eq_and_abIndivBidRank_eq (n : ℕ) [NeZero n] {r : ℕ} (hr : 1 ≤ r)
    (s : ℕ) (θ : ℝ) :
    (icMeasure n).real {π | abIndivExitRound n θ π = r ∧ abIndivBidRank n r θ π = s} =
      ∫ π, ({π' | abIndivExitRound n θ π' = r}.indicator
        (fun π' ↦ urnProb (abUrnParams n r π') s)) π ∂(icMeasure n) := by
  simpa only [abIndivBidRank_def, abIndivExitRound_def] using
    prob_abExitRound_eq_and_abAgentBidRank_eq hr s (lastAgent n θ)

end Papers.arxiv_2205_15418

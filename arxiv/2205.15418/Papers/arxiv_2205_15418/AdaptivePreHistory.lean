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

public import Papers.arxiv_2205_15418.FirstClaimBidding
public import Papers.arxiv_2205_15418.ConvergenceInProb
public import Papers.arxiv_2205_15418.BostonMechanisms

/-!
# Pre-Round-r Conditioning for Adaptive Boston

This module formalizes the pre-round-$r$ conditioning (`abPreHistory`) under `icMeasure n` for
Adaptive Boston in Pritchard and Wilson (`arXiv:2205.15418v1`, Section 4): conditioning on
the item-masked profile outside `abAvail n π r` determines `abState n π k` for $k \le r$
while leaving round-$r$ bids of remaining agents independent and uniform on `abAvail n π r`.
Together with `lem_A_of_pos`, this gives the conditional mean and variance bound for round-$r$
segment matchings and the individual survival recursion.

## Main declarations

- `Papers.arxiv_2205_15418.abItemMask`, `Papers.arxiv_2205_15418.abPreHistory`,
  `abState_eq_of_abPreHistory_eq`, `abUnmatched_eq_of_abPreHistory_eq`,
  `abAvail_eq_of_abPreHistory_eq`, `abMatchedAt_eq_of_abPreHistory_eq`.
- `Papers.arxiv_2205_15418.condVar_abMatchedSeg_le_condMean`,
  `Papers.arxiv_2205_15418.condMean_abMatchedSeg_eq_sum`, `condMean_abMatchedSeg_eq`.
- `Papers.arxiv_2205_15418.condMean_abIndivSurvival_succ`, `prob_abIndivExitRound_ge_succ`.

## Source correspondence

- `arxiv.tex`, Section 4:
  lines 723–732 and 1063–1073.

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

/-! ### Part A: Pre-round-`r` conditioning (`abPreHistory`) -/

/-- Item-masked preference list hiding items in `A` (`none`) and recording items outside `A`. -/
def abItemMask {n : ℕ} (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Fin n → Option (Fin n) :=
  fun k ↦ if σ k ∈ A then none else some (σ k)

/-- Unfolding lemma for `abItemMask`. -/
theorem abItemMask_def {n : ℕ} (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    abItemMask A σ = fun k ↦ if σ k ∈ A then none else some (σ k) := by unfold abItemMask; rfl

/-- Pre-round-`r` history map on `Profile n`: records `abAvail n π r` and each agent's preference
positions for all items outside `abAvail n π r`. -/
def abPreHistory (n r : ℕ) (π : Profile n) :
    Finset (Fin n) × (Fin n → Fin n → Option (Fin n)) :=
  (abAvail n π r, fun a ↦ abItemMask (abAvail n π r) (π a))

/-- Unfolding lemma for `abPreHistory`. -/
theorem abPreHistory_def (n r : ℕ) (π : Profile n) :
    abPreHistory n r π = (abAvail n π r, fun a ↦ abItemMask (abAvail n π r) (π a)) := by
  unfold abPreHistory; rfl

private lemma abItemMask_eq_iff {n : ℕ} (A : Finset (Fin n)) (σ σ₀ : Equiv.Perm (Fin n)) :
    abItemMask A σ = abItemMask A σ₀ ↔
      ∃ τ : Equiv.Perm A, σ = Equiv.Perm.ofSubtype τ * σ₀ := by
  constructor
  · intro h
    have h_fix : ∀ {π₁ π₂ : Equiv.Perm (Fin n)}, abItemMask A π₁ = abItemMask A π₂ →
        ∀ x : Fin n, x ∉ A → (π₁ * π₂⁻¹) x = x := by
      intro π₁ π₂ hmask x hx
      have hk := congr_fun hmask (π₂.symm x)
      simp only [abItemMask, π₂.apply_symm_apply x, ite_eq_right hx] at hk
      by_cases h1 : π₁ (π₂.symm x) ∈ A
      · rw [ite_eq_left h1] at hk; cases hk
      · rw [ite_eq_right h1, Option.some.injEq] at hk; exact hk
    have h_out := h_fix h; have h_out_inv := h_fix h.symm
    have h_mem : ∀ x : Fin n, (σ * σ₀⁻¹) x ∈ A ↔ x ∈ A := fun x ↦
      ⟨fun hxA ↦ by_contra fun hx ↦ hx (h_out x hx ▸ hxA), fun hxA ↦ by_contra fun hx ↦ by
         have h_back := h_out_inv ((σ * σ₀⁻¹) x) hx
         rw [show (σ₀ * σ⁻¹) ((σ * σ₀⁻¹) x) = x by
           change σ₀ (σ.symm (σ (σ₀.symm x))) = x; simp] at h_back
         exact hx (h_back ▸ hxA)⟩
    refine ⟨(σ * σ₀⁻¹).subtypePerm h_mem, ?_⟩
    rw [Equiv.Perm.ofSubtype_subtypePerm h_mem
      (fun x hx_ne ↦ by_contra fun hxA ↦ hx_ne (h_out x hxA)), inv_mul_cancel_right]
  · rintro ⟨τ, rfl⟩; ext k : 1
    change (if (Equiv.Perm.ofSubtype τ) (σ₀ k) ∈ A then none
      else some ((Equiv.Perm.ofSubtype τ) (σ₀ k))) =
      if σ₀ k ∈ A then none else some (σ₀ k)
    by_cases hk : σ₀ k ∈ A
    · rw [ite_eq_left (by rw [Equiv.Perm.ofSubtype_apply_of_mem τ hk]; exact (τ ⟨σ₀ k, hk⟩).2),
        ite_eq_left hk]
    · have h_val := Equiv.Perm.ofSubtype_apply_of_not_mem τ hk
      rw [ite_eq_right (h_val.symm ▸ hk), ite_eq_right hk, h_val]

private lemma abUnmatched_abAvail_ofSubtype_mul {n r : ℕ} (π₀ : Profile n)
    (τ : Fin n → Equiv.Perm (abAvail n π₀ r)) :
    let π' : Profile n := fun a ↦ Equiv.Perm.ofSubtype (τ a) * π₀ a
    (∀ k ≤ r, abUnmatched n π' k = abUnmatched n π₀ k ∧ abAvail n π' k = abAvail n π₀ k) ∧
      (∀ k < r, abMatchedAt n π' k = abMatchedAt n π₀ k) := by
  intro π'
  have h_state := abState_eq_of_bids_eq (m := r) (π := π') (π₀ := π₀) fun k hk hk1 hA_k b hb ↦ by
    have h_not_succ := not_mem_abAvail_succ_of_mem_abUnmatched n π₀ hk1 hb hA_k
    exact bestItem_ofSubtype_mul_of_notMem (abAvail_subset_of_le n π₀ hk.le) hA_k (π₀ b)
      (fun h_in ↦ h_not_succ (abAvail_subset_of_le n π₀ hk h_in)) (τ b)
  refine ⟨h_state, fun k hk ↦ ?_⟩
  ext a; rw [mem_abMatchedAt_iff, mem_abMatchedAt_iff, (h_state k hk.le).1, (h_state (k + 1) hk).1]

private lemma abPreHistory_eq_iff_exists_perm {n r : ℕ} (π π₀ : Profile n) :
    abPreHistory n r π = abPreHistory n r π₀ ↔
      ∃ τ : Fin n → Equiv.Perm (abAvail n π₀ r),
        π = fun a ↦ Equiv.Perm.ofSubtype (τ a) * π₀ a := by
  constructor
  · intro h
    have hA : abAvail n π r = abAvail n π₀ r := congr_arg Prod.fst h
    choose τ hτ using fun a ↦ (abItemMask_eq_iff (abAvail n π₀ r) (π a) (π₀ a)).mp
      (by simpa [abPreHistory, hA] using congr_fun (congr_arg Prod.snd h) a)
    exact ⟨τ, funext hτ⟩
  · rintro ⟨τ, rfl⟩
    have h_eq := (abUnmatched_abAvail_ofSubtype_mul π₀ τ).1 r le_rfl
    refine Prod.ext h_eq.2 (funext fun a ↦ ?_)
    change abItemMask (abAvail n _ r) (Equiv.Perm.ofSubtype (τ a) * π₀ a) =
      abItemMask (abAvail n π₀ r) (π₀ a)
    rw [h_eq.2]; exact (abItemMask_eq_iff (abAvail n π₀ r) _ (π₀ a)).mpr ⟨τ a, rfl⟩

/-- Profiles in the same fiber of `abPreHistory n r` share `abState n · k` for all `k ≤ r`. -/
theorem abState_eq_of_abPreHistory_eq {n r : ℕ} {π₁ π₂ : Profile n}
    (h : abPreHistory n r π₁ = abPreHistory n r π₂) {k : ℕ} (hk : k ≤ r) :
    abState n π₁ k = abState n π₂ k := by
  rcases (abPreHistory_eq_iff_exists_perm π₁ π₂).mp h with ⟨τ, rfl⟩
  have h_eq := (abUnmatched_abAvail_ofSubtype_mul π₂ τ).1 k hk
  exact Prod.ext h_eq.1 h_eq.2

/-- Profiles in the same fiber of `abPreHistory n r` share `abUnmatched n · k` for all `k ≤ r`. -/
theorem abUnmatched_eq_of_abPreHistory_eq {n r : ℕ} {π₁ π₂ : Profile n}
    (h : abPreHistory n r π₁ = abPreHistory n r π₂) {k : ℕ} (hk : k ≤ r) :
    abUnmatched n π₁ k = abUnmatched n π₂ k :=
  congr_arg Prod.fst (abState_eq_of_abPreHistory_eq h hk)

/-- Profiles in the same fiber of `abPreHistory n r` share `abAvail n · k` for all `k ≤ r`. -/
theorem abAvail_eq_of_abPreHistory_eq {n r : ℕ} {π₁ π₂ : Profile n}
    (h : abPreHistory n r π₁ = abPreHistory n r π₂) {k : ℕ} (hk : k ≤ r) :
    abAvail n π₁ k = abAvail n π₂ k :=
  congr_arg Prod.snd (abState_eq_of_abPreHistory_eq h hk)

/-- Profiles in the same fiber of `abPreHistory n r` share `abMatchedAt n · k` for all `k < r`. -/
theorem abMatchedAt_eq_of_abPreHistory_eq {n r : ℕ} {π₁ π₂ : Profile n}
    (h : abPreHistory n r π₁ = abPreHistory n r π₂) {k : ℕ} (hk : k < r) :
    abMatchedAt n π₁ k = abMatchedAt n π₂ k := by
  rcases (abPreHistory_eq_iff_exists_perm π₁ π₂).mp h with ⟨τ, rfl⟩
  exact (abUnmatched_abAvail_ofSubtype_mul π₂ τ).2 k hk

/-- For `1 ≤ r`, survival `r ≤ abExitRound n π a` is constant on fibers of `abPreHistory n r`. -/
theorem le_abExitRound_iff_of_abPreHistory_eq {n r : ℕ} (hr : 1 ≤ r) {π₁ π₂ : Profile n}
    (h : abPreHistory n r π₁ = abPreHistory n r π₂) (a : Fin n) :
    r ≤ abExitRound n π₁ a ↔ r ≤ abExitRound n π₂ a := by
  rw [← mem_abUnmatched_iff_le_abExitRound n π₁ a hr,
    ← mem_abUnmatched_iff_le_abExitRound n π₂ a hr, abUnmatched_eq_of_abPreHistory_eq h le_rfl]

/-- For `1 ≤ r`, `r ≤ abIndivExitRound n θ π` is constant on fibers of `abPreHistory n r`. -/
theorem le_abIndivExitRound_iff_of_abPreHistory_eq {n : ℕ} [NeZero n] {r : ℕ} (hr : 1 ≤ r)
    (θ : ℝ) {π₁ π₂ : Profile n} (h : abPreHistory n r π₁ = abPreHistory n r π₂) :
    r ≤ abIndivExitRound n θ π₁ ↔ r ≤ abIndivExitRound n θ π₂ := by
  rw [abIndivExitRound_def, abIndivExitRound_def]
  exact le_abExitRound_iff_of_abPreHistory_eq hr h (lastAgent n θ)

/-- Round-`r` matched count in `initialAgents n θ` equals the one-round drop
`abAgentCount n r θ π - abAgentCount n (r + 1) θ π`. -/
theorem card_abMatchedAt_inter_initialAgents_eq_sub (n r : ℕ) (θ : ℝ) (π : Profile n) :
    (((abMatchedAt n π r) ∩ initialAgents n θ).card : ℝ) =
      abAgentCount n r θ π - abAgentCount n (r + 1) θ π := by
  rw [abAgentCount_def, abAgentCount_def, abUnmatched_succ]
  have h_sdiff : (abUnmatched n π r \ abMatchedAt n π r) ∩ initialAgents n θ =
      (abUnmatched n π r ∩ initialAgents n θ) \ (abMatchedAt n π r ∩ initialAgents n θ) := by
    ext a; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  have h_sub : abMatchedAt n π r ∩ initialAgents n θ ⊆ abUnmatched n π r ∩ initialAgents n θ :=
    Finset.inter_subset_inter_right (abMatchedAt_subset_abUnmatched n π r)
  rw [h_sdiff, Finset.card_sdiff_of_subset h_sub, Nat.cast_sub (Finset.card_le_card h_sub)]; ring

private lemma condMean_and_condVar_abMatchedAt_inter_of_nonempty {n r : ℕ} (hr : 1 ≤ r)
    (S : Finset (Fin n)) (π₀ : Profile n) (hA : (abAvail n π₀ r).Nonempty) :
    let U := abUnmatched n π₀ r; let isoU := U.orderIsoOfFin rfl
    let A_S : Finset (Fin U.card) := Finset.univ.filter (fun idx ↦ (isoU idx : Fin n) ∈ S)
    let X : Profile n → ℝ := fun π ↦ (((abMatchedAt n π r) ∩ S).card : ℝ)
    condVar (icMeasure n) (abPreHistory n r) X π₀ ≤
      condMean (icMeasure n) (abPreHistory n r) X π₀ ∧
    condMean (icMeasure n) (abPreHistory n r) X π₀ =
      ∑ idx ∈ A_S, (1 - 1 / abTotalCount n r π₀) ^ (idx : ℕ) := by
  intro U isoU A_S X
  let A := abAvail n π₀ r; let m := A.card
  have hm : 1 ≤ m := Finset.card_pos.mpr hA
  have : NeZero m := ⟨by omega⟩
  let eA : A ≃ Fin m := A.equivFin
  let Φ : (Fin n → Equiv.Perm A) → Profile n := fun τ a ↦ Equiv.Perm.ofSubtype (τ a) * π₀ a
  have hΦ_inj : Function.Injective Φ := fun _ _ h ↦
    funext fun a ↦ Equiv.Perm.ofSubtype_injective (mul_right_cancel (congr_fun h a))
  have hΦ_range : Set.range Φ = abPreHistory n r ⁻¹' {abPreHistory n r π₀} := by
    ext π; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff,
      abPreHistory_eq_iff_exists_perm]
    exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ, hτ.symm⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ, hτ.symm⟩⟩
  let x₀ : ∀ a : Fin n, A := fun a ↦ ⟨bestItem (π₀ a) A hA, bestItem_mem (π₀ a) A hA⟩
  let Ψ : (Fin n → Equiv.Perm A) → BiddingSample U.card m :=
    fun τ idx ↦ eA (τ (isoU idx) (x₀ (isoU idx)))
  let ω₁ := Ψ 1; let K := (Finset.univ.filter (fun τ ↦ Ψ τ = ω₁)).card
  have hK : ∀ ω : BiddingSample U.card m, (Finset.univ.filter (fun τ ↦ Ψ τ = ω)).card = K := by
    intro ω
    let sw : Fin n → Equiv.Perm A := fun a ↦ if ha : a ∈ U then
      Equiv.swap (eA.symm (ω (isoU.symm ⟨a, ha⟩))) (eA.symm (ω₁ (isoU.symm ⟨a, ha⟩))) else 1
    have h_sw : ∀ (τ : Fin n → Equiv.Perm A) (idx : Fin U.card),
        Ψ (fun a ↦ sw a * τ a) idx =
          eA (Equiv.swap (eA.symm (ω idx)) (eA.symm (ω₁ idx)) (eA.symm (Ψ τ idx))) := fun τ idx ↦ by
      change eA ((sw (isoU idx) * τ (isoU idx)) (x₀ (isoU idx))) = _
      dsimp only [sw, Ψ, ω₁]
      rw [dite_eq_left (isoU idx).2, isoU.symm_apply_apply, Equiv.Perm.mul_apply]
      simp only [eA.symm_apply_apply]
    refine Finset.card_bij (fun τ _ a ↦ sw a * τ a)
      (fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun idx ↦ by
        rw [h_sw, (Finset.mem_filter.mp hτ).2, Equiv.swap_apply_left, eA.apply_symm_apply]⟩)
      (fun _ _ _ _ h ↦ funext fun a ↦ mul_left_cancel (congr_fun h a))
      fun τ hτ ↦ ⟨fun a ↦ sw a * τ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun idx ↦ by
        rw [h_sw, (Finset.mem_filter.mp hτ).2, Equiv.swap_apply_right, eA.apply_symm_apply]⟩,
        funext fun a ↦ by dsimp only [sw]; split_ifs <;> simp⟩
  have h_match : ∀ τ : Fin n → Equiv.Perm A, X (Φ τ) = firstChoiceCount m A_S (Ψ τ) := by
    intro τ
    have h_eq := (abUnmatched_abAvail_ofSubtype_mul π₀ τ).1 r le_rfl
    have hA' : (abAvail n (Φ τ) r).Nonempty := h_eq.2 ▸ hA
    have h_bid_τ : ∀ idx : Fin U.card,
        bestItem (Φ τ (isoU idx)) (abAvail n (Φ τ) r) hA' = (eA.symm (Ψ τ idx)).1 := fun idx ↦ by
      rw [bestItem_congr_set h_eq.2 hA' hA, bestItem_ofSubtype_mul_self hA (π₀ (isoU idx))]
      dsimp only [Ψ]; rw [eA.symm_apply_apply]
    change (((abMatchedAt n (Φ τ) r) ∩ S).card : ℝ) =
      (((A_S.filter (isFirstBlueChoice Finset.univ (Ψ τ)))).card : ℝ)
    congr 1; symm
    refine Finset.card_bij (fun idx _ ↦ (isoU idx : Fin n)) ?_
      (fun _ _ _ _ h ↦ isoU.injective (Subtype.ext h)) ?_
    · intro idx hidx
      rcases Finset.mem_filter.mp hidx with ⟨hidx_S, _, hfirst⟩
      refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_filter.mp hidx_S).2⟩
      rw [mem_abMatchedAt_iff_of_nonempty n (Φ τ) hr hA', h_eq.1]
      refine ⟨(isoU idx).2, fun b hb hlt h_eq_bid ↦ ?_⟩
      let idx' : Fin U.card := isoU.symm ⟨b, hb⟩
      have hb_sub : isoU idx' = ⟨b, hb⟩ := isoU.apply_symm_apply ⟨b, hb⟩
      have hidx'_lt : idx' < idx := by
        rw [← isoU.lt_iff_lt]; exact lt_of_eq_of_lt hb_sub (Subtype.mk_lt_mk.mpr hlt)
      rw [← show (isoU idx' : Fin n) = b from Subtype.ext_iff.mp hb_sub, h_bid_τ idx',
        h_bid_τ idx] at h_eq_bid
      exact hfirst idx' hidx'_lt (eA.symm.injective (Subtype.ext h_eq_bid))
    · intro a ha
      rcases Finset.mem_inter.mp ha with ⟨ha_M, ha_S⟩
      rw [mem_abMatchedAt_iff_of_nonempty n (Φ τ) hr hA', h_eq.1] at ha_M
      let idx : Fin U.card := isoU.symm ⟨a, ha_M.1⟩
      have ha_eq : (isoU idx : Fin n) = a := Subtype.ext_iff.mp (isoU.apply_symm_apply ⟨a, ha_M.1⟩)
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ha_eq.symm ▸ ha_S⟩, Finset.mem_univ _, fun idx' hlt h_eq_Ψ ↦ ?_⟩, ha_eq⟩
      refine ha_M.2 (isoU idx') (isoU idx').2 (ha_eq ▸ isoU.lt_iff_lt.mpr hlt) ?_
      rw [← ha_eq, h_bid_τ idx', h_bid_τ idx, h_eq_Ψ]
  have h_push_int : ∀ Y : BiddingSample U.card m → ℝ,
      (Fintype.card (Fin n → Equiv.Perm A) : ℝ)⁻¹ * ∑ τ, Y (Ψ τ) =
        ∫ ω, Y ω ∂(biddingMeasure U.card m) := by
    intro Y
    have h_card_mul := card_eq_mul_of_const_fiber Ψ K hK
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ by
      rw [h0, zero_mul] at h_card_mul; exact Fintype.card_ne_zero h_card_mul
    have hδ_ne : (Fintype.card (BiddingSample U.card m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h_bm : biddingMeasure U.card m = ProbabilityTheory.uniformOn Set.univ := rfl
    rw [sum_comp_of_const_fiber Ψ K hK Y, h_card_mul, Nat.cast_mul, mul_inv,
      integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, h_bm, uniformOn_univ_real_singleton, ← Finset.mul_sum]
    field_simp [hK_ne, hδ_ne]
  have h_mean : condMean (icMeasure n) (abPreHistory n r) X π₀ =
      ∫ ω, firstChoiceCount m A_S ω ∂(biddingMeasure U.card m) := by
    change ∫ π, X π ∂(ProbabilityTheory.cond (icMeasure n) _) = _
    rw [integral_cond_icMeasure_of_inj_range hΦ_inj hΦ_range]; simp_rw [h_match]; exact h_push_int _
  have h_var : condVar (icMeasure n) (abPreHistory n r) X π₀ =
      ProbabilityTheory.variance (firstChoiceCount m A_S) (biddingMeasure U.card m) := by
    change ProbabilityTheory.variance X (ProbabilityTheory.cond (icMeasure n) _) = _
    rw [ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable,
      integral_cond_icMeasure_of_inj_range hΦ_inj hΦ_range,
      integral_cond_icMeasure_of_inj_range hΦ_inj hΦ_range]
    simp_rw [h_match]
    rw [h_push_int (firstChoiceCount m A_S),
      h_push_int (fun ω ↦ (firstChoiceCount m A_S ω -
        ∫ ω', firstChoiceCount m A_S ω' ∂(biddingMeasure U.card m)) ^ 2),
      ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable]
  obtain ⟨h_lem_var, h_lem_mean⟩ := lem_A_of_pos hm A_S
  rw [h_var, h_mean, ← show (m : ℝ) = abTotalCount n r π₀ by
    rw [abTotalCount_def, card_abUnmatched_eq_card_abAvail]]
  exact ⟨h_lem_var, h_lem_mean⟩

private lemma ae_abMatchedSeg_eq_zero_of_avail_empty {n r : ℕ} {θ : ℝ} {π : Profile n}
    (h_emp : abAvail n π r = ∅) :
    (fun π' ↦ (((abMatchedAt n π' r) ∩ initialAgents n θ).card : ℝ)) =ᵐ[
      ProbabilityTheory.cond (icMeasure n) (abPreHistory n r ⁻¹' {abPreHistory n r π})] 0 := by
  filter_upwards [ae_cond_mem (@MeasurableSet.of_discrete (Profile n) _ _ _)] with π' hπ'
  have hU : abUnmatched n π' r = ∅ := by
    rw [← Finset.card_eq_zero, card_abUnmatched_eq_card_abAvail,
      abAvail_eq_of_abPreHistory_eq hπ' le_rfl, h_emp, Finset.card_empty]
  simp [Finset.subset_empty.mp (hU ▸ abMatchedAt_subset_abUnmatched n π' r)]

/-- Conditional variance bound for the number of agents in `initialAgents n θ` matched at round
`r` (`1 ≤ r`) in Adaptive Boston given `abPreHistory n r`. -/
theorem condVar_abMatchedSeg_le_condMean (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) (π : Profile n) :
    condVar (icMeasure n) (abPreHistory n r)
        (fun π' ↦ (((abMatchedAt n π' r) ∩ initialAgents n θ).card : ℝ)) π ≤
      condMean (icMeasure n) (abPreHistory n r)
        (fun π' ↦ (((abMatchedAt n π' r) ∩ initialAgents n θ).card : ℝ)) π := by
  rcases (abAvail n π r).eq_empty_or_nonempty with h_emp | hA
  · let μ := ProbabilityTheory.cond (icMeasure n) (abPreHistory n r ⁻¹' {abPreHistory n r π})
    have : IsProbabilityMeasure μ := isProbabilityMeasure_cond_icMeasure ⟨π, rfl⟩
    have h_ae := ae_abMatchedSeg_eq_zero_of_avail_empty (θ := θ) h_emp
    change ProbabilityTheory.variance _ μ ≤ ∫ π', _ ∂μ
    rw [variance_congr h_ae, integral_congr_ae h_ae]; simp
  · exact (condMean_and_condVar_abMatchedAt_inter_of_nonempty hr (initialAgents n θ) π hA).1

/-- Conditional expectation of the number of agents in `initialAgents n θ` matched at round `r`
(`1 ≤ r`) in Adaptive Boston given `abPreHistory n r`, in geometric-sum form. -/
theorem condMean_abMatchedSeg_eq_sum (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) (π : Profile n) :
    condMean (icMeasure n) (abPreHistory n r)
        (fun π' ↦ (((abMatchedAt n π' r) ∩ initialAgents n θ).card : ℝ)) π =
      ∑ k ∈ Finset.range (((abUnmatched n π r) ∩ initialAgents n θ).card),
        (1 - 1 / abTotalCount n r π) ^ k := by
  rcases (abAvail n π r).eq_empty_or_nonempty with h_emp | hA
  · have hU : abUnmatched n π r = ∅ := by
      rw [← Finset.card_eq_zero, card_abUnmatched_eq_card_abAvail, h_emp, Finset.card_empty]
    change ∫ π', _ ∂(ProbabilityTheory.cond (icMeasure n) _) = _
    rw [integral_congr_ae (ae_abMatchedSeg_eq_zero_of_avail_empty (θ := θ) h_emp), hU]; simp
  · rw [(condMean_and_condVar_abMatchedAt_inter_of_nonempty hr (initialAgents n θ) π hA).2]
    set U := abUnmatched n π r; set isoU := U.orderIsoOfFin rfl
    set A_S : Finset (Fin U.card) :=
      Finset.univ.filter (fun idx ↦ (isoU idx : Fin n) ∈ initialAgents n θ)
    set K := (U ∩ initialAgents n θ).card
    have h_KU : K ≤ U.card := Finset.card_le_card Finset.inter_subset_left
    have h_card_AS : A_S.card = K := Finset.card_bij (fun idx _ ↦ (isoU idx : Fin n))
      (fun idx hidx ↦ Finset.mem_inter.mpr ⟨(isoU idx).2, (Finset.mem_filter.mp hidx).2⟩)
      (fun _ _ _ _ h ↦ isoU.injective (Subtype.ext h)) fun a ha ↦ by
        rcases Finset.mem_inter.mp ha with ⟨haU, haI⟩
        refine ⟨isoU.symm ⟨a, haU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Subtype.ext_iff.mp (isoU.apply_symm_apply ⟨a, haU⟩)⟩
        simpa [Subtype.ext_iff.mp (isoU.apply_symm_apply ⟨a, haU⟩)] using haI
    have h_card_lt : (Finset.univ.filter (fun idx : Fin U.card ↦ (idx : ℕ) < K)).card = K := by
      trans (Finset.range K).card
      · exact Finset.card_bij (fun idx _ ↦ (idx : ℕ))
          (fun _ hidx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hidx).2)
          (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦
            ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) h_KU⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
      · exact Finset.card_range K
    have h_AS_eq : A_S = Finset.univ.filter (fun idx : Fin U.card ↦ (idx : ℕ) < K) := by
      refine Finset.eq_of_subset_of_card_le (fun idx hidx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩) (by rw [h_card_lt, h_card_AS])
      have h_sub : Finset.univ.filter (fun j : Fin U.card ↦ j ≤ idx) ⊆ A_S := fun j hj ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_initialAgents_iff _ _ _).mpr ?_⟩
        have hle_nat : ((isoU j : Fin n) : ℕ) ≤ ((isoU idx : Fin n) : ℕ) :=
          isoU.le_iff_le.mpr (Finset.mem_filter.mp hj).2
        have hn_pos : (0 : ℝ) < (n : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := (isoU j : Fin n).isLt; omega))
        exact (show (((isoU j : Fin n) : ℕ) + 1 : ℝ) / n ≤ (((isoU idx : Fin n) : ℕ) + 1 : ℝ) / n
          by gcongr).trans ((mem_initialAgents_iff _ _ _).mp (Finset.mem_filter.mp hidx).2)
      have h_le := Finset.card_le_card h_sub
      have h_iic : (Finset.univ.filter (fun j : Fin U.card ↦ j ≤ idx)).card = (idx : ℕ) + 1 := by
        convert Fin.card_Iic idx; ext j; simp
      omega
    change ∑ idx ∈ A_S, (1 - 1 / abTotalCount n r π) ^ (idx : ℕ) = _
    rw [h_AS_eq]
    exact Finset.sum_bij (fun idx _ ↦ (idx : ℕ))
      (fun _ hidx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hidx).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) h_KU⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩) fun _ _ ↦ rfl

/-- Conditional expectation of the number of agents in `initialAgents n θ` matched at round `r`
(`1 ≤ r`) in Adaptive Boston given `abPreHistory n r`, in closed geometric form. -/
theorem condMean_abMatchedSeg_eq (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) (π : Profile n) :
    condMean (icMeasure n) (abPreHistory n r)
        (fun π' ↦ (((abMatchedAt n π' r) ∩ initialAgents n θ).card : ℝ)) π =
      abTotalCount n r π *
        (1 - (1 - 1 / abTotalCount n r π) ^ (((abUnmatched n π r) ∩ initialAgents n θ).card)) := by
  rw [condMean_abMatchedSeg_eq_sum n hr θ π, abTotalCount_def]
  set M := (abUnmatched n π r).card; set K := ((abUnmatched n π r) ∩ initialAgents n θ).card
  have hKM : K ≤ M := Finset.card_le_card Finset.inter_subset_left
  rcases M with _ | _ | M'
  · have hK0 : K = 0 := by omega
    simp [hK0]
  · interval_cases K <;> simp
  · have hM_ne : ((M' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h_ne : 1 - 1 / ((M' + 2 : ℕ) : ℝ) ≠ 1 := fun h ↦ one_div_ne_zero hM_ne (by linarith)
    rw [geom_sum_eq h_ne,
      show 1 - 1 / ((M' + 2 : ℕ) : ℝ) - 1 = -(1 / ((M' + 2 : ℕ) : ℝ)) by ring]
    field_simp [hM_ne]; ring

/-- Conditional survival probability of `lastAgent n θ` past round `r` given `abPreHistory n r`,
evaluated on any profile `π` with `r ≤ abIndivExitRound n θ π` (`1 ≤ r`, `1 / n ≤ θ ≤ 1`). -/
theorem condMean_abIndivSurvival_succ_of_le (n : ℕ) [NeZero n] {r : ℕ} (hr : 1 ≤ r)
    {θ : ℝ} (hθ0 : 1 / (n : ℝ) ≤ θ) (hθ1 : θ ≤ 1) {π : Profile n}
    (hπ : r ≤ abIndivExitRound n θ π) :
    condMean (icMeasure n) (abPreHistory n r)
        ({π' | r + 1 ≤ abIndivExitRound n θ π'}.indicator (fun _ ↦ (1 : ℝ))) π =
      1 - (1 - 1 / abTotalCount n r π) ^
        ((((abUnmatched n π r) ∩ initialAgents n θ).card) - 1) := by
  let a₀ := lastAgent n θ
  have ha₀_U : a₀ ∈ abUnmatched n π r := by
    rw [mem_abUnmatched_iff_le_abExitRound n π a₀ hr, ← abIndivExitRound_def]; exact hπ
  have hA : (abAvail n π r).Nonempty := abAvail_nonempty_of_mem_abUnmatched n π ha₀_U
  set U := abUnmatched n π r; set isoU := U.orderIsoOfFin rfl
  let idx₀ : Fin U.card := isoU.symm ⟨a₀, ha₀_U⟩
  have h_idx₀_eq : (isoU idx₀ : Fin n) = a₀ :=
    Subtype.ext_iff.mp (isoU.apply_symm_apply ⟨a₀, ha₀_U⟩)
  have h_idx₀_val : (idx₀ : ℕ) = (U ∩ initialAgents n θ).card - 1 := by
    rw [initialAgents_eq_Iic_lastAgent n hθ0 hθ1]
    have h_inter : U ∩ Finset.Iic a₀ = insert a₀ (U.filter (fun b ↦ b < a₀)) := by
      ext b; simp only [Finset.mem_inter, Finset.mem_Iic, Finset.mem_insert, Finset.mem_filter]
      exact ⟨fun ⟨hbU, hle⟩ ↦ (lt_or_eq_of_le hle).symm.imp id (fun hlt ↦ ⟨hbU, hlt⟩),
        fun h ↦ h.elim (fun h_eq ↦ ⟨h_eq ▸ ha₀_U, h_eq.le⟩) (fun ⟨hbU, hlt⟩ ↦ ⟨hbU, hlt.le⟩)⟩
    rw [h_inter, Finset.card_insert_of_notMem (by simp), Nat.add_sub_cancel, ← Fin.card_Iio idx₀]
    refine Finset.card_bij (fun idx _ ↦ (isoU idx : Fin n))
      (fun idx hidx ↦ Finset.mem_filter.mpr
        ⟨(isoU idx).2, h_idx₀_eq ▸ isoU.lt_iff_lt.mpr (Finset.mem_Iio.mp hidx)⟩)
      (fun _ _ _ _ h ↦ isoU.injective (Subtype.ext h)) fun b hb ↦ ?_
    rcases Finset.mem_filter.mp hb with ⟨hbU, hlt⟩
    refine ⟨isoU.symm ⟨b, hbU⟩, Finset.mem_Iio.mpr (by
      rw [← isoU.lt_iff_lt]
      exact lt_of_eq_of_lt (isoU.apply_symm_apply ⟨b, hbU⟩)
        (Subtype.mk_lt_mk.mpr (h_idx₀_eq ▸ hlt))),
      Subtype.ext_iff.mp (isoU.apply_symm_apply ⟨b, hbU⟩)⟩
  have h_matched_mean : condMean (icMeasure n) (abPreHistory n r)
        (fun π' ↦ (((abMatchedAt n π' r) ∩ {a₀}).card : ℝ)) π =
      (1 - 1 / abTotalCount n r π) ^ ((U ∩ initialAgents n θ).card - 1) := by
    have h_raw := (condMean_and_condVar_abMatchedAt_inter_of_nonempty hr {a₀} π hA).2
    have h_sing : Finset.univ.filter
        (fun idx : Fin U.card ↦ (isoU idx : Fin n) ∈ ({a₀} : Finset (Fin n))) = {idx₀} := by
      ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ isoU.injective (Subtype.ext (h.trans h_idx₀_eq.symm)), fun h ↦ h ▸ h_idx₀_eq⟩
    dsimp only [U, isoU] at h_raw ⊢
    rw [h_raw, h_sing, Finset.sum_singleton, h_idx₀_val]
  let μ := ProbabilityTheory.cond (icMeasure n) (abPreHistory n r ⁻¹' {abPreHistory n r π})
  have : IsProbabilityMeasure μ := isProbabilityMeasure_cond_icMeasure ⟨π, rfl⟩
  have h_ae : ({π' | r + 1 ≤ abIndivExitRound n θ π'}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[μ]
      fun π' ↦ 1 - (((abMatchedAt n π' r) ∩ {a₀}).card : ℝ) := by
    filter_upwards [ae_cond_mem (@MeasurableSet.of_discrete (Profile n) _ _ _)] with π' hπ'
    have ha₀_U' : a₀ ∈ abUnmatched n π' r := by rwa [abUnmatched_eq_of_abPreHistory_eq hπ' le_rfl]
    have h_iff : r + 1 ≤ abIndivExitRound n θ π' ↔ a₀ ∉ abMatchedAt n π' r := by
      rw [mem_abMatchedAt_iff n π' r a₀, abIndivExitRound_def,
        ← mem_abUnmatched_iff_le_abExitRound n π' a₀ (by omega)]; tauto
    by_cases h_surv : r + 1 ≤ abIndivExitRound n θ π'
    · rw [Set.indicator_of_mem h_surv]; simp [Finset.inter_singleton_of_notMem (h_iff.mp h_surv)]
    · rw [Set.indicator_of_notMem h_surv]
      simp [Finset.inter_singleton_of_mem (by_contra fun h ↦ h_surv (h_iff.mpr h))]
  change ∫ π', _ ∂μ = _
  rw [integral_congr_ae h_ae, integral_sub (integrable_const 1) Integrable.of_finite,
    integral_const, probReal_univ, one_smul]
  exact congr_arg (1 - ·) h_matched_mean

/-- Indicator form of the conditional survival probability of `lastAgent n θ` across round `r`
given `abPreHistory n r` (`1 ≤ r`, `1 / n ≤ θ ≤ 1`). -/
theorem condMean_abIndivSurvival_succ (n : ℕ) [NeZero n] {r : ℕ} (hr : 1 ≤ r)
    {θ : ℝ} (hθ0 : 1 / (n : ℝ) ≤ θ) (hθ1 : θ ≤ 1) (π : Profile n) :
    condMean (icMeasure n) (abPreHistory n r)
        ({π' | r + 1 ≤ abIndivExitRound n θ π'}.indicator (fun _ ↦ (1 : ℝ))) π =
      ({π' | r ≤ abIndivExitRound n θ π'}.indicator
        (fun π' ↦ 1 - (1 - 1 / abTotalCount n r π') ^
          ((((abUnmatched n π' r) ∩ initialAgents n θ).card) - 1))) π := by
  by_cases hπ : r ≤ abIndivExitRound n θ π
  · rw [Set.indicator_of_mem hπ]; exact condMean_abIndivSurvival_succ_of_le n hr hθ0 hθ1 hπ
  · rw [Set.indicator_of_notMem hπ]
    let μ := ProbabilityTheory.cond (icMeasure n) (abPreHistory n r ⁻¹' {abPreHistory n r π})
    have h_ae : ({π' | r + 1 ≤ abIndivExitRound n θ π'}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[μ] 0 := by
      filter_upwards [ae_cond_mem (@MeasurableSet.of_discrete (Profile n) _ _ _)] with π' hπ'
      have h_not : ¬ (r ≤ abIndivExitRound n θ π') := by
        rwa [le_abIndivExitRound_iff_of_abPreHistory_eq hr θ hπ']
      exact Set.indicator_of_notMem (fun h_succ ↦ h_not (Nat.le_of_succ_le h_succ)) _
    change ∫ π', _ ∂μ = 0; rw [integral_congr_ae h_ae]; simp

/-- Integrated round-to-round survival recursion for `lastAgent n θ` in Adaptive Boston
(Equation ). -/
theorem prob_abIndivExitRound_ge_succ (n : ℕ) [NeZero n] {r : ℕ} (hr : 1 ≤ r)
    {θ : ℝ} (hθ0 : 1 / (n : ℝ) ≤ θ) (hθ1 : θ ≤ 1) :
    (icMeasure n).real {π | r + 1 ≤ abIndivExitRound n θ π} =
      ∫ π, ({π' | r ≤ abIndivExitRound n θ π'}.indicator
        (fun π' ↦ 1 - (1 - 1 / abTotalCount n r π') ^
          ((((abUnmatched n π' r) ∩ initialAgents n θ).card) - 1))) π ∂(icMeasure n) := by
  rw [measureReal_eq_integral_indicator_one, ← integral_condMean (icMeasure n) (abPreHistory n r)]
  exact integral_congr_ae (Eventually.of_forall fun π ↦
    condMean_abIndivSurvival_succ n hr hθ0 hθ1 π)


end Papers.arxiv_2205_15418

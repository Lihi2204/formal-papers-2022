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

public import Papers.arxiv_2205_15418.BostonMechanisms
public import Papers.arxiv_2205_15418.ConvergenceInProb
public import Papers.arxiv_2205_15418.LimitFunctions
import Papers.arxiv_2205_15418.FirstClaimBidding

/-!
# Asymptotic Analysis of the Naive Boston Mechanism

Section 3 of Pritchard and Wilson (`arXiv:2205.15418v1`) for Naive Boston under Impartial Culture:
remaining agent/item counts (`tendstoInProb_nbAgentCount`, `tendstoInProb_nbTotalCount`),
obtained-rank counts (`nbObtainedCount_eq_sub`, `tendstoInProb_nbObtainedCount_sub`,
`tendstoInProb_nbObtainedCount`), and individual survival/exit-round probabilities
(`tendsto_prob_nbIndivExitRound_ge`, `tendsto_pnat_prob_nbIndivExitRound_ge`,
`tendsto_prob_nbIndivExitRound_eq`, `tendsto_pnat_prob_nbIndivExitRound_eq`).

## Source correspondence
- `arxiv.tex`, Section 3:
  , ,
  , and .

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

/-! ### Prefix-history determinism and coupling to `FirstClaimBidding` -/

private lemma card_filter_lt_fin {M K : ℕ} (hK : K ≤ M) :
    (Finset.univ.filter (fun idx : Fin M ↦ (idx : ℕ) < K)).card = K :=
  (Finset.card_bij (fun (idx : Fin M) _ ↦ (idx : ℕ))
    (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
    (Finset.card_range K)
private lemma card_inter_eq_card_filter_orderIso {α : Type*} [LinearOrder α] (U T : Finset α) :
    (U ∩ T).card = (Finset.univ.filter (fun idx : Fin U.card ↦
      ((U.orderIsoOfFin rfl) idx : α) ∈ T)).card := by
  let eU := U.orderIsoOfFin rfl; symm
  exact Finset.card_bij (fun idx _ ↦ (eU idx).1)
    (fun idx h ↦ Finset.mem_inter.mpr ⟨(eU idx).2, (Finset.mem_filter.mp h).2⟩)
    (fun _ _ _ _ h ↦ eU.injective (Subtype.ext h))
    (fun a ha ↦ ⟨eU.symm ⟨a, (Finset.mem_inter.mp ha).1⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [eU] using (Finset.mem_inter.mp ha).2⟩, by simp [eU]⟩)
private lemma cast_sub_add_one {n r : ℕ} (hr : r ≤ n) :
    ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
  rw [show n - r + 1 = n + 1 - r by omega, Nat.cast_sub (by omega)]; push_cast; ring

private def nbHistory (n r : ℕ) (π : Profile n) : Fin n → Fin (r - 1) → Fin n :=
  fun a j ↦ if h : (j : ℕ) < n then π a ⟨j, h⟩ else a
private lemma nbHistory_apply_of_le {n r : ℕ} (hr : r ≤ n) (π : Profile n) (a : Fin n)
    (j : Fin (r - 1)) : nbHistory n r π a j = π a ⟨j, by omega⟩ := by
  dsimp [nbHistory]; rw [dite_eq_left (by omega)]
private lemma nbHistory_injective_of_le {n r : ℕ} (hr : r ≤ n) (π : Profile n) (a : Fin n) :
    Function.Injective (nbHistory n r π a) := fun _ _ h_eq ↦ by
  rw [nbHistory_apply_of_le hr, nbHistory_apply_of_le hr] at h_eq
  have hv := congrArg Fin.val ((π a).injective h_eq); exact Fin.ext hv

private lemma nbUnmatched_and_nbAvail_eq_of_nbHistory_eq {n r : ℕ} {π₁ π₂ : Profile n}
    (h : nbHistory n r π₁ = nbHistory n r π₂) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    nbUnmatched n π₁ k = nbUnmatched n π₂ k ∧ nbAvail n π₁ k = nbAvail n π₂ k := by
  induction k, hk1 using Nat.le_induction with
  | base => exact ⟨by rw [nbUnmatched_one, nbUnmatched_one], by rw [nbAvail_one, nbAvail_one]⟩
  | succ j hj1 ih =>
    rcases ih (by omega) with ⟨ihU, ihA⟩
    by_cases hjn : j ≤ n
    · have hbid : nbBid n π₁ j hjn = nbBid n π₂ j hjn := by
        ext a; have hh := congr_fun (congr_fun h a) ⟨j - 1, by omega⟩
        dsimp [nbHistory] at hh; rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hh
        rw [nbBid_def, nbBid_def]; exact congrArg Fin.val hh
      have hM : nbMatchedAt n π₁ j = nbMatchedAt n π₂ j := by
        ext a; rw [mem_nbMatchedAt_iff_of_le n π₁ hj1 hjn a,
          mem_nbMatchedAt_iff_of_le n π₂ hj1 hjn a, ihU, ihA, hbid]
      exact ⟨by rw [nbUnmatched_succ, nbUnmatched_succ, ihU, hM],
        by rw [nbAvail_succ_of_le n π₁ hj1 hjn, nbAvail_succ_of_le n π₂ hj1 hjn, ihA, hM, hbid]⟩
    · have h_emp : ∀ π : Profile n, nbUnmatched n π (j + 1) = ∅ ∧ nbAvail n π (j + 1) = ∅ :=
        fun π ↦ by
          have hU : nbUnmatched n π (j + 1) = ∅ := Finset.subset_empty.mp
            (nbUnmatched_add_one_eq_empty n π ▸ nbUnmatched_subset_of_le n π (by omega))
          exact ⟨hU, Finset.card_eq_zero.mp (by rw [← card_nbUnmatched_eq_card_nbAvail, hU]; rfl)⟩
      exact ⟨(h_emp π₁).1.trans (h_emp π₂).1.symm, (h_emp π₁).2.trans (h_emp π₂).2.symm⟩

private def nbRemItems {n r : ℕ} (π₀ : Profile n) (a : Fin n) : Finset (Fin n) :=
  Finset.univ \ Finset.univ.image (nbHistory n r π₀ a)
private lemma card_nbRemItems {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (π₀ : Profile n) (a : Fin n) :
    (nbRemItems (r := r) π₀ a).card = n - r + 1 := by
  dsimp [nbRemItems]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ (nbHistory_injective_of_le hr π₀ a),
    Finset.card_univ, Fintype.card_fin]; omega
private lemma nbBid_mem_nbRemItems {n r : ℕ} (hr : r ≤ n) {π π₀ : Profile n}
    (h : nbHistory n r π = nbHistory n r π₀) (a : Fin n) :
    nbBid n π r hr a ∈ nbRemItems (r := r) π₀ a :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h_im ↦ by
    rcases Finset.mem_image.mp h_im with ⟨j, _, hj_eq⟩
    rw [← h, nbHistory_apply_of_le hr, nbBid_def] at hj_eq
    have := congrArg Fin.val ((π a).injective hj_eq); dsimp at this; omega⟩
private lemma nbAvail_subset_nbRemItems {n r : ℕ} (hr : r ≤ n) (π₀ : Profile n)
    {a : Fin n} (ha : a ∈ nbUnmatched n π₀ r) : nbAvail n π₀ r ⊆ nbRemItems (r := r) π₀ a :=
  fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h_im ↦ by
    rcases Finset.mem_image.mp h_im with ⟨j, _, rfl⟩; rw [nbHistory_apply_of_le hr] at hx
    exact not_mem_nbAvail_of_lt n π₀ ha ⟨j, by omega⟩ (by dsimp; omega) hx⟩
private lemma card_nbAvail_le {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (π₀ : Profile n) :
    (nbAvail n π₀ r).card ≤ n - r + 1 := by
  rcases (nbUnmatched n π₀ r).eq_empty_or_nonempty with hU | ⟨a, ha⟩
  · rw [← card_nbUnmatched_eq_card_nbAvail, hU, Finset.card_empty]; omega
  · exact (Finset.card_le_card (nbAvail_subset_nbRemItems hr π₀ ha)).trans_eq
      (card_nbRemItems hr1 hr π₀ a)

private noncomputable def nbItemEquiv {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (π₀ : Profile n)
    (a : Fin n) : ↥(nbRemItems (r := r) π₀ a) ≃ Fin (n - r + 1) := by
  by_cases ha : a ∈ nbUnmatched n π₀ r
  · let Av := nbAvail n π₀ r; have hA_le := card_nbAvail_le hr1 hr π₀
    have hR := card_nbRemItems hr1 hr π₀ a
    have hC : (nbRemItems (r := r) π₀ a \ Av).card = (n - r + 1) - Av.card := by
      rw [Finset.card_sdiff_of_subset (nbAvail_subset_nbRemItems hr π₀ ha), hR]
    let eA := (Av.orderIsoOfFin rfl).symm.toEquiv
    let eC := ((nbRemItems (r := r) π₀ a \ Av).orderIsoOfFin hC).symm.toEquiv
    refine Equiv.ofBijective (fun x ↦ if hx : x.1 ∈ Av then
        ⟨(eA ⟨x.1, hx⟩ : ℕ), lt_of_lt_of_le (eA ⟨x.1, hx⟩).isLt hA_le⟩
      else ⟨Av.card + (eC ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩ : ℕ), by omega⟩) ?_
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x₁ x₂ h_eq ↦ ?_, by rw [Fintype.card_coe, hR, Fintype.card_fin]⟩
    have h_val := congrArg Fin.val h_eq; dsimp at h_val
    split_ifs at h_val with h1 h2 h2
    · have h12 : (⟨x₁.1, h1⟩ : ↥Av) = ⟨x₂.1, h2⟩ := eA.injective (Fin.ext h_val)
      exact Subtype.ext (congrArg (fun z : ↥Av ↦ z.1) h12)
    · have := (eA ⟨x₁.1, h1⟩).isLt; dsimp at h_val; omega
    · have := (eA ⟨x₂.1, h2⟩).isLt; dsimp at h_val; omega
    · dsimp at h_val
      have h12 : (⟨x₁.1, Finset.mem_sdiff.mpr ⟨x₁.2, h1⟩⟩ :
          ↥(nbRemItems (r := r) π₀ a \ Av)) = ⟨x₂.1, Finset.mem_sdiff.mpr ⟨x₂.2, h2⟩⟩ :=
        eC.injective (Fin.ext (by omega))
      exact Subtype.ext (congrArg (fun z : ↥(nbRemItems (r := r) π₀ a \ Av) ↦ z.1) h12)
  · exact ((nbRemItems (r := r) π₀ a).orderIsoOfFin (card_nbRemItems hr1 hr π₀ a)).symm.toEquiv
private lemma nbItemEquiv_val_of_mem_avail {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (π₀ : Profile n)
    {a : Fin n} (ha : a ∈ nbUnmatched n π₀ r) (x : ↥(nbRemItems (r := r) π₀ a))
    (hx : x.1 ∈ nbAvail n π₀ r) : (nbItemEquiv hr1 hr π₀ a x : ℕ) =
      (((nbAvail n π₀ r).orderIsoOfFin rfl).symm ⟨x.1, hx⟩ : ℕ) := by
  dsimp [nbItemEquiv]; rw [dite_eq_left ha]
  change (if hx' : x.1 ∈ nbAvail n π₀ r then _ else _ : Fin (n - r + 1)).val = _
  rw [dite_eq_left hx]
private lemma nbItemEquiv_val_lt_iff {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (π₀ : Profile n)
    {a : Fin n} (ha : a ∈ nbUnmatched n π₀ r) (x : ↥(nbRemItems (r := r) π₀ a)) :
    (nbItemEquiv hr1 hr π₀ a x : ℕ) < (nbAvail n π₀ r).card ↔ x.1 ∈ nbAvail n π₀ r := by
  refine ⟨fun h_lt ↦ by_contra fun hx ↦ ?_, fun hx ↦ ?_⟩
  · dsimp [nbItemEquiv] at h_lt; rw [dite_eq_left ha] at h_lt
    change (if hx' : x.1 ∈ nbAvail n π₀ r then _ else _ : Fin (n - r + 1)).val < _ at h_lt
    rw [dite_eq_right hx] at h_lt; dsimp at h_lt; omega
  · rw [nbItemEquiv_val_of_mem_avail hr1 hr π₀ ha x hx]
    exact (((nbAvail n π₀ r).orderIsoOfFin rfl).symm ⟨x.1, hx⟩).isLt
private lemma nbItemEquiv_eq_iff_of_mem_avail {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n)
    (π₀ : Profile n) {a b : Fin n} (ha : a ∈ nbUnmatched n π₀ r) (hb : b ∈ nbUnmatched n π₀ r)
    (x : ↥(nbRemItems (r := r) π₀ a)) (y : ↥(nbRemItems (r := r) π₀ b))
    (hx : x.1 ∈ nbAvail n π₀ r) :
    nbItemEquiv hr1 hr π₀ b y = nbItemEquiv hr1 hr π₀ a x ↔ y.1 = x.1 := by
  refine ⟨fun h_eq ↦ ?_, fun h_yx ↦ ?_⟩
  · have hy := (nbItemEquiv_val_lt_iff hr1 hr π₀ hb y).mp
      (h_eq ▸ (nbItemEquiv_val_lt_iff hr1 hr π₀ ha x).mpr hx)
    have hv := congrArg Fin.val h_eq
    rw [nbItemEquiv_val_of_mem_avail hr1 hr π₀ hb y hy,
      nbItemEquiv_val_of_mem_avail hr1 hr π₀ ha x hx] at hv
    exact congrArg Subtype.val (((nbAvail n π₀ r).orderIsoOfFin rfl).symm.injective (Fin.ext hv))
  · ext; rw [nbItemEquiv_val_of_mem_avail hr1 hr π₀ hb y (h_yx ▸ hx),
      nbItemEquiv_val_of_mem_avail hr1 hr π₀ ha x hx]; congr 2; exact Subtype.ext h_yx

private def nbBlueSet {n r : ℕ} (π₀ : Profile n) : Finset (Fin (n - r + 1)) :=
  Finset.univ.filter (fun idx : Fin (n - r + 1) ↦ (idx : ℕ) < (nbAvail n π₀ r).card)
private noncomputable def nbSampleOfProfile {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (π₀ : Profile n)
    (π : Profile n) : BiddingSample (nbUnmatched n π₀ r).card (n - r + 1) :=
  if h : nbHistory n r π = nbHistory n r π₀ then
    let eU := (nbUnmatched n π₀ r).orderIsoOfFin rfl
    fun idx ↦ nbItemEquiv hr1 hr π₀ (eU idx).1
      ⟨nbBid n π r hr (eU idx).1, nbBid_mem_nbRemItems hr h (eU idx).1⟩
  else fun _ ↦ ⟨0, by omega⟩
private lemma nbSampleOfProfile_apply {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (π₀ : Profile n)
    {π : Profile n} (h : nbHistory n r π = nbHistory n r π₀)
    (idx : Fin (nbUnmatched n π₀ r).card) : nbSampleOfProfile hr1 hr π₀ π idx =
      nbItemEquiv hr1 hr π₀ (((nbUnmatched n π₀ r).orderIsoOfFin rfl) idx).1
        ⟨nbBid n π r hr (((nbUnmatched n π₀ r).orderIsoOfFin rfl) idx).1,
          nbBid_mem_nbRemItems hr h (((nbUnmatched n π₀ r).orderIsoOfFin rfl) idx).1⟩ := by
  unfold nbSampleOfProfile; rw [dite_eq_left h]

private lemma nbMatchedAt_inter_card_eq_firstBlueCount {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n)
    (π₀ : Profile n) (S : Finset (Fin n)) {π : Profile n}
    (h : nbHistory n r π = nbHistory n r π₀) :
    (((nbMatchedAt n π r ∩ S).card : ℕ) : ℝ) = firstBlueCount (nbBlueSet (r := r) π₀)
      (Finset.univ.filter (fun idx : Fin (nbUnmatched n π₀ r).card ↦
        (((nbUnmatched n π₀ r).orderIsoOfFin rfl) idx : Fin n) ∈ S))
      (nbSampleOfProfile hr1 hr π₀ π) := by
  rcases nbUnmatched_and_nbAvail_eq_of_nbHistory_eq h hr1 le_rfl with ⟨hU, hAvail⟩
  let eU := (nbUnmatched n π₀ r).orderIsoOfFin rfl
  have h_sub : nbMatchedAt n π r ∩ S = nbUnmatched n π₀ r ∩ (nbMatchedAt n π r ∩ S) := by
    ext a; simp only [Finset.mem_inter]
    exact ⟨fun ⟨hm, hs⟩ ↦ ⟨hU ▸ nbMatchedAt_subset_nbUnmatched n π r hm, hm, hs⟩, And.right⟩
  change _ = ((Finset.filter _ _).card : ℝ)
  rw [h_sub, card_inter_eq_card_filter_orderIso]; congr 2; ext idx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    mem_nbMatchedAt_iff_of_le n π hr1 hr, hU, hAvail]
  refine ⟨fun ⟨⟨_, hb_av, hno_lt⟩, haS⟩ ↦ ⟨haS, ?_, fun idx' hlt h_eq ↦ ?_⟩,
    fun ⟨haS, hB, hfirst⟩ ↦ ⟨⟨(eU idx).2, ?_, fun b hbU hlt h_bid ↦ ?_⟩, haS⟩⟩
  · rw [nbSampleOfProfile_apply hr1 hr π₀ h idx, nbBlueSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (nbItemEquiv_val_lt_iff hr1 hr π₀ (eU idx).2 _).mpr hb_av⟩
  · rw [nbSampleOfProfile_apply hr1 hr π₀ h idx', nbSampleOfProfile_apply hr1 hr π₀ h idx] at h_eq
    exact hno_lt (eU idx').1 (eU idx').2 (Subtype.mk_lt_mk.mp (eU.lt_iff_lt.mpr hlt))
      ((nbItemEquiv_eq_iff_of_mem_avail hr1 hr π₀ (eU idx).2 (eU idx').2 _ _ hb_av).mp h_eq)
  · rw [nbSampleOfProfile_apply hr1 hr π₀ h idx, nbBlueSet, Finset.mem_filter,
      nbItemEquiv_val_lt_iff hr1 hr π₀ (eU idx).2] at hB; exact hB.2
  · rw [nbSampleOfProfile_apply hr1 hr π₀ h idx, nbBlueSet, Finset.mem_filter,
      nbItemEquiv_val_lt_iff hr1 hr π₀ (eU idx).2] at hB
    let idx' := eU.symm ⟨b, hbU⟩
    have h_eU : (eU idx').1 = b := congrArg Subtype.val (eU.apply_symm_apply ⟨b, hbU⟩)
    apply hfirst idx' (by rw [← eU.lt_iff_lt, Subtype.mk_lt_mk, h_eU]; exact hlt)
    rw [nbSampleOfProfile_apply hr1 hr π₀ h idx', nbSampleOfProfile_apply hr1 hr π₀ h idx]
    refine (nbItemEquiv_eq_iff_of_mem_avail hr1 hr π₀ (eU idx).2 (eU idx').2 _ _ hB.2).mpr ?_
    change nbBid n π r hr (eU idx').1 = _; rwa [h_eU]

private lemma measureReal_eq_integral_ite {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) (p : Ω → Prop) [DecidablePred p] :
    P.real {ω | p ω} = ∫ ω, (if p ω then (1 : ℝ) else 0) ∂P := by
  have h : (fun ω ↦ if p ω then (1 : ℝ) else 0) = {ω | p ω}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : p ω <;> simp [hω]
  rw [h, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]

private lemma map_cond_nbSampleOfProfile {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n) (π₀ : Profile n) :
    Measure.map (nbSampleOfProfile hr1 hr π₀)
      (ProbabilityTheory.cond (icMeasure n) (nbHistory n r ⁻¹' {nbHistory n r π₀})) =
    biddingMeasure (nbUnmatched n π₀ r).card (n - r + 1) := by
  let U := nbUnmatched n π₀ r; let eU := U.orderIsoOfFin rfl
  let F_fin : Finset (Profile n) := Finset.univ.filter (fun π ↦ nbHistory n r π = nbHistory n r π₀)
  let ω₀ := nbSampleOfProfile hr1 hr π₀ π₀
  let C := (F_fin.filter (fun π ↦ nbSampleOfProfile hr1 hr π₀ π = ω₀)).card
  have hC : 0 < C := Finset.card_pos.mpr ⟨π₀, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
  let Φ : BiddingSample U.card (n - r + 1) → BiddingSample U.card (n - r + 1) →
      Profile n → Profile n := fun ω₁ ω₂ π a ↦
    if ha : a ∈ U then (π a).trans (Equiv.swap
      ((nbItemEquiv hr1 hr π₀ a).symm (ω₁ (eU.symm ⟨a, ha⟩))).1
      ((nbItemEquiv hr1 hr π₀ a).symm (ω₂ (eU.symm ⟨a, ha⟩))).1) else π a
  have hΦ_inv : ∀ ω₁ ω₂ π, Φ ω₂ ω₁ (Φ ω₁ ω₂ π) = π := fun ω₁ ω₂ π ↦ by
    funext a; ext x; dsimp [Φ]; split_ifs <;> simp [Equiv.swap_comm]
  have hΦ_maps : ∀ ω₁ ω₂ π, π ∈ F_fin.filter (fun π ↦ nbSampleOfProfile hr1 hr π₀ π = ω₁) →
      Φ ω₁ ω₂ π ∈ F_fin.filter (fun π ↦ nbSampleOfProfile hr1 hr π₀ π = ω₂) := by
    intro ω₁ ω₂ π hπ
    have h_hist := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
    have h_hist' : nbHistory n r (Φ ω₁ ω₂ π) = nbHistory n r π₀ := by
      funext a; funext j; rw [nbHistory_apply_of_le hr, ← h_hist, nbHistory_apply_of_le hr]
      dsimp [Φ]; split_ifs with ha; swap; · rfl
      have h_im : π a ⟨j, by omega⟩ ∈ Finset.univ.image (nbHistory n r π₀ a) := by
        rw [← nbHistory_apply_of_le hr, h_hist]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      exact Equiv.swap_apply_of_ne_of_ne
        (fun e ↦ (Finset.mem_sdiff.mp ((nbItemEquiv hr1 hr π₀ a).symm _).2).2 (e ▸ h_im))
        (fun e ↦ (Finset.mem_sdiff.mp ((nbItemEquiv hr1 hr π₀ a).symm _).2).2 (e ▸ h_im))
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_hist'⟩, ?_⟩
    funext idx; let a := (eU idx).1; have ha : a ∈ U := (eU idx).2
    have h_at := congr_fun (Finset.mem_filter.mp hπ).2 idx
    rw [nbSampleOfProfile_apply hr1 hr π₀ h_hist idx] at h_at
    have h_bid : nbBid n π r hr a = ((nbItemEquiv hr1 hr π₀ a).symm (ω₁ idx)).1 :=
      congrArg Subtype.val ((nbItemEquiv hr1 hr π₀ a).eq_symm_apply.mpr h_at)
    have h_phi_bid : nbBid n (Φ ω₁ ω₂ π) r hr a = ((nbItemEquiv hr1 hr π₀ a).symm (ω₂ idx)).1 := by
      rw [nbBid_def]; dsimp [Φ]; rw [dite_eq_left ha]
      change Equiv.swap ((nbItemEquiv hr1 hr π₀ a).symm (ω₁ (eU.symm ⟨a, ha⟩))).1
        ((nbItemEquiv hr1 hr π₀ a).symm (ω₂ (eU.symm ⟨a, ha⟩))).1 (nbBid n π r hr a) = _
      rw [eU.symm_apply_apply idx, h_bid, Equiv.swap_apply_left]
    rw [nbSampleOfProfile_apply hr1 hr π₀ h_hist' idx]
    have h_sub : (⟨nbBid n (Φ ω₁ ω₂ π) r hr a, nbBid_mem_nbRemItems hr h_hist' a⟩ :
        ↥(nbRemItems (r := r) π₀ a)) = (nbItemEquiv hr1 hr π₀ a).symm (ω₂ idx) :=
      Subtype.ext h_phi_bid
    change nbItemEquiv hr1 hr π₀ a
      ⟨nbBid n (Φ ω₁ ω₂ π) r hr a, nbBid_mem_nbRemItems hr h_hist' a⟩ = _
    rw [h_sub, Equiv.apply_symm_apply]
  have hfib : ∀ ω : BiddingSample U.card (n - r + 1),
      (F_fin.filter (fun π ↦ nbSampleOfProfile hr1 hr π₀ π = ω)).card = C := fun ω ↦
    Finset.card_bij (fun π _ ↦ Φ ω ω₀ π) (hΦ_maps ω ω₀)
      (fun _ _ _ _ h ↦ by simpa [hΦ_inv] using congrArg (Φ ω₀ ω) h)
      (fun π hπ ↦ ⟨Φ ω₀ ω π, hΦ_maps ω₀ ω π hπ, hΦ_inv ω₀ ω π⟩)
  have hcard : F_fin.card = Fintype.card (BiddingSample U.card (n - r + 1)) * C := by
    rw [Finset.card_eq_sum_card_fiberwise (f := nbSampleOfProfile hr1 hr π₀) (s := F_fin)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.sum_congr rfl (fun ω _ ↦ hfib ω),
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine Measure.ext_of_singleton fun ω ↦ ?_
  have hcond : ProbabilityTheory.cond (icMeasure n) (nbHistory n r ⁻¹' {nbHistory n r π₀}) =
      ProbabilityTheory.uniformOn (F_fin : Set (Profile n)) := by
    change ProbabilityTheory.cond (ProbabilityTheory.cond Measure.count Set.univ) _ =
      ProbabilityTheory.cond Measure.count (F_fin : Set (Profile n))
    rw [ProbabilityTheory.cond_cond_eq_cond_inter MeasurableSet.univ MeasurableSet.of_discrete,
      Set.univ_inter]; congr 1; ext π; simp [F_fin]
  have hpre : nbSampleOfProfile hr1 hr π₀ ⁻¹' {ω} =
      ((Finset.univ.filter (fun π ↦ nbSampleOfProfile hr1 hr π₀ π = ω) : Finset _) : Set _) := by
    ext π; simp
  have h_eq : (F_fin ∩ Finset.univ.filter (fun π ↦ nbSampleOfProfile hr1 hr π₀ π = ω)).card = C :=
    by rw [← hfib ω]; congr 1; ext π; simp [F_fin]
  change (Measure.map _ _) {ω} = ProbabilityTheory.uniformOn Set.univ {ω}
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton ω), hcond, hpre,
    ProbabilityTheory.uniformOn_apply_finset, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton, h_eq, hcard, Nat.cast_mul,
    show (C : ℝ≥0∞) / ((Fintype.card (BiddingSample U.card (n - r + 1)) : ℝ≥0∞) * C) =
      (1 * (C : ℝ≥0∞)) / ((Fintype.card (BiddingSample U.card (n - r + 1)) : ℝ≥0∞) * C) by
      rw [one_mul],
    ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hC.ne') (ENNReal.natCast_ne_top C)]

private lemma ae_cond_nbMatchedAt_inter {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n)
    (S : Finset (Fin n)) (π₀ : Profile n) :
    (fun π ↦ (((nbMatchedAt n π r ∩ S).card : ℕ) : ℝ)) =ᵐ[
      ProbabilityTheory.cond (icMeasure n) (nbHistory n r ⁻¹' {nbHistory n r π₀})]
    (firstBlueCount (nbBlueSet (r := r) π₀)
      (Finset.univ.filter (fun idx : Fin (nbUnmatched n π₀ r).card ↦
        (((nbUnmatched n π₀ r).orderIsoOfFin rfl) idx : Fin n) ∈ S)) ∘
      nbSampleOfProfile hr1 hr π₀) := by
  filter_upwards [ae_cond_mem (@MeasurableSet.of_discrete (Profile n) _ _ _)] with π hπ
  exact nbMatchedAt_inter_card_eq_firstBlueCount hr1 hr π₀ S hπ
private lemma condMean_nbMatchedAt_inter {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n)
    (S : Finset (Fin n)) (π₀ : Profile n) :
    condMean (icMeasure n) (nbHistory n r)
        (fun π ↦ (((nbMatchedAt n π r ∩ S).card : ℕ) : ℝ)) π₀ =
      ∫ ω, firstBlueCount (nbBlueSet (r := r) π₀)
        (Finset.univ.filter (fun idx : Fin (nbUnmatched n π₀ r).card ↦
          (((nbUnmatched n π₀ r).orderIsoOfFin rfl) idx : Fin n) ∈ S)) ω
        ∂(biddingMeasure (nbUnmatched n π₀ r).card (n - r + 1)) := by
  change ∫ π, _ ∂_ = _
  rw [integral_congr_ae (ae_cond_nbMatchedAt_inter hr1 hr S π₀)]
  dsimp only [Function.comp_def]
  rw [← integral_map (φ := nbSampleOfProfile hr1 hr π₀) AEMeasurable.of_discrete
      Measurable.of_discrete.aestronglyMeasurable, map_cond_nbSampleOfProfile hr1 hr π₀]
private lemma condVar_nbMatchedAt_inter_le {n r : ℕ} (hr1 : 1 ≤ r)
    (S : Finset (Fin n)) (π₀ : Profile n) :
    condVar (icMeasure n) (nbHistory n r) (fun π ↦ (((nbMatchedAt n π r ∩ S).card : ℕ) : ℝ)) π₀ ≤
      condMean (icMeasure n) (nbHistory n r)
        (fun π ↦ (((nbMatchedAt n π r ∩ S).card : ℕ) : ℝ)) π₀ := by
  by_cases hr : r ≤ n
  · change ProbabilityTheory.variance _ _ ≤ _
    rw [ProbabilityTheory.variance_congr (ae_cond_nbMatchedAt_inter hr1 hr S π₀),
      ← ProbabilityTheory.variance_map AEMeasurable.of_discrete AEMeasurable.of_discrete,
      map_cond_nbSampleOfProfile hr1 hr π₀, condMean_nbMatchedAt_inter hr1 hr S π₀]
    exact (lem_Aprime_of_pos (by omega : 1 ≤ n - r + 1) _ _).1
  · have hzero : (fun π : Profile n ↦ (((nbMatchedAt n π r ∩ S).card : ℕ) : ℝ)) = 0 := by
      ext π; have hM : nbMatchedAt n π r = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
        rw [mem_nbMatchedAt_iff_nbExitRound_eq] at ha; have := (nbExitRound_bounds n π a).2; omega
      simp [hM]
    change ProbabilityTheory.variance _ _ ≤ ∫ π, _ ∂_; rw [hzero, ProbabilityTheory.variance_zero]
    simp

/-! ### Group survival asymptotics and rank counts -/

private lemma tendsto_div_sub_add_one (r : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - (r : ℝ) + 1)) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - ((r : ℝ) - 1) * (1 / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have h_lim := (tendsto_const_nhds (x := (1 : ℝ))).div h1 one_ne_zero
  rw [div_one] at h_lim; refine h_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (r + 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_den : 1 - ((r : ℝ) - 1) * (1 / (n : ℝ)) = ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) := by
    rw [eq_div_iff hn0]; linear_combination -(((r : ℝ) - 1) * one_div_mul_cancel hn0)
  dsimp; rw [h_den, one_div_div]
private lemma tendsto_mul_log_one_sub_inv (r : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - (r : ℝ) + 1) * Real.log (1 - 1 / ((n : ℝ) - (r : ℝ) + 1)))
      Filter.atTop (nhds (-1)) := by
  let t : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) - (r : ℝ) + 1))
  have ht0 : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have hp := ((tendsto_div_sub_add_one r).mul
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).neg
    rw [one_mul, neg_zero] at hp; refine hp.congr' ?_
    filter_upwards [eventually_ge_atTop (r + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [t]; rw [mul_one_div, div_right_comm, div_self hn0]
  have ht_ne : ∀ᶠ n in Filter.atTop, t n ∈ ({0}ᶜ : Set ℝ) := by
    filter_upwards [eventually_ge_atTop (r + 1)] with n hn
    have hm : (0 : ℝ) < (n : ℝ) - (r : ℝ) + 1 := by
      have : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (one_div_ne_zero hm.ne'))
  have hsl := (((Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht0 ht_ne)).neg
  rw [inv_one] at hsl; refine hsl.congr' ?_
  filter_upwards [eventually_ge_atTop (r + 1)] with n _
  dsimp [Function.comp_def, t]
  rw [Real.log_one, sub_zero, inv_neg, neg_mul, neg_neg, ← sub_eq_add_neg, one_div, inv_inv]
private lemma tendstoInProb_one_sub_inv_pow {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {K : ∀ n, Ω n → ℕ} (r : ℕ) {c : ℝ}
    (hK : TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * (K n ω : ℝ)) c) :
    TendstoInProb P (fun n ω ↦ (1 - 1 / ((n : ℝ) - (r : ℝ) + 1)) ^ (K n ω)) (Real.exp (-c)) := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) / ((n : ℝ) - (r : ℝ) + 1)) *
    (((n : ℝ) - (r : ℝ) + 1) * Real.log (1 - 1 / ((n : ℝ) - (r : ℝ) + 1)))
  have ha : Filter.Tendsto a Filter.atTop (nhds (-1)) := by
    have h := (tendsto_div_sub_add_one r).mul (tendsto_mul_log_one_sub_inv r); rwa [one_mul] at h
  have h_prod : TendstoInProb P (fun n ω ↦ ((1 / (n : ℝ)) * (K n ω : ℝ)) * a n) (-c) := by
    have h := hK.mul (tendstoInProb_of_tendsto P ha); rwa [mul_neg_one] at h
  refine (h_prod.comp_continuousAt Real.continuous_exp.continuousAt).congr_eventually ?_
  filter_upwards [eventually_ge_atTop (r + 1)] with n hn ω
  set m : ℝ := (n : ℝ) - (r : ℝ) + 1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ m := by
    have : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [m]; linarith
  have hy_pos : 0 < 1 - 1 / m := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h_alg : ((1 / (n : ℝ)) * (K n ω : ℝ)) * a n = (K n ω : ℝ) * Real.log (1 - 1 / m) := by
    change ((1 / (n : ℝ)) * (K n ω : ℝ)) * (((n : ℝ) / m) * (m * Real.log (1 - 1 / m))) = _
    rw [← mul_assoc ((n : ℝ) / m), div_mul_cancel₀ _ (by linarith : m ≠ 0)]
    linear_combination (K n ω : ℝ) * Real.log (1 - 1 / m) * one_div_mul_cancel hn_ne
  change Real.exp (((1 / (n : ℝ)) * (K n ω : ℝ)) * a n) = _
  rw [h_alg, Real.exp_nat_mul, Real.exp_log hy_pos]

private lemma condMean_nbMatchedAt_initialAgents {n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n)
    (θ : ℝ) (π₀ : Profile n) :
    condMean (icMeasure n) (nbHistory n r)
        (fun π ↦ (((nbMatchedAt n π r ∩ initialAgents n θ).card : ℕ) : ℝ)) π₀ =
      nbTotalCount n r π₀ * (1 - (1 - 1 / ((n : ℝ) - (r : ℝ) + 1)) ^
        (nbUnmatched n π₀ r ∩ initialAgents n θ).card) := by
  rw [condMean_nbMatchedAt_inter hr1 hr (initialAgents n θ) π₀]
  let U := nbUnmatched n π₀ r; let eU := U.orderIsoOfFin rfl
  let A := Finset.univ.filter (fun idx : Fin U.card ↦ (eU idx : Fin n) ∈ initialAgents n θ)
  have hA_card : A.card = (U ∩ initialAgents n θ).card :=
    (card_inter_eq_card_filter_orderIso U (initialAgents n θ)).symm
  have h_le_U : A.card ≤ U.card := by simpa using Finset.card_le_univ A
  have hA_eq : A = Finset.univ.filter (fun idx : Fin U.card ↦ (idx : ℕ) < A.card) := by
    refine Finset.eq_of_subset_of_card_le (fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ?_⟩) (by rw [card_filter_lt_fin h_le_U])
    have h_iic : Finset.Iic idx ⊆ A := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_initialAgents_iff n θ _).mpr ((show relPos n (eU j).1 ≤ relPos n (eU idx).1 by
        change ((eU j).1.val + 1 : ℝ) / n ≤ ((eU idx).1.val + 1 : ℝ) / n
        have hle : (eU j).1.val ≤ (eU idx).1.val :=
          Fin.le_iff_val_le_val.mp (Subtype.mk_le_mk.mp (eU.monotone (Finset.mem_Iic.mp hj)))
        gcongr).trans ((mem_initialAgents_iff n θ _).mp (Finset.mem_filter.mp hidx).2))⟩
    have h_le := Finset.card_le_card h_iic; rw [Fin.card_Iic] at h_le; omega
  change ∫ ω, firstBlueCount (nbBlueSet (r := r) π₀) A ω ∂(biddingMeasure U.card (n - r + 1)) = _
  rw [hA_eq, integral_firstBlueCount_filter_lt (by omega : 1 ≤ n - r + 1) (nbBlueSet (r := r) π₀)
    h_le_U, nbBlueSet, card_filter_lt_fin (card_nbAvail_le hr1 hr π₀),
    ← card_nbUnmatched_eq_card_nbAvail, ← nbTotalCount_def, hA_card, cast_sub_add_one hr]

private lemma nbAgentCount_one_right (n r : ℕ) (π : Profile n) :
    nbAgentCount n r 1 π = nbTotalCount n r π := by
  have h_univ : initialAgents n 1 = Finset.univ := by
    ext a; simp only [mem_initialAgents_iff, Finset.mem_univ, iff_true]
    change ((a : ℕ) + 1 : ℝ) / (n : ℝ) ≤ 1
    rw [div_le_one (Nat.cast_pos.mpr (by have := a.isLt; omega))]; exact_mod_cast a.isLt
  rw [nbAgentCount_def, nbTotalCount_def, h_univ, Finset.inter_univ]
private lemma nbAgentCount_succ_eq (n k : ℕ) (θ : ℝ) (π : Profile n) :
    nbAgentCount n (k + 1) θ π =
      nbAgentCount n k θ π - (((nbMatchedAt n π k ∩ initialAgents n θ).card : ℕ) : ℝ) := by
  have h_sdiff : nbUnmatched n π (k + 1) ∩ initialAgents n θ =
      (nbUnmatched n π k ∩ initialAgents n θ) \ (nbMatchedAt n π k ∩ initialAgents n θ) := by
    rw [nbUnmatched_succ]; ext a; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  have h_sub := Finset.inter_subset_inter (nbMatchedAt_subset_nbUnmatched n π k)
    (Finset.Subset.refl (initialAgents n θ))
  rw [nbAgentCount_def, nbAgentCount_def, h_sdiff, Finset.card_sdiff_of_subset h_sub,
    Nat.cast_sub (Finset.card_le_card h_sub)]

/-- For every round `r ≥ 1` and relative position `θ ∈ [0, 1]`, `(1 / n) * nbAgentCount n r θ`
converges in probability under `icMeasure n` to `naiveZ r θ`. -/
theorem tendstoInProb_nbAgentCount {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * nbAgentCount n r θ π) (naiveZ r θ) := by
  induction r, hr using Nat.le_induction generalizing θ with
  | base =>
    rw [naiveZ_one_left]
    refine (tendstoInProb_of_tendsto (fun n ↦ icMeasure n) ?_).congr_eventually
      (Eventually.of_forall fun n π ↦ by
        rw [nbAgentCount_def, nbUnmatched_one, Finset.univ_inter, card_initialAgents n h0 h1])
    have h_low : Filter.Tendsto (fun n : ℕ ↦ θ - 1 / (n : ℝ)) Filter.atTop (nhds θ) := by
      simpa using (tendsto_const_nhds (x := θ)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h_sq : ∀ᶠ n : ℕ in Filter.atTop,
        θ - 1 / (n : ℝ) ≤ (1 / (n : ℝ)) * (⌊(n : ℝ) * θ⌋₊ : ℝ) ∧
        (1 / (n : ℝ)) * (⌊(n : ℝ) * θ⌋₊ : ℝ) ≤ θ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h_m1 := mul_le_mul_of_nonneg_left
        (le_of_lt (Nat.sub_one_lt_floor ((n : ℝ) * θ))) (one_div_nonneg.mpr hn_pos.le)
      have h_m2 := mul_le_mul_of_nonneg_left
        (Nat.floor_le (by positivity) : (⌊(n : ℝ) * θ⌋₊ : ℝ) ≤ (n : ℝ) * θ)
        (one_div_nonneg.mpr hn_pos.le)
      have h_a1 : (1 / (n : ℝ)) * ((n : ℝ) * θ - 1) = θ - 1 / (n : ℝ) := by
        linear_combination θ * one_div_mul_cancel hn_pos.ne'
      have h_a2 : (1 / (n : ℝ)) * ((n : ℝ) * θ) = θ := by
        linear_combination θ * one_div_mul_cancel hn_pos.ne'
      exact ⟨by linarith, by linarith⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds
      (h_sq.mono fun _ ↦ And.left) (h_sq.mono fun _ ↦ And.right)
  | succ k hk ih =>
    let S_n : ∀ n, Profile n → ℝ := fun n π ↦
      (((nbMatchedAt n π k ∩ initialAgents n θ).card : ℕ) : ℝ)
    have h_tot : TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 / (n : ℝ)) * nbTotalCount n k π) (omegaSeq k) := by
      have h1_ih := ih zero_le_one le_rfl; rw [naiveZ_one_right hk] at h1_ih
      exact h1_ih.congr_eventually (Eventually.of_forall fun n π ↦ by rw [nbAgentCount_one_right])
    have h_cmean : TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 / (n : ℝ)) * condMean (icMeasure n) (nbHistory n k) (S_n n) π)
        ((1 - Real.exp (-naiveZ k θ)) * omegaSeq k) := by
      have h_prod := h_tot.mul ((tendstoInProb_const (fun n ↦ icMeasure n) 1).sub
        (tendstoInProb_one_sub_inv_pow k (ih h0 h1)))
      rw [mul_comm (omegaSeq k)] at h_prod; refine h_prod.congr_eventually ?_
      filter_upwards [eventually_ge_atTop k] with n hn π
      rw [condMean_nbMatchedAt_initialAgents hk hn θ π, mul_assoc]
    have h_S := lem_CC_of_fiber (fun n ↦ icMeasure n) (fun n ↦ nbHistory n k) S_n
      (fun n π ↦ condVar_nbMatchedAt_inter_le hk (initialAgents n θ) π) h_cmean
    rw [naiveZ_succ hk θ]
    refine ((ih h0 h1).sub h_S).congr_eventually (Eventually.of_forall fun n π ↦ ?_)
    rw [nbAgentCount_succ_eq]; dsimp only [S_n]; ring

/-- In particular, for every round `r ≥ 1`, `(1 / n) * nbTotalCount n r` converges in probability
under `icMeasure n` to `omegaSeq r`. -/
theorem tendstoInProb_nbTotalCount {r : ℕ} (hr : 1 ≤ r) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * nbTotalCount n r π) (omegaSeq r) := by
  have h := tendstoInProb_nbAgentCount hr zero_le_one le_rfl; rw [naiveZ_one_right hr] at h
  exact h.congr_eventually (Eventually.of_forall fun n π ↦ by rw [nbAgentCount_one_right])

/-- The number `nbObtainedCount n s θ π` of agents in `initialAgents n θ` matched to their `s`-th
preference in Naive Boston equals `nbAgentCount n s θ π - nbAgentCount n (s + 1) θ π`. -/
theorem nbObtainedCount_eq_sub (n s : ℕ) (θ : ℝ) (π : Profile n) :
    nbObtainedCount n s θ π = nbAgentCount n s θ π - nbAgentCount n (s + 1) θ π := by
  have h_eq : (initialAgents n θ).filter (fun a ↦ nbPrefRank n π a = s) =
      nbMatchedAt n π s ∩ initialAgents n θ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_inter, nbPrefRank_def,
      ← mem_nbMatchedAt_iff_nbExitRound_eq, and_comm]
  rw [nbObtainedCount_def, h_eq, nbAgentCount_succ_eq]; ring

/-- For `s ≥ 1` and `θ ∈ [0, 1]`, `(1 / n) * nbObtainedCount n s θ` converges in probability under
`icMeasure n` to `naiveZ s θ - naiveZ (s + 1) θ`. -/
theorem tendstoInProb_nbObtainedCount_sub {s : ℕ} (hs : 1 ≤ s) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n) (fun n π ↦ (1 / (n : ℝ)) * nbObtainedCount n s θ π)
      (naiveZ s θ - naiveZ (s + 1) θ) :=
  ((tendstoInProb_nbAgentCount hs h0 h1).sub
    (tendstoInProb_nbAgentCount (by omega : 1 ≤ s + 1) h0 h1)).congr_eventually
    (Eventually.of_forall fun n π ↦ by rw [nbObtainedCount_eq_sub n s θ π]; ring)

/-- For `s ≥ 1` and `θ ∈ [0, 1]`, `(1 / n) * nbObtainedCount n s θ` converges in probability under
`icMeasure n` to `∫ φ in (0 : ℝ)..θ, naiveQ s φ`. -/
theorem tendstoInProb_nbObtainedCount {s : ℕ} (hs : 1 ≤ s) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n) (fun n π ↦ (1 / (n : ℝ)) * nbObtainedCount n s θ π)
      (∫ φ in (0 : ℝ)..θ, naiveQ s φ) := by
  rw [integral_naiveQ hs θ]; exact tendstoInProb_nbObtainedCount_sub hs h0 h1

/-! ### Individual agent exit-round and preference-rank asymptotics -/

/-- The preference rank obtained by `lastAgent n θ` in Naive Boston equals his exit round
`nbIndivExitRound n θ π`. -/
@[simp]
theorem nbPrefRank_lastAgent (n : ℕ) [NeZero n] (θ : ℝ) (π : Profile n) :
    nbPrefRank n π (lastAgent n θ) = nbIndivExitRound n θ π := by
  rw [nbPrefRank_def, nbIndivExitRound_def]

private lemma condMean_nbMatchedAt_lastAgent {M r : ℕ} [NeZero M] (hr1 : 1 ≤ r) (hr : r ≤ M)
    {θ : ℝ} (h_inv : 1 / (M : ℝ) ≤ θ) (h1 : θ ≤ 1) (π₀ : Profile M) :
    condMean (icMeasure M) (nbHistory M r)
        (fun π ↦ (((nbMatchedAt M π r ∩ {lastAgent M θ}).card : ℕ) : ℝ)) π₀ =
      if lastAgent M θ ∈ nbUnmatched M π₀ r then
        (nbTotalCount M r π₀ / ((M : ℝ) - (r : ℝ) + 1)) * (1 - 1 / ((M : ℝ) - (r : ℝ) + 1)) ^
          ((nbUnmatched M π₀ r ∩ initialAgents M θ).card - 1)
      else 0 := by
  rw [condMean_nbMatchedAt_inter hr1 hr {lastAgent M θ} π₀,
    integral_firstBlueCount (by omega : 1 ≤ M - r + 1), nbBlueSet,
    card_filter_lt_fin (card_nbAvail_le hr1 hr π₀), ← card_nbUnmatched_eq_card_nbAvail,
    ← nbTotalCount_def, cast_sub_add_one hr]
  by_cases ha : lastAgent M θ ∈ nbUnmatched M π₀ r
  · rw [ite_eq_left ha]
    let eU := (nbUnmatched M π₀ r).orderIsoOfFin rfl; let idx₀ := eU.symm ⟨lastAgent M θ, ha⟩
    have h_sing : Finset.univ.filter (fun idx : Fin (nbUnmatched M π₀ r).card ↦
        (((nbUnmatched M π₀ r).orderIsoOfFin rfl) idx : Fin M) ∈
          ({lastAgent M θ} : Finset (Fin M))) = {idx₀} := by
      ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ by simpa [idx₀, eU] using congrArg eU.symm (Subtype.ext h : eU idx = ⟨_, ha⟩),
        fun h ↦ by subst h; exact congrArg Subtype.val (eU.apply_symm_apply _)⟩
    have h_card : (nbUnmatched M π₀ r ∩ initialAgents M θ).card = (idx₀ : ℕ) + 1 := by
      rw [initialAgents_eq_Iic_lastAgent M h_inv h1, card_inter_eq_card_filter_orderIso,
        ← Fin.card_Iic idx₀]; congr 1; ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      have h_eq : (eU idx₀ : Fin M) = lastAgent M θ := congrArg Subtype.val (eU.apply_symm_apply _)
      exact ⟨fun h ↦ eU.le_iff_le.mp (Subtype.mk_le_mk.mpr (h_eq.symm ▸ h)),
        fun h ↦ h_eq ▸ Subtype.mk_le_mk.mp (eU.monotone h)⟩
    rw [h_sing, Finset.sum_singleton, h_card, Nat.add_sub_cancel]
  · rw [ite_eq_right ha]
    have h_emp : Finset.univ.filter (fun idx : Fin (nbUnmatched M π₀ r).card ↦
        (((nbUnmatched M π₀ r).orderIsoOfFin rfl) idx : Fin M) ∈
          ({lastAgent M θ} : Finset (Fin M))) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun idx _ hmem ↦
        ha (Finset.mem_singleton.mp hmem ▸ (((nbUnmatched M π₀ r).orderIsoOfFin rfl) idx).2)
    rw [h_emp, Finset.sum_empty, mul_zero]

private lemma tendsto_integral_mul_of_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, DiscreteMeasurableSpace (Ω n)] [∀ n, Finite (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {I Y : ∀ n, Ω n → ℝ} {a c : ℝ}
    (hI : Filter.Tendsto (fun n ↦ ∫ ω, I n ω ∂(P n)) Filter.atTop (nhds a))
    (hI_bdd : ∀ n ω, |I n ω| ≤ 1) (hY_bdd : ∀ᶠ n in Filter.atTop, ∀ ω, |Y n ω| ≤ 1)
    (hY : TendstoInProb P Y c) :
    Filter.Tendsto (fun n ↦ ∫ ω, I n ω * Y n ω ∂(P n)) Filter.atTop (nhds (a * c)) := by
  have h1 : Filter.Tendsto (fun n ↦ ∫ ω, I n ω * (Y n ω - c) ∂(P n)) Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hY.tendsto_integral_abs_sub_of_bounded (fun _ ↦ Integrable.of_finite)
        hY_bdd) (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [Real.norm_eq_abs]; refine abs_integral_le_integral_abs.trans
      (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_)
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hI_bdd n ω)
  have h2 := h1.add (hI.mul_const c); rw [zero_add] at h2
  refine h2.congr fun n ↦ ?_
  rw [← integral_mul_const, ← integral_add Integrable.of_finite Integrable.of_finite]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

private lemma tendstoInProb_nbIndivSurvFactor {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure (n + 1)) (fun n π ↦
      1 - (nbTotalCount (n + 1) k π / (((n + 1 : ℕ) : ℝ) - (k : ℝ) + 1)) *
        (1 - 1 / (((n + 1 : ℕ) : ℝ) - (k : ℝ) + 1)) ^
          ((nbUnmatched (n + 1) π k ∩ initialAgents (n + 1) θ).card - 1)) (naiveF k θ) := by
  refine fun ε hε ↦ (?_ : TendstoInProb (fun N ↦ icMeasure N) (fun N π ↦
    1 - (nbTotalCount N k π / ((N : ℝ) - (k : ℝ) + 1)) * (1 - 1 / ((N : ℝ) - (k : ℝ) + 1)) ^
      ((nbUnmatched N π k ∩ initialAgents N θ).card - 1)) (naiveF k θ)) ε hε |>.comp
    (tendsto_add_atTop_nat 1)
  have h_base := tendstoInProb_nbAgentCount hk h0 h1
  have h_K_pred : TendstoInProb (fun N ↦ icMeasure N)
      (fun N π ↦ (1 / (N : ℝ)) * (((nbUnmatched N π k ∩ initialAgents N θ).card - 1 : ℕ) : ℝ))
      (naiveZ k θ) := by
    have h_low : TendstoInProb (fun N ↦ icMeasure N)
        (fun N π ↦ (1 / (N : ℝ)) * nbAgentCount N k θ π - 1 / (N : ℝ)) (naiveZ k θ) := by
      simpa using h_base.sub (tendstoInProb_of_tendsto (fun N ↦ icMeasure N)
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    refine TendstoInProb.of_le_le h_low h_base ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N _ π
      rw [nbAgentCount_def]; set K := (nbUnmatched N π k ∩ initialAgents N θ).card
      have h_ge : (K : ℝ) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by cases K <;> simp
      have h_mul := mul_le_mul_of_nonneg_left h_ge (one_div_nonneg.mpr (Nat.cast_nonneg N))
      linarith [show (1 / (N : ℝ)) * ((K : ℝ) - 1) = (1 / (N : ℝ)) * K - 1 / (N : ℝ) by ring]
    · filter_upwards [eventually_ge_atTop 1] with N _ π
      rw [nbAgentCount_def]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ 1))
        (one_div_nonneg.mpr (Nat.cast_nonneg N))
  have h_ratio : TendstoInProb (fun N ↦ icMeasure N)
      (fun N π ↦ nbTotalCount N k π / ((N : ℝ) - (k : ℝ) + 1)) (omegaSeq k) := by
    have h_mul := (tendstoInProb_nbTotalCount hk).mul
      (tendstoInProb_of_tendsto (fun N ↦ icMeasure N) (tendsto_div_sub_add_one k))
    rw [mul_one] at h_mul; refine h_mul.congr_eventually ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN π
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ((1 / (N : ℝ)) * nbTotalCount N k π) * ((N : ℝ) / ((N : ℝ) - (k : ℝ) + 1))
        = nbTotalCount N k π * ((1 / (N : ℝ)) * (N : ℝ)) / ((N : ℝ) - (k : ℝ) + 1) := by ring
      _ = nbTotalCount N k π / ((N : ℝ) - (k : ℝ) + 1) := by rw [one_div_mul_cancel hN_ne, mul_one]
  exact (tendstoInProb_const (fun N ↦ icMeasure N) 1).sub
    (h_ratio.mul (tendstoInProb_one_sub_inv_pow k h_K_pred))

/-- For every round `r ≥ 1` and relative position `θ ∈ [0, 1]`, the probability under
`icMeasure (n + 1)` that `lastAgent (n + 1) θ` is still unmatched at round `r`
(`r ≤ nbIndivExitRound (n + 1) θ π`) converges to `naiveZPrime r θ` as `n → ∞`. -/
theorem tendsto_prob_nbIndivExitRound_ge {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (icMeasure (n + 1)).real {π | r ≤ nbIndivExitRound (n + 1) θ π})
      Filter.atTop (nhds (naiveZPrime r θ)) := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [naiveZPrime_one_left]
    have h_u : ∀ n : ℕ, {π : Profile (n + 1) | 1 ≤ nbIndivExitRound (n + 1) θ π} = Set.univ :=
      fun n ↦ by ext π; simp [nbIndivExitRound_def, (nbExitRound_bounds (n + 1) π _).1]
    simp_rw [h_u, probReal_univ]; exact tendsto_const_nhds
  | succ k hk ih =>
    rcases eq_or_lt_of_le h0 with rfl | hθ_pos
    · rw [naiveZPrime_zero_right (by omega : 1 < k + 1)]
      have h_emp : ∀ n : ℕ, {π : Profile (n + 1) | k + 1 ≤ nbIndivExitRound (n + 1) 0 π} = ∅ := by
        intro n; ext π; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [nbIndivExitRound_def, lastAgent_of_lt_inv (n + 1) (by positivity)]
        have h_one := nbPrefRank_zero (n + 1) π (Nat.succ_pos n)
        rw [nbPrefRank_def] at h_one; change nbExitRound (n + 1) π ⟨0, _⟩ < k + 1; rw [h_one]; omega
      simp_rw [h_emp, measureReal_empty]; exact tendsto_const_nhds
    · let Y : ∀ n : ℕ, Profile (n + 1) → ℝ := fun n π ↦
        1 - (nbTotalCount (n + 1) k π / (((n + 1 : ℕ) : ℝ) - (k : ℝ) + 1)) *
          (1 - 1 / (((n + 1 : ℕ) : ℝ) - (k : ℝ) + 1)) ^
            ((nbUnmatched (n + 1) π k ∩ initialAgents (n + 1) θ).card - 1)
      have hY_bdd : ∀ᶠ n in Filter.atTop, ∀ π : Profile (n + 1), |Y n π| ≤ 1 := by
        filter_upwards [eventually_ge_atTop k] with n hn π
        have hM_le : k ≤ n + 1 := by omega
        set m : ℝ := ((n + 1 : ℕ) : ℝ) - (k : ℝ) + 1
        have hm2 : (2 : ℝ) ≤ m := by
          have : (k : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show k + 1 ≤ n + 1 by omega)
          dsimp [m]; linarith
        have hm_pos : 0 < m := by linarith
        have h_b0 : 0 ≤ 1 - 1 / m := by rw [sub_nonneg, div_le_one hm_pos]; linarith
        have ha0 : 0 ≤ nbTotalCount (n + 1) k π / m := by rw [nbTotalCount_def]; positivity
        have ha1 : nbTotalCount (n + 1) k π / m ≤ 1 := by
          rw [div_le_one hm_pos, nbTotalCount_def]
          exact (Nat.cast_le.mpr ((card_nbUnmatched_eq_card_nbAvail _ _ _).trans_le
            (card_nbAvail_le hk hM_le π))).trans_eq (cast_sub_add_one hM_le)
        set e := (nbUnmatched (n + 1) π k ∩ initialAgents (n + 1) θ).card - 1
        have hb0 : 0 ≤ (1 - 1 / m) ^ e := pow_nonneg h_b0 e
        have hb1 : (1 - 1 / m) ^ e ≤ 1 := pow_le_one₀ h_b0 (sub_le_self 1 (by positivity))
        rw [abs_le]; exact ⟨by nlinarith, by linarith [mul_nonneg ha0 hb0]⟩
      let ind_k : ∀ n : ℕ, Profile (n + 1) → ℝ := fun n π ↦
        if k ≤ nbIndivExitRound (n + 1) θ π then 1 else 0
      rw [naiveZPrime_succ hk θ]
      refine (tendsto_integral_mul_of_tendstoInProb
        (by simpa [measureReal_eq_integral_ite, ind_k] using ih)
        (fun n π ↦ by split_ifs <;> norm_num) hY_bdd
        (tendstoInProb_nbIndivSurvFactor hk h0 h1)).congr' ?_
      have h_inv_ev : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((n + 1 : ℕ) : ℝ) ≤ θ :=
        (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hθ_pos)).mono fun _ h ↦ h.le
      filter_upwards [eventually_ge_atTop k, h_inv_ev] with n hn h_inv
      have hM_le : k ≤ n + 1 := by omega
      let m_match : Profile (n + 1) → ℝ := fun π ↦
        (((nbMatchedAt (n + 1) π k ∩ {lastAgent (n + 1) θ}).card : ℕ) : ℝ)
      symm; rw [measureReal_eq_integral_ite]
      have h_ind_step : ∀ π : Profile (n + 1),
          (if k + 1 ≤ nbIndivExitRound (n + 1) θ π then (1 : ℝ) else 0) =
            ind_k n π - m_match π := fun π ↦ by
        dsimp only [ind_k, m_match]
        have h_card : (((nbMatchedAt (n + 1) π k ∩ {lastAgent (n + 1) θ}).card : ℕ) : ℝ) =
            if lastAgent (n + 1) θ ∈ nbMatchedAt (n + 1) π k then 1 else 0 := by
          by_cases hm : lastAgent (n + 1) θ ∈ nbMatchedAt (n + 1) π k
          · rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hm), ite_eq_left hm]
            simp
          · have h0 : nbMatchedAt (n + 1) π k ∩ {lastAgent (n + 1) θ} = ∅ := by
              ext x; simp +contextual [hm]
            rw [h0, ite_eq_right hm]; simp
        rw [h_card]; simp only [mem_nbMatchedAt_iff_nbExitRound_eq, ← nbIndivExitRound_def]
        split_ifs <;> first | (norm_num; done) | omega
      simp_rw [h_ind_step]
      rw [integral_sub Integrable.of_finite Integrable.of_finite,
        ← integral_condMean (icMeasure (n + 1)) (nbHistory (n + 1) k) m_match,
        ← integral_sub Integrable.of_finite Integrable.of_finite]
      refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
      change ind_k n π - condMean (icMeasure (n + 1)) (nbHistory (n + 1) k) m_match π =
        ind_k n π * Y n π
      dsimp only [ind_k, m_match, Y]; rw [condMean_nbMatchedAt_lastAgent hk hM_le h_inv h1 π]
      have h_iff : k ≤ nbIndivExitRound (n + 1) θ π ↔
          lastAgent (n + 1) θ ∈ nbUnmatched (n + 1) π k := by
        rw [nbIndivExitRound_def, mem_nbUnmatched_iff_le_nbExitRound (n + 1) π _ hk]
      by_cases hU : lastAgent (n + 1) θ ∈ nbUnmatched (n + 1) π k
      · rw [ite_eq_left (h_iff.mpr hU), ite_eq_left hU, one_mul]
      · rw [ite_eq_right (fun h ↦ hU (h_iff.mp h)), ite_eq_right hU, sub_zero, zero_mul]

private lemma tendsto_pnat_natPred : Filter.Tendsto PNat.natPred Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨b + 1, Nat.succ_pos b⟩, fun a ha ↦ by
    have : b + 1 ≤ (a : ℕ) := ha; have := PNat.natPred_add_one a; omega⟩
private lemma prob_nbIndivExitRound_congr {m₁ m₂ : ℕ} [h₁ : NeZero m₁] [h₂ : NeZero m₂]
    (hm : m₁ = m₂) (P : ℕ → Prop) (θ : ℝ) :
    (icMeasure m₁).real {π | P (@nbIndivExitRound m₁ h₁ θ π)} =
      (icMeasure m₂).real {π | P (@nbIndivExitRound m₂ h₂ θ π)} := by
  subst hm; congr

/-- Positive-integer (`ℕ+`) formulation of individual survival asymptotics in Naive Boston:
`P(R_n(θ) ≥ r) → naiveZPrime r θ` as `n → ∞` over `ℕ+`. -/
theorem tendsto_pnat_prob_nbIndivExitRound_ge {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Filter.Tendsto (fun n : ℕ+ ↦ (icMeasure n).real {π | r ≤ nbIndivExitRound n θ π})
      Filter.atTop (nhds (naiveZPrime r θ)) :=
  ((tendsto_prob_nbIndivExitRound_ge hr h0 h1).comp tendsto_pnat_natPred).congr fun n ↦
    prob_nbIndivExitRound_congr (PNat.natPred_add_one n) (r ≤ ·) θ

/-- For every `r ≥ 1` and relative position `θ ∈ [0, 1]`, the probability under
`icMeasure (n + 1)` that `lastAgent (n + 1) θ` exits at round `r` (equivalently, obtains his `r`-th
preference) in Naive Boston converges to `naiveQ r θ` as `n → ∞`. -/
theorem tendsto_prob_nbIndivExitRound_eq {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Filter.Tendsto (fun n : ℕ ↦ (icMeasure (n + 1)).real {π | nbIndivExitRound (n + 1) θ π = r})
      Filter.atTop (nhds (naiveQ r θ)) := by
  change Filter.Tendsto _ _ (nhds (naiveZPrime r θ - naiveZPrime (r + 1) θ))
  refine ((tendsto_prob_nbIndivExitRound_ge hr h0 h1).sub
    (tendsto_prob_nbIndivExitRound_ge (by omega : 1 ≤ r + 1) h0 h1)).congr fun n ↦ ?_
  rw [measureReal_eq_integral_ite, measureReal_eq_integral_ite, measureReal_eq_integral_ite,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
  dsimp; split_ifs <;> first | (norm_num; done) | omega

/-- Positive-integer (`ℕ+`) formulation of individual exit-round (and obtained-rank) probability
convergence in Naive Boston: `P(R_n(θ) = r) → naiveQ r θ` as `n → ∞` over `ℕ+`. -/
theorem tendsto_pnat_prob_nbIndivExitRound_eq {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Filter.Tendsto (fun n : ℕ+ ↦ (icMeasure n).real {π | nbIndivExitRound n θ π = r})
      Filter.atTop (nhds (naiveQ r θ)) :=
  ((tendsto_prob_nbIndivExitRound_eq hr h0 h1).comp tendsto_pnat_natPred).congr fun n ↦
    prob_nbIndivExitRound_congr (PNat.natPred_add_one n) (· = r) θ

end Papers.arxiv_2205_15418

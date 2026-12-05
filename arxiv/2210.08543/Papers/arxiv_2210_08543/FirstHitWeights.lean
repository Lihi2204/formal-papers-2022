module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/


public import Papers.arxiv_2210_08543.IdealTailTransfer

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# First-Hit Prefix Weights and Partition Function Finiteness (`arXiv:2210.08543`)

Lean 4 formalization of the First-Hit prefix weights `firstHitWeight` and the normalizing
partition function `firstHitTotalWeight` for a one-dimensional minimal ideal
`I : MinOneIdealPoset (Fin d → ℕ)`, together with positivity (`firstHitTotalWeight_pos`) and
summability/finiteness (`firstHitTotalWeight_ne_top`), supporting Section 1.3 of
A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`, `main.tex`, lines 118–129, before
`\end{document}`), under standard Lean axioms.

## Main declarations
- `firstHitWeight`, `firstHitWeight_def`, `firstHitTotalWeight`, `firstHitTotalWeight_def`
- `firstHitWeight_pos`, `firstHitWeight_le_one`, `firstHitTotalWeight_pos`,
  `firstHitTotalWeight_ne_top`

## Formalization notes
Uses the non-strict `offsetLatticeSequences` repair documented in `LatticeSequences.lean`
(`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. First-Hit weights and summability -/

section FirstHitWeights

/-- Unnormalized weight of a First-Hit prefix `p : FirstHitCode I` under probability vector
`Λ : (RayIndex I)ᵒᵈ → ℝ`. -/
def firstHitWeight {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ}
    (hΛ : IsProbabilityVector Λ) (p : FirstHitCode I) : ℝ≥0∞ :=
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ := ⟨fun _ ↦ trivial⟩
  (∏ z ∈ (firstHitIdeal p).toFinset \ (overlapLowerSet I).toFinset,
    ENNReal.ofReal (Λ (tailRayProj I z))) *
    bernoulliSeqMeasure hΛ (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p))

/-- Definitional unfolding of `firstHitWeight`. -/
theorem firstHitWeight_def {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ}
    (hΛ : IsProbabilityVector Λ) (p : FirstHitCode I) :
    firstHitWeight I hΛ p =
      let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
      let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ := ⟨fun _ ↦ trivial⟩
      (∏ z ∈ (firstHitIdeal p).toFinset \ (overlapLowerSet I).toFinset,
        ENNReal.ofReal (Λ (tailRayProj I z))) *
        bernoulliSeqMeasure hΛ (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p)) :=
  by rfl

/-- Total normalizing weight `Z(I, Λ)` summed over all `p : FirstHitCode I`. -/
def firstHitTotalWeight {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ}
    (hΛ : IsProbabilityVector Λ) : ℝ≥0∞ :=
  ∑' p : FirstHitCode I, firstHitWeight I hΛ p

/-- Definitional unfolding of `firstHitTotalWeight`. -/
theorem firstHitTotalWeight_def {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ) :
    firstHitTotalWeight I hΛ = ∑' p : FirstHitCode I, firstHitWeight I hΛ p := by rfl

/-- Every First-Hit prefix has strictly positive weight when `∀ c, 0 < Λ c` and
`AgreesWithOrder Λ`. -/
theorem firstHitWeight_pos {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ}
    (hΛ : IsProbabilityVector Λ) (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c)
    (hord : AgreesWithOrder Λ) (p : FirstHitCode I) : 0 < firstHitWeight I hΛ p := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ := ⟨fun _ ↦ trivial⟩
  rw [firstHitWeight_def]
  refine ENNReal.mul_pos ?_ (measure_offsetLatticeSequences_pos hΛ hord
    (firstHitOffset_mono I p)).ne'
  rw [Finset.prod_ne_zero_iff]
  exact fun z _ ↦ (ENNReal.ofReal_pos.mpr (hpos _)).ne'

/-- Every First-Hit weight is at most `1`. -/
theorem firstHitWeight_le_one {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ}
    (hΛ : IsProbabilityVector Λ) (p : FirstHitCode I) : firstHitWeight I hΛ p ≤ 1 := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ := ⟨fun _ ↦ trivial⟩
  rw [firstHitWeight_def]
  refine mul_le_one' ?_ prob_le_one
  exact Finset.prod_le_one fun z _ ↦ ENNReal.ofReal_le_one.mpr (hΛ.le_one _)

/-- The normalizing constant `firstHitTotalWeight I hΛ` is strictly positive. -/
theorem firstHitTotalWeight_pos {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (hord : AgreesWithOrder Λ) :
    0 < firstHitTotalWeight I hΛ := by
  obtain ⟨p₀⟩ := instNonemptyFirstHitCode I
  exact lt_of_lt_of_le (firstHitWeight_pos I hΛ hpos hord p₀) (le_tsum (firstHitWeight I hΛ) p₀)

private lemma tsum_nat_eq_tsum_add_of_lt_eq_zero {f : ℕ → ℝ≥0∞} (m : ℕ)
    (hzero : ∀ i < m, f i = 0) : (∑' n : ℕ, f n) = ∑' k : ℕ, f (m + k) := by
  induction m generalizing f with
  | zero => exact tsum_congr fun k ↦ congrArg f (Nat.zero_add k).symm
  | succ m ih =>
    calc ∑' n : ℕ, f n
        = f 0 + ∑' n : ℕ, f (n + 1) := tsum_eq_zero_add' CompleteLattice.summable
      _ = ∑' n : ℕ, f (n + 1) := by rw [hzero 0 (Nat.succ_pos m), zero_add]
      _ = ∑' k : ℕ, f (m + k + 1) := ih fun i hi ↦ hzero (i + 1) (Nat.succ_lt_succ hi)
      _ = ∑' k : ℕ, f (m + 1 + k) := tsum_congr fun k ↦ congrArg f (by omega)

private lemma tsum_add_pow_mul_geom_ne_top (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ENNReal.ofReal (((m + k : ℕ) : ℝ) ^ m * r ^ k)) ≠ ⊤ := by
  let B : ℕ → ℝ≥0 := fun k ↦
    ⟨((m + k : ℕ) : ℝ) ^ m * r ^ k, mul_nonneg (pow_nonneg (Nat.cast_nonneg _) m)
      (pow_nonneg hr0 k)⟩
  have hsum_B : Summable fun k : ℕ ↦ (B k : ℝ) := by
    have hs1 : Summable fun k : ℕ ↦ ((2 * m : ℕ) : ℝ) ^ m * r ^ k :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
    have hs2 : Summable fun k : ℕ ↦ (2 : ℝ) ^ m * ((k : ℝ) ^ m * r ^ k) :=
      (summable_pow_mul_geometric_of_norm_lt_one m hnorm).mul_left ((2 : ℝ) ^ m)
    refine Summable.of_nonneg_of_le (fun k ↦ (B k).2) (fun k ↦ ?_) (hs1.add hs2)
    have hpow : (((m + k : ℕ) : ℝ) ^ m) ≤ ((2 * m : ℕ) : ℝ) ^ m + (2 : ℝ) ^ m * (k : ℝ) ^ m := by
      rcases le_total k m with hkm | hmk
      · have hle1 : ((m + k : ℕ) : ℝ) ^ m ≤ ((2 * m : ℕ) : ℝ) ^ m := by
          exact_mod_cast Nat.pow_le_pow_left (by omega) m
        have hnonneg : 0 ≤ (2 : ℝ) ^ m * (k : ℝ) ^ m := by positivity
        linarith
      · have hm_le : (m : ℝ) ≤ k := by exact_mod_cast hmk
        have hle2 : ((m + k : ℕ) : ℝ) ^ m ≤ (2 : ℝ) ^ m * (k : ℝ) ^ m := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) m
        have hnonneg : 0 ≤ ((2 * m : ℕ) : ℝ) ^ m := by positivity
        linarith
    calc (B k : ℝ) = ((m + k : ℕ) : ℝ) ^ m * r ^ k := rfl
      _ ≤ (((2 * m : ℕ) : ℝ) ^ m + (2 : ℝ) ^ m * (k : ℝ) ^ m) * r ^ k :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg hr0 k)
      _ = ((2 * m : ℕ) : ℝ) ^ m * r ^ k + (2 : ℝ) ^ m * ((k : ℝ) ^ m * r ^ k) := by ring
  have hB_eq : (fun k : ℕ ↦ ENNReal.ofReal (((m + k : ℕ) : ℝ) ^ m * r ^ k)) =
      fun k ↦ (B k : ℝ≥0∞) := by
    funext k
    change ENNReal.ofReal (B k : ℝ) = (B k : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  rw [hB_eq]
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hsum_B

private def overlapRay {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (z : Fin d → ℕ) :
    (RayIndex I)ᵒᵈ :=
  let _ := Classical.propDecidable (z ∈ overlapLowerSet I)
  if hz : z ∈ overlapLowerSet I then
    OrderDual.toDual (exists_two_rayChains_of_mem_overlapLowerSet I hz).choose
  else Classical.arbitrary _

private lemma mem_rayChain_overlapRay {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {z : Fin d → ℕ} (hz : z ∈ overlapLowerSet I) :
    z ∈ rayChain I (OrderDual.ofDual (overlapRay I z)) := by
  rw [overlapRay, dite_eq_left hz, OrderDual.ofDual_toDual]
  exact (exists_two_rayChains_of_mem_overlapLowerSet I hz).choose_spec.choose_spec.2.1

/-- Helper bounding `∑' p, firstHitWeight I hΛ p` for `overlapLowerSet I ≠ ⊥`. -/
private theorem firstHitTotalWeight_ne_top_of_ne_bot {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (hbot : overlapLowerSet I ≠ ⊥) :
    firstHitTotalWeight I hΛ ≠ ⊤ := by
  classical
  let O := overlapLowerSet I
  let m := O.card
  have hO_ne : (O : Set (Fin d → ℕ)).Nonempty := by
    by_contra! hemp
    apply hbot; apply SetLike.coe_injective; ext z
    simp only [FinLowerSet.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hz; change z ∈ (O : Set (Fin d → ℕ)) at hz; rw [hemp] at hz; exact hz
  obtain ⟨z₀, hz₀⟩ := hO_ne
  have hm_pos : 0 < m := by
    rw [show m = O.toFinset.card from FinLowerSet.card_def O, Finset.card_pos]
    exact ⟨z₀, FinLowerSet.mem_toFinset.mpr hz₀⟩
  obtain ⟨c₁, c₂, hne12, _, _⟩ := exists_two_rayChains_of_mem_overlapLowerSet I hz₀
  let qmin : ℝ := Finset.univ.inf' Finset.univ_nonempty Λ
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty Λ
  have hqmin_pos : 0 < qmin := by dsimp only [qmin]; rw [hc₀]; exact hpos c₀
  have hqmin_lt_one : qmin < 1 := by
    have hne_dual : (OrderDual.toDual c₁ : (RayIndex I)ᵒᵈ) ≠ OrderDual.toDual c₂ :=
      fun h ↦ hne12 (congrArg Sigma.fst (OrderDual.toDual.injective h))
    obtain ⟨c_alt, hne_alt⟩ : ∃ c_alt : (RayIndex I)ᵒᵈ, c_alt ≠ c₀ := by
      by_cases hc : c₀ = OrderDual.toDual c₁
      · exact ⟨OrderDual.toDual c₂, fun h ↦ hne_dual (h.trans hc).symm⟩
      · exact ⟨OrderDual.toDual c₁, fun h ↦ hc h.symm⟩
    have hle : Λ c₀ + Λ c_alt ≤ ∑ c : (RayIndex I)ᵒᵈ, Λ c := by
      rw [← Finset.sum_pair hne_alt.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun c _ _ ↦ hΛ.nonneg c
    have := hpos c_alt
    linarith [hΛ.sum_eq_one]
  let r : ℝ := 1 - qmin
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hqmin_lt_one.le
  have hr_lt_one : r < 1 := sub_lt_self 1 hqmin_pos
  have hqmin_le : ∀ c : (RayIndex I)ᵒᵈ, qmin ≤ Λ c := fun c ↦
    Finset.inf'_le _ (Finset.mem_univ c)
  let eO : Fin m ≃ ↥O.toFinset :=
    (Fintype.equivFinOfCardEq (by simp [m, FinLowerSet.card_def])).symm
  let wgt : ℕ → ℝ≥0∞ := fun N ↦ ∑' p : { p : FirstHitCode I // p.1.1 = N },
    firstHitWeight I hΛ p.1
  have hfib : firstHitTotalWeight I hΛ = ∑' N : ℕ, wgt N :=
    (tsum_fiberwise (firstHitWeight I hΛ) fun p : FirstHitCode I ↦ p.1.1).symm
  have hwgt_lt : ∀ N < m, wgt N = 0 := by
    intro N hNm
    have hemp : IsEmpty { p : FirstHitCode I // p.1.1 = N } := ⟨fun p ↦ by
      have hle : m ≤ p.1.1.1 := by
        simpa [m, card_firstHitIdeal] using
          FinLowerSet.card_le_card_of_le (overlapLowerSet_le_firstHitIdeal p.1)
      have hpN := p.2
      omega⟩
    simp [wgt, tsum_empty]
  have hbound_N : ∀ N : ℕ, m ≤ N →
      wgt N ≤ ENNReal.ofReal ((N : ℝ) ^ m * r ^ (N - m)) := by
    intro N hmN
    have hN_pos : 0 < N := hm_pos.trans_le hmN
    let posOf (p : { p : FirstHitCode I // p.1.1 = N }) : Fin m → Fin N := fun a ↦
      Fin.cast p.2 (Classical.choose (((isFirstHitPrefix_iff I p.1.1.2).mp p.1.2).2.2.2.2.1
        (eO a).1 (FinLowerSet.mem_toFinset.mp (eO a).2)))
    have hpos_val : ∀ (p : { p : FirstHitCode I // p.1.1 = N }) (a : Fin m),
        p.1.1.2 ⟨(posOf p a).1, (posOf p a).isLt.trans_eq p.2.symm⟩ = (eO a).1 := by
      intro p a
      have hspec := Classical.choose_spec (((isFirstHitPrefix_iff I p.1.1.2).mp
        p.1.2).2.2.2.2.1 (eO a).1 (FinLowerSet.mem_toFinset.mp (eO a).2))
      simpa [posOf] using hspec
    have hwgt_eq : wgt N = ∑ pos : Fin m → Fin N,
        ∑' p : { p : { q : FirstHitCode I // q.1.1 = N } // posOf p = pos },
          firstHitWeight I hΛ p.1.1 := by
      dsimp only [wgt]
      rw [← tsum_fiberwise (fun p : { q : FirstHitCode I // q.1.1 = N } ↦
        firstHitWeight I hΛ p.1) posOf, tsum_fintype]
      rfl
    have hterm_pos : ∀ pos : Fin m → Fin N,
        (∑' p : { p : { q : FirstHitCode I // q.1.1 = N } // posOf p = pos },
          firstHitWeight I hΛ p.1.1) ≤ ENNReal.ofReal (r ^ (N - m)) := by
      intro pos
      by_cases hemp : IsEmpty { p : { q : FirstHitCode I // q.1.1 = N } // posOf p = pos }
      · simp [tsum_empty]
      · rw [not_isEmpty_iff] at hemp
        obtain ⟨⟨p₀, hp₀⟩⟩ := hemp
        have hpos_inj : Function.Injective pos := fun a₁ a₂ heq ↦ by
          have hidx1 : (⟨(posOf p₀ a₁).1, (posOf p₀ a₁).isLt.trans_eq p₀.2.symm⟩ :
              Fin p₀.1.1.1) = ⟨(pos a₁).1, (pos a₁).isLt.trans_eq p₀.2.symm⟩ :=
            Fin.ext (by rw [hp₀])
          have hidx2 : (⟨(posOf p₀ a₂).1, (posOf p₀ a₂).isLt.trans_eq p₀.2.symm⟩ :
              Fin p₀.1.1.1) = ⟨(pos a₂).1, (pos a₂).isLt.trans_eq p₀.2.symm⟩ :=
            Fin.ext (by rw [hp₀])
          have hval : (eO a₁).1 = (eO a₂).1 := by
            rw [← hpos_val p₀ a₁, ← hpos_val p₀ a₂, hidx1, hidx2]
            exact congrArg (fun k : Fin N ↦ p₀.1.1.2 ⟨k.1, k.isLt.trans_eq p₀.2.symm⟩) heq
          exact eO.injective (Subtype.ext hval)
        let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩
        have hlast_mem : lastIdx ∈ Finset.univ.image pos := by
          have hlast_O : p₀.1.1.2 ⟨lastIdx.1, lastIdx.isLt.trans_eq p₀.2.symm⟩ ∈ O := by
            rcases ((isFirstHitPrefix_iff I p₀.1.1.2).mp p₀.1.2).2.2.2.2.2 with h0 | ⟨_, hl⟩
            · exact absurd (p₀.2.symm.trans h0) hN_pos.ne'
            · have hp₀_eq : (⟨lastIdx.1, lastIdx.isLt.trans_eq p₀.2.symm⟩ : Fin p₀.1.1.1) =
                  ⟨p₀.1.1.1 - 1, Nat.sub_lt (p₀.2.symm ▸ hN_pos) zero_lt_one⟩ :=
                Fin.ext (by dsimp [lastIdx]; omega)
              rw [hp₀_eq]; exact hl
          let a_last : Fin m := eO.symm ⟨_, FinLowerSet.mem_toFinset.mpr hlast_O⟩
          refine Finset.mem_image.mpr ⟨a_last, Finset.mem_univ _, ?_⟩
          have h_eq : p₀.1.1.2 ⟨(posOf p₀ a_last).1,
              (posOf p₀ a_last).isLt.trans_eq p₀.2.symm⟩ =
              p₀.1.1.2 ⟨lastIdx.1, lastIdx.isLt.trans_eq p₀.2.symm⟩ :=
            (hpos_val p₀ a_last).trans (show (eO a_last).1 = _ by simp [a_last])
          have heq := ((isFirstHitPrefix_iff I p₀.1.1.2).mp p₀.1.2).2.1 h_eq
          rw [← hp₀]; exact Fin.ext (congrArg (Fin.val : Fin p₀.1.1.1 → ℕ) heq)
        let a_last : Fin m := (Finset.mem_image.mp hlast_mem).choose
        let z_last : Fin d → ℕ := (eO a_last).1
        have hz_last_O : z_last ∈ O := FinLowerSet.mem_toFinset.mp (eO a_last).2
        have ha_last_pos : pos a_last = lastIdx :=
          (Finset.mem_image.mp hlast_mem).choose_spec.2
        have hz_last_eq : ∀ p : { p : { q : FirstHitCode I // q.1.1 = N } // posOf p = pos },
            p.1.1.1.2 ⟨lastIdx.1, lastIdx.isLt.trans_eq p.1.2.symm⟩ = z_last := fun p ↦ by
          have heq := hpos_val p.1 a_last
          have hidx : posOf p.1 a_last = lastIdx := by rw [p.2]; exact ha_last_pos
          have hfi : (⟨(posOf p.1 a_last).1, (posOf p.1 a_last).isLt.trans_eq p.1.2.symm⟩ :
              Fin p.1.1.1.1) = ⟨lastIdx.1, lastIdx.isLt.trans_eq p.1.2.symm⟩ :=
            Fin.ext (congrArg (Fin.val : Fin N → ℕ) hidx)
          change _ = (eO a_last).1
          rw [← hfi, heq]
        let c_star : (RayIndex I)ᵒᵈ := overlapRay I z_last
        let S : Finset (Fin N) := Finset.univ \ (Finset.univ.image pos)
        have hS_card : S.card = N - m := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_image_of_injective _ hpos_inj,
            Finset.card_univ, Fintype.card_fin]
        have hnotO : ∀ p : { p : { q : FirstHitCode I // q.1.1 = N } // posOf p = pos },
            ∀ i ∈ S, p.1.1.1.2 (Fin.cast p.1.2.symm i) ∉ O := fun p i hi hmemO ↦ by
          let a : Fin m := eO.symm ⟨_, FinLowerSet.mem_toFinset.mpr hmemO⟩
          have h_eq : p.1.1.1.2 ⟨(posOf p.1 a).1,
              (posOf p.1 a).isLt.trans_eq p.1.2.symm⟩ =
              p.1.1.1.2 (Fin.cast p.1.2.symm i) :=
            (hpos_val p.1 a).trans (show (eO a).1 = _ by simp [a])
          have heq := ((isFirstHitPrefix_iff I p.1.1.1.2).mp p.1.1.2).2.1 h_eq
          have hia : pos a = i := by
            rw [← p.2]; exact Fin.ext (congrArg (Fin.val : Fin p.1.1.1.1 → ℕ) heq)
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hia⟩)
        have hne_star : ∀ p : { p : { q : FirstHitCode I // q.1.1 = N } // posOf p = pos },
            ∀ i : ↥S, tailRayProj I (p.1.1.1.2 (Fin.cast p.1.2.symm i.1)) ≠ c_star := by
          intro p i hceq
          have hiO := hnotO p i.1 i.2
          have hiI : p.1.1.1.2 (Fin.cast p.1.2.symm i.1) ∈ I.1 :=
            ((isFirstHitPrefix_iff I p.1.1.1.2).mp p.1.1.2).1 _
          obtain ⟨c', hc'_ray, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I hiI hiO
          have hrp : rayProj I (p.1.1.1.2 (Fin.cast p.1.2.symm i.1)) = some c' :=
            (rayProj_eq_some_iff I _ c').mpr ⟨hiI, hiO, hc'_ray⟩
          have hc'_eq : c' = OrderDual.ofDual c_star :=
            OrderDual.toDual.injective ((tailRayProj_eq_of_rayProj hrp).symm.trans hceq)
          rw [hc'_eq] at hc'_ray
          have hz_ray : z_last ∈ rayChain I (OrderDual.ofDual c_star) :=
            mem_rayChain_overlapRay hz_last_O
          have hne_val : p.1.1.1.2 (Fin.cast p.1.2.symm i.1) ≠ z_last := fun heq ↦
            hiO (heq ▸ hz_last_O)
          rcases (isChain_rayChain I (OrderDual.ofDual c_star)).total hc'_ray hz_ray with
              hle | hle
          · exact hiO (O.mem_of_le hle hz_last_O)
          · have hlt : z_last < p.1.1.1.2 (Fin.cast p.1.2.symm i.1) :=
              lt_of_le_of_ne hle hne_val.symm
            rw [← hz_last_eq p] at hlt
            have hlt_idx := ((isFirstHitPrefix_iff I p.1.1.1.2).mp p.1.1.2).2.2.1 hlt
            have hlt_n : N - 1 < i.1.1 := Fin.lt_def.mp hlt_idx
            have hi_lt : i.1.1 < N := i.1.isLt
            omega
        let Φ : { p : { q : FirstHitCode I // q.1.1 = N } // posOf p = pos } →
            (↥S → { c : (RayIndex I)ᵒᵈ // c ≠ c_star }) :=
          fun p i ↦ ⟨tailRayProj I (p.1.1.1.2 (Fin.cast p.1.2.symm i.1)), hne_star p i⟩
        have hΦ_inj : Function.Injective Φ := by
          intro p₁ p₂ hΦ
          have heq_w : ∀ k : ℕ, (hk : k < N) →
              p₁.1.1.1.2 ⟨k, hk.trans_eq p₁.1.2.symm⟩ =
                p₂.1.1.1.2 ⟨k, hk.trans_eq p₂.1.2.symm⟩ := by
            intro k
            induction k using Nat.strongRecOn with
            | ind k ih =>
              intro hk
              by_cases hk_img : (⟨k, hk⟩ : Fin N) ∈ Finset.univ.image pos
              · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hk_img
                have hka₁ : posOf p₁.1 a = ⟨k, hk⟩ := p₁.2.symm ▸ ha
                have hka₂ : posOf p₂.1 a = ⟨k, hk⟩ := p₂.2.symm ▸ ha
                have h1 := hpos_val p₁.1 a
                have h2 := hpos_val p₂.1 a
                have hs1 : (⟨(posOf p₁.1 a).1, (posOf p₁.1 a).isLt.trans_eq p₁.1.2.symm⟩ :
                    Fin p₁.1.1.1.1) = ⟨k, hk.trans_eq p₁.1.2.symm⟩ :=
                  Fin.ext (congrArg (Fin.val : Fin N → ℕ) hka₁)
                have hs2 : (⟨(posOf p₂.1 a).1, (posOf p₂.1 a).isLt.trans_eq p₂.1.2.symm⟩ :
                    Fin p₂.1.1.1.1) = ⟨k, hk.trans_eq p₂.1.2.symm⟩ :=
                  Fin.ext (congrArg (Fin.val : Fin N → ℕ) hka₂)
                rw [← hs1, h1, ← hs2, h2]
              · have hkS : (⟨k, hk⟩ : Fin N) ∈ S :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk_img⟩
                have hray_eq : tailRayProj I (p₁.1.1.1.2 ⟨k, hk.trans_eq p₁.1.2.symm⟩) =
                    tailRayProj I (p₂.1.1.1.2 ⟨k, hk.trans_eq p₂.1.2.symm⟩) :=
                  congrArg Subtype.val (congrFun hΦ ⟨⟨k, hk⟩, hkS⟩)
                have h1_notO := hnotO p₁ ⟨k, hk⟩ hkS
                have h2_notO := hnotO p₂ ⟨k, hk⟩ hkS
                have h1_I := ((isFirstHitPrefix_iff I p₁.1.1.1.2).mp p₁.1.1.2).1
                  (Fin.cast p₁.1.2.symm ⟨k, hk⟩)
                have h2_I := ((isFirstHitPrefix_iff I p₂.1.1.1.2).mp p₂.1.1.2).1
                  (Fin.cast p₂.1.2.symm ⟨k, hk⟩)
                obtain ⟨c₁', hc₁', _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I h1_I h1_notO
                obtain ⟨c₂', hc₂', _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I h2_I h2_notO
                have hrp₁ : rayProj I _ = some c₁' :=
                  (rayProj_eq_some_iff I _ c₁').mpr ⟨h1_I, h1_notO, hc₁'⟩
                have hrp₂ : rayProj I _ = some c₂' :=
                  (rayProj_eq_some_iff I _ c₂').mpr ⟨h2_I, h2_notO, hc₂'⟩
                have hc_eq : c₁' = c₂' := OrderDual.toDual.injective
                  ((tailRayProj_eq_of_rayProj hrp₁).symm.trans
                    (hray_eq.trans (tailRayProj_eq_of_rayProj hrp₂)))
                subst hc_eq
                obtain ⟨t₁, ht₁⟩ := mem_rayChain.mp hc₁'
                obtain ⟨t₂, ht₂⟩ := mem_rayChain.mp hc₂'
                change p₁.1.1.1.2 ⟨k, hk.trans_eq p₁.1.2.symm⟩ = _ at ht₁
                change p₂.1.1.1.2 ⟨k, hk.trans_eq p₂.1.2.symm⟩ = _ at ht₂
                have hcnt_t : ∀ (q : { p : { q : FirstHitCode I // q.1.1 = N } //
                      posOf p = pos }) (t : ℕ)
                    (ht : q.1.1.1.2 ⟨k, hk.trans_eq q.1.2.symm⟩ =
                      insertCoord c₁'.1.1 t c₁'.2.1),
                    t = (Finset.univ.filter fun j : Fin N ↦
                      j.1 < k ∧ q.1.1.1.2 ⟨j.1, j.isLt.trans_eq q.1.2.symm⟩ ∈
                        rayChain I c₁').card := by
                  intro q t ht
                  rw [← Finset.card_range t]
                  refine (Finset.card_bij
                    (fun (j : Fin N) _ ↦ (q.1.1.1.2 ⟨j.1, j.isLt.trans_eq q.1.2.symm⟩) c₁'.1.1)
                    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun s hs ↦ ?_)).symm
                  · obtain ⟨hjk, hray⟩ := (Finset.mem_filter.mp hj).2
                    obtain ⟨s, hs⟩ := mem_rayChain.mp hray
                    rw [hs, insertCoord_apply_self, Finset.mem_range]
                    by_contra! hts
                    rcases eq_or_lt_of_le hts with rfl | hlt
                    · have hidx := ((isFirstHitPrefix_iff I q.1.1.1.2).mp q.1.1.2).2.1
                        (hs.trans ht.symm)
                      have hval := congrArg (Fin.val : Fin q.1.1.1.1 → ℕ) hidx
                      dsimp only at hval; omega
                    · have hpt_lt : q.1.1.1.2 ⟨k, hk.trans_eq q.1.2.symm⟩ <
                          q.1.1.1.2 ⟨j.1, j.isLt.trans_eq q.1.2.symm⟩ := by
                        rw [ht, hs]; exact insertCoord_strictMono_left c₁'.1.1 c₁'.2.1 hlt
                      have hidx := ((isFirstHitPrefix_iff I q.1.1.1.2).mp q.1.1.2).2.2.1 hpt_lt
                      have hval := Fin.lt_def.mp hidx
                      dsimp only at hval; omega
                  · obtain ⟨_, hray₁⟩ := (Finset.mem_filter.mp hj₁).2
                    obtain ⟨_, hray₂⟩ := (Finset.mem_filter.mp hj₂).2
                    obtain ⟨s₁, hs₁⟩ := mem_rayChain.mp hray₁
                    obtain ⟨s₂, hs₂⟩ := mem_rayChain.mp hray₂
                    rw [hs₁, hs₂, insertCoord_apply_self, insertCoord_apply_self] at heq
                    subst heq
                    have hidx := ((isFirstHitPrefix_iff I q.1.1.1.2).mp q.1.1.2).2.1
                      (hs₁.trans hs₂.symm)
                    have hval := congrArg (Fin.val : Fin q.1.1.1.1 → ℕ) hidx
                    dsimp only at hval; exact Fin.ext hval
                  · have hst := Finset.mem_range.mp hs
                    have hlt_pt : insertCoord c₁'.1.1 s c₁'.2.1 <
                        q.1.1.1.2 ⟨k, hk.trans_eq q.1.2.symm⟩ := by
                      rw [ht]; exact insertCoord_strictMono_left c₁'.1.1 c₁'.2.1 hst
                    obtain ⟨j, hj_lt, hj_val⟩ := ((isFirstHitPrefix_iff I q.1.1.1.2).mp
                      q.1.1.2).2.2.2.1 ⟨k, hk.trans_eq q.1.2.symm⟩ _ hlt_pt
                    have hj_N : j.1 < N := (Fin.lt_def.mp hj_lt).trans hk
                    have hj_eq : q.1.1.1.2 ⟨j.1, hj_N.trans_eq q.1.2.symm⟩ =
                        insertCoord c₁'.1.1 s c₁'.2.1 := by simpa using hj_val
                    refine ⟨⟨j.1, hj_N⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Fin.lt_def.mp hj_lt, mem_rayChain.mpr ⟨s, hj_eq⟩⟩, ?_⟩
                    rw [hj_eq, insertCoord_apply_self]
                have hflt_eq :
                    (Finset.univ.filter fun j : Fin N ↦
                      j.1 < k ∧ p₁.1.1.1.2 ⟨j.1, j.isLt.trans_eq p₁.1.2.symm⟩ ∈
                        rayChain I c₁') =
                    Finset.univ.filter fun j : Fin N ↦
                      j.1 < k ∧ p₂.1.1.1.2 ⟨j.1, j.isLt.trans_eq p₂.1.2.symm⟩ ∈
                        rayChain I c₁' := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  refine and_congr_right fun hj ↦ ?_
                  rw [ih j.1 hj j.isLt]
                have ht_eq : t₁ = t₂ := by
                  rw [hcnt_t p₁ t₁ ht₁, hcnt_t p₂ t₂ ht₂, hflt_eq]
                rw [ht₁, ht₂, ht_eq]
          rcases p₁ with ⟨⟨⟨⟨n₁, w₁⟩, hw₁⟩, hn₁⟩, hp₁⟩
          rcases p₂ with ⟨⟨⟨⟨n₂, w₂⟩, hw₂⟩, hn₂⟩, hp₂⟩
          dsimp only at hn₁ hn₂; subst hn₁ hn₂
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ heq_w i.1 i.isLt))
        have hweight_le : ∀ p : { p : { q : FirstHitCode I // q.1.1 = N } // posOf p = pos },
            firstHitWeight I hΛ p.1.1 ≤ ∏ i : ↥S, ENNReal.ofReal (Λ (Φ p i).1) := by
          intro p
          let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
          let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ := ⟨fun _ ↦ trivial⟩
          rw [firstHitWeight_def]
          refine (mul_le_of_le_one_right' prob_le_one).trans (le_of_eq ?_)
          refine Finset.prod_bij (fun i _ ↦ p.1.1.1.2 (Fin.cast p.1.2.symm i.1))
            (fun i _ ↦ Finset.mem_sdiff.mpr
              ⟨FinLowerSet.mem_toFinset.mpr (mem_firstHitIdeal.mpr ⟨Fin.cast p.1.2.symm i.1, rfl⟩),
                FinLowerSet.mem_toFinset.not.mpr (hnotO p i.1 i.2)⟩)
            (fun i₁ _ i₂ _ heq ↦ Subtype.ext (Fin.cast_injective p.1.2.symm
              (((isFirstHitPrefix_iff I p.1.1.1.2).mp p.1.1.2).2.1 heq)))
            (fun z hz ↦ ?_) (fun _ _ ↦ rfl) |>.symm
          obtain ⟨hzG, hzO⟩ := Finset.mem_sdiff.mp hz
          obtain ⟨j, hj⟩ := mem_firstHitIdeal.mp (FinLowerSet.mem_toFinset.mp hzG)
          let i : Fin N := Fin.cast p.1.2 j
          have hiS : i ∈ S := by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun himg ↦ ?_⟩
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp himg
            have hja : posOf p.1 a = i := p.2.symm ▸ ha
            have hval := hpos_val p.1 a
            have hji : (⟨(posOf p.1 a).1, (posOf p.1 a).isLt.trans_eq p.1.2.symm⟩ :
                Fin p.1.1.1.1) = j := Fin.ext (by rw [hja]; rfl)
            rw [hji, hj] at hval
            have heO_mem : (eO a).1 ∈ overlapLowerSet I := FinLowerSet.mem_toFinset.mp (eO a).2
            exact (FinLowerSet.mem_toFinset.not.mp hzO) (hval ▸ heO_mem)
          exact ⟨⟨i, hiS⟩, Finset.mem_univ _, by simpa [i] using hj⟩
        calc (∑' p : { p : { q : FirstHitCode I // q.1.1 = N } // posOf p = pos },
                firstHitWeight I hΛ p.1.1)
            ≤ ∑' p : { p : { q : FirstHitCode I // q.1.1 = N } // posOf p = pos },
                ∏ i : ↥S, ENNReal.ofReal (Λ (Φ p i).1) := tsum_le_tsum hweight_le
          _ ≤ ∑' f : ↥S → { c : (RayIndex I)ᵒᵈ // c ≠ c_star },
                ∏ i : ↥S, ENNReal.ofReal (Λ (f i).1) :=
              tsum_comp_le_tsum_of_injective hΦ_inj
                (fun f : ↥S → { c : (RayIndex I)ᵒᵈ // c ≠ c_star } ↦
                  ∏ i : ↥S, ENNReal.ofReal (Λ (f i).1))
          _ = ∑ f : ↥S → { c : (RayIndex I)ᵒᵈ // c ≠ c_star },
                ∏ i : ↥S, ENNReal.ofReal (Λ (f i).1) := tsum_fintype _
          _ = ∏ _ : ↥S, ∑ c : { c : (RayIndex I)ᵒᵈ // c ≠ c_star }, ENNReal.ofReal (Λ c.1) :=
              (Fintype.prod_sum
                fun (_ : ↥S) (c : { c : (RayIndex I)ᵒᵈ // c ≠ c_star }) ↦
                  ENNReal.ofReal (Λ c.1)).symm
          _ = (∑ c : { c : (RayIndex I)ᵒᵈ // c ≠ c_star }, ENNReal.ofReal (Λ c.1)) ^
                (N - m) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS_card]
          _ = ENNReal.ofReal ((∑ c : { c : (RayIndex I)ᵒᵈ // c ≠ c_star }, Λ c.1) ^ (N - m)) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hΛ.nonneg c.1),
                ENNReal.ofReal_pow (Finset.sum_nonneg fun c _ ↦ hΛ.nonneg c.1)]
          _ ≤ ENNReal.ofReal (r ^ (N - m)) := by
              have hsum_sub : ∑ c : { c : (RayIndex I)ᵒᵈ // c ≠ c_star }, Λ c.1 =
                  1 - Λ c_star := by
                have hadd := Fintype.sum_eq_add_sum_subtype_ne Λ c_star
                rw [hΛ.sum_eq_one] at hadd
                exact eq_sub_of_add_eq' hadd.symm
              have hle_r : ∑ c : { c : (RayIndex I)ᵒᵈ // c ≠ c_star }, Λ c.1 ≤ r := by
                rw [hsum_sub]; exact sub_le_sub_left (hqmin_le c_star) 1
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
                (Finset.sum_nonneg fun c _ ↦ hΛ.nonneg c.1) hle_r _)
    calc wgt N
        ≤ ∑ _ : Fin m → Fin N, ENNReal.ofReal (r ^ (N - m)) := by
          rw [hwgt_eq]; exact Finset.sum_le_sum fun pos _ ↦ hterm_pos pos
      _ = ENNReal.ofReal ((N : ℝ) ^ m * r ^ (N - m)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, Nat.cast_pow,
            ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) m)]
  have htsum_eq : firstHitTotalWeight I hΛ = ∑' k : ℕ, wgt (m + k) :=
    hfib.trans (tsum_nat_eq_tsum_add_of_lt_eq_zero m hwgt_lt)
  have hle_B : firstHitTotalWeight I hΛ ≤
      ∑' k : ℕ, ENNReal.ofReal (((m + k : ℕ) : ℝ) ^ m * r ^ k) := by
    rw [htsum_eq]
    refine tsum_le_tsum fun k ↦ ?_
    have hk := hbound_N (m + k) (Nat.le_add_right m k)
    rwa [Nat.add_sub_cancel_left] at hk
  have hB_ne_top : (∑' k : ℕ, ENNReal.ofReal (((m + k : ℕ) : ℝ) ^ m * r ^ k)) ≠ ⊤ :=
    tsum_add_pow_mul_geom_ne_top m hr_nonneg hr_lt_one
  exact (hle_B.trans_lt (lt_top_iff_ne_top.mpr hB_ne_top)).ne

/-- The normalizing constant `firstHitTotalWeight I hΛ` is finite when `∀ c, 0 < Λ c`. -/
theorem firstHitTotalWeight_ne_top {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) :
    firstHitTotalWeight I hΛ ≠ ⊤ := by
  by_cases hbot : overlapLowerSet I = ⊥
  · obtain ⟨p₀⟩ := instNonemptyFirstHitCode I
    have hsub : Subsingleton (FirstHitCode I) := ⟨fun p₁ p₂ ↦ by
      have h1 : p₁.1.1 = 0 := (firstHitCode_len_eq_zero_iff p₁).mpr hbot
      have h2 : p₂.1.1 = 0 := (firstHitCode_len_eq_zero_iff p₂).mpr hbot
      rcases p₁ with ⟨⟨n₁, w₁⟩, hw₁⟩; rcases p₂ with ⟨⟨n₂, w₂⟩, hw₂⟩
      dsimp only at h1 h2; subst h1 h2
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i ↦ Fin.elim0 i)))⟩
    have hsum_eq : firstHitTotalWeight I hΛ = firstHitWeight I hΛ p₀ := by
      rw [firstHitTotalWeight_def,
        tsum_eq_single p₀ fun p hp ↦ absurd (Subsingleton.elim p p₀) hp]
    rw [hsum_eq]
    exact ((firstHitWeight_le_one I hΛ p₀).trans_lt ENNReal.one_lt_top).ne
  · exact firstHitTotalWeight_ne_top_of_ne_bot I hΛ hpos hbot

end FirstHitWeights

end Papers.arxiv_2210_08543

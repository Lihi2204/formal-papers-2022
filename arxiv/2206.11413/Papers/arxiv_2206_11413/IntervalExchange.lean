module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Reflections in an
   octagonal mirror maze", arXiv:2206.11413, https://arxiv.org/abs/2206.11413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11413.IntervalExchangePotential
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Iterated Complete Interval Exchange Transformations

This module proves exact correctness, state-size bounds, and `O(m² log M)` running time (via
`Cslib.Algorithms.Lean.TimeM`) for accelerated first-return induction (`ietFastAdvance` and
`completeIETIterate`) on complete integer interval exchange transformations.

## Main definitions

* `Papers.arxiv_2206_11413.ForwardInv`: forward-loop invariant preserving validity, band count,
  total weight, and unwind equivalence.
* `Papers.arxiv_2206_11413.ietFastAdvanceTimeM`, `completeIETIterateTimeM`:
  `TimeM ℕ`-instrumented fast IET iteration.

## Main results

* `Papers.arxiv_2206_11413.ietFastAdvance_correct`:
  `ietFastAdvance bands M x K = weightedAdvance bands x K`.
* `Papers.arxiv_2206_11413.completeIETIterate_eq_iterate`:
  `completeIETIterate μ x K = μ.evalTotal^[K] x` for all `x < μ.rangeLen`.
* `Papers.arxiv_2206_11413.ietForwardStep_iterate_bounds`: polynomial bit-length bounds on all
  intermediate states.
* `Papers.arxiv_2206_11413.completeIETIterateTimeM_time_le`:
  explicit `O(m² log M)` time bound for `completeIETIterateTimeM`.
-/

public section

namespace Papers.arxiv_2206_11413

open Cslib.Algorithms.Lean

/-! ### Forward-Step Invariant and Unwind Commutation Lemmas -/

/-- Loop invariant preserved by `ietForwardStep`. -/
structure ForwardInv (M₀ : ℕ) (bands₀ : List WeightedBand) (x₀ K₀ : ℕ)
    (st : AdvanceState) : Prop where
  valid : IsValidWeightedIET st.rangeLen st.bands
  range_le : st.rangeLen ≤ M₀
  len_le : st.bands.length ≤ bands₀.length
  weight_le : totalWeight st.bands ≤ totalWeight bands₀
  pos_lt : st.rangeLen = 0 ∨ st.pos < st.rangeLen
  done_of_zero : st.rangeLen = 0 → st.done = true
  done_fixed : st.done = true →
    weightedAdvance st.bands st.pos st.budget = (st.pos, st.budget)
  unwind_eq : st.stack.foldl ietUnwindStep (weightedAdvance st.bands st.pos st.budget) =
    weightedAdvance bands₀ x₀ K₀

private theorem weightedAdvance_fixed_band {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M) (htA : bA.tgtStart + bA.len = M)
    {x K : ℕ} (hx : bA.inSrc x) :
    weightedAdvance bands x K = (x, K % bA.weight) := by
  have hw := hv.weight_pos bA hbA
  have hstep : weightedStep bands x = (x, bA.weight) := by
    rw [weightedStep_eq_of_mem_band hv hbA hx]
    have hx' := (WeightedBand.inSrc_iff _ _).mp hx
    exact Prod.ext (by omega) rfl
  have hx_lt : x < M := lt_of_lt_of_le ((WeightedBand.inSrc_iff _ _).mp hx).2 (hv.src_le bA hbA)
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    rw [weightedAdvance_unfold hv hx_lt, hstep]
    dsimp only
    by_cases hlt : K < bA.weight
    · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      rw [ih (K - bA.weight) (by omega), ← Nat.mod_eq_sub_mod (by omega)]

private theorem weightedAdvance_eq_self_of_lt {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {x K : ℕ} (hx : x < M)
    (hK : K < (weightedStep bands x).2) :
    weightedAdvance bands x K = (x, K) := by
  rw [weightedAdvance_unfold hv hx]
  simp [hK]

private theorem move1_unwind_eq {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (htA_lt : bA.tgtStart + bA.len < M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (hRa : M - (bA.tgtStart + bA.len) ≤ bA.len)
    {x K : ℕ} (hx : x < M - (bA.len / (M - (bA.tgtStart + bA.len))) *
      (M - (bA.tgtStart + bA.len))) :
    let R := M - (bA.tgtStart + bA.len)
    let q := bA.len / R
    let rem := bA.len % R
    let newBands := move1Bands bands M R q rem bA.weight
    ietUnwindStep (weightedAdvance newBands x K) (.move1 bands R bA.weight) =
      weightedAdvance bands x K := by
  intro R q rem newBands
  set cut := M - q * R
  have hR_pos : 0 < R := by omega
  have ha_pos := hv.len_pos bA hbA
  have hwA_pos := hv.weight_pos bA hbA
  have hdiv : q * R + rem = bA.len := by
    dsimp only [q, rem]; rw [mul_comm]; exact Nat.div_add_mod _ _
  have hrem_lt : rem < R := Nat.mod_lt _ hR_pos
  have hq_pos : 0 < q := Nat.div_pos hRa hR_pos
  have hmv := move1_valid hv hbA hsA htA_lt huniqA hRa
  have hv' : IsValidWeightedIET cut newBands := hmv.1
  have hfr : IsFirstReturn bands newBands cut := hmv.2.1
  clear hmv
  have hret := weightedAdvance_of_isFirstReturn hv hv' (by omega) hfr (x := x) (K := K) hx
  have hlt_rem := weightedAdvance_lt_and_rem hv' (x := x) (K := K) hx
  have hx' : (weightedAdvance newBands x K).1 < cut := hlt_rem.1
  have hK' : (weightedAdvance newBands x K).2 <
      (weightedStep newBands (weightedAdvance newBands x K).1).2 := hlt_rem.2
  clear hlt_rem
  set r := weightedAdvance newBands x K
  change ietUnwindStep r (.move1 bands R bA.weight) = weightedAdvance bands x K
  rw [hret]
  obtain ⟨j, hj, _⟩ := hv.src_part r.1 (by omega)
  have hj' := (WeightedBand.inSrc_iff _ _).mp hj
  simp only [Fin.getElem_fin] at hj'
  have hp_eq : weightedStep bands r.1 =
      (r.1 - bands[j.1].srcStart + bands[j.1].tgtStart, bands[j.1].weight) :=
    weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj
  by_cases hjs : bands[j.1].srcStart + bands[j.1].len = M
  · have hjeq := huniqA _ (List.getElem_mem j.2) hjs
    rw [hjeq] at hj'
    have hrm : 0 < rem := by omega
    let bA' : WeightedBand := { bA with len := rem }
    have hmem : bA' ∈ newBands := List.mem_flatMap.mpr ⟨bA, hbA, by simp [hsA, hrm, bA']⟩
    have hkin : bA'.inSrc r.1 := (WeightedBand.inSrc_iff _ _).mpr ⟨hj'.1, by dsimp [bA']; omega⟩
    have hstep' := weightedStep_eq_of_mem_band hv' hmem hkin
    rw [hstep'] at hK'
    have hlt : r.2 < (weightedStep bands r.1).2 := by rw [hp_eq, hjeq]; exact hK'
    rw [weightedAdvance_eq_self_of_lt hv (by omega) hlt]
    simp [ietUnwindStep_move1, hlt]
  · by_cases hjt : M - R ≤ bands[j.1].tgtStart
    · let bj := bands[j.1]
      let b' : WeightedBand :=
        { bj with tgtStart := bj.tgtStart - q * R, weight := bj.weight + q * bA.weight }
      have hmem : b' ∈ newBands :=
        List.mem_flatMap.mpr ⟨bj, List.getElem_mem j.2, by simp [bj, hjs, hjt, b']⟩
      have hkin : b'.inSrc r.1 := (WeightedBand.inSrc_iff _ _).mpr hj'
      have hstep' := weightedStep_eq_of_mem_band hv' hmem hkin
      rw [hstep'] at hK'
      dsimp only [b', bj] at hK'
      simp only [ietUnwindStep_move1]
      by_cases hlt : r.2 < (weightedStep bands r.1).2
      · simp only [hlt, ↓reduceIte]
        exact (weightedAdvance_eq_self_of_lt hv (by omega) hlt).symm
      · simp only [hlt, ↓reduceIte]
        set p := weightedStep bands r.1
        set rem2 := r.2 - p.2
        set t := rem2 / bA.weight
        have hp2 : p.2 = bands[j.1].weight := congrArg Prod.snd hp_eq
        have hp1 : p.1 = r.1 - bands[j.1].srcStart + bands[j.1].tgtStart := congrArg Prod.fst hp_eq
        have htl := hv.tgt_le _ (List.getElem_mem j.2)
        have hrem2_lt : rem2 < q * bA.weight := by omega
        have ht_lt : t < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrem2_lt)
        have hstep1 : weightedAdvance bands r.1 r.2 = weightedAdvance bands p.1 rem2 := by
          rw [weightedAdvance_unfold hv (by omega)]
          simp [p, hlt, rem2]
        rw [hstep1]
        have hlo : t = 0 ∨ bA.srcStart + (t - 1) * R ≤ p.1 := by
          rcases Nat.eq_zero_or_pos t with ht0 | htpos
          · exact Or.inl ht0
          · right
            have h1 : (t - 1) * R ≤ (q - 1) * R := Nat.mul_le_mul_right R (by omega)
            have hqR : (q - 1) * R + R = q * R := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq_pos]
            omega
        have hshift := weightedSteps_shift_down (R := R) hv hbA hsA rfl t p.1 hlo (by omega)
        have ht_cost : t * bA.weight ≤ rem2 := by
          dsimp only [t]; rw [mul_comm]; exact Nat.mul_div_le _ _
        rw [weightedAdvance_steps hv (s := t) (by omega) (by rw [hshift]; exact ht_cost), hshift]
        dsimp only
        have hz_in : bA.inSrc (p.1 - t * R) := by
          have htR : t * R + R ≤ q * R := by
            have : (t + 1) * R ≤ q * R := Nat.mul_le_mul_right R (by omega)
            linarith
          exact (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
        have hrem_eq : rem2 - t * bA.weight = rem2 % bA.weight := by
          have := Nat.div_add_mod rem2 bA.weight
          dsimp only [t]; rw [mul_comm] at this; omega
        rw [hrem_eq]
        have hlt_rem : rem2 % bA.weight < (weightedStep bands (p.1 - t * R)).2 := by
          rw [weightedStep_eq_of_mem_band hv hbA hz_in]
          exact Nat.mod_lt _ hwA_pos
        exact (weightedAdvance_eq_self_of_lt hv (by omega) hlt_rem).symm
    · have hmem : bands[j.1] ∈ newBands :=
        List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, hjt]⟩
      have hstep' := weightedStep_eq_of_mem_band hv' hmem hj
      rw [hstep'] at hK'
      have hlt : r.2 < (weightedStep bands r.1).2 := by rw [hp_eq]; exact hK'
      rw [weightedAdvance_eq_self_of_lt hv (by omega) hlt]
      simp [ietUnwindStep_move1, hlt]

private theorem move2_unwind_eq {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bB : WeightedBand}
    (hbB : bB ∈ bands) (htB : bB.tgtStart + bB.len = M)
    (hsB_lt : bB.srcStart + bB.len < M)
    (huniqB : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB)
    (hSb : M - (bB.srcStart + bB.len) ≤ bB.len)
    {x K : ℕ} (hx : x < M - (bB.len / (M - (bB.srcStart + bB.len))) *
      (M - (bB.srcStart + bB.len))) :
    let S := M - (bB.srcStart + bB.len)
    let q := bB.len / S
    let rem := bB.len % S
    let cut := M - q * S
    let newBands := move2Bands bands M S q rem bB.weight
    ietUnwindStep (weightedAdvance newBands x K) (.move2 cut S q bB.weight) =
      weightedAdvance bands x K := by
  intro S q rem cut newBands
  have hS_pos : 0 < S := by omega
  have hb_pos := hv.len_pos bB hbB
  have hwB_pos := hv.weight_pos bB hbB
  have hdiv : q * S + rem = bB.len := by
    dsimp only [q, rem]; rw [mul_comm]; exact Nat.div_add_mod _ _
  have hrem_lt : rem < S := Nat.mod_lt _ hS_pos
  have hq_pos : 0 < q := Nat.div_pos hSb hS_pos
  have hS_le : S ≤ q * S := Nat.le_mul_of_pos_left S hq_pos
  have hmv := move2_valid hv hbB htB hsB_lt huniqB hSb
  have hv' : IsValidWeightedIET cut newBands := hmv.1
  have hfr : IsFirstReturn bands newBands cut := hmv.2.1
  clear hmv
  have hret := weightedAdvance_of_isFirstReturn hv hv' (by omega) hfr (x := x) (K := K) hx
  have hlt_rem := weightedAdvance_lt_and_rem hv' (x := x) (K := K) hx
  have hx' : (weightedAdvance newBands x K).1 < cut := hlt_rem.1
  have hK' : (weightedAdvance newBands x K).2 <
      (weightedStep newBands (weightedAdvance newBands x K).1).2 := hlt_rem.2
  clear hlt_rem
  set r := weightedAdvance newBands x K
  change ietUnwindStep r (.move2 cut S q bB.weight) = weightedAdvance bands x K
  rw [hret]
  have hother_src : ∀ b ∈ bands, b.tgtStart + b.len ≠ M →
      b.srcStart + b.len ≤ bB.srcStart ∨ M - S ≤ b.srcStart := by
    intro b hb hne
    have hbne : b ≠ bB := fun h => hne (h ▸ htB)
    have hpos := hv.len_pos b hb
    by_contra hnot; push Not at hnot
    exact hv.src_disjoint_mem hb hbB hbne (x := max b.srcStart bB.srcStart)
      ⟨(WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩,
       (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩⟩
  simp only [ietUnwindStep_move2]
  by_cases hge : cut - S ≤ r.1
  · simp only [hge, ↓reduceIte]
    have hrq : r.1 + q * S < M := by omega
    obtain ⟨j, hj, _⟩ := hv.src_part (r.1 + q * S) hrq
    have hj' := (WeightedBand.inSrc_iff _ _).mp hj
    simp only [Fin.getElem_fin] at hj'
    have hjt : bands[j.1].tgtStart + bands[j.1].len ≠ M := by
      intro h; have := huniqB _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
    have hjs : M - S ≤ bands[j.1].srcStart := by
      rcases hother_src _ (List.getElem_mem j.2) hjt with hlt | hge'
      · omega
      · exact hge'
    let bj := bands[j.1]
    let b' : WeightedBand :=
      { bj with srcStart := bj.srcStart - q * S, weight := bj.weight + q * bB.weight }
    have hmem : b' ∈ newBands :=
      List.mem_flatMap.mpr ⟨bj, List.getElem_mem j.2, by simp [bj, hjt, hjs, b']⟩
    have hkin : b'.inSrc r.1 :=
      (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [b', bj]; omega, by dsimp [b', bj]; omega⟩
    have hstep' := weightedStep_eq_of_mem_band hv' hmem hkin
    rw [hstep'] at hK'
    dsimp only [b', bj] at hK'
    by_cases hlt : r.2 < q * bB.weight
    · simp only [hlt, ↓reduceIte]
      set t := r.2 / bB.weight
      have ht_lt : t < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
      have htS_lt : r.1 + t * S < M := by
        have : t * S ≤ q * S := Nat.mul_le_mul_right S (by omega)
        omega
      have hshift := weightedSteps_shift_up (S := S) hv hbB htB rfl t r.1 (by omega) htS_lt
      have ht_cost : t * bB.weight ≤ r.2 := by
        dsimp only [t]; rw [mul_comm]; exact Nat.mul_div_le _ _
      rw [weightedAdvance_steps hv (s := t) (by omega) (by rw [hshift]; exact ht_cost), hshift]
      dsimp only
      have hrem_eq : r.2 - t * bB.weight = r.2 % bB.weight := by
        have := Nat.div_add_mod r.2 bB.weight
        dsimp only [t]; rw [mul_comm] at this; omega
      rw [hrem_eq]
      have hz_in : bB.inSrc (r.1 + t * S) := by
        have htS : t * S + S ≤ q * S := by
          have : (t + 1) * S ≤ q * S := Nat.mul_le_mul_right S (by omega)
          linarith
        exact (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
      have hlt_rem : r.2 % bB.weight < (weightedStep bands (r.1 + t * S)).2 := by
        rw [weightedStep_eq_of_mem_band hv hbB hz_in]
        exact Nat.mod_lt _ hwB_pos
      exact (weightedAdvance_eq_self_of_lt hv htS_lt hlt_rem).symm
    · simp only [hlt, ↓reduceIte]
      have hshift := weightedSteps_shift_up (S := S) hv hbB htB rfl q r.1 (by omega) hrq
      rw [weightedAdvance_steps hv (s := q) (by omega) (by rw [hshift]; omega), hshift]
      dsimp only
      have hlt_rem : r.2 - q * bB.weight < (weightedStep bands (r.1 + q * S)).2 := by
        rw [weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj]
        omega
      exact (weightedAdvance_eq_self_of_lt hv hrq hlt_rem).symm
  · simp only [hge, ↓reduceIte]
    by_cases hy1 : r.1 < bB.srcStart
    · obtain ⟨j, hj, _⟩ := hv.src_part r.1 (by omega)
      have hj' := (WeightedBand.inSrc_iff _ _).mp hj
      simp only [Fin.getElem_fin] at hj'
      have hjt : bands[j.1].tgtStart + bands[j.1].len ≠ M := by
        intro h; have := huniqB _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
      have hjs : ¬ (M - S ≤ bands[j.1].srcStart) := by omega
      have hmem : bands[j.1] ∈ newBands :=
        List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjt, hjs]⟩
      have hstep' := weightedStep_eq_of_mem_band hv' hmem hj
      rw [hstep'] at hK'
      have hlt : r.2 < (weightedStep bands r.1).2 := by
        rw [weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj]; exact hK'
      exact (weightedAdvance_eq_self_of_lt hv (by omega) hlt).symm
    · have hrm : 0 < rem := by omega
      let bB' : WeightedBand := { bB with len := rem }
      have hmem : bB' ∈ newBands := List.mem_flatMap.mpr ⟨bB, hbB, by simp [htB, hrm, bB']⟩
      have hyin : bB.inSrc r.1 := (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
      have hkin : bB'.inSrc r.1 :=
        (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [bB']; omega, by dsimp [bB']; omega⟩
      have hstep' := weightedStep_eq_of_mem_band hv' hmem hkin
      rw [hstep'] at hK'
      have hlt : r.2 < (weightedStep bands r.1).2 := by
        rw [weightedStep_eq_of_mem_band hv hbB hyin]; exact hK'
      exact (weightedAdvance_eq_self_of_lt hv (by omega) hlt).symm

private theorem move3a_unwind_eq {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (ha_lt_R : bA.len < M - (bA.tgtStart + bA.len))
    {x K : ℕ} (hx : x < M - bA.len) :
    let cut := M - bA.len
    let newBands := move3aBands bands M cut bA.tgtStart bA.weight
    ietUnwindStep (weightedAdvance newBands x K) (.move3 bands) =
      weightedAdvance bands x K := by
  intro cut newBands
  obtain ⟨hv', hfr⟩ := move3a_valid hv hbA hsA huniqA ha_lt_R
  have hret := weightedAdvance_of_isFirstReturn hv hv' (by omega) hfr (K := K) hx
  have ⟨hx', hK'⟩ := weightedAdvance_lt_and_rem hv' (K := K) hx
  set r := weightedAdvance newBands x K
  change ietUnwindStep r (.move3 bands) = weightedAdvance bands x K
  rw [hret]
  obtain ⟨j, hj, _⟩ := hv.src_part r.1 (by omega)
  have hj' := (WeightedBand.inSrc_iff _ _).mp hj
  simp only [Fin.getElem_fin] at hj'
  have hjs : bands[j.1].srcStart + bands[j.1].len ≠ M := by
    intro h; have := huniqA _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
  have hp_eq := weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj
  set z := r.1 - bands[j.1].srcStart + bands[j.1].tgtStart
  have htl := hv.tgt_le _ (List.getElem_mem j.2)
  by_cases hz : z < cut
  · have hw_eq : (weightedStep newBands r.1).2 = bands[j.1].weight := by
      by_cases h1 : bands[j.1].tgtStart + bands[j.1].len ≤ cut
      · have hmem : bands[j.1] ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, h1]⟩
        rw [weightedStep_eq_of_mem_band hv' hmem hj]
      · have h2 : ¬ (cut ≤ bands[j.1].tgtStart) := by omega
        let bL : WeightedBand :=
          WeightedBand.mk bands[j.1].srcStart bands[j.1].tgtStart
            (cut - bands[j.1].tgtStart) bands[j.1].weight
        have hmem : bL ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, h1, h2, bL]⟩
        have hkin : bL.inSrc r.1 := (WeightedBand.inSrc_iff _ _).mpr ⟨hj'.1, by dsimp [bL]; omega⟩
        rw [weightedStep_eq_of_mem_band hv' hmem hkin]
    have hlt : r.2 < (weightedStep bands r.1).2 := by rw [hp_eq, ← hw_eq]; exact hK'
    rw [weightedAdvance_eq_self_of_lt hv (by omega) hlt]
    simp [ietUnwindStep_move3, hlt]
  · have h1 : ¬ (bands[j.1].tgtStart + bands[j.1].len ≤ cut) := by omega
    have hw_eq : (weightedStep newBands r.1).2 = bands[j.1].weight + bA.weight := by
      by_cases h2 : cut ≤ bands[j.1].tgtStart
      · let bj' : WeightedBand :=
          WeightedBand.mk bands[j.1].srcStart
            (bands[j.1].tgtStart - cut + bA.tgtStart)
            bands[j.1].len (bands[j.1].weight + bA.weight)
        have hmem : bj' ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, h1, h2, bj']⟩
        have hkin : bj'.inSrc r.1 := (WeightedBand.inSrc_iff _ _).mpr hj'
        rw [weightedStep_eq_of_mem_band hv' hmem hkin]
      · let bR : WeightedBand :=
          { srcStart := bands[j.1].srcStart + (cut - bands[j.1].tgtStart),
            tgtStart := bA.tgtStart,
            len := bands[j.1].tgtStart + bands[j.1].len - cut,
            weight := bands[j.1].weight + bA.weight }
        have hmem : bR ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, h1, h2, bR]⟩
        have hkin : bR.inSrc r.1 :=
          (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [bR]; omega, by dsimp [bR]; omega⟩
        rw [weightedStep_eq_of_mem_band hv' hmem hkin]
    rw [hw_eq] at hK'
    simp only [ietUnwindStep_move3]
    by_cases hlt : r.2 < (weightedStep bands r.1).2
    · simp only [hlt, ↓reduceIte]
      exact (weightedAdvance_eq_self_of_lt hv (by omega) hlt).symm
    · simp only [hlt, ↓reduceIte]
      rw [weightedAdvance_unfold hv (by omega)]
      simp only [hlt, ↓reduceIte]
      rw [hp_eq] at hlt ⊢
      dsimp only at hlt ⊢
      have hzin : bA.inSrc z := (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
      have hlt2 : r.2 - bands[j.1].weight < (weightedStep bands z).2 := by
        rw [weightedStep_eq_of_mem_band hv hbA hzin]; omega
      exact (weightedAdvance_eq_self_of_lt hv (by omega) hlt2).symm

private theorem move3b_unwind_eq {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bB : WeightedBand}
    (hbB : bB ∈ bands) (htB : bB.tgtStart + bB.len = M)
    (huniqB : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB)
    (hb_lt_S : bB.len < M - (bB.srcStart + bB.len))
    {x K : ℕ} (hx : x < M - bB.len) :
    let cut := M - bB.len
    let newBands := move3bBands bands M cut bB.srcStart bB.weight
    ietUnwindStep (weightedAdvance newBands x K) (.move3 bands) =
      weightedAdvance bands x K := by
  intro cut newBands
  obtain ⟨hv', hfr⟩ := move3b_valid hv hbB htB huniqB hb_lt_S
  have hret := weightedAdvance_of_isFirstReturn hv hv' (by omega) hfr (K := K) hx
  have ⟨hx', hK'⟩ := weightedAdvance_lt_and_rem hv' (K := K) hx
  set r := weightedAdvance newBands x K
  change ietUnwindStep r (.move3 bands) = weightedAdvance bands x K
  rw [hret]
  by_cases hyB : bB.inSrc r.1
  · have hyB' := (WeightedBand.inSrc_iff _ _).mp hyB
    set z := r.1 - bB.srcStart + cut
    have hz_lt : z < M := by omega
    obtain ⟨j, hj, _⟩ := hv.src_part z hz_lt
    have hj' := (WeightedBand.inSrc_iff _ _).mp hj
    simp only [Fin.getElem_fin] at hj'
    have hjt : bands[j.1].tgtStart + bands[j.1].len ≠ M := by
      intro h; have := huniqB _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
    have h1 : ¬ (bands[j.1].srcStart + bands[j.1].len ≤ cut) := by omega
    have hw_eq : (weightedStep newBands r.1).2 = bands[j.1].weight + bB.weight := by
      by_cases h2 : cut ≤ bands[j.1].srcStart
      · let bj' : WeightedBand :=
          WeightedBand.mk (bands[j.1].srcStart - cut + bB.srcStart)
            bands[j.1].tgtStart bands[j.1].len (bands[j.1].weight + bB.weight)
        have hmem : bj' ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjt, h1, h2, bj']⟩
        have hkin : bj'.inSrc r.1 :=
          (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [bj']; omega, by dsimp [bj']; omega⟩
        rw [weightedStep_eq_of_mem_band hv' hmem hkin]
      · let bR : WeightedBand :=
          { srcStart := bB.srcStart,
            tgtStart := bands[j.1].tgtStart + (cut - bands[j.1].srcStart),
            len := bands[j.1].srcStart + bands[j.1].len - cut,
            weight := bands[j.1].weight + bB.weight }
        have hmem : bR ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjt, h1, h2, bR]⟩
        have hkin : bR.inSrc r.1 :=
          (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [bR]; omega, by dsimp [bR]; omega⟩
        rw [weightedStep_eq_of_mem_band hv' hmem hkin]
    rw [hw_eq] at hK'
    have hp_eq : weightedStep bands r.1 = (z, bB.weight) := by
      rw [weightedStep_eq_of_mem_band hv hbB hyB]
      exact Prod.ext (by dsimp [z]; omega) rfl
    simp only [ietUnwindStep_move3]
    by_cases hlt : r.2 < (weightedStep bands r.1).2
    · simp only [hlt, ↓reduceIte]
      exact (weightedAdvance_eq_self_of_lt hv (by omega) hlt).symm
    · simp only [hlt, ↓reduceIte]
      rw [weightedAdvance_unfold hv (by omega)]
      simp only [hlt, ↓reduceIte]
      rw [hp_eq] at hlt ⊢
      dsimp only at hlt ⊢
      have hlt2 : r.2 - bB.weight < (weightedStep bands z).2 := by
        rw [weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj]; omega
      exact (weightedAdvance_eq_self_of_lt hv hz_lt hlt2).symm
  · obtain ⟨j, hj, _⟩ := hv.src_part r.1 (by omega)
    have hj' := (WeightedBand.inSrc_iff _ _).mp hj
    simp only [Fin.getElem_fin] at hj'
    have hjt : bands[j.1].tgtStart + bands[j.1].len ≠ M := by
      intro h; have := huniqB _ (List.getElem_mem j.2) h
      rw [this] at hj'; exact hyB ((WeightedBand.inSrc_iff _ _).mpr hj')
    have hw_eq : (weightedStep newBands r.1).2 = bands[j.1].weight := by
      by_cases h1 : bands[j.1].srcStart + bands[j.1].len ≤ cut
      · have hmem : bands[j.1] ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjt, h1]⟩
        rw [weightedStep_eq_of_mem_band hv' hmem hj]
      · have h2 : ¬ (cut ≤ bands[j.1].srcStart) := by omega
        let bL : WeightedBand :=
          WeightedBand.mk bands[j.1].srcStart bands[j.1].tgtStart
            (cut - bands[j.1].srcStart) bands[j.1].weight
        have hmem : bL ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjt, h1, h2, bL]⟩
        have hkin : bL.inSrc r.1 := (WeightedBand.inSrc_iff _ _).mpr ⟨hj'.1, by dsimp [bL]; omega⟩
        rw [weightedStep_eq_of_mem_band hv' hmem hkin]
    have hlt : r.2 < (weightedStep bands r.1).2 := by
      rw [weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj, ← hw_eq]; exact hK'
    rw [weightedAdvance_eq_self_of_lt hv (by omega) hlt]
    simp [ietUnwindStep_move3, hlt]

/-! ### Main Forward-Step Preservation Theorem -/

/-- `ietForwardStep` preserves `ForwardInv` and strictly decreases `ietMeasure` whenever
`st.done = false`. -/
theorem ietForwardStep_spec {M₀ : ℕ} {bands₀ : List WeightedBand} {x₀ K₀ : ℕ}
    {st : AdvanceState} (hinv : ForwardInv M₀ bands₀ x₀ K₀ st) :
    ForwardInv M₀ bands₀ x₀ K₀ (ietForwardStep st) ∧
      (st.done = false → ietMeasure (ietForwardStep st) < ietMeasure st) := by
  by_cases hdone : st.done = true
  · have hstep : ietForwardStep st = { st with done := true } := ietForwardStep_of_done hdone
    have hst : { st with done := true } = st := by cases st; simp_all
    rw [hstep, hst]
    exact ⟨hinv, fun hf => by simp [hdone] at hf⟩
  · have hdone_f : st.done = false := Bool.eq_false_iff.mpr hdone
    have hM_pos : 0 < st.rangeLen := by
      by_contra h0
      exact hdone (hinv.done_of_zero (by omega))
    have hpos_lt : st.pos < st.rangeLen := by
      rcases hinv.pos_lt with h0 | hlt
      · omega
      · exact hlt
    obtain ⟨bA, hbA, hfA, hsA, huniqA⟩ := findRightSrc_spec hinv.valid hM_pos
    obtain ⟨bB, hbB, hfB, htB, huniqB⟩ := findRightTgt_spec hinv.valid hM_pos
    have ha_pos := hinv.valid.len_pos bA hbA
    have hb_pos := hinv.valid.len_pos bB hbB
    have hwA_pos := hinv.valid.weight_pos bA hbA
    have hwB_pos := hinv.valid.weight_pos bB hbB
    have hrange_le := hinv.range_le
    have hlen_le0 := hinv.len_le
    simp only [ietForwardStep_eq, hdone_f, Nat.ne_of_gt hM_pos, Bool.false_or, decide_false,
      Bool.false_eq_true, ↓reduceIte, hfA, hfB]
    -- Case 0: bA = bB
    by_cases h0 : bA.tgtStart + bA.len = st.rangeLen
    · simp only [h0, ↓reduceIte]
      by_cases hcut : st.rangeLen - bA.len ≤ st.pos
      · simp only [hcut, ↓reduceIte]
        have hin : bA.inSrc st.pos := (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
        have hadv := weightedAdvance_fixed_band hinv.valid hbA hsA h0 (K := st.budget) hin
        have hadv_mod := weightedAdvance_fixed_band hinv.valid hbA hsA h0
          (K := st.budget % bA.weight) hin
        rw [Nat.mod_mod] at hadv_mod
        refine ⟨⟨hinv.valid, hrange_le, hlen_le0, hinv.weight_le, hinv.pos_lt,
          fun h => by dsimp only at h; omega, fun _ => hadv_mod, ?_⟩,
          fun _ => by simp [ietMeasure_eq, hdone_f]⟩
        dsimp only; rw [hadv_mod, ← hadv]; exact hinv.unwind_eq
      · simp only [hcut, ↓reduceIte]
        have hcut_pos : 0 < st.rangeLen - bA.len := by omega
        set newB := st.bands.filter fun bd => decide (bd.srcStart + bd.len ≠ st.rangeLen)
        have hmv := move0_valid hinv.valid hbA hsA h0 huniqA
        have hv' : IsValidWeightedIET (st.rangeLen - bA.len) newB := hmv.1
        have hfr : IsFirstReturn st.bands newB (st.rangeLen - bA.len) := hmv.2.1
        have hlen : newB.length + 1 = st.bands.length := hmv.2.2
        clear hmv
        have hret := weightedAdvance_of_isFirstReturn hinv.valid hv' (by omega) hfr
          (x := st.pos) (K := st.budget) (by omega)
        have ⟨hx', hK'⟩ := weightedAdvance_lt_and_rem hv' (x := st.pos) (K := st.budget) (by omega)
        set r := weightedAdvance newB st.pos st.budget
        have hr_eq : weightedAdvance st.bands r.1 r.2 = r := by
          obtain ⟨j, hj, _⟩ := hinv.valid.src_part r.1 (by omega)
          have hj' := (WeightedBand.inSrc_iff _ _).mp hj
          simp only [Fin.getElem_fin] at hj'
          have hjs : st.bands[j.1].srcStart + st.bands[j.1].len ≠ st.rangeLen := by
            intro h; have := huniqA _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
          have hmem : st.bands[j.1] ∈ newB :=
            List.mem_filter.mpr ⟨List.getElem_mem j.2, by simp [hjs]⟩
          rw [weightedStep_eq_of_mem_band hv' hmem hj] at hK'
          have hlt : r.2 < (weightedStep st.bands r.1).2 := by
            rw [weightedStep_eq_of_mem_band hinv.valid (List.getElem_mem j.2) hj]; exact hK'
          exact weightedAdvance_eq_self_of_lt hinv.valid (by omega) hlt
        refine ⟨⟨hv', by dsimp only; omega, by dsimp only; omega,
          le_trans totalWeight_move0_le hinv.weight_le, Or.inr (by dsimp only; omega),
          fun h => by dsimp only at h; omega, fun h => by simp at h, ?_⟩, ?_⟩
        · dsimp only; change st.stack.foldl ietUnwindStep r = _
          rw [← hr_eq, ← hret]; exact hinv.unwind_eq
        · intro _
          simp only [ietMeasure_eq, hdone_f, Bool.false_eq_true, ↓reduceIte]
          have hm : newB.length + Nat.log 2 (ietPotential (st.rangeLen - bA.len) newB) <
              st.bands.length + Nat.log 2 (ietPotential st.rangeLen st.bands) :=
            move0_measure_lt hinv.valid hbA hsA h0 huniqA hcut_pos
          omega
    · simp only [h0, ↓reduceIte]
      have htA_lt : bA.tgtStart + bA.len < st.rangeLen := by
        have := hinv.valid.tgt_le bA hbA; omega
      have hsB_lt : bB.srcStart + bB.len < st.rangeLen := by
        have := hinv.valid.src_le bB hbB
        by_contra hge
        have heq : bB.srcStart + bB.len = st.rangeLen := by omega
        rw [huniqA bB hbB heq] at htB; exact h0 htB
      set R := st.rangeLen - (bA.tgtStart + bA.len)
      set S := st.rangeLen - (bB.srcStart + bB.len)
      have hR_pos : 0 < R := by omega
      have hS_pos : 0 < S := by omega
      -- Case 1: R ≤ a
      by_cases h1 : R ≤ bA.len
      · simp only [h1, ↓reduceIte]
        set q := bA.len / R
        set rem := bA.len % R
        set cut := st.rangeLen - q * R
        set newB := move1Bands st.bands st.rangeLen R q rem bA.weight
        have hdiv : q * R + rem = bA.len := by
          dsimp only [q, rem]; rw [mul_comm]; exact Nat.div_add_mod _ _
        have hrem_lt : rem < R := Nat.mod_lt _ hR_pos
        have hq_pos : 0 < q := Nat.div_pos h1 hR_pos
        have hcut_pos : 0 < cut := by omega
        have hmv := move1_valid hinv.valid hbA hsA htA_lt huniqA h1
        have hv' : IsValidWeightedIET cut newB := hmv.1
        have hlen0 : rem = 0 → newB.length + 1 = st.bands.length := hmv.2.2.1
        have hlen1 : 0 < rem → newB.length = st.bands.length := hmv.2.2.2
        clear hmv
        have hlen_le : newB.length ≤ st.bands.length := by
          rcases Nat.eq_zero_or_pos rem with hrm | hrm
          · have := hlen0 hrm; omega
          · have := hlen1 hrm; omega
        have hwt_eq : totalWeight newB = totalWeight st.bands :=
          totalWeight_move1_eq hinv.valid hbA hsA htA_lt huniqA h1
        have hmeas : newB.length + Nat.log 2 (ietPotential cut newB) <
            st.bands.length + Nat.log 2 (ietPotential st.rangeLen st.bands) :=
          move1_measure_lt hinv.valid hbA hsA htA_lt huniqA hbB htB huniqB h1
        by_cases hcut : cut ≤ st.pos
        · simp only [hcut, ↓reduceIte]
          set s := 1 + (st.pos - cut) / R
          have hs_lo : (s - 1) * R ≤ st.pos - cut := by
            dsimp only [s]; simp only [Nat.add_sub_cancel_left]
            rw [mul_comm]; exact Nat.mul_div_le _ _
          have hs_hi : st.pos - cut < s * R := by
            have := Nat.lt_mul_div_succ (st.pos - cut) hR_pos
            dsimp only [s]; rw [add_comm 1, mul_comm]; exact this
          by_cases hbud : st.budget < s * bA.weight
          · simp only [hbud, ↓reduceIte]
            set t := st.budget / bA.weight
            have ht_lt : t < s := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hbud)
            have ht_le : t * R ≤ (s - 1) * R := Nat.mul_le_mul_right R (by omega)
            have hlo_t : t = 0 ∨ bA.srcStart + (t - 1) * R ≤ st.pos := by
              rcases Nat.eq_zero_or_pos t with ht0 | htpos
              · exact Or.inl ht0
              · right; have : (t - 1) * R ≤ t * R := Nat.mul_le_mul_right R (by omega); omega
            have hshift := weightedSteps_shift_down (R := R) hinv.valid hbA hsA rfl t st.pos
              hlo_t hpos_lt
            have ht_cost : t * bA.weight ≤ st.budget := by
              dsimp only [t]; rw [mul_comm]; exact Nat.mul_div_le _ _
            have hrem_eq : st.budget - t * bA.weight = st.budget % bA.weight := by
              have := Nat.div_add_mod st.budget bA.weight
              dsimp only [t]; rw [mul_comm] at this; omega
            have hz_in : bA.inSrc (st.pos - t * R) :=
              (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
            have hlt_rem : st.budget % bA.weight < (weightedStep st.bands (st.pos - t * R)).2 := by
              rw [weightedStep_eq_of_mem_band hinv.valid hbA hz_in]
              exact Nat.mod_lt _ hwA_pos
            have hfix := weightedAdvance_eq_self_of_lt hinv.valid (by omega) hlt_rem
            have hadv : weightedAdvance st.bands st.pos st.budget =
                (st.pos - t * R, st.budget % bA.weight) := by
              rw [weightedAdvance_steps hinv.valid (s := t) hpos_lt (by rw [hshift]; exact ht_cost),
                hshift]
              dsimp only; rw [hrem_eq]; exact hfix
            refine ⟨⟨hinv.valid, hrange_le, hlen_le0, hinv.weight_le,
              Or.inr (by dsimp only; omega), fun h => by dsimp only at h; omega, fun _ => hfix,
              ?_⟩, fun _ => by simp [ietMeasure_eq, hdone_f]⟩
            dsimp only; rw [hfix, ← hadv]; exact hinv.unwind_eq
          · simp only [hbud, ↓reduceIte]
            have hlo_s : s = 0 ∨ bA.srcStart + (s - 1) * R ≤ st.pos := Or.inr (by omega)
            have hshift := weightedSteps_shift_down (R := R) hinv.valid hbA hsA rfl s st.pos
              hlo_s hpos_lt
            have hsR_le : s * R ≤ st.pos := by
              have h1' : (s - 1) * R + R = s * R := by
                rw [← Nat.succ_mul, Nat.succ_eq_add_one,
                  Nat.sub_add_cancel (Nat.le_add_right 1 _)]
              omega
            have hx₁_lt : st.pos - s * R < cut := by omega
            have hunw : ietUnwindStep (weightedAdvance newB (st.pos - s * R)
                (st.budget - s * bA.weight)) (.move1 st.bands R bA.weight) =
                weightedAdvance st.bands (st.pos - s * R) (st.budget - s * bA.weight) :=
              move1_unwind_eq hinv.valid hbA hsA htA_lt huniqA h1
                (x := st.pos - s * R) (K := st.budget - s * bA.weight) hx₁_lt
            have hstep_adv : weightedAdvance st.bands st.pos st.budget =
                weightedAdvance st.bands (st.pos - s * R) (st.budget - s * bA.weight) := by
              rw [weightedAdvance_steps hinv.valid (s := s) hpos_lt (by rw [hshift]; omega), hshift]
            refine ⟨⟨hv', by dsimp only; omega, by dsimp only; omega,
              by dsimp only; rw [hwt_eq]; exact hinv.weight_le, Or.inr hx₁_lt,
              fun h => by dsimp only at h; omega, fun h => by simp at h, ?_⟩, ?_⟩
            · dsimp only; simp only [List.foldl_cons]
              rw [hunw, ← hstep_adv]; exact hinv.unwind_eq
            · intro _
              simp only [ietMeasure_eq, hdone_f, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [hcut, ↓reduceIte]
          have hpos_cut : st.pos < cut := by omega
          have hunw : ietUnwindStep (weightedAdvance newB st.pos st.budget)
              (.move1 st.bands R bA.weight) = weightedAdvance st.bands st.pos st.budget :=
            move1_unwind_eq hinv.valid hbA hsA htA_lt huniqA h1
              (x := st.pos) (K := st.budget) hpos_cut
          refine ⟨⟨hv', by dsimp only; omega, by dsimp only; omega,
            by dsimp only; rw [hwt_eq]; exact hinv.weight_le, Or.inr (by dsimp only; omega),
            fun h => by dsimp only at h; omega, fun h => by simp at h, ?_⟩, ?_⟩
          · dsimp only; simp only [List.foldl_cons]; rw [hunw]; exact hinv.unwind_eq
          · intro _
            simp only [ietMeasure_eq, hdone_f, Bool.false_eq_true, ↓reduceIte]; omega
      -- Case 2: S ≤ b
      · simp only [h1, ↓reduceIte]
        by_cases h2 : S ≤ bB.len
        · simp only [h2, ↓reduceIte]
          set q := bB.len / S
          set rem := bB.len % S
          set cut := st.rangeLen - q * S
          set newB := move2Bands st.bands st.rangeLen S q rem bB.weight
          have hdiv : q * S + rem = bB.len := by
            dsimp only [q, rem]; rw [mul_comm]; exact Nat.div_add_mod _ _
          have hrem_lt : rem < S := Nat.mod_lt _ hS_pos
          have hq_pos : 0 < q := Nat.div_pos h2 hS_pos
          have hcut_pos : 0 < cut := by omega
          have hmv := move2_valid hinv.valid hbB htB hsB_lt huniqB h2
          have hv' : IsValidWeightedIET cut newB := hmv.1
          have hlen0 : rem = 0 → newB.length + 1 = st.bands.length := hmv.2.2.1
          have hlen1 : 0 < rem → newB.length = st.bands.length := hmv.2.2.2
          clear hmv
          have hlen_le : newB.length ≤ st.bands.length := by
            rcases Nat.eq_zero_or_pos rem with hrm | hrm
            · have := hlen0 hrm; omega
            · have := hlen1 hrm; omega
          have hwt_eq : totalWeight newB = totalWeight st.bands :=
            totalWeight_move2_eq hinv.valid hbB htB hsB_lt huniqB h2
          have hmeas : newB.length + Nat.log 2 (ietPotential cut newB) <
              st.bands.length + Nat.log 2 (ietPotential st.rangeLen st.bands) :=
            move2_measure_lt hinv.valid hbA hsA huniqA hbB htB hsB_lt huniqB h2
          by_cases hcut : cut ≤ st.pos
          · simp only [hcut, ↓reduceIte]
            have hphase : ∀ x' K' stopped,
                (x', K', stopped) =
                  (if st.pos < st.rangeLen - S then
                     let s := 1 + (st.rangeLen - S - 1 - st.pos) / S
                     if st.budget < s * bB.weight then
                       (st.pos + (st.budget / bB.weight) * S, st.budget % bB.weight, true)
                     else
                       (st.pos + s * S, st.budget - s * bB.weight, false)
                   else (st.pos, st.budget, false)) →
                x' < st.rangeLen ∧
                weightedAdvance st.bands st.pos st.budget = weightedAdvance st.bands x' K' ∧
                (stopped = true → weightedAdvance st.bands x' K' = (x', K')) ∧
                (stopped = false → st.rangeLen - S ≤ x') := by
              intro x' K' stopped heq
              by_cases hltS : st.pos < st.rangeLen - S
              · simp only [hltS, ↓reduceIte] at heq
                set s := 1 + (st.rangeLen - S - 1 - st.pos) / S
                have hs_lo : (s - 1) * S ≤ st.rangeLen - S - 1 - st.pos := by
                  dsimp only [s]; simp only [Nat.add_sub_cancel_left]
                  rw [mul_comm]; exact Nat.mul_div_le _ _
                have hs_hi : st.rangeLen - S - 1 - st.pos < s * S := by
                  have := Nat.lt_mul_div_succ (st.rangeLen - S - 1 - st.pos) hS_pos
                  dsimp only [s]; rw [add_comm 1, mul_comm]; exact this
                have hs_mul : (s - 1) * S + S = s * S := by
                  rw [← Nat.succ_mul, Nat.succ_eq_add_one,
                    Nat.sub_add_cancel (Nat.le_add_right 1 _)]
                by_cases hbud : st.budget < s * bB.weight
                · simp only [hbud, ↓reduceIte, Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, rfl, rfl⟩
                  set t := st.budget / bB.weight
                  have ht_lt : t < s := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hbud)
                  have ht_le : t * S ≤ (s - 1) * S := Nat.mul_le_mul_right S (by omega)
                  have hx'_lt : st.pos + t * S < st.rangeLen := by omega
                  have hshift := weightedSteps_shift_up (S := S) hinv.valid hbB htB rfl t st.pos
                    (by omega) hx'_lt
                  have ht_cost : t * bB.weight ≤ st.budget := by
                    dsimp only [t]; rw [mul_comm]; exact Nat.mul_div_le _ _
                  have hrem_eq : st.budget - t * bB.weight = st.budget % bB.weight := by
                    have := Nat.div_add_mod st.budget bB.weight
                    dsimp only [t]; rw [mul_comm] at this; omega
                  have hz_in : bB.inSrc (st.pos + t * S) :=
                    (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
                  have hlt_rem : st.budget % bB.weight <
                      (weightedStep st.bands (st.pos + t * S)).2 := by
                    rw [weightedStep_eq_of_mem_band hinv.valid hbB hz_in]
                    exact Nat.mod_lt _ hwB_pos
                  have hfix := weightedAdvance_eq_self_of_lt hinv.valid hx'_lt hlt_rem
                  refine ⟨hx'_lt, ?_, fun _ => hfix, fun h => by simp at h⟩
                  rw [weightedAdvance_steps hinv.valid (s := t) hpos_lt
                    (by rw [hshift]; exact ht_cost), hshift]
                  dsimp only; rw [hrem_eq]
                · simp only [hbud, ↓reduceIte, Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, rfl, rfl⟩
                  have hx'_lt : st.pos + s * S < st.rangeLen := by omega
                  have hshift := weightedSteps_shift_up (S := S) hinv.valid hbB htB rfl s st.pos
                    (by omega) hx'_lt
                  refine ⟨hx'_lt, ?_, fun h => by simp at h, fun _ => by omega⟩
                  rw [weightedAdvance_steps hinv.valid (s := s) hpos_lt (by rw [hshift]; omega),
                    hshift]
              · simp only [hltS, ↓reduceIte, Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl, rfl⟩
                exact ⟨hpos_lt, rfl, fun h => by simp at h, fun _ => by omega⟩
            set trip := (if st.pos < st.rangeLen - S then
              let s := 1 + (st.rangeLen - S - 1 - st.pos) / S
              if st.budget < s * bB.weight then
                (st.pos + (st.budget / bB.weight) * S, st.budget % bB.weight, true)
              else
                (st.pos + s * S, st.budget - s * bB.weight, false)
            else (st.pos, st.budget, false))
            obtain ⟨hx'_lt, hadv_eq, hstop_t, hstop_f⟩ := hphase trip.1 trip.2.1 trip.2.2 rfl
            by_cases hst : trip.2.2 = true
            · simp only [hst, ↓reduceIte]
              have hfix := hstop_t hst
              refine ⟨⟨hinv.valid, hrange_le, hlen_le0, hinv.weight_le, Or.inr hx'_lt,
                fun h => by dsimp only at h; omega, fun _ => hfix, ?_⟩,
                fun _ => by simp [ietMeasure_eq, hdone_f]⟩
              dsimp only; rw [← hadv_eq]; exact hinv.unwind_eq
            · have hst_f : trip.2.2 = false := Bool.eq_false_iff.mpr hst
              simp only [hst_f, Bool.false_eq_true, ↓reduceIte]
              have hx'_ge : st.rangeLen - S ≤ trip.1 := hstop_f hst_f
              by_cases hbud2 : trip.2.1 < (weightedStep st.bands trip.1).2
              · simp only [hbud2, ↓reduceIte]
                have hfix := weightedAdvance_eq_self_of_lt hinv.valid hx'_lt hbud2
                refine ⟨⟨hinv.valid, hrange_le, hlen_le0, hinv.weight_le, Or.inr hx'_lt,
                  fun h => by dsimp only at h; omega, fun _ => hfix, ?_⟩,
                  fun _ => by simp [ietMeasure_eq, hdone_f]⟩
                dsimp only; rw [← hadv_eq]; exact hinv.unwind_eq
              · simp only [hbud2, ↓reduceIte]
                obtain ⟨j, hj, _⟩ := hinv.valid.src_part trip.1 hx'_lt
                have hj' := (WeightedBand.inSrc_iff _ _).mp hj
                simp only [Fin.getElem_fin] at hj'
                have hjb_ne : st.bands[j.1] ≠ bB := by intro h; rw [h] at hj'; omega
                have hp_eq := weightedStep_eq_of_mem_band hinv.valid (List.getElem_mem j.2) hj
                have hp1_lt : (weightedStep st.bands trip.1).1 < cut := by
                  rw [hp_eq]; dsimp only
                  have hpos := hinv.valid.len_pos _ (List.getElem_mem j.2)
                  have hle_bB : st.bands[j.1].tgtStart + st.bands[j.1].len ≤ bB.tgtStart := by
                    by_contra hgt; push Not at hgt
                    have htle := hinv.valid.tgt_le _ (List.getElem_mem j.2)
                    exact hinv.valid.tgt_disjoint_mem (List.getElem_mem j.2) hbB hjb_ne
                      (y := st.bands[j.1].tgtStart + st.bands[j.1].len - 1)
                      ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
                       (WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩⟩
                  omega
                have hunw : ietUnwindStep (weightedAdvance newB (weightedStep st.bands trip.1).1
                    (trip.2.1 - (weightedStep st.bands trip.1).2))
                    (.move2 cut S q bB.weight) =
                    weightedAdvance st.bands (weightedStep st.bands trip.1).1
                      (trip.2.1 - (weightedStep st.bands trip.1).2) :=
                  move2_unwind_eq hinv.valid hbB htB hsB_lt huniqB h2
                    (x := (weightedStep st.bands trip.1).1)
                    (K := trip.2.1 - (weightedStep st.bands trip.1).2) hp1_lt
                have hstep1 : weightedAdvance st.bands trip.1 trip.2.1 =
                    weightedAdvance st.bands (weightedStep st.bands trip.1).1
                      (trip.2.1 - (weightedStep st.bands trip.1).2) := by
                  rw [weightedAdvance_unfold hinv.valid hx'_lt]; simp [hbud2]
                refine ⟨⟨hv', by dsimp only; omega, by dsimp only; omega,
                  by dsimp only; rw [hwt_eq]; exact hinv.weight_le, Or.inr hp1_lt,
                  fun h => by dsimp only at h; omega, fun h => by simp at h, ?_⟩, ?_⟩
                · dsimp only; simp only [List.foldl_cons]
                  rw [hunw, ← hstep1, ← hadv_eq]; exact hinv.unwind_eq
                · intro _
                  simp only [ietMeasure_eq, hdone_f, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [hcut, ↓reduceIte]
            have hpos_cut : st.pos < cut := by omega
            have hunw : ietUnwindStep (weightedAdvance newB st.pos st.budget)
                (.move2 cut S q bB.weight) = weightedAdvance st.bands st.pos st.budget :=
              move2_unwind_eq hinv.valid hbB htB hsB_lt huniqB h2
                (x := st.pos) (K := st.budget) hpos_cut
            refine ⟨⟨hv', by dsimp only; omega, by dsimp only; omega,
              by dsimp only; rw [hwt_eq]; exact hinv.weight_le, Or.inr (by dsimp only; omega),
              fun h => by dsimp only at h; omega, fun h => by simp at h, ?_⟩, ?_⟩
            · dsimp only; simp only [List.foldl_cons]; rw [hunw]; exact hinv.unwind_eq
            · intro _
              simp only [ietMeasure_eq, hdone_f, Bool.false_eq_true, ↓reduceIte]; omega
        -- Case 3a & 3b: a < R and b < S
        · simp only [h2, ↓reduceIte]
          have ha_lt_R : bA.len < R := by omega
          have hb_lt_S : bB.len < S := by omega
          by_cases hba : bB.len ≤ bA.len
          · simp only [hba, ↓reduceIte]
            set cut := st.rangeLen - bA.len
            set newB := move3aBands st.bands st.rangeLen cut bA.tgtStart bA.weight
            have hv' : IsValidWeightedIET cut newB :=
              (move3a_valid hinv.valid hbA hsA huniqA ha_lt_R).1
            have hm3a := move3a_measure_lt hinv.valid hbA hsA huniqA huniqB ha_lt_R hba
            have hmeas : newB.length + Nat.log 2 (ietPotential cut newB) <
                st.bands.length + Nat.log 2 (ietPotential st.rangeLen st.bands) := hm3a.1
            have hlen_le : newB.length ≤ st.bands.length := hm3a.2
            clear hm3a
            have hwt_eq : totalWeight newB = totalWeight st.bands :=
              totalWeight_move3a_eq hinv.valid hbA hsA huniqA ha_lt_R
            by_cases hcut : cut ≤ st.pos
            · simp only [hcut, ↓reduceIte]
              have hin : bA.inSrc st.pos := (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
              have hp_eq := weightedStep_eq_of_mem_band hinv.valid hbA hin
              by_cases hbud : st.budget < bA.weight
              · simp only [hbud, ↓reduceIte]
                have hlt : st.budget < (weightedStep st.bands st.pos).2 := by rw [hp_eq]; exact hbud
                have hfix := weightedAdvance_eq_self_of_lt hinv.valid hpos_lt hlt
                refine ⟨⟨hinv.valid, hrange_le, hlen_le0, hinv.weight_le, Or.inr hpos_lt,
                  fun h => by dsimp only at h; omega, fun _ => hfix, hinv.unwind_eq⟩,
                  fun _ => by simp [ietMeasure_eq, hdone_f]⟩
              · simp only [hbud, ↓reduceIte]
                have hx₁_lt : st.pos - bA.srcStart + bA.tgtStart < cut := by omega
                have hunw : ietUnwindStep (weightedAdvance newB
                    (st.pos - bA.srcStart + bA.tgtStart) (st.budget - bA.weight))
                    (.move3 st.bands) =
                    weightedAdvance st.bands (st.pos - bA.srcStart + bA.tgtStart)
                      (st.budget - bA.weight) :=
                  move3a_unwind_eq hinv.valid hbA hsA huniqA ha_lt_R
                    (x := st.pos - bA.srcStart + bA.tgtStart)
                    (K := st.budget - bA.weight) hx₁_lt
                have hstep1 : weightedAdvance st.bands st.pos st.budget =
                    weightedAdvance st.bands (st.pos - bA.srcStart + bA.tgtStart)
                      (st.budget - bA.weight) := by
                  rw [weightedAdvance_unfold hinv.valid hpos_lt, hp_eq]; simp [hbud]
                refine ⟨⟨hv', by dsimp only; omega, by dsimp only; omega,
                  by dsimp only; rw [hwt_eq]; exact hinv.weight_le, Or.inr hx₁_lt,
                  fun h => by dsimp only at h; omega, fun h => by simp at h, ?_⟩, ?_⟩
                · dsimp only; simp only [List.foldl_cons]
                  rw [hunw, ← hstep1]; exact hinv.unwind_eq
                · intro _
                  simp only [ietMeasure_eq, hdone_f, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [hcut, ↓reduceIte]
              have hunw : ietUnwindStep (weightedAdvance newB st.pos st.budget)
                  (.move3 st.bands) = weightedAdvance st.bands st.pos st.budget :=
                move3a_unwind_eq hinv.valid hbA hsA huniqA ha_lt_R
                  (x := st.pos) (K := st.budget) (by omega)
              refine ⟨⟨hv', by dsimp only; omega, by dsimp only; omega,
                by dsimp only; rw [hwt_eq]; exact hinv.weight_le, Or.inr (by dsimp only; omega),
                fun h => by dsimp only at h; omega, fun h => by simp at h, ?_⟩, ?_⟩
              · dsimp only; simp only [List.foldl_cons]; rw [hunw]; exact hinv.unwind_eq
              · intro _
                simp only [ietMeasure_eq, hdone_f, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [hba, ↓reduceIte]
            set cut := st.rangeLen - bB.len
            set newB := move3bBands st.bands st.rangeLen cut bB.srcStart bB.weight
            have hv' : IsValidWeightedIET cut newB :=
              (move3b_valid hinv.valid hbB htB huniqB hb_lt_S).1
            have hm3b := move3b_measure_lt hinv.valid huniqA hbB htB huniqB hb_lt_S (by omega)
            have hmeas : newB.length + Nat.log 2 (ietPotential cut newB) <
                st.bands.length + Nat.log 2 (ietPotential st.rangeLen st.bands) := hm3b.1
            have hlen_le : newB.length ≤ st.bands.length := hm3b.2
            clear hm3b
            have hwt_eq : totalWeight newB = totalWeight st.bands :=
              totalWeight_move3b_eq hinv.valid hbB htB huniqB hb_lt_S
            by_cases hcut : cut ≤ st.pos
            · simp only [hcut, ↓reduceIte]
              by_cases hbud : st.budget < (weightedStep st.bands st.pos).2
              · simp only [hbud, ↓reduceIte]
                have hfix := weightedAdvance_eq_self_of_lt hinv.valid hpos_lt hbud
                refine ⟨⟨hinv.valid, hrange_le, hlen_le0, hinv.weight_le, Or.inr hpos_lt,
                  fun h => by dsimp only at h; omega, fun _ => hfix, hinv.unwind_eq⟩,
                  fun _ => by simp [ietMeasure_eq, hdone_f]⟩
              · simp only [hbud, ↓reduceIte]
                obtain ⟨j, hj, _⟩ := hinv.valid.src_part st.pos hpos_lt
                have hj' := (WeightedBand.inSrc_iff _ _).mp hj
                simp only [Fin.getElem_fin] at hj'
                have hjb_ne : st.bands[j.1] ≠ bB := by intro h; rw [h] at hj'; omega
                have hp_eq := weightedStep_eq_of_mem_band hinv.valid (List.getElem_mem j.2) hj
                have hp1_lt : (weightedStep st.bands st.pos).1 < cut := by
                  rw [hp_eq]; dsimp only
                  have hpos := hinv.valid.len_pos _ (List.getElem_mem j.2)
                  have hle_bB : st.bands[j.1].tgtStart + st.bands[j.1].len ≤ bB.tgtStart := by
                    by_contra hgt; push Not at hgt
                    have htle := hinv.valid.tgt_le _ (List.getElem_mem j.2)
                    exact hinv.valid.tgt_disjoint_mem (List.getElem_mem j.2) hbB hjb_ne
                      (y := st.bands[j.1].tgtStart + st.bands[j.1].len - 1)
                      ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
                       (WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩⟩
                  omega
                have hunw : ietUnwindStep (weightedAdvance newB (weightedStep st.bands st.pos).1
                    (st.budget - (weightedStep st.bands st.pos).2)) (.move3 st.bands) =
                    weightedAdvance st.bands (weightedStep st.bands st.pos).1
                      (st.budget - (weightedStep st.bands st.pos).2) :=
                  move3b_unwind_eq hinv.valid hbB htB huniqB hb_lt_S
                    (x := (weightedStep st.bands st.pos).1)
                    (K := st.budget - (weightedStep st.bands st.pos).2) hp1_lt
                have hstep1 : weightedAdvance st.bands st.pos st.budget =
                    weightedAdvance st.bands (weightedStep st.bands st.pos).1
                      (st.budget - (weightedStep st.bands st.pos).2) := by
                  rw [weightedAdvance_unfold hinv.valid hpos_lt]; simp [hbud]
                refine ⟨⟨hv', by dsimp only; omega, by dsimp only; omega,
                  by dsimp only; rw [hwt_eq]; exact hinv.weight_le, Or.inr hp1_lt,
                  fun h => by dsimp only at h; omega, fun h => by simp at h, ?_⟩, ?_⟩
                · dsimp only; simp only [List.foldl_cons]
                  rw [hunw, ← hstep1]; exact hinv.unwind_eq
                · intro _
                  simp only [ietMeasure_eq, hdone_f, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [hcut, ↓reduceIte]
              have hunw : ietUnwindStep (weightedAdvance newB st.pos st.budget)
                  (.move3 st.bands) = weightedAdvance st.bands st.pos st.budget :=
                move3b_unwind_eq hinv.valid hbB htB huniqB hb_lt_S
                  (x := st.pos) (K := st.budget) (by omega)
              refine ⟨⟨hv', by dsimp only; omega, by dsimp only; omega,
                by dsimp only; rw [hwt_eq]; exact hinv.weight_le, Or.inr (by dsimp only; omega),
                fun h => by dsimp only at h; omega, fun h => by simp at h, ?_⟩, ?_⟩
              · dsimp only; simp only [List.foldl_cons]; rw [hunw]; exact hinv.unwind_eq
              · intro _
                simp only [ietMeasure_eq, hdone_f, Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Termination, Correctness, and PolyTime Invariant Extraction -/

theorem ietForwardStep_iterate_spec {M₀ : ℕ} {bands₀ : List WeightedBand} {x₀ K₀ : ℕ}
    {st : AdvanceState} (hinv : ForwardInv M₀ bands₀ x₀ K₀ st) (n : ℕ) :
    ForwardInv M₀ bands₀ x₀ K₀ (ietForwardStep^[n] st) ∧
      ietMeasure (ietForwardStep^[n] st) + n ≤ ietMeasure st +
        (if (ietForwardStep^[n] st).done then n else 0) := by
  induction n generalizing st with
  | zero => simp [hinv]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hinv1, hdrop⟩ := ietForwardStep_spec hinv
    obtain ⟨hinvk, hmk⟩ := ih hinv1
    refine ⟨hinvk, ?_⟩
    by_cases hd : st.done = true
    · have hst : ietForwardStep st = st := by
        simp only [ietForwardStep_eq, hd, Bool.true_or, ↓reduceIte]
        cases st; simp_all
      have hdk : (ietForwardStep^[k] (ietForwardStep st)).done = true := by
        clear hmk hinvk hinv1 hdrop ih
        rw [hst]
        induction k with
        | zero => exact hd
        | succ m ihm => rw [Function.iterate_succ_apply, hst]; exact ihm
      simp [hdk, ietMeasure_eq, hd]
    · have hdf : st.done = false := Bool.eq_false_iff.mpr hd
      have hlt := hdrop hdf
      split_ifs at hmk ⊢ <;> omega

theorem ietForwardStep_done_of_ge_measure {M₀ : ℕ} {bands₀ : List WeightedBand} {x₀ K₀ : ℕ}
    {st : AdvanceState} (hinv : ForwardInv M₀ bands₀ x₀ K₀ st)
    {n : ℕ} (hn : ietMeasure st ≤ n) :
    (ietForwardStep^[n] st).done = true := by
  obtain ⟨_, hm⟩ := ietForwardStep_iterate_spec hinv n
  by_contra hne
  have hf : (ietForwardStep^[n] st).done = false := Bool.eq_false_iff.mpr hne
  simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero] at hm
  have hpos : 0 < ietMeasure (ietForwardStep^[n] st) := by simp [ietMeasure_eq, hf]
  omega

/-- Exact correctness of `ietFastAdvance` on any valid weighted IET. -/
theorem ietFastAdvance_correct {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {x K : ℕ} (hx : x < M) :
    ietFastAdvance bands M x K = weightedAdvance bands x K := by
  simp only [ietFastAdvance_eq]
  let init : AdvanceState :=
    { bands := bands, rangeLen := M, pos := x, budget := K, done := false, stack := [] }
  have hinv0 : ForwardInv M bands x K init :=
    ⟨hv, le_refl M, le_refl bands.length, le_refl _, Or.inr hx,
      fun h => by dsimp only [init] at h; omega, fun h => by simp [init] at h, rfl⟩
  have hmeas0 : ietMeasure init ≤ ietFuel bands.length M := ietMeasure_init_le_fuel hv x K
  obtain ⟨hinvf, _⟩ := ietForwardStep_iterate_spec hinv0 (ietFuel bands.length M)
  have hdone := ietForwardStep_done_of_ge_measure hinv0 hmeas0
  rw [← hinvf.done_fixed hdone]
  exact hinvf.unwind_eq

/-- Main correctness theorem for iterated complete integer IETs: `completeIETIterate μ x K`
computes `μ.evalTotal^[K] x` for all `x < μ.rangeLen`. -/
theorem completeIETIterate_eq_iterate (μ : CompleteIET) {x K : ℕ} (hx : x < μ.rangeLen) :
    completeIETIterate μ x K = μ.evalTotal^[K] x := by
  simp only [completeIETIterate_eq]
  rw [ietFastAdvance_correct μ.isValidWeightedIET hx, μ.weightedAdvance_eq_iterate hx]

private theorem ietForwardStep_stack_budget (st : AdvanceState) :
    (ietForwardStep st).stack.length ≤ st.stack.length + 1 ∧
      (ietForwardStep st).budget ≤ st.budget := by
  rw [ietForwardStep_eq]
  by_cases hstop : (st.done || decide (st.rangeLen = 0)) = true
  · simp only [hstop, ↓reduceIte]; exact ⟨Nat.le_succ _, le_refl _⟩
  · have hstop_f : (st.done || decide (st.rangeLen = 0)) = false := Bool.eq_false_iff.mpr hstop
    simp only [hstop_f, Bool.false_eq_true, ↓reduceIte]
    cases findRightSrc st.rangeLen st.bands with
    | none => exact ⟨Nat.le_succ _, le_refl _⟩
    | some bA =>
      cases findRightTgt st.rangeLen st.bands with
      | none => exact ⟨Nat.le_succ _, le_refl _⟩
      | some bB =>
        dsimp only
        by_cases h0 : bA.tgtStart + bA.len = st.rangeLen
        · simp only [h0, ↓reduceIte]
          by_cases hc : st.rangeLen - bA.len ≤ st.pos
          · simp only [hc, ↓reduceIte]; exact ⟨Nat.le_succ _, Nat.mod_le _ _⟩
          · simp only [hc, ↓reduceIte]; exact ⟨Nat.le_succ _, le_refl _⟩
        · simp only [h0, ↓reduceIte]
          by_cases h1 : st.rangeLen - (bA.tgtStart + bA.len) ≤ bA.len
          · simp only [h1, ↓reduceIte]
            by_cases hc : st.rangeLen -
                bA.len / (st.rangeLen - (bA.tgtStart + bA.len)) *
                  (st.rangeLen - (bA.tgtStart + bA.len)) ≤ st.pos
            · simp only [hc, ↓reduceIte]
              split_ifs
              · exact ⟨Nat.le_succ _, Nat.mod_le _ _⟩
              · exact ⟨by simp, Nat.sub_le _ _⟩
            · simp only [hc, ↓reduceIte]; exact ⟨by simp, le_refl _⟩
          · simp only [h1, ↓reduceIte]
            by_cases h2 : st.rangeLen - (bB.srcStart + bB.len) ≤ bB.len
            · simp only [h2, ↓reduceIte]
              by_cases hc : st.rangeLen -
                  bB.len / (st.rangeLen - (bB.srcStart + bB.len)) *
                    (st.rangeLen - (bB.srcStart + bB.len)) ≤ st.pos
              · simp only [hc, ↓reduceIte]
                split_ifs <;>
                  refine ⟨by simp, ?_⟩ <;>
                  first
                  | exact le_refl _
                  | exact Nat.mod_le _ _
                  | exact Nat.sub_le _ _
                  | exact le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
                  | exact le_trans (Nat.sub_le _ _) (Nat.mod_le _ _)
              · simp only [hc, ↓reduceIte]; exact ⟨by simp, le_refl _⟩
            · simp only [h2, ↓reduceIte]
              by_cases h3 : bB.len ≤ bA.len
              · simp only [h3, ↓reduceIte]
                split_ifs
                · exact ⟨Nat.le_succ _, le_refl _⟩
                · exact ⟨by simp, Nat.sub_le _ _⟩
                · exact ⟨by simp, le_refl _⟩
              · simp only [h3, ↓reduceIte]
                split_ifs
                · exact ⟨Nat.le_succ _, le_refl _⟩
                · exact ⟨by simp, Nat.sub_le _ _⟩
                · exact ⟨by simp, le_refl _⟩

private theorem le_sum_of_mem {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons c cs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp only [List.sum_cons]; omega
    · simp only [List.sum_cons]; have := ih h'; omega

/-- Every state reachable by `ietForwardStep^[n]` from a valid weighted IET satisfies the
band-count, stack-depth, and total-weight (bit-length) bounds needed for polynomial-time
complexity. -/
theorem ietForwardStep_iterate_bounds {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {x K : ℕ} (hx : x < M) (n : ℕ) :
    let init : AdvanceState :=
      { bands := bands, rangeLen := M, pos := x, budget := K, done := false, stack := [] }
    let st := ietForwardStep^[n] init
    st.rangeLen ≤ M ∧ st.bands.length ≤ bands.length ∧
      totalWeight st.bands ≤ totalWeight bands ∧
      st.stack.length ≤ n ∧
      (∀ b ∈ st.bands, b.srcStart ≤ M ∧ b.tgtStart ≤ M ∧ b.len ≤ M ∧
        b.weight ≤ totalWeight bands) ∧
      (st.rangeLen = 0 ∨ st.pos < st.rangeLen) ∧
      st.budget ≤ K := by
  intro init st
  have hinv0 : ForwardInv M bands x K init :=
    ⟨hv, le_refl M, le_refl bands.length, le_refl _, Or.inr hx,
      fun h => by dsimp only [init] at h; omega, fun h => by simp [init] at h, rfl⟩
  obtain ⟨hinv, _⟩ := ietForwardStep_iterate_spec hinv0 n
  have hstack_bud : ∀ k, (ietForwardStep^[k] init).stack.length ≤ k ∧
      (ietForwardStep^[k] init).budget ≤ K := by
    intro k
    induction k with
    | zero => simp [init]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := ietForwardStep_stack_budget (ietForwardStep^[m] init)
      exact ⟨by omega, le_trans h2 ih.2⟩
  have hbnd : ∀ b ∈ st.bands, b.srcStart ≤ M ∧ b.tgtStart ≤ M ∧ b.len ≤ M ∧
      b.weight ≤ totalWeight bands := by
    intro b hb
    have hs := hinv.valid.src_le b hb
    have ht := hinv.valid.tgt_le b hb
    have hlp := hinv.valid.len_pos b hb
    have hmem_sum : b.len * b.weight ≤ totalWeight st.bands :=
      le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
    have hw_le : b.weight ≤ b.len * b.weight := Nat.le_mul_of_pos_left _ hlp
    have hrl := hinv.range_le
    exact ⟨by omega, by omega, by omega, le_trans hw_le (le_trans hmem_sum hinv.weight_le)⟩
  exact ⟨hinv.range_le, hinv.len_le, hinv.weight_le, (hstack_bud n).1, hbnd,
    hinv.pos_lt, (hstack_bud n).2⟩

/-! ### `TimeM ℕ` Operation-Count Instrumentation (`O(m² log M)`) -/

/-- `TimeM ℕ`-instrumented forward loop (charging `4 * st.bands.length + 1` ticks per active step,
matching the four linear passes over `st.bands`, and `1` tick once `done`). -/
@[expose] def ietForwardLoopTimeM : ℕ → AdvanceState → TimeM ℕ AdvanceState
  | 0, st => pure st
  | n + 1, st => do
    if st.done then
      TimeM.tick 1
      pure st
    else
      TimeM.tick (4 * st.bands.length + 1)
      ietForwardLoopTimeM n (ietForwardStep st)

/-- `TimeM ℕ`-instrumented unwind pass (charging `m + 1` ticks per frame). -/
@[expose] def ietUnwindTimeM (m : ℕ) : List MoveFrame → ℕ × ℕ → TimeM ℕ (ℕ × ℕ)
  | [], acc => pure acc
  | fr :: frs, acc => do
    TimeM.tick (m + 1)
    ietUnwindTimeM m frs (ietUnwindStep acc fr)

/-- `TimeM ℕ`-instrumented `ietFastAdvance`. -/
@[expose] def ietFastAdvanceTimeM (bands : List WeightedBand) (M x K : ℕ) : TimeM ℕ (ℕ × ℕ) := do
  let init : AdvanceState :=
    { bands := bands, rangeLen := M, pos := x, budget := K, done := false, stack := [] }
  let finalSt ← ietForwardLoopTimeM (ietFuel bands.length M) init
  ietUnwindTimeM bands.length finalSt.stack (finalSt.pos, finalSt.budget)

/-- `TimeM ℕ`-instrumented `completeIETIterate`. -/
@[expose] def completeIETIterateTimeM (μ : CompleteIET) (x K : ℕ) : TimeM ℕ ℕ := do
  TimeM.tick (μ.bands.length + 1)
  let r ← ietFastAdvanceTimeM (μ.bands.map Band.toWeighted) μ.rangeLen x K
  pure r.1

private theorem ietForwardStep_idempotent_of_done {st : AdvanceState} (hd : st.done = true) :
    ietForwardStep st = st := by
  simp only [ietForwardStep_eq, hd, Bool.true_or, ↓reduceIte]
  cases st; simp_all

private theorem ietForwardLoopTimeM_ret (n : ℕ) (st : AdvanceState) :
    (ietForwardLoopTimeM n st).ret = ietForwardStep^[n] st := by
  induction n generalizing st with
  | zero => simp [ietForwardLoopTimeM]
  | succ k ih =>
    simp only [ietForwardLoopTimeM]
    by_cases hd : st.done = true
    · simp only [hd, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      clear ih
      induction k with
      | zero => exact (ietForwardStep_idempotent_of_done hd).symm
      | succ m ihm =>
        rw [Function.iterate_succ_apply, ietForwardStep_idempotent_of_done hd]; exact ihm
    · have hdf : st.done = false := Bool.eq_false_iff.mpr hd
      simp only [hdf, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
      rw [ih, ← Function.iterate_succ_apply]

private theorem ietForwardLoopTimeM_time_le {M₀ : ℕ} {bands₀ : List WeightedBand} {x₀ K₀ : ℕ}
    (n : ℕ) {st : AdvanceState} (hinv : ForwardInv M₀ bands₀ x₀ K₀ st) :
    (ietForwardLoopTimeM n st).time ≤ n * (4 * bands₀.length + 1) := by
  induction n generalizing st with
  | zero => simp [ietForwardLoopTimeM]
  | succ k ih =>
    simp only [ietForwardLoopTimeM]
    by_cases hd : st.done = true
    · simp only [hd, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      nlinarith
    · have hdf : st.done = false := Bool.eq_false_iff.mpr hd
      simp only [hdf, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
      obtain ⟨hinv1, _⟩ := ietForwardStep_spec hinv
      have h1 := ih hinv1
      have hlen := hinv.len_le
      nlinarith

private theorem ietUnwindTimeM_ret (m : ℕ) (stk : List MoveFrame) (acc : ℕ × ℕ) :
    (ietUnwindTimeM m stk acc).ret = stk.foldl ietUnwindStep acc := by
  induction stk generalizing acc with
  | nil => simp [ietUnwindTimeM]
  | cons fr frs ih =>
    simp only [ietUnwindTimeM, List.foldl_cons, TimeM.ret_bind]
    exact ih _

private theorem ietUnwindTimeM_time (m : ℕ) (stk : List MoveFrame) (acc : ℕ × ℕ) :
    (ietUnwindTimeM m stk acc).time = stk.length * (m + 1) := by
  induction stk generalizing acc with
  | nil => simp [ietUnwindTimeM]
  | cons fr frs ih =>
    simp only [ietUnwindTimeM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    rw [ih]; ring

/-- `completeIETIterateTimeM` returns `completeIETIterate μ x K`. -/
theorem completeIETIterateTimeM_ret (μ : CompleteIET) (x K : ℕ) :
    (completeIETIterateTimeM μ x K).ret = completeIETIterate μ x K := by
  simp only [completeIETIterateTimeM, ietFastAdvanceTimeM, completeIETIterate_eq, ietFastAdvance_eq,
    TimeM.ret_bind, TimeM.ret_pure, ietForwardLoopTimeM_ret, ietUnwindTimeM_ret]

/-- Explicit `O(m² log M)` operation-count bound for `completeIETIterateTimeM`:
on a complete IET of `m = μ.bands.length` bands over `[0, M)`, the instrumented running time
is at most `20 * (m² * (Nat.log 2 M + 1) + m + 1)`. -/
theorem completeIETIterateTimeM_time_le (μ : CompleteIET) {x K : ℕ} (hx : x < μ.rangeLen) :
    (completeIETIterateTimeM μ x K).time ≤
      20 * (μ.bands.length * μ.bands.length * (Nat.log 2 μ.rangeLen + 1) +
        μ.bands.length + 1) := by
  set bands := μ.bands.map Band.toWeighted
  have hblen : bands.length = μ.bands.length := List.length_map ..
  set m := μ.bands.length
  set M := μ.rangeLen
  set fuel := ietFuel bands.length M
  let init : AdvanceState :=
    { bands := bands, rangeLen := M, pos := x, budget := K, done := false, stack := [] }
  have hinv0 : ForwardInv M bands x K init :=
    ⟨μ.isValidWeightedIET, le_refl M, le_refl bands.length, le_refl _, Or.inr hx,
      fun h => by dsimp only [init] at h; omega, fun h => by simp [init] at h, rfl⟩
  simp only [completeIETIterateTimeM, ietFastAdvanceTimeM, TimeM.time_bind, TimeM.time_tick,
    TimeM.time_pure, add_zero, ietForwardLoopTimeM_ret, ietUnwindTimeM_time]
  have hloop := ietForwardLoopTimeM_time_le fuel hinv0
  have hstk := (ietForwardStep_iterate_bounds μ.isValidWeightedIET (K := K) hx fuel).2.2.2.1
  have hfuel : fuel = m + 2 * m * (Nat.log 2 M + 1) + 1 := by simp [fuel, ietFuel_eq, hblen]
  have hstk_time : (ietForwardStep^[fuel] init).stack.length * (bands.length + 1) ≤
      fuel * (m + 1) := by
    rw [hblen]; exact Nat.mul_le_mul_right _ hstk
  have hloop' : (ietForwardLoopTimeM fuel init).time ≤ fuel * (4 * m + 1) := by
    simpa [hblen] using hloop
  have hcomb : (m + 1) + (ietForwardLoopTimeM fuel init).time +
      (ietForwardStep^[fuel] init).stack.length * (bands.length + 1) ≤
      (m + 1) + fuel * (5 * m + 2) := by
    calc (m + 1) + (ietForwardLoopTimeM fuel init).time +
          (ietForwardStep^[fuel] init).stack.length * (bands.length + 1)
        ≤ (m + 1) + fuel * (4 * m + 1) + fuel * (m + 1) := by omega
      _ = (m + 1) + fuel * (5 * m + 2) := by ring
  have hL : 1 ≤ Nat.log 2 M + 1 := Nat.succ_pos _
  have hm_sq : m ≤ m * m := Nat.le_mul_self m
  have hml : m * (Nat.log 2 M + 1) ≤ m * m * (Nat.log 2 M + 1) := Nat.mul_le_mul_right _ hm_sq
  have hpoly : (m + 1) + (m + 2 * m * (Nat.log 2 M + 1) + 1) * (5 * m + 2) ≤
      20 * (m * m * (Nat.log 2 M + 1) + m + 1) := by nlinarith
  calc m + 1 + ((ietForwardLoopTimeM fuel init).time +
          (ietForwardStep^[fuel] init).stack.length * (bands.length + 1))
      = (m + 1) + (ietForwardLoopTimeM fuel init).time +
          (ietForwardStep^[fuel] init).stack.length * (bands.length + 1) := by ring
    _ ≤ (m + 1) + fuel * (5 * m + 2) := hcomb
    _ = (m + 1) + (m + 2 * m * (Nat.log 2 M + 1) + 1) * (5 * m + 2) := by rw [hfuel]
    _ ≤ 20 * (m * m * (Nat.log 2 M + 1) + m + 1) := hpoly

end Papers.arxiv_2206_11413

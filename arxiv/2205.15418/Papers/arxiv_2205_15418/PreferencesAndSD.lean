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

public import Mathlib.Probability.UniformOn
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Impartial Culture Preference Profiles, Relative Positions, and Serial Dictatorship

This module formalizes the Impartial Culture preference profile space, relative position segments
(Definition 2.6 of Pritchard and Wilson, `arXiv:2205.15418v1`), the preference-selection primitives,
and the Serial Dictatorship mechanism.

## Main declarations

- `Papers.arxiv_2205_15418.Profile`, `Papers.arxiv_2205_15418.icMeasure`:
  Impartial Culture uniform probability space on preference profiles of `n` agents over `n` items.
- `Papers.arxiv_2205_15418.relPos`, `Papers.arxiv_2205_15418.initialAgents`,
  `Papers.arxiv_2205_15418.lastAgent`:
  Relative positions, initial agent segments `A_n(θ)`, and the last agent `a_n(θ)`.
- `Papers.arxiv_2205_15418.bestRankIdx`, `Papers.arxiv_2205_15418.bestItem`:
  Most-preferred item in a nonempty available set under a permutation.
- `Papers.arxiv_2205_15418.sdAvailBefore`, `Papers.arxiv_2205_15418.sdMatch`,
  `Papers.arxiv_2205_15418.sdPrefRank`, `Papers.arxiv_2205_15418.sdObtainedCount`:
  Serial Dictatorship execution and rank statistics.

## Source correspondence

- `arxiv.tex`, Section 2

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory

/-- Preference profile of `n` agents over `n` items: each agent `a : Fin n` has a strict linear
preference order represented by a permutation `π a : Equiv.Perm (Fin n)`, where `π a k` is agent
`a`'s `(k.val + 1)`-th most-preferred item and `((π a).symm i).val + 1` is the 1-based preference
rank of item `i` for agent `a`. -/
def Profile (n : ℕ) : Type := Fin n → Equiv.Perm (Fin n)

instance instFintypeProfile (n : ℕ) : Fintype (Profile n) :=
  inferInstanceAs (Fintype (Fin n → Equiv.Perm (Fin n)))

instance instDecidableEqProfile (n : ℕ) : DecidableEq (Profile n) :=
  inferInstanceAs (DecidableEq (Fin n → Equiv.Perm (Fin n)))

instance instInhabitedProfile (n : ℕ) : Inhabited (Profile n) :=
  ⟨fun _ ↦ Equiv.refl (Fin n)⟩

instance instMeasurableSpaceProfile (n : ℕ) : MeasurableSpace (Profile n) := ⊤

instance instDiscreteMeasurableSpaceProfile (n : ℕ) : DiscreteMeasurableSpace (Profile n) :=
  ⟨fun _ ↦ trivial⟩

/-- Coercion allowing `π a` to be applied directly for `π : Profile n` and `a : Fin n`. -/
instance instCoeFunProfile (n : ℕ) : CoeFun (Profile n) (fun _ ↦ Fin n → Equiv.Perm (Fin n)) :=
  ⟨id⟩

/-- Impartial Culture probability measure on `Profile n` (uniform distribution over all
preference profiles). -/
noncomputable def icMeasure (n : ℕ) : Measure (Profile n) :=
  ProbabilityTheory.uniformOn Set.univ

instance instIsProbabilityMeasureIcMeasure (n : ℕ) : IsProbabilityMeasure (icMeasure n) := by
  dsimp [icMeasure]; infer_instance

/-- Every singleton `{π}` has positive measure under `icMeasure n`. -/
theorem icMeasure_singleton_pos (n : ℕ) (π : Profile n) : 0 < (icMeasure n).real {π} := by
  dsimp [icMeasure, Measure.real]
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast, one_div_pos]
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- Relative position `((a : ℕ) + 1) / n` of agent `a : Fin n` in the tiebreak order `ρ`. -/
noncomputable def relPos (n : ℕ) (a : Fin n) : ℝ :=
  ((a : ℕ) + 1 : ℝ) / (n : ℝ)

/-- Initial segment `A_n(θ)` of agents whose relative position in `ρ` is at most `θ`. -/
noncomputable def initialAgents (n : ℕ) (θ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun a : Fin n ↦ relPos n a ≤ θ)

/-- Membership in `initialAgents n θ` is equivalent to `relPos n a ≤ θ`. -/
@[simp]
theorem mem_initialAgents_iff (n : ℕ) (θ : ℝ) (a : Fin n) :
    a ∈ initialAgents n θ ↔ relPos n a ≤ θ :=
  Finset.mem_filter_univ a

/-- For `0 ≤ θ`, agent `a : Fin n` belongs to `initialAgents n θ` if and only if
`(a : ℕ) < ⌊(n : ℝ) * θ⌋₊`. -/
theorem mem_initialAgents_iff_lt_floor {n : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (a : Fin n) :
    a ∈ initialAgents n θ ↔ (a : ℕ) < ⌊(n : ℝ) * θ⌋₊ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := a.isLt; omega))
  rw [mem_initialAgents_iff, relPos, div_le_iff₀ hn_pos, mul_comm θ (n : ℝ)]
  have h_cast : ((a : ℕ) + 1 : ℝ) = (((a : ℕ) + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [h_cast, ← Nat.le_floor_iff (mul_nonneg hn_pos.le h0)]
  omega

/-- For `0 ≤ θ ≤ 1`, the number of agents in `initialAgents n θ` is `⌊n * θ⌋₊`. -/
theorem card_initialAgents (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (initialAgents n θ).card = ⌊(n : ℝ) * θ⌋₊ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [initialAgents]
  · have h_le_n : ⌊(n : ℝ) * θ⌋₊ ≤ n :=
      Nat.floor_le_of_le (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
    rw [← Finset.card_range ⌊(n : ℝ) * θ⌋₊]
    refine Finset.card_bij (fun a _ ↦ (a : ℕ)) ?_ ?_ ?_
    · exact fun a ha ↦ Finset.mem_range.mpr ((mem_initialAgents_iff_lt_floor h0 a).mp ha)
    · exact fun _ _ _ _ h ↦ Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, lt_of_lt_of_le hk h_le_n⟩,
        (mem_initialAgents_iff_lt_floor h0 ⟨k, lt_of_lt_of_le hk h_le_n⟩).mpr hk, rfl⟩

/-- The last agent `a_n(θ)` in `initialAgents n θ` when `θ ≥ 1 / n`, and the first agent `0` when
`θ < 1 / n`. -/
noncomputable def lastAgent (n : ℕ) [NeZero n] (θ : ℝ) : Fin n :=
  ⟨min (⌊(n : ℝ) * θ⌋₊ - 1) (n - 1), by have := NeZero.pos n; omega⟩

/-- When `θ < 1 / n`, `lastAgent n θ` is the first agent `0`. -/
theorem lastAgent_of_lt_inv (n : ℕ) [NeZero n] {θ : ℝ} (hθ : θ < 1 / (n : ℝ)) :
    lastAgent n θ = ⟨0, NeZero.pos n⟩ := by
  ext; dsimp [lastAgent]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h_fl : ⌊(n : ℝ) * θ⌋₊ = 0 := Nat.floor_eq_zero.mpr ((lt_div_iff₀' hn_pos).mp hθ)
  simp [h_fl]

/-- For `1 / n ≤ θ ≤ 1`, `lastAgent n θ` belongs to `initialAgents n θ`. -/
theorem lastAgent_mem_initialAgents (n : ℕ) [NeZero n] {θ : ℝ} (h0 : 1 / (n : ℝ) ≤ θ)
    (h1 : θ ≤ 1) :
    lastAgent n θ ∈ initialAgents n θ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hθ0 : 0 ≤ θ := (one_div_nonneg.mpr hn_pos.le).trans h0
  rw [mem_initialAgents_iff_lt_floor hθ0]
  have h_mul : 1 ≤ (n : ℝ) * θ := by
    rw [mul_comm]; exact (div_le_iff₀ hn_pos).mp h0
  have h_ge1 : 1 ≤ ⌊(n : ℝ) * θ⌋₊ := (Nat.le_floor_iff (mul_nonneg hn_pos.le hθ0)).mpr (by simpa)
  have h_le_n : ⌊(n : ℝ) * θ⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
  dsimp [lastAgent]; omega

/-- For `θ ≤ 1`, every agent in `initialAgents n θ` is at most `lastAgent n θ` in `ρ`. -/
theorem le_lastAgent_of_mem_initialAgents (n : ℕ) [NeZero n] {θ : ℝ} (h1 : θ ≤ 1)
    {a : Fin n} (ha : a ∈ initialAgents n θ) :
    a ≤ lastAgent n θ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hθ0 : 0 ≤ θ := by
    have h_rel := (mem_initialAgents_iff n θ a).mp ha
    have : 0 < relPos n a := by dsimp [relPos]; positivity
    linarith
  have h_lt := (mem_initialAgents_iff_lt_floor hθ0 a).mp ha
  have h_le_n : ⌊(n : ℝ) * θ⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
  rw [Fin.le_iff_val_le_val]; dsimp [lastAgent]; omega

/-- For `1 / n ≤ θ ≤ 1`, `initialAgents n θ` is the closed initial interval
`Iic (lastAgent n θ)`. -/
theorem initialAgents_eq_Iic_lastAgent (n : ℕ) [NeZero n] {θ : ℝ} (h0 : 1 / (n : ℝ) ≤ θ)
    (h1 : θ ≤ 1) :
    initialAgents n θ = Finset.Iic (lastAgent n θ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hθ0 : 0 ≤ θ := (one_div_nonneg.mpr hn_pos.le).trans h0
  have h_mul : 1 ≤ (n : ℝ) * θ := by
    rw [mul_comm]; exact (div_le_iff₀ hn_pos).mp h0
  have h_ge1 : 1 ≤ ⌊(n : ℝ) * θ⌋₊ := (Nat.le_floor_iff (mul_nonneg hn_pos.le hθ0)).mpr (by simpa)
  have h_le_n : ⌊(n : ℝ) * θ⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
  ext a
  rw [Finset.mem_Iic, mem_initialAgents_iff_lt_floor hθ0, Fin.le_iff_val_le_val]
  dsimp [lastAgent]; omega

/-- For `θ = 1` and `1 ≤ n`, `lastAgent n 1 = ⟨n - 1, _⟩`. -/
theorem lastAgent_one (n : ℕ) [NeZero n] :
    lastAgent n 1 = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
  ext; dsimp [lastAgent]; rw [mul_one, Nat.floor_natCast]; omega

/-- The 0-based preference index `σ.symm i` of the most-preferred item `i ∈ S` under permutation
`σ : Equiv.Perm (Fin n)`. -/
def bestRankIdx {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) :
    Fin n :=
  (S.image σ.symm).min' (hS.image σ.symm)

/-- The most-preferred item in a nonempty set `S : Finset (Fin n)` under permutation
`σ : Equiv.Perm (Fin n)`. -/
def bestItem {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) :
    Fin n :=
  σ (bestRankIdx σ S hS)

/-- Unfolding lemma for `bestItem`. -/
theorem bestItem_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) :
    bestItem σ S hS = σ (bestRankIdx σ S hS) := rfl

/-- Applying `σ.symm` to `bestItem σ S hS` recovers `bestRankIdx σ S hS`. -/
@[simp]
theorem symm_bestItem_eq_bestRankIdx {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : S.Nonempty) :
    σ.symm (bestItem σ S hS) = bestRankIdx σ S hS :=
  σ.symm_apply_apply _

/-- The most-preferred item `bestItem σ S hS` belongs to `S`. -/
theorem bestItem_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) :
    bestItem σ S hS ∈ S := by
  rcases Finset.mem_image.mp (Finset.min'_mem (S.image σ.symm) (hS.image σ.symm)) with
    ⟨i, hiS, h_eq⟩
  dsimp [bestItem, bestRankIdx]; rwa [← h_eq, σ.apply_symm_apply]

/-- Every item `i ∈ S` has preference index `σ.symm i` at least `bestRankIdx σ S hS`. -/
theorem bestRankIdx_le_symm_of_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : S.Nonempty) {i : Fin n} (hi : i ∈ S) :
    bestRankIdx σ S hS ≤ σ.symm i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem σ.symm hi)

/-- No item of preference index `k < bestRankIdx σ S hS` belongs to `S`. -/
theorem not_mem_of_lt_bestRankIdx {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : S.Nonempty) {k : Fin n} (hk : k < bestRankIdx σ S hS) :
    σ k ∉ S := fun hkS ↦ by
  have h_le := bestRankIdx_le_symm_of_mem σ S hS hkS
  rw [σ.symm_apply_apply] at h_le
  exact not_le_of_gt hk h_le

/-- Uniqueness characterization of `bestItem σ S hS`. -/
theorem bestItem_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : S.Nonempty) (i : Fin n) :
    bestItem σ S hS = i ↔ i ∈ S ∧ ∀ j ∈ S, σ.symm i ≤ σ.symm j := by
  constructor
  · rintro rfl
    exact ⟨bestItem_mem σ S hS, fun j hj ↦ by
      rw [symm_bestItem_eq_bestRankIdx]; exact bestRankIdx_le_symm_of_mem σ S hS hj⟩
  · rintro ⟨hiS, hmin⟩
    have h1 : σ.symm (bestItem σ S hS) ≤ σ.symm i := by
      rw [symm_bestItem_eq_bestRankIdx]; exact bestRankIdx_le_symm_of_mem σ S hS hiS
    exact σ.symm.injective (le_antisymm h1 (hmin _ (bestItem_mem σ S hS)))

/-! ### Serial Dictatorship (`sd*`) -/

/-- Set of items still available before the `(k + 1)`-th agent (`0`-based index `k`) chooses in
Serial Dictatorship. -/
def sdAvailBefore (n : ℕ) (π : Profile n) : ℕ → Finset (Fin n)
  | 0 => Finset.univ
  | k + 1 =>
    if h : k < n ∧ (sdAvailBefore n π k).Nonempty then
      (sdAvailBefore n π k).erase (bestItem (π ⟨k, h.1⟩) (sdAvailBefore n π k) h.2)
    else
      sdAvailBefore n π k

/-- Equation lemma for `sdAvailBefore` at `k + 1`. -/
theorem sdAvailBefore_succ (n : ℕ) (π : Profile n) (k : ℕ) :
    sdAvailBefore n π (k + 1) =
      if h : k < n ∧ (sdAvailBefore n π k).Nonempty then
        (sdAvailBefore n π k).erase (bestItem (π ⟨k, h.1⟩) (sdAvailBefore n π k) h.2)
      else
        sdAvailBefore n π k := rfl

/-- After `k` agents (`k ≤ n`) have chosen in Serial Dictatorship, exactly `n - k` items remain
available. -/
theorem card_sdAvailBefore (n : ℕ) (π : Profile n) {k : ℕ} (hk : k ≤ n) :
    (sdAvailBefore n π k).card = n - k := by
  induction k with
  | zero => simp [sdAvailBefore]
  | succ k ih =>
    have hk_lt : k < n := by omega
    have ih_k := ih hk_lt.le
    have h_ne : (sdAvailBefore n π k).Nonempty := by
      rw [← Finset.card_pos, ih_k]; omega
    have h : k < n ∧ (sdAvailBefore n π k).Nonempty := ⟨hk_lt, h_ne⟩
    rw [sdAvailBefore_succ, dite_eq_left h,
      Finset.card_erase_of_mem (bestItem_mem (π ⟨k, hk_lt⟩) _ h_ne), ih_k]
    omega

/-- For every agent `a : Fin n`, the set of available items `sdAvailBefore n π a.val` when `a`
chooses in Serial Dictatorship is nonempty. -/
theorem sdAvailBefore_nonempty (n : ℕ) (π : Profile n) (a : Fin n) :
    (sdAvailBefore n π (a : ℕ)).Nonempty := by
  rw [← Finset.card_pos, card_sdAvailBefore n π a.isLt.le]
  have := a.isLt; omega

/-- Item assigned to agent `a : Fin n` in Serial Dictatorship. -/
def sdMatch (n : ℕ) (π : Profile n) (a : Fin n) : Fin n :=
  bestItem (π a) (sdAvailBefore n π (a : ℕ)) (sdAvailBefore_nonempty n π a)

/-- Unfolding lemma for `sdMatch`. -/
theorem sdMatch_def (n : ℕ) (π : Profile n) (a : Fin n) :
    sdMatch n π a = bestItem (π a) (sdAvailBefore n π (a : ℕ)) (sdAvailBefore_nonempty n π a) :=
  rfl

/-- The 1-based preference rank of the item obtained by agent `a : Fin n` in Serial Dictatorship. -/
def sdPrefRank (n : ℕ) (π : Profile n) (a : Fin n) : ℕ :=
  ((π a).symm (sdMatch n π a) : ℕ) + 1

/-- Unfolding lemma for `sdPrefRank`. -/
theorem sdPrefRank_def (n : ℕ) (π : Profile n) (a : Fin n) :
    sdPrefRank n π a = ((π a).symm (sdMatch n π a) : ℕ) + 1 := rfl

/-- In Serial Dictatorship, the `(a.val + 1)`-th agent obtains an item of preference rank between
`1` and `a.val + 1`. -/
theorem sdPrefRank_bounds (n : ℕ) (π : Profile n) (a : Fin n) :
    1 ≤ sdPrefRank n π a ∧ sdPrefRank n π a ≤ (a : ℕ) + 1 := by
  refine ⟨by dsimp [sdPrefRank]; omega, ?_⟩
  dsimp [sdPrefRank, sdMatch]
  rw [symm_bestItem_eq_bestRankIdx]
  let idx := bestRankIdx (π a) (sdAvailBefore n π (a : ℕ)) (sdAvailBefore_nonempty n π a)
  suffices (idx : ℕ) ≤ (a : ℕ) by omega
  have h_sub : (Finset.Iio idx).image (π a) ⊆ Finset.univ \ sdAvailBefore n π (a : ℕ) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    rw [Finset.mem_Iio] at hk
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_of_lt_bestRankIdx (π a) _ _ hk⟩
  have h_card := Finset.card_le_card h_sub
  rw [Finset.card_image_of_injective _ (π a).injective, Fin.card_Iio,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_sdAvailBefore n π a.isLt.le] at h_card
  have := a.isLt; omega

/-- The first agent in the tiebreak order `ρ` always obtains his first preference in Serial
Dictatorship. -/
theorem sdPrefRank_zero (n : ℕ) (π : Profile n) (hn : 0 < n) :
    sdPrefRank n π ⟨0, hn⟩ = 1 := by
  have h := sdPrefRank_bounds n π ⟨0, hn⟩
  change 1 ≤ sdPrefRank n π ⟨0, hn⟩ ∧ sdPrefRank n π ⟨0, hn⟩ ≤ 0 + 1 at h
  omega

/-- Number `S_n(s, θ)` of members of `initialAgents n θ` matched to their `s`-th preference in
Serial Dictatorship. -/
noncomputable def sdObtainedCount (n s : ℕ) (θ : ℝ) (π : Profile n) : ℝ :=
  (((initialAgents n θ).filter (fun a ↦ sdPrefRank n π a = s)).card : ℝ)

/-- Unfolding lemma for `sdObtainedCount`. -/
theorem sdObtainedCount_def (n s : ℕ) (θ : ℝ) (π : Profile n) :
    sdObtainedCount n s θ π =
      (((initialAgents n θ).filter (fun a ↦ sdPrefRank n π a = s)).card : ℝ) := rfl

end Papers.arxiv_2205_15418

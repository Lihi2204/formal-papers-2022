module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Papers.arxiv_2202_04938.MainCharacterization

/-!
# Canonical and Non-Canonical $\beta$-Shift Subshifts

Formalizes the bundled `Subshift` carriers for the canonical and non-canonical $\beta$-shifts
$S_\beta$ and $S_\beta'$ from Section 6 (`\label{Sec : NonCanonicalShift}`) of
Charlier–Cisternino–Stipulanti, their prefix-language bridges to `infSetFactors`, their equality
and strict inclusion characterization via `IsSimpleParry β`, and the equivalence between `IsParry`
and `Dynamics.IsBetaNumber`.

## Main declarations

- `canonicalBetaShift`, `canonicalBetaShiftEmbedded`, `nonCanonicalBetaShift`: bundled subshifts
  $S_\beta$ and $S_\beta'$, prefix-language bridges to `infSetFactors`, and separation by
  `IsSimpleParry β`.
- `quasiGreedyRemainder_eq_upperBetaOrbit`, `isParry_iff_isBetaNumber`: equivalence between
  `IsParry` and `Dynamics.IsBetaNumber`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.04938v1`), Section 6
(lines 597–607).

-/

public section

namespace Papers.arxiv_2202_04938

section SubshiftCarriers

open SymbolicDynamics.FullShift

private lemma isClosed_shiftMaxSubshift (K : ℕ) (a : ℕ → ℕ) :
    IsClosed {w : ℕ → Fin K | ∀ i : ℕ, toLex (shift i fun k ↦ (w k).1) ≤ toLex a} := by
  rw [show {w : ℕ → Fin K | ∀ i : ℕ, toLex (shift i fun k ↦ (w k).1) ≤ toLex a} =
      ⋂ (i : ℕ) (n : ℕ), (fun (w : ℕ → Fin K) (j : Fin n) ↦ w (i + j.1)) ⁻¹'
        {v : Fin n → Fin K |
          wordLexLe (List.ofFn fun j : Fin n ↦ (v j).1) (List.infPrefix a n)} by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    refine forall_congr' fun i ↦ ?_; rw [toLex_le_iff_forall_prefix]
    exact forall_congr' fun n ↦ by rw [List.infPrefix_eq_ofFn]; rfl]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun n ↦
    (isClosed_discrete _).preimage (continuous_pi fun j ↦ continuous_apply (i + j.1))

private lemma mapsTo_shiftMaxSubshift (K : ℕ) (a : ℕ → ℕ) (g : ℕ) :
    Set.MapsTo (shift g)
      {w : ℕ → Fin K | ∀ i : ℕ, toLex (shift i fun k ↦ (w k).1) ≤ toLex a}
      {w : ℕ → Fin K | ∀ i : ℕ, toLex (shift i fun k ↦ (w k).1) ≤ toLex a} := fun w hw i ↦ by
  rw [show (shift i fun k ↦ (shift g w k).1) = shift (g + i) fun k ↦ (w k).1 by
    ext k; simp [shift_apply, Nat.add_assoc]]
  exact hw (g + i)

/-- The canonical $\beta$-shift $S_\beta$ as a bundled subshift over `Fin (Nat.ceil β)`. -/
noncomputable def canonicalBetaShift (β : ℝ) : Subshift (Fin (Nat.ceil β)) ℕ where
  carrier := {w | ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex (quasiGreedyBetaExpansion β)}
  isClosed := isClosed_shiftMaxSubshift (Nat.ceil β) (quasiGreedyBetaExpansion β)
  mapsTo g := mapsTo_shiftMaxSubshift (Nat.ceil β) (quasiGreedyBetaExpansion β) g

/-- Definitional unfolding for `canonicalBetaShift`. -/
lemma canonicalBetaShift_def (β : ℝ) :
    (canonicalBetaShift β : Set (ℕ → Fin (Nat.ceil β))) =
      {w | ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex (quasiGreedyBetaExpansion β)} := by rfl

/-- Membership characterization for `canonicalBetaShift β`. -/
@[simp] lemma mem_canonicalBetaShift_iff {β : ℝ} {w : ℕ → Fin (Nat.ceil β)} :
    w ∈ canonicalBetaShift β ↔
      ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex (quasiGreedyBetaExpansion β) := by rfl

/-- Embedded canonical $\beta$-shift $S_\beta$ over `Fin (Nat.floor β + 1)`. -/
noncomputable def canonicalBetaShiftEmbedded (β : ℝ) : Subshift (Fin (Nat.floor β + 1)) ℕ where
  carrier := {w | ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex (quasiGreedyBetaExpansion β)}
  isClosed := isClosed_shiftMaxSubshift (Nat.floor β + 1) (quasiGreedyBetaExpansion β)
  mapsTo g := mapsTo_shiftMaxSubshift (Nat.floor β + 1) (quasiGreedyBetaExpansion β) g

/-- Definitional unfolding for `canonicalBetaShiftEmbedded`. -/
lemma canonicalBetaShiftEmbedded_def (β : ℝ) :
    (canonicalBetaShiftEmbedded β : Set (ℕ → Fin (Nat.floor β + 1))) =
      {w | ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex (quasiGreedyBetaExpansion β)} := by rfl

/-- Membership characterization for `canonicalBetaShiftEmbedded β`. -/
@[simp] lemma mem_canonicalBetaShiftEmbedded_iff {β : ℝ} {w : ℕ → Fin (Nat.floor β + 1)} :
    w ∈ canonicalBetaShiftEmbedded β ↔
      ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex (quasiGreedyBetaExpansion β) := by rfl

/-- The non-canonical $\beta$-shift $S_\beta'$ as a bundled subshift over `Fin (Nat.floor β + 1)`.
-/
noncomputable def nonCanonicalBetaShift (β : ℝ) : Subshift (Fin (Nat.floor β + 1)) ℕ where
  carrier := {w | ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex (betaExpansion β 1)}
  isClosed := isClosed_shiftMaxSubshift (Nat.floor β + 1) (betaExpansion β 1)
  mapsTo g := mapsTo_shiftMaxSubshift (Nat.floor β + 1) (betaExpansion β 1) g

/-- Definitional unfolding for `nonCanonicalBetaShift`. -/
lemma nonCanonicalBetaShift_def (β : ℝ) :
    (nonCanonicalBetaShift β : Set (ℕ → Fin (Nat.floor β + 1))) =
      {w | ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex (betaExpansion β 1)} := by rfl

/-- Membership characterization for `nonCanonicalBetaShift β`. -/
@[simp] lemma mem_nonCanonicalBetaShift_iff {β : ℝ} {w : ℕ → Fin (Nat.floor β + 1)} :
    w ∈ nonCanonicalBetaShift β ↔
      ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex (betaExpansion β 1) := by rfl

private lemma apply_zero_le_of_toLex_le' {u v : ℕ → ℕ} (h : toLex u ≤ toLex v) : u 0 ≤ v 0 := by
  rcases eq_or_lt_of_le h with heq | hlt
  · exact (congrFun (toLex.injective heq) 0).le
  · obtain ⟨i, hpre, hilt⟩ := toLex_lt_iff.mp hlt
    cases i with | zero => exact hilt.le | succ i => exact (hpre 0 (Nat.succ_pos i)).le

private lemma prefixWord_map_val {K : ℕ} (w : ℕ → Fin K) (m : ℕ) :
    (prefixWord w m).map Fin.val = List.infPrefix (fun k ↦ (w k).1) m := by
  rw [prefixWord_def, List.infPrefix_eq_ofFn]; simp [Function.comp_def]

private lemma prefixLanguage_shiftMax_eq_infSetFactors {K : ℕ} {a : ℕ → ℕ} {S : Set (ℕ → ℕ)}
    (hS : ∀ w : ℕ → ℕ, w ∈ S ↔ (∀ n, w n < K) ∧ ∀ i, toLex (shift i w) ≤ toLex a)
    {Y : Subshift (Fin K) ℕ}
    (hY : ∀ w : ℕ → Fin K, w ∈ Y ↔ ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex a) :
    List.map Fin.val '' prefixLanguage (Y : Set (ℕ → Fin K)) = infSetFactors S := by
  refine Set.ext fun u ↦ ?_; rw [Set.mem_image]; constructor
  · rintro ⟨v, ⟨y, hy, hvy⟩, rfl⟩
    refine mem_infSetFactors_iff.mpr
      ⟨fun k ↦ (y k).1, (hS _).mpr ⟨fun n ↦ (y n).2, (hY y).mp hy⟩, 0, ?_⟩
    rw [List.infSlice_zero_left, List.length_map, ← prefixWord_map_val]
    exact congrArg (List.map Fin.val) hvy
  · intro hu
    obtain ⟨w, hw, i, hu_eq⟩ := mem_infSetFactors_iff.mp hu
    obtain ⟨hwK, hwa⟩ := (hS w).mp hw
    let y : ℕ → Fin K := fun n ↦ ⟨w n, hwK n⟩
    refine ⟨prefixWord (shift i y) u.length,
      prefixWord_mem_prefixLanguage (Y.mapsTo i ((hY y).mpr hwa)) _, ?_⟩
    rw [← hu_eq, prefixWord_map_val, List.infPrefix_eq_ofFn, List.infSlice_eq_ofFn]
    exact List.ext_getElem (by simp) fun j _ _ ↦ by simp [shift_apply, y]

private lemma mem_prefixLanguage_shiftMax_iff {K : ℕ} {a : ℕ → ℕ} {S : Set (ℕ → ℕ)}
    (hS : ∀ w : ℕ → ℕ, w ∈ S ↔ (∀ n, w n < K) ∧ ∀ i, toLex (shift i w) ≤ toLex a)
    {Y : Subshift (Fin K) ℕ}
    (hY : ∀ w : ℕ → Fin K, w ∈ Y ↔ ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex a)
    (u : List (Fin K)) :
    u ∈ prefixLanguage (Y : Set (ℕ → Fin K)) ↔ u.map Fin.val ∈ infSetFactors S := by
  rw [← prefixLanguage_shiftMax_eq_infSetFactors hS hY]
  exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨v, hv, hmap⟩ ↦
    List.map_injective_iff.mpr Fin.val_injective hmap ▸ hv⟩

/-- Mapping `prefixLanguage (canonicalBetaShift β)` via `Fin.val` yields
`infSetFactors (canonicalBetaShiftSet β)`. -/
theorem image_map_val_prefixLanguage_canonicalBetaShift (β : ℝ) :
    List.map Fin.val '' prefixLanguage (canonicalBetaShift β : Set (ℕ → Fin (Nat.ceil β))) =
      infSetFactors (canonicalBetaShiftSet β) :=
  prefixLanguage_shiftMax_eq_infSetFactors
    (fun _ ↦ mem_canonicalBetaShiftSet_iff) (fun _ ↦ mem_canonicalBetaShift_iff)

/-- Membership in `prefixLanguage (canonicalBetaShift β)` via `infSetFactors`. -/
theorem mem_prefixLanguage_canonicalBetaShift_iff {β : ℝ} (u : List (Fin (Nat.ceil β))) :
    u ∈ prefixLanguage (canonicalBetaShift β : Set (ℕ → Fin (Nat.ceil β))) ↔
      u.map Fin.val ∈ infSetFactors (canonicalBetaShiftSet β) :=
  mem_prefixLanguage_shiftMax_iff
    (fun _ ↦ mem_canonicalBetaShiftSet_iff) (fun _ ↦ mem_canonicalBetaShift_iff) u

/-- For `1 < β`, mapping `prefixLanguage (canonicalBetaShiftEmbedded β)` via `Fin.val` yields
`infSetFactors (canonicalBetaShiftSet β)`. -/
theorem image_map_val_prefixLanguage_canonicalBetaShiftEmbedded {β : ℝ} (hβ : 1 < β) :
    List.map Fin.val ''
        prefixLanguage (canonicalBetaShiftEmbedded β : Set (ℕ → Fin (Nat.floor β + 1))) =
      infSetFactors (canonicalBetaShiftSet β) := by
  refine prefixLanguage_shiftMax_eq_infSetFactors (fun w ↦ ?_)
    (fun _ ↦ mem_canonicalBetaShiftEmbedded_iff)
  rw [canonicalBetaShiftSet_eq_of_one_lt hβ, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun n ↦ ?_, h⟩, fun h ↦ h.2⟩
  have hle : w n ≤ quasiGreedyBetaExpansion β 0 := by
    simpa [shift_apply] using apply_zero_le_of_toLex_le' (h n)
  exact lt_of_le_of_lt hle (lt_of_lt_of_le (quasiGreedyBetaExpansion_lt_ceil hβ 0)
    (Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one β).le)))

private lemma mem_nonCanonicalBetaShiftSet_iff' {β : ℝ} (w : ℕ → ℕ) :
    w ∈ nonCanonicalBetaShiftSet β ↔
      (∀ n, w n < Nat.floor β + 1) ∧ ∀ i, toLex (shift i w) ≤ toLex (betaExpansion β 1) := by
  rw [mem_nonCanonicalBetaShiftSet_iff]
  exact and_congr_left fun _ ↦ forall_congr' fun _ ↦ Nat.lt_add_one_iff.symm

/-- Mapping `prefixLanguage (nonCanonicalBetaShift β)` via `Fin.val` yields
`infSetFactors (nonCanonicalBetaShiftSet β)`. -/
theorem image_map_val_prefixLanguage_nonCanonicalBetaShift (β : ℝ) :
    List.map Fin.val ''
        prefixLanguage (nonCanonicalBetaShift β : Set (ℕ → Fin (Nat.floor β + 1))) =
      infSetFactors (nonCanonicalBetaShiftSet β) :=
  prefixLanguage_shiftMax_eq_infSetFactors mem_nonCanonicalBetaShiftSet_iff'
    (fun _ ↦ mem_nonCanonicalBetaShift_iff)

/-- Membership in `prefixLanguage (nonCanonicalBetaShift β)` via `infSetFactors`. -/
theorem mem_prefixLanguage_nonCanonicalBetaShift_iff {β : ℝ}
    (u : List (Fin (Nat.floor β + 1))) :
    u ∈ prefixLanguage (nonCanonicalBetaShift β : Set (ℕ → Fin (Nat.floor β + 1))) ↔
      u.map Fin.val ∈ infSetFactors (nonCanonicalBetaShiftSet β) :=
  mem_prefixLanguage_shiftMax_iff mem_nonCanonicalBetaShiftSet_iff'
    (fun _ ↦ mem_nonCanonicalBetaShift_iff) u

/-- For `1 < β`, `canonicalBetaShiftSet β ⊆ nonCanonicalBetaShiftSet β`. -/
theorem canonicalBetaShiftSet_subset_nonCanonicalBetaShiftSet {β : ℝ} (hβ : 1 < β) :
    canonicalBetaShiftSet β ⊆ nonCanonicalBetaShiftSet β := fun w hw ↦ by
  rw [canonicalBetaShiftSet_eq_of_one_lt hβ, Set.mem_ofPred_eq] at hw
  rw [nonCanonicalBetaShiftSet_eq β, Set.mem_ofPred_eq]
  exact fun i ↦ le_trans (hw i)
    (betaExpansion_maximal hβ (isBetaRepresentation_quasiGreedyBetaExpansion hβ))

/-- For `1 < β`, `betaExpansion β 1 ∈ nonCanonicalBetaShiftSet β`. -/
theorem betaExpansion_one_mem_nonCanonicalBetaShiftSet {β : ℝ} (hβ : 1 < β) :
    betaExpansion β 1 ∈ nonCanonicalBetaShiftSet β := by
  rw [nonCanonicalBetaShiftSet_eq β, Set.mem_ofPred_eq]
  exact toLex_shift_betaExpansion_one_le hβ

/-- For `1 < β`, `betaExpansion β 1 ∈ canonicalBetaShiftSet β ↔ ¬ IsSimpleParry β`. -/
theorem betaExpansion_one_mem_canonicalBetaShiftSet_iff {β : ℝ} (hβ : 1 < β) :
    betaExpansion β 1 ∈ canonicalBetaShiftSet β ↔ ¬ IsSimpleParry β := by
  rw [canonicalBetaShiftSet_eq_of_one_lt hβ, Set.mem_ofPred_eq]
  constructor
  · intro h hsp
    have h0 := h 0; rw [shift_zero] at h0
    have h1 := toLex.injective (le_antisymm h0
      (betaExpansion_maximal hβ (isBetaRepresentation_quasiGreedyBetaExpansion hβ)))
    exact ((betaExpansion_one_eq_quasiGreedyBetaExpansion_iff hβ hβ).mp h1).2 hsp
  · intro hnot i
    rw [quasiGreedyBetaExpansion_of_not_isSimpleParry hβ hnot]
    exact toLex_shift_betaExpansion_one_le hβ i

/-- For `1 < β`, `S_β = S_β'` iff `β` is not a simple Parry number. -/
theorem canonicalBetaShiftSet_eq_nonCanonicalBetaShiftSet_iff {β : ℝ} (hβ : 1 < β) :
    canonicalBetaShiftSet β = nonCanonicalBetaShiftSet β ↔ ¬ IsSimpleParry β := by
  refine ⟨fun heq ↦ (betaExpansion_one_mem_canonicalBetaShiftSet_iff hβ).mp
      (heq ▸ betaExpansion_one_mem_nonCanonicalBetaShiftSet hβ), fun hnot ↦ ?_⟩
  rw [canonicalBetaShiftSet_eq_of_one_lt hβ, nonCanonicalBetaShiftSet_eq β,
    quasiGreedyBetaExpansion_of_not_isSimpleParry hβ hnot]

/-- When `IsSimpleParry β`, `canonicalBetaShiftSet β ⊂ nonCanonicalBetaShiftSet β`. -/
theorem canonicalBetaShiftSet_ssubset_nonCanonicalBetaShiftSet {β : ℝ} (hsp : IsSimpleParry β) :
    canonicalBetaShiftSet β ⊂ nonCanonicalBetaShiftSet β :=
  ssubset_iff_subset_ne.mpr
    ⟨canonicalBetaShiftSet_subset_nonCanonicalBetaShiftSet (isSimpleParry_iff.mp hsp).1,
      fun heq ↦ ((canonicalBetaShiftSet_eq_nonCanonicalBetaShiftSet_iff
        (isSimpleParry_iff.mp hsp).1).mp heq) hsp⟩

/-- For `1 < β`, `canonicalBetaShiftEmbedded β = nonCanonicalBetaShift β ↔ ¬ IsSimpleParry β`. -/
theorem canonicalBetaShiftEmbedded_eq_nonCanonicalBetaShift_iff {β : ℝ} (hβ : 1 < β) :
    canonicalBetaShiftEmbedded β = nonCanonicalBetaShift β ↔ ¬ IsSimpleParry β := by
  constructor
  · intro heq
    have hfac : infSetFactors (canonicalBetaShiftSet β) =
        infSetFactors (nonCanonicalBetaShiftSet β) := by
      rw [← image_map_val_prefixLanguage_canonicalBetaShiftEmbedded hβ,
        ← image_map_val_prefixLanguage_nonCanonicalBetaShift β, heq]
    exact ((infSetFactors_canonical_eq_nonCanonical_iff hβ hβ).mp hfac).2
  · intro hnot; ext w
    rw [mem_canonicalBetaShiftEmbedded_iff, mem_nonCanonicalBetaShift_iff,
      quasiGreedyBetaExpansion_of_not_isSimpleParry hβ hnot]

/-- When `IsSimpleParry β`, `canonicalBetaShiftEmbedded β < nonCanonicalBetaShift β`. -/
theorem canonicalBetaShiftEmbedded_lt_nonCanonicalBetaShift {β : ℝ} (hsp : IsSimpleParry β) :
    canonicalBetaShiftEmbedded β < nonCanonicalBetaShift β := by
  have hβ := (isSimpleParry_iff.mp hsp).1
  refine lt_of_le_of_ne ?_ fun heq ↦
    ((canonicalBetaShiftEmbedded_eq_nonCanonicalBetaShift_iff hβ).mp heq) hsp
  intro w hw
  rw [mem_canonicalBetaShiftEmbedded_iff] at hw; rw [mem_nonCanonicalBetaShift_iff]
  exact fun i ↦ le_trans (hw i)
    (betaExpansion_maximal hβ (isBetaRepresentation_quasiGreedyBetaExpansion hβ))

/-- `quasiGreedyRemainder β i` coincides with `Dynamics.upperBetaOrbit β i`. -/
theorem quasiGreedyRemainder_eq_upperBetaOrbit (β : ℝ) (i : ℕ) :
    quasiGreedyRemainder β i = Dynamics.upperBetaOrbit β i := by
  induction i with
  | zero => rw [quasiGreedyRemainder_zero, Dynamics.upperBetaOrbit_zero]
  | succ i ih =>
    rw [Dynamics.upperBetaOrbit_succ, Dynamics.upperBetaMap_apply, ← ih,
      quasiGreedyRemainder_succ, quasiGreedyBetaExpansion_apply]

private lemma apply_eq_mod_of_ultimatelyPeriodic {α : Type*} {m p : ℕ}
    {a : ℕ → α} (hper : ∀ k ≥ m, a (k + p) = a k) {r : ℕ} (hm : m ≤ r) :
    a (m + (r - m) % p) = a r := by
  have hstep : ∀ q t : ℕ, a (m + t + q * p) = a (m + t) := fun q t ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]
  have hsplit : r = m + (r - m) % p + ((r - m) / p) * p := by
    calc r = m + (r - m) := (Nat.add_sub_cancel' hm).symm
      _ = m + (p * ((r - m) / p) + (r - m) % p) := by rw [Nat.div_add_mod]
      _ = m + (r - m) % p + ((r - m) / p) * p := by ring
  conv_rhs => rw [hsplit, hstep ((r - m) / p) ((r - m) % p)]

private lemma quasiGreedyRemainder_hasSum (β : ℝ) (hβ : 1 < β) (k : ℕ) :
    HasSum (fun j : ℕ ↦ (quasiGreedyBetaExpansion β (k + j) : ℝ) / β ^ (j + 1))
      (quasiGreedyRemainder β k) := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ div_nonneg (Nat.cast_nonneg _)
    (pow_nonneg hβpos.le _)) _).mpr ?_
  have hsum : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (quasiGreedyBetaExpansion β (k + j) : ℝ) / β ^ (j + 1) +
        quasiGreedyRemainder β (k + N) / β ^ N = quasiGreedyRemainder β k := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, show (quasiGreedyBetaExpansion β (k + N) : ℝ) /
          β ^ (N + 1) + quasiGreedyRemainder β (k + (N + 1)) / β ^ (N + 1) =
          quasiGreedyRemainder β (k + N) / β ^ N by
        rw [← Nat.add_assoc, quasiGreedyRemainder_succ, ← add_div, add_sub_cancel,
          pow_succ', mul_div_mul_left _ _ hβpos.ne'], ih]
  rw [show (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (quasiGreedyBetaExpansion β (k + j) : ℝ) /
      β ^ (j + 1)) = fun N ↦ quasiGreedyRemainder β k - quasiGreedyRemainder β (k + N) / β ^ N
    from funext fun N ↦ eq_sub_of_add_eq (hsum N)]
  have hrem_tend : Filter.Tendsto (fun N ↦ quasiGreedyRemainder β (k + N) / β ^ N)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβpos.le) (inv_lt_one_of_one_lt₀ hβ))
      (fun N ↦ div_nonneg (quasiGreedyRemainder_pos hβ (k + N)).le (pow_nonneg hβpos.le N))
      fun N ↦ by
        dsimp only; rw [div_eq_mul_inv, ← inv_pow]
        exact mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr hβpos.le) N)
          (quasiGreedyRemainder_le_one hβ (k + N))
  simpa only [sub_zero] using tendsto_const_nhds.sub hrem_tend

/-- `IsParry β` is equivalent to `Dynamics.IsBetaNumber β`. -/
theorem isParry_iff_isBetaNumber {β : ℝ} : IsParry β ↔ Dynamics.IsBetaNumber β := by
  rw [isParry_iff, Dynamics.isBetaNumber_iff]
  constructor
  · rintro ⟨hβ, hper⟩
    have hqper : ∃ m p : ℕ, 1 ≤ p ∧
        ∀ k ≥ m, quasiGreedyBetaExpansion β (k + p) = quasiGreedyBetaExpansion β k := by
      by_cases hsp : IsSimpleParry β
      · obtain ⟨p, hp, hper_p⟩ := (isSimpleParry_iff_isPeriodicOneSided_quasiGreedy hβ).mp hsp
        exact ⟨0, p, hp, fun k _ ↦ hper_p k⟩
      · rw [quasiGreedyBetaExpansion_of_not_isSimpleParry hβ hsp]; exact hper
    obtain ⟨m, p, hp, hper_qg⟩ := hqper
    have hrem_per : ∀ k ≥ m, quasiGreedyRemainder β (k + p) = quasiGreedyRemainder β k := by
      intro k hk
      rw [← (quasiGreedyRemainder_hasSum β hβ (k + p)).tsum_eq,
        ← (quasiGreedyRemainder_hasSum β hβ k).tsum_eq]
      exact tsum_congr fun j ↦ by
        rw [show k + p + j = k + j + p by omega, hper_qg (k + j) (by omega)]
    have hrem_fin : (Set.range (quasiGreedyRemainder β)).Finite := by
      refine ((Finset.range (m + p)).finite_toSet.image (quasiGreedyRemainder β)).subset ?_
      rintro _ ⟨k, rfl⟩
      by_cases hk : k < m
      · exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
      · exact ⟨m + (k - m) % p, Finset.mem_coe.mpr (Finset.mem_range.mpr
          (by have := Nat.mod_lt (k - m) hp; omega)),
          apply_eq_mod_of_ultimatelyPeriodic hrem_per (not_lt.mp hk)⟩
    have hfun : Dynamics.upperBetaOrbit β = quasiGreedyRemainder β :=
      funext fun i ↦ (quasiGreedyRemainder_eq_upperBetaOrbit β i).symm
    exact ⟨hβ, hfun.symm ▸ hrem_fin⟩
  · rintro ⟨hβ, hfin⟩
    refine ⟨hβ, ?_⟩
    by_cases hsp : IsSimpleParry β
    · exact (isParry_iff.mp hsp.isParry).2
    · obtain ⟨k₁, k₂, hlt, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
        (f := Dynamics.upperBetaOrbit β) (fun _ ↦ Set.mem_range_self _) hfin
      have hrem_eq : quasiGreedyRemainder β k₁ = quasiGreedyRemainder β k₂ := by
        rw [quasiGreedyRemainder_eq_upperBetaOrbit, quasiGreedyRemainder_eq_upperBetaOrbit, heq]
      let p := k₂ - k₁; have hp : 1 ≤ p := by omega
      have hrem_per : ∀ j : ℕ, quasiGreedyRemainder β (k₁ + j + p) =
          quasiGreedyRemainder β (k₁ + j) := fun j ↦ by
        induction j with
        | zero => simpa [show k₁ + p = k₂ by omega] using hrem_eq.symm
        | succ j ih =>
          rw [show k₁ + (j + 1) + p = k₁ + j + p + 1 by omega,
            show k₁ + (j + 1) = k₁ + j + 1 by omega, quasiGreedyRemainder_succ,
            quasiGreedyRemainder_succ, quasiGreedyBetaExpansion_apply,
            quasiGreedyBetaExpansion_apply, ih]
      refine ⟨k₁, p, hp, fun k hk ↦ ?_⟩
      rw [← quasiGreedyBetaExpansion_of_not_isSimpleParry hβ hsp]
      have hk' := hrem_per (k - k₁)
      rw [show k₁ + (k - k₁) = k by omega] at hk'
      rw [quasiGreedyBetaExpansion_apply, quasiGreedyBetaExpansion_apply, hk']

end SubshiftCarriers

end Papers.arxiv_2202_04938

module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, and Walter Trump,
"The Binary Two-Up Sequence", arXiv:2209.04108 (v1), https://arxiv.org/abs/2209.04108.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04108.MainTheorem

/-!
# Block-Level Spectral Induction (`Section 6`)

This module establishes the inductive block-level spectral invariant `BlockSpectra B` across
every block `R(B)` (`B ≥ 2`) of De Vlieger, Scheuerle, Sigrist, Sloane, and Trump,
*The Binary Two-Up Sequence* (`arXiv:2209.04108v1`), feeding into the explicit atom formulas of
Theorems 6.1–6.4 in `Papers.arxiv_2209_04108.Spectra`.

## Main declarations

* `BinaryTwoUp.XUSpectrumAt`: explicit 12-term exponent specification for an `X U` pair.
* `BinaryTwoUp.HalfBlockSpectra`: inductive spectral state of a half-block `(V W)^m X U`.
* `BinaryTwoUp.BlockSpectra`, `BinaryTwoUp.blockSpectra`: proof that `BlockSpectra B` holds for
  all `B ≥ 2` by induction from `B = 2`.

## Source correspondence

* Section 6 (`\label{SecSpectra}`) — `XUSpectrumAt`, `HalfBlockSpectra`, `BlockSpectra`,
  `blockSpectra`
-/

public section

namespace Papers.arxiv_2209_04108.BinaryTwoUp

/-! ### Block-level spectral invariant across `R(B)` (`B ≥ 2`) -/

/-- Explicit 12-term exponent specification for an `X U` atom pair starting at index `p` with
parameter `x` and auxiliary exponents `s₄, t', u', v', w'`. -/
@[expose] def XUSpectrumAt (p x s₄ t' u' v' w' : ℕ) : Prop :=
  binaryTwoUp p = twoPowPair (4 * x + 2) (8 * x + 5) ∧
  binaryTwoUp (p + 1) = 2 ^ (16 * x + 10) ∧
  binaryTwoUp (p + 2) = 2 ^ (16 * x + 11) ∧
  binaryTwoUp (p + 3) = 2 ^ (16 * x + 12) ∧
  binaryTwoUp (p + 4) = twoPowPair s₄ (8 * x + 6) ∧
  binaryTwoUp (p + 5) = 2 ^ (16 * x + 13) ∧
  binaryTwoUp (p + 6) = twoPowPair t' u' ∧
  binaryTwoUp (p + 7) = 2 ^ (16 * x + 14) ∧
  binaryTwoUp (p + 8) = twoPowPair v' w' ∧
  binaryTwoUp (p + 9) = 2 ^ (16 * x + 15) ∧
  binaryTwoUp (p + 10) = 2 ^ (16 * x + 16) ∧
  binaryTwoUp (p + 11) = 2 ^ (16 * x + 17)

theorem XUSpectrumAt_def {p x s₄ t' u' v' w' : ℕ} :
    XUSpectrumAt p x s₄ t' u' v' w' ↔
      binaryTwoUp p = twoPowPair (4 * x + 2) (8 * x + 5) ∧
      binaryTwoUp (p + 1) = 2 ^ (16 * x + 10) ∧
      binaryTwoUp (p + 2) = 2 ^ (16 * x + 11) ∧
      binaryTwoUp (p + 3) = 2 ^ (16 * x + 12) ∧
      binaryTwoUp (p + 4) = twoPowPair s₄ (8 * x + 6) ∧
      binaryTwoUp (p + 5) = 2 ^ (16 * x + 13) ∧
      binaryTwoUp (p + 6) = twoPowPair t' u' ∧
      binaryTwoUp (p + 7) = 2 ^ (16 * x + 14) ∧
      binaryTwoUp (p + 8) = twoPowPair v' w' ∧
      binaryTwoUp (p + 9) = 2 ^ (16 * x + 15) ∧
      binaryTwoUp (p + 10) = 2 ^ (16 * x + 16) ∧
      binaryTwoUp (p + 11) = 2 ^ (16 * x + 17) :=
  Iff.rfl

/-- Inductive spectral invariant for a half-block `(V W)^(2^(B - 1) - 1) X U` starting at index `s`
with block index `B ≥ 2` and parameter `k`. -/
@[expose] def HalfBlockSpectra (B k s : ℕ) : Prop :=
  LocalBoundaryAt (2 * s - 2) (8 * muSeq (k + 4)) (8 * muSeq (k + 4) + 1)
    (16 * muSeq (k + 4) + 2) ∧
  IsVWInputBlockAt s (4 * muSeq (k + 4)) (4 * muSeq (k + 4) + 1)
    (8 * muSeq (k + 4) + 2) (2 * muSeq (k + 4)) (4 * muSeq (k + 4) + 2) ∧
  (∃ y₀, IsVWInputBlockAt (s + 6) (2 * muSeq (k + 4) + 1) (4 * muSeq (k + 4) + 3)
    (8 * muSeq (k + 4) + 6) y₀ (4 * muSeq (k + 4) + 4)) ∧
  (∀ j, 1 ≤ j → j ≤ 2 ^ (B - 1) - 2 →
    ∃ y_j,
      IsVWInputBlockAt (s + 12 * j) (2 * (muSeq (k + 4) + j)) (4 * (muSeq (k + 4) + j) + 1)
        (8 * (muSeq (k + 4) + j) + 2) (muSeq (k + 4) + j) (4 * (muSeq (k + 4) + j) + 2) ∧
      IsVWInputBlockAt (s + 12 * j + 6) (2 * muSeq (k + 4) + 2 * j + 1)
        (4 * muSeq (k + 4) + 4 * j + 3) (8 * muSeq (k + 4) + 8 * j + 6) y_j
        (4 * muSeq (k + 4) + 4 * j + 4)) ∧
  (∃ s₄ t' u' v' w',
    XUSpectrumAt (s + 12 * (2 ^ (B - 1) - 1)) (muSeq (k + 3) - 1) s₄ t' u' v' w' ∧
    (B = 2 → (k = 0 → s₄ = 1 ∧ t' = 4 ∧ u' = 5 ∧ v' = 11 ∧ w' = 23) ∧
      (k = 1 → s₄ = 3 ∧ t' = 6 ∧ u' = 7 ∧ v' = 15 ∧ w' = 31)) ∧
    (B = 3 → (k = 2 → s₄ = 4 ∧ t' = 5 ∧ u' = 23 ∧ v' = 11 ∧ w' = 47) ∧
      (k = 3 → s₄ = 6 ∧ t' = 7 ∧ u' = 31 ∧ v' = 15 ∧ w' = 63)) ∧
    (B = 4 → (k = 4 → s₄ = 5 ∧ t' = 23 ∧ u' = 47 ∧ v' = 11 ∧ w' = 95) ∧
      (k = 5 → s₄ = 7 ∧ t' = 31 ∧ u' = 63 ∧ v' = 15 ∧ w' = 127)) ∧
    (5 ≤ B → s₄ = muSeq (k + 3) - 1 ∧
      t' = 2 * (muSeq (k + 3) - 1) + 1 ∧ u' = 4 * (muSeq (k + 3) - 1) + 3 ∧
      w' = 8 * (muSeq (k + 3) - 1) + 7 ∧
      (k % 2 = 0 → v' = 11) ∧ (k % 2 = 1 → v' = 15)))

/-- Full block-level spectral invariant across both halves of `R(B)` (`B ≥ 2`). -/
@[expose] def BlockSpectra (B : ℕ) : Prop :=
  HalfBlockSpectra B (2 * B - 4) (blockRStart B) ∧
  HalfBlockSpectra B (2 * B - 3) (blockRStart B + 12 * 2 ^ (B - 1))

theorem blockSpectra_def {B : ℕ} :
    BlockSpectra B ↔
      HalfBlockSpectra B (2 * B - 4) (blockRStart B) ∧
      HalfBlockSpectra B (2 * B - 3) (blockRStart B + 12 * 2 ^ (B - 1)) :=
  Iff.rfl

theorem two_pow_sub_one_mul {B : ℕ} (hB : 2 ≤ B) :
    2 ^ B = 2 * 2 ^ (B - 1) := by
  rcases Nat.exists_eq_add_of_le' hB with ⟨r, hr⟩
  rw [hr]; simp [pow_add]; ring

theorem muSeq_even_four_add {B : ℕ} (hB : 2 ≤ B) :
    muSeq ((2 * B - 4) + 4) = 2 ^ B := by
  rw [show (2 * B - 4) + 4 = 2 * B by omega]
  exact muSeq_two_mul (by omega)

theorem muSeq_odd_four_add {B : ℕ} (hB : 2 ≤ B) :
    muSeq ((2 * B - 3) + 4) = 3 * 2 ^ (B - 1) := by
  rw [show (2 * B - 3) + 4 = 2 * B + 1 by omega]
  exact muSeq_two_mul_add_one (by omega)

private theorem localBoundaryAt_set_nextExp {n t u z c : ℕ}
    (hbnd : LocalBoundaryAt n t u z) (hc_gt : u < c)
    (hodd : (binaryTwoUp (n + 1)).popcount = 2)
    (heven : binaryTwoUp (n + 2) = 2 ^ c) :
    LocalBoundaryAt n t u c := by
  obtain ⟨hevn, hn_pos, htu, _, hfree, hend, _⟩ := localBoundaryAt_iff.mp hbnd
  have hnext1 : nextExp (n + 1) = c := by
    have hpop : (binaryTwoUp (n + 1 + 1)).popcount = 1 := by
      rw [show n + 1 + 1 = n + 2 by omega, heven, Nat.popcount_two_pow]
    have hpow := binaryTwoUp_eq_two_pow_nextExp_of_popcount_eq_one hpop
    rw [show n + 1 + 1 = n + 2 by omega, heven] at hpow
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow.symm
  have hnext0 : nextExp n = c := by
    rw [← nextExp_succ_of_two_le_popcount (by omega : 2 ≤ (binaryTwoUp (n + 1)).popcount), hnext1]
  exact localBoundaryAt_iff.mpr ⟨hevn, hn_pos, htu, hc_gt, hfree, hend, hnext0⟩

private theorem blockSpectra_two : BlockSpectra 2 := by
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7, _, _, _⟩ := terms_atom_V_0_0
  obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7, _, _, _⟩ := terms_atom_W_0_0
  obtain ⟨hx1, hu1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12,
    hu2, hu3, hu4, hu5, hu6, hu7, hu8⟩ := terms_atoms_XU_4
  obtain ⟨hv1', hv2', hv3', hv4', hv5', hv6', hv7', _, _, _⟩ := terms_atom_V_1_0
  obtain ⟨hw1', hw2', hw3', hw4', hw5', hw6', hw7', _, _, _⟩ := terms_atom_W_1_0
  obtain ⟨hx1', hu1', hx2', hx3', hx4', hx5', hx6', hx7', hx8', hx9', hx10', hx11', hx12',
    hu2', hu3', hu4', hu5', hu6', hu7', hu8'⟩ := terms_atoms_XU_5
  have hbnd96 : LocalBoundaryAt 96 32 33 66 :=
    localBoundaryAt_iff.mpr ⟨by omega, ⟨48, rfl⟩, by omega, by omega,
      freeBitsAfter_96, isAtomEnd_96, nextExp_96⟩
  have hblkV0 : IsVWInputBlockAt 49 16 17 34 8 18 :=
    isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
      hv2, hv3, hv4, hv5, hv6, hv7⟩
  have hblkW0 : IsVWInputBlockAt 55 9 19 38 0 20 :=
    isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
      hw2, hw3, hw4, hw5, hw6, hw7⟩
  obtain ⟨_, hbnd108_raw, _, _⟩ := local_six_to_VW (by omega : 2 ≤ 49) hbnd96 hblkV0 (by omega)
  have hbnd108 : LocalBoundaryAt 108 18 37 74 := by convert hbnd108_raw using 1
  obtain ⟨_, hbnd120_raw, _, _⟩ := local_six_to_VW (by omega : 2 ≤ 55) hbnd108 hblkW0 (by omega)
  have hbnd120 : LocalBoundaryAt 120 20 41 82 := by convert hbnd120_raw using 1
  have hblkXU4 : IsXUInputBlockAt 61 10 21 42 1 22 4 5 11 23 :=
    isXUInputBlockAt_iff.mpr ⟨isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
      hx2, hx3, hx4, hx5, hx6, hx7⟩, by omega, by omega, by omega, by omega, by omega,
      hx8, hx9, hu2, hu3, hu4, hu5, hasAncestorPropertyAt_67⟩
  have hnot_uw4 : 2 ^ 5 + 2 ^ 23 ∉ (Finset.Iic 120).image binaryTwoUp := by
    have hv := isValidRBlock (k := 2) (by omega)
    rw [isValidRBlock_def, isValidHalfBlock_def] at hv
    have hready : IsReadyXUBlockAt 61 := by
      simpa [blockRStart_two] using hv.1.2.2.2.2
    rw [isReadyXUBlockAt_def] at hready
    obtain ⟨_, _, _, _, _, t₁, u₁, v₁, w₁, hXU1, hnot_uw, _⟩ := hready
    obtain ⟨_, ht₁u₁, hv₁w₁, _, _, _, ha0, _, ha2, _, _, _, _⟩ := isXUInputBlockAt_iff.mp hXU1
    have hu_eq : u₁ = 5 :=
      ((twoPowPair_eq_twoPowPair_iff ht₁u₁ (by omega : 4 < 5)).mp (ha0.symm.trans hx8)).2
    have hw_eq : w₁ = 23 :=
      ((twoPowPair_eq_twoPowPair_iff hv₁w₁ (by omega : 11 < 23)).mp (ha2.symm.trans hu2)).2
    rw [hu_eq, hw_eq, show 2 * 61 - 2 = 120 by decide] at hnot_uw
    exact hnot_uw
  have hnot_tu4 : twoPowPair 20 41 ≠ twoPowPair 5 23 := by
    intro h; rw [twoPowPair_eq_twoPowPair_iff (by omega : 20 < 41) (by omega : 5 < 23)] at h; omega
  obtain ⟨_, hbnd144, _, _, _⟩ :=
    local_XU_to_VWXU (by omega : 7 ≤ 61) hbnd120 hblkXU4 (by omega) hnot_uw4 hnot_tu4
  have hmu3 : muSeq 3 = 3 := by simp [muSeq_initial_values]
  have hmu4 : muSeq 4 = 4 := by simp [muSeq_initial_values]
  have hmu5 : muSeq 5 = 6 := by simp [muSeq_initial_values]
  refine ⟨⟨?_, ?_, ⟨0, ?_⟩, fun j hj1 hj2 ↦ by omega, ⟨1, 4, 5, 11, 23, ?_⟩⟩,
    ⟨?_, ?_, ⟨2, ?_⟩, fun j hj1 hj2 ↦ by omega, ⟨3, 6, 7, 15, 31, ?_⟩⟩⟩
  · rw [blockRStart_two, show 0 + 4 = 4 by decide, hmu4]
    exact hbnd96
  · rw [blockRStart_two, show 0 + 4 = 4 by decide, hmu4]
    exact hblkV0
  · rw [blockRStart_two, show 0 + 4 = 4 by decide, hmu4]
    exact hblkW0
  · rw [blockRStart_two]
    refine ⟨?_, fun _ ↦ ⟨fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h ↦ by omega⟩,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
    rw [XUSpectrumAt, show 0 + 3 = 3 by decide, hmu3]
    simp only [show 49 + 12 * (2 ^ (2 - 1) - 1) = 61 by decide,
      show 3 - 1 = 2 by decide, show 4 * 2 + 2 = 10 by decide, show 8 * 2 + 5 = 21 by decide,
      show 16 * 2 + 10 = 42 by decide, show 16 * 2 + 11 = 43 by decide,
      show 16 * 2 + 12 = 44 by decide, show 8 * 2 + 6 = 22 by decide,
      show 16 * 2 + 13 = 45 by decide, show 16 * 2 + 14 = 46 by decide,
      show 16 * 2 + 15 = 47 by decide, show 16 * 2 + 16 = 48 by decide,
      show 16 * 2 + 17 = 49 by decide, show 61 + 1 = 62 by decide, show 61 + 2 = 63 by decide,
      show 61 + 3 = 64 by decide, show 61 + 4 = 65 by decide, show 61 + 5 = 66 by decide,
      show 61 + 6 = 67 by decide, show 61 + 7 = 68 by decide, show 61 + 8 = 69 by decide,
      show 61 + 9 = 70 by decide, show 61 + 10 = 71 by decide, show 61 + 11 = 72 by decide]
    exact ⟨hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hu2, hu3, hu4, hu5⟩
  · rw [blockRStart_two, show 1 + 4 = 5 by decide, hmu5]
    simpa [show 2 * (49 + 12 * 2 ^ (2 - 1)) - 2 = 2 * 61 + 22 by decide] using hbnd144
  · rw [blockRStart_two, show 1 + 4 = 5 by decide, hmu5]
    simpa [show 49 + 12 * 2 ^ (2 - 1) = 73 by decide] using
      isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
        hv2', hv3', hv4', hv5', hv6', hv7'⟩
  · rw [blockRStart_two, show 1 + 4 = 5 by decide, hmu5]
    simpa [show 49 + 12 * 2 ^ (2 - 1) + 6 = 79 by decide] using
      isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
        hw2', hw3', hw4', hw5', hw6', hw7'⟩
  · rw [blockRStart_two]
    refine ⟨?_, fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
    rw [XUSpectrumAt, show 1 + 3 = 4 by decide, hmu4]
    simp only [show 49 + 12 * 2 ^ (2 - 1) + 12 * (2 ^ (2 - 1) - 1) = 85 by decide,
      show 4 - 1 = 3 by decide, show 4 * 3 + 2 = 14 by decide, show 8 * 3 + 5 = 29 by decide,
      show 16 * 3 + 10 = 58 by decide, show 16 * 3 + 11 = 59 by decide,
      show 16 * 3 + 12 = 60 by decide, show 8 * 3 + 6 = 30 by decide,
      show 16 * 3 + 13 = 61 by decide, show 16 * 3 + 14 = 62 by decide,
      show 16 * 3 + 15 = 63 by decide, show 16 * 3 + 16 = 64 by decide,
      show 16 * 3 + 17 = 65 by decide,
      show 85 + 1 = 86 by decide, show 85 + 2 = 87 by decide, show 85 + 3 = 88 by decide,
      show 85 + 4 = 89 by decide, show 85 + 5 = 90 by decide, show 85 + 6 = 91 by decide,
      show 85 + 7 = 92 by decide, show 85 + 8 = 93 by decide, show 85 + 9 = 94 by decide,
      show 85 + 10 = 95 by decide, show 85 + 11 = 96 by decide]
    exact ⟨hx2', hx3', hx4', hx5', hx6', hx7', hx8', hx9', hu2', hu3', hu4', hu5'⟩

private theorem halfBlockSpectra_vw_prefix {B k s : ℕ} (hB : 2 ≤ B)
    (hspec : HalfBlockSpectra B k s) (hs_ge : 7 ≤ s) :
    ∀ r, r ≤ 2 ^ (B - 1) - 1 →
      (1 ≤ r →
        LocalBoundaryAt (2 * (s + 12 * r) - 2)
          (4 * muSeq (k + 4) + 4 * r) (8 * muSeq (k + 4) + 8 * r + 1)
          (16 * muSeq (k + 4) + 16 * r + 2)) ∧
      (1 ≤ r →
        IsVWInputBlockAt (2 * s - 1)
          (4 * muSeq ((k + 2) + 4)) (4 * muSeq ((k + 2) + 4) + 1)
          (8 * muSeq ((k + 2) + 4) + 2) (2 * muSeq ((k + 2) + 4))
          (4 * muSeq ((k + 2) + 4) + 2) ∧
        (∃ y₀, IsVWInputBlockAt (2 * s - 1 + 6)
          (2 * muSeq ((k + 2) + 4) + 1) (4 * muSeq ((k + 2) + 4) + 3)
          (8 * muSeq ((k + 2) + 4) + 6) y₀ (4 * muSeq ((k + 2) + 4) + 4))) ∧
      (∀ j, 1 ≤ j → j ≤ 2 * r - 1 →
        ∃ y_j,
          IsVWInputBlockAt (2 * s - 1 + 12 * j)
            (2 * (muSeq ((k + 2) + 4) + j)) (4 * (muSeq ((k + 2) + 4) + j) + 1)
            (8 * (muSeq ((k + 2) + 4) + j) + 2) (muSeq ((k + 2) + 4) + j)
            (4 * (muSeq ((k + 2) + 4) + j) + 2) ∧
          IsVWInputBlockAt (2 * s - 1 + 12 * j + 6)
            (2 * muSeq ((k + 2) + 4) + 2 * j + 1)
            (4 * muSeq ((k + 2) + 4) + 4 * j + 3)
            (8 * muSeq ((k + 2) + 4) + 8 * j + 6) y_j
            (4 * muSeq ((k + 2) + 4) + 4 * j + 4)) := by
  have hpowB1_ge2 : 2 ≤ 2 ^ (B - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hbnd0, hV₀, ⟨y₀, hW₀⟩, hVW_mid, _⟩ := hspec
  have hmu_add : muSeq ((k + 2) + 4) = 2 * muSeq (k + 4) := by
    rw [show (k + 2) + 4 = (k + 4) + 2 by omega]
    exact muSeq_add_two (by omega)
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun j hj1 hj2 ↦ by omega⟩
  | succ r ih =>
    intro hr
    obtain ⟨hbnd_r, h0_r, hmid_r⟩ := ih (by omega)
    by_cases hr0 : r = 0
    · subst hr0
      obtain ⟨_, hbnd_w0, hV_new0, hW_new0⟩ :=
        local_six_to_VW (by omega : 2 ≤ s) hbnd0 hV₀ (by omega)
      have hbnd_w0' : LocalBoundaryAt (2 * (s + 6) - 2) (4 * muSeq (k + 4) + 2)
          (8 * muSeq (k + 4) + 5) (16 * muSeq (k + 4) + 10) := by
        convert hbnd_w0 using 1; omega
      obtain ⟨_, hbnd_next, hV_new1, hW_new1⟩ :=
        local_six_to_VW (by omega : 2 ≤ s + 6) hbnd_w0' hW₀ (by omega)
      have hbnd_next0 : LocalBoundaryAt (2 * (s + 12 * 1) - 2)
          (4 * muSeq (k + 4) + 4 * 1) (8 * muSeq (k + 4) + 8 * 1 + 1)
          (16 * muSeq (k + 4) + 16 * 1 + 2) := by
        convert hbnd_next using 1; omega
      refine ⟨fun _ ↦ hbnd_next0,
        fun _ ↦ ⟨?_, 2 * muSeq (k + 4), ?_⟩, fun j hj1 hj2 ↦ ?_⟩
      · rw [hmu_add]; convert hV_new0 using 1 <;> omega
      · rw [hmu_add]; convert hW_new0 using 1 <;> omega
      · obtain rfl : j = 1 := by omega
        refine ⟨y₀, ?_, ?_⟩
        · rw [hmu_add]; convert hV_new1 using 1 <;> omega
        · rw [hmu_add]; convert hW_new1 using 1 <;> omega
    · have hbnd_r' := hbnd_r (by omega)
      obtain ⟨y_r, hV_r, hW_r⟩ := hVW_mid r (by omega) (by omega)
      obtain ⟨_, hbnd_w, hV_even, hW_even⟩ :=
        local_six_to_VW (by omega : 2 ≤ s + 12 * r) hbnd_r' hV_r (by omega)
      have hbnd_w' : LocalBoundaryAt (2 * (s + 12 * r + 6) - 2)
          (4 * muSeq (k + 4) + 4 * r + 2) (8 * muSeq (k + 4) + 8 * r + 5)
          (16 * muSeq (k + 4) + 16 * r + 10) := by
        rw [show 2 * (s + 12 * r + 6) - 2 = 2 * (s + 12 * r) + 10 by omega,
          show 4 * muSeq (k + 4) + 4 * r + 2 = 4 * (muSeq (k + 4) + r) + 2 by omega,
          show 8 * muSeq (k + 4) + 8 * r + 5 = 8 * (muSeq (k + 4) + r) + 2 + 3 by omega,
          show 16 * muSeq (k + 4) + 16 * r + 10 = 16 * muSeq (k + 4) + 16 * r + 2 + 8 by omega]
        exact hbnd_w
      obtain ⟨_, hbnd_next, hV_odd, hW_odd⟩ :=
        local_six_to_VW (by omega : 2 ≤ s + 12 * r + 6) hbnd_w' hW_r (by omega)
      have hbnd_next0 : LocalBoundaryAt (2 * (s + 12 * (r + 1)) - 2)
          (4 * muSeq (k + 4) + 4 * (r + 1)) (8 * muSeq (k + 4) + 8 * (r + 1) + 1)
          (16 * muSeq (k + 4) + 16 * (r + 1) + 2) := by
        rw [show 2 * (s + 12 * (r + 1)) - 2 = 2 * (s + 12 * r + 6) + 10 by omega,
          show 4 * muSeq (k + 4) + 4 * (r + 1) = 4 * muSeq (k + 4) + 4 * r + 4 by omega,
          show 8 * muSeq (k + 4) + 8 * (r + 1) + 1 =
            8 * muSeq (k + 4) + 8 * r + 6 + 3 by omega,
          show 16 * muSeq (k + 4) + 16 * (r + 1) + 2 =
            16 * muSeq (k + 4) + 16 * r + 10 + 8 by omega]
        exact hbnd_next
      refine ⟨fun _ ↦ hbnd_next0,
        fun _ ↦ h0_r (by omega), fun j hj1 hj2 ↦ ?_⟩
      by_cases hj_old : j ≤ 2 * r - 1
      · exact hmid_r j hj1 hj_old
      · rcases (by omega : j = 2 * r ∨ j = 2 * r + 1) with rfl | rfl
        · refine ⟨muSeq (k + 4) + r, ?_, ?_⟩
          · rw [hmu_add]; convert hV_even using 1 <;> omega
          · rw [hmu_add]; convert hW_even using 1 <;> omega
        · refine ⟨y_r, ?_, ?_⟩
          · rw [hmu_add]; convert hV_odd using 1 <;> omega
          · rw [hmu_add]; convert hW_odd using 1 <;> omega

private theorem xuSpectrumAt_step {p x s₄ t' u' v' w' : ℕ} (hp : 61 ≤ p)
    (hbnd : LocalBoundaryAt (2 * p - 2) (8 * x + 4) (16 * x + 9) (32 * x + 18))
    (hready : IsReadyXUBlockAt p)
    (hspec : XUSpectrumAt p x s₄ t' u' v' w')
    (hs4_lt : s₄ < 8 * x + 6) (ht'u' : t' < u') (hv'w' : v' < w') :
    IsVWInputBlockAt (2 * p - 1) (8 * x + 4) (16 * x + 9) (32 * x + 18) (4 * x + 2) (16 * x + 10) ∧
      IsVWInputBlockAt (2 * p + 5) (8 * x + 5) (16 * x + 11) (32 * x + 22) s₄ (16 * x + 12) ∧
      XUSpectrumAt (2 * p + 11) (2 * x + 1) t' u' w' v' (16 * x + 15) ∧
      LocalBoundaryAt (2 * p + 22) (16 * x + 16) (16 * x + 17) (32 * x + 34) := by
  have he0a : 4 * (2 * x + 1) + 2 = 8 * x + 6 := by ring
  have he0b : 8 * (2 * x + 1) + 5 = 16 * x + 10 + 3 := by ring
  have he1 : 16 * (2 * x + 1) + 10 = 32 * x + 18 + 8 := by ring
  have he2 : 16 * (2 * x + 1) + 11 = 32 * x + 18 + 8 + 1 := by ring
  have he3 : 16 * (2 * x + 1) + 12 = 32 * x + 18 + 8 + 2 := by ring
  have he4b : 8 * (2 * x + 1) + 6 = 16 * x + 10 + 4 := by ring
  have he5 : 16 * (2 * x + 1) + 13 = 32 * x + 18 + 8 + 3 := by ring
  have he7 : 16 * (2 * x + 1) + 14 = 32 * x + 18 + 8 + 4 := by ring
  have he9 : 16 * (2 * x + 1) + 15 = 32 * x + 18 + 8 + 5 := by ring
  have he10 : 16 * (2 * x + 1) + 16 = 32 * x + 18 + 8 + 6 := by ring
  have he11 : 16 * (2 * x + 1) + 17 = 32 * x + 18 + 8 + 7 := by ring
  rw [isReadyXUBlockAt_def] at hready
  obtain ⟨b₁, c₁, d₁, e₁, f₁, t₁, u₁, v₁, w₁, hXU, hnot_uw, hgap⟩ := hready
  obtain ⟨hd₁z, hnot_tu⟩ := hgap _ _ _ hbnd
  obtain ⟨hvw₁, ht₁u₁, hv₁w₁, _, _, _, ha0, ha1, ha2, ha3, ha4, ha5⟩ :=
    isXUInputBlockAt_iff.mp hXU
  obtain ⟨hb₁c₁, _, he₁f₁, _, hb0, hb1, _, _, hb4, _⟩ := isVWInputBlockAt_iff.mp hvw₁
  obtain ⟨sb0, sb1, _, _, sb4, _, sb6, _, sb8, _, _, _⟩ := hspec
  have hbc_eq : b₁ = 4 * x + 2 ∧ c₁ = 8 * x + 5 :=
    (twoPowPair_eq_twoPowPair_iff hb₁c₁ (by omega : 4 * x + 2 < 8 * x + 5)).mp
      (hb0.symm.trans sb0)
  have hd_eq : d₁ = 16 * x + 10 :=
    Nat.pow_right_injective (by decide : 1 < 2) (hb1.symm.trans sb1)
  have hef_eq : e₁ = s₄ ∧ f₁ = 8 * x + 6 :=
    (twoPowPair_eq_twoPowPair_iff he₁f₁ hs4_lt).mp (hb4.symm.trans sb4)
  have htu_eq : t₁ = t' ∧ u₁ = u' :=
    (twoPowPair_eq_twoPowPair_iff ht₁u₁ ht'u').mp (ha0.symm.trans sb6)
  have hvw_eq : v₁ = v' ∧ w₁ = w' :=
    (twoPowPair_eq_twoPowPair_iff hv₁w₁ hv'w').mp (ha2.symm.trans sb8)
  obtain ⟨rfl, rfl⟩ := hbc_eq
  subst hd_eq
  obtain ⟨rfl, rfl⟩ := hef_eq
  obtain ⟨rfl, rfl⟩ := htu_eq
  obtain ⟨rfl, rfl⟩ := hvw_eq
  obtain ⟨_, hbnd_xu, hV, hW, hXU'⟩ :=
    local_XU_to_VWXU (by omega) hbnd hXU hd₁z hnot_uw hnot_tu
  obtain ⟨hvw', _, _, _, _, _, ha6', ha7', ha8', ha9', ha10', ha11', _⟩ :=
    isXUInputBlockAt_iff.mp hXU'
  obtain ⟨_, _, _, _, ha0', ha1', ha2', ha3', ha4', ha5'⟩ := isVWInputBlockAt_iff.mp hvw'
  refine ⟨hV, ?_, ?_, ?_⟩
  · convert hW using 1
  · rw [XUSpectrumAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ha6', ?_, ha8', ?_, ?_, ?_⟩
    · rw [ha0', he0a, he0b]
    · rw [ha1', he1]
    · rw [ha2', he2]
    · rw [ha3', he3]
    · rw [ha4', he4b]
    · rw [ha5', he5]
    · rw [ha7', he7]
    · rw [ha9', he9]
    · rw [ha10', he10]
    · rw [ha11', he11]
  · convert hbnd_xu using 1

private theorem halfBlockSpectra_step {B k s : ℕ} (hB : 2 ≤ B)
    (hk_bounds : k = 2 * B - 4 ∨ k = 2 * B - 3)
    (hs_ge49 : 49 ≤ s)
    (hspec : HalfBlockSpectra B k s)
    (hvalid : IsValidHalfBlock (2 ^ (B - 1) - 1) s) :
    IsVWInputBlockAt (2 * s - 1)
      (4 * muSeq ((k + 2) + 4)) (4 * muSeq ((k + 2) + 4) + 1)
      (8 * muSeq ((k + 2) + 4) + 2) (2 * muSeq ((k + 2) + 4))
      (4 * muSeq ((k + 2) + 4) + 2) ∧
    (∃ y₀, IsVWInputBlockAt (2 * s - 1 + 6)
      (2 * muSeq ((k + 2) + 4) + 1) (4 * muSeq ((k + 2) + 4) + 3)
      (8 * muSeq ((k + 2) + 4) + 6) y₀ (4 * muSeq ((k + 2) + 4) + 4)) ∧
    (∀ j, 1 ≤ j → j ≤ 2 ^ (B + 1 - 1) - 2 →
      ∃ y_j,
        IsVWInputBlockAt (2 * s - 1 + 12 * j)
          (2 * (muSeq ((k + 2) + 4) + j)) (4 * (muSeq ((k + 2) + 4) + j) + 1)
          (8 * (muSeq ((k + 2) + 4) + j) + 2) (muSeq ((k + 2) + 4) + j)
          (4 * (muSeq ((k + 2) + 4) + j) + 2) ∧
        IsVWInputBlockAt (2 * s - 1 + 12 * j + 6)
          (2 * muSeq ((k + 2) + 4) + 2 * j + 1)
          (4 * muSeq ((k + 2) + 4) + 4 * j + 3)
          (8 * muSeq ((k + 2) + 4) + 8 * j + 6) y_j
          (4 * muSeq ((k + 2) + 4) + 4 * j + 4)) ∧
    (∃ s₄ t' u' v' w',
      XUSpectrumAt (2 * s - 1 + 12 * (2 ^ (B + 1 - 1) - 1))
        (muSeq ((k + 2) + 3) - 1) s₄ t' u' v' w' ∧
      (B + 1 = 2 → (k + 2 = 0 → s₄ = 1 ∧ t' = 4 ∧ u' = 5 ∧ v' = 11 ∧ w' = 23) ∧
        (k + 2 = 1 → s₄ = 3 ∧ t' = 6 ∧ u' = 7 ∧ v' = 15 ∧ w' = 31)) ∧
      (B + 1 = 3 → (k + 2 = 2 → s₄ = 4 ∧ t' = 5 ∧ u' = 23 ∧ v' = 11 ∧ w' = 47) ∧
        (k + 2 = 3 → s₄ = 6 ∧ t' = 7 ∧ u' = 31 ∧ v' = 15 ∧ w' = 63)) ∧
      (B + 1 = 4 → (k + 2 = 4 → s₄ = 5 ∧ t' = 23 ∧ u' = 47 ∧ v' = 11 ∧ w' = 95) ∧
        (k + 2 = 5 → s₄ = 7 ∧ t' = 31 ∧ u' = 63 ∧ v' = 15 ∧ w' = 127)) ∧
      (5 ≤ B + 1 → s₄ = muSeq ((k + 2) + 3) - 1 ∧
        t' = 2 * (muSeq ((k + 2) + 3) - 1) + 1 ∧
        u' = 4 * (muSeq ((k + 2) + 3) - 1) + 3 ∧
        w' = 8 * (muSeq ((k + 2) + 3) - 1) + 7 ∧
        ((k + 2) % 2 = 0 → v' = 11) ∧ ((k + 2) % 2 = 1 → v' = 15))) ∧
    LocalBoundaryAt (2 * (s + 12 * 2 ^ (B - 1)) - 2)
      (8 * muSeq ((k + 1) + 4)) (8 * muSeq ((k + 1) + 4) + 1)
      (16 * muSeq ((k + 1) + 4) + 2) := by
  have hpowB1 : 1 ≤ 2 ^ (B - 1) := Nat.one_le_two_pow
  have hpowB1_ge2 : 2 ≤ 2 ^ (B - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpowB : 2 ^ B = 2 * 2 ^ (B - 1) := two_pow_sub_one_mul hB
  have hmu_k3_pos : 1 ≤ muSeq (k + 3) := by
    rcases hk_bounds with rfl | rfl
    · rw [show 2 * B - 4 + 3 = 2 * (B - 1) + 1 by omega, muSeq_two_mul_add_one (by omega)]
      have := Nat.one_le_two_pow (n := B - 1 - 1); omega
    · rw [show 2 * B - 3 + 3 = 2 * B by omega, muSeq_two_mul (by omega)]
      exact Nat.one_le_two_pow
  rw [isValidHalfBlock_def] at hvalid
  obtain ⟨hbnd_p0, h0_new, hmid_new⟩ :=
    halfBlockSpectra_vw_prefix hB hspec hvalid.1 (2 ^ (B - 1) - 1) le_rfl
  have hbnd_p := hbnd_p0 (by omega : 1 ≤ 2 ^ (B - 1) - 1)
  obtain ⟨hV₀_new, hW₀_new⟩ := h0_new (by omega : 1 ≤ 2 ^ (B - 1) - 1)
  obtain ⟨_, _, _, _, s₄, t', u', v', w', hXU, hB2, hB3, hB4, hB5⟩ := hspec
  obtain ⟨hs4_lt, ht'_lt, hv'_lt⟩ : s₄ < 8 * (muSeq (k + 3) - 1) + 6 ∧ t' < u' ∧ v' < w' := by
    by_cases hB2_eq : B = 2
    · subst hB2_eq; rcases hk_bounds with rfl | rfl
      · obtain ⟨hs4, ht', hu', hv', hw'⟩ := (hB2 rfl).1 rfl; omega
      · obtain ⟨hs4, ht', hu', hv', hw'⟩ := (hB2 rfl).2 rfl; omega
    · by_cases hB3_eq : B = 3
      · subst hB3_eq; rcases hk_bounds with rfl | rfl
        · obtain ⟨hs4, ht', hu', hv', hw'⟩ := (hB3 rfl).1 rfl; omega
        · obtain ⟨hs4, ht', hu', hv', hw'⟩ := (hB3 rfl).2 rfl
          have hmu6 : muSeq 6 = 8 := by simp [muSeq_initial_values]
          rw [show 2 * 3 - 3 + 3 = 6 by omega, hmu6]; omega
      · by_cases hB4_eq : B = 4
        · subst hB4_eq; rcases hk_bounds with rfl | rfl
          · obtain ⟨hs4, ht', hu', hv', hw'⟩ := (hB4 rfl).1 rfl; omega
          · obtain ⟨hs4, ht', hu', hv', hw'⟩ := (hB4 rfl).2 rfl
            have hmu8 : muSeq 8 = 16 := by
              rw [show (8 : ℕ) = 2 * 4 by omega, muSeq_two_mul (by omega)]; decide
            rw [show 2 * 4 - 3 + 3 = 8 by omega, hmu8]; omega
        · obtain ⟨hs4, ht', hu', hw', hv_ev, hv_od⟩ := hB5 (by omega)
          have hv_lt : v' ≤ 15 := by
            rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
            · rw [hv_ev hev]; omega
            · rw [hv_od hodd]
          have hx_ge : 2 ≤ muSeq (k + 3) - 1 := by
            rcases hk_bounds with rfl | rfl
            · rw [show 2 * B - 4 + 3 = 2 * (B - 1) + 1 by omega, muSeq_two_mul_add_one (by omega)]
              have : 8 ≤ 2 ^ (B - 1 - 1) := by
                calc 8 = 2 ^ 3 := rfl
                  _ ≤ 2 ^ (B - 1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            · rw [show 2 * B - 3 + 3 = 2 * B by omega, muSeq_two_mul (by omega)]
              have : 32 ≤ 2 ^ B := by
                calc 32 = 2 ^ 5 := rfl
                  _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
              omega
          omega
  have hmu_add : muSeq ((k + 2) + 4) = 2 * muSeq (k + 4) := by
    rw [show (k + 2) + 4 = (k + 4) + 2 by omega]; exact muSeq_add_two (by omega)
  have hmu_sum : muSeq (k + 4) + 2 ^ (B - 1) = 2 * muSeq (k + 3) := by
    rcases hk_bounds with rfl | rfl
    · rw [muSeq_even_four_add hB, show 2 * B - 4 + 3 = 2 * (B - 1) + 1 by omega,
        muSeq_two_mul_add_one (by omega), show B - 1 - 1 = B - 2 by omega,
        two_pow_sub_one_mul hB]
      have hpow2 : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
        rcases Nat.exists_eq_add_of_le' hB with ⟨r, hr⟩
        rw [hr]; simp [pow_add]; ring
      omega
    · rw [muSeq_odd_four_add hB, show 2 * B - 3 + 3 = 2 * B by omega,
        muSeq_two_mul (by omega), two_pow_sub_one_mul hB]
      omega
  have hmu_k5 : muSeq ((k + 2) + 3) = 2 * muSeq (k + 3) := by
    rw [show (k + 2) + 3 = (k + 3) + 2 by omega]
    exact muSeq_add_two (by omega)
  have hx_step : muSeq ((k + 2) + 3) - 1 = 2 * (muSeq (k + 3) - 1) + 1 := by omega
  have hp_ge61 : 61 ≤ s + 12 * (2 ^ (B - 1) - 1) := by omega
  have hidx_eq : 2 * s - 1 + 12 * (2 ^ B - 1) =
      2 * (s + 12 * (2 ^ (B - 1) - 1)) + 11 := by
    rw [hpowB]; omega
  have hbnd_p_32 :
      LocalBoundaryAt (2 * (s + 12 * (2 ^ (B - 1) - 1)) - 2)
        (8 * (muSeq (k + 3) - 1) + 4) (16 * (muSeq (k + 3) - 1) + 9)
        (32 * (muSeq (k + 3) - 1) + 18) := by
    have h1 : 4 * muSeq (k + 4) + 4 * (2 ^ (B - 1) - 1) = 8 * (muSeq (k + 3) - 1) + 4 := by
      omega
    have h2 : 8 * muSeq (k + 4) + 8 * (2 ^ (B - 1) - 1) + 1 = 16 * (muSeq (k + 3) - 1) + 9 := by
      omega
    have h3 : 16 * muSeq (k + 4) + 16 * (2 ^ (B - 1) - 1) + 2 = 32 * (muSeq (k + 3) - 1) + 18 := by
      omega
    rw [h1, h2, h3] at hbnd_p
    exact hbnd_p
  have hready_p : IsReadyXUBlockAt (s + 12 * (2 ^ (B - 1) - 1)) := hvalid.2.2.2.2
  obtain ⟨hV_last, hW_last, hXU_new, hbnd_xu⟩ :=
    xuSpectrumAt_step hp_ge61 hbnd_p_32 hready_p hXU hs4_lt ht'_lt hv'_lt
  refine ⟨hV₀_new, hW₀_new, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    rw [show B + 1 - 1 = B by omega] at hj2
    by_cases hj_lt : j ≤ 2 * (2 ^ (B - 1) - 1) - 1
    · exact hmid_new j hj1 hj_lt
    · obtain rfl : j = 2 ^ B - 2 := by rw [hpowB] at hj2 ⊢; have := hpowB1_ge2; omega
      refine ⟨s₄, ?_, ?_⟩
      · rw [hmu_add, hpowB]; convert hV_last using 1 <;> omega
      · rw [hmu_add, hpowB]; convert hW_last using 1 <;> omega
  · refine ⟨t', u', w', v', 16 * (muSeq (k + 3) - 1) + 15, ?_,
      fun h ↦ by omega, ?_, ?_, ?_⟩
    · rw [show B + 1 - 1 = B by omega, hidx_eq, hx_step]
      exact hXU_new
    · intro hB3_eq
      obtain ⟨h0, h1⟩ := hB2 (by omega)
      refine ⟨fun hk2 ↦ ?_, fun hk3 ↦ ?_⟩
      · obtain ⟨_, ht', hu', hv', hw'⟩ := h0 (by omega)
        have hmu3 : muSeq 3 = 3 := by simp [muSeq_initial_values]
        rw [show k + 3 = 3 by omega, hmu3]
        exact ⟨ht', hu', hw', hv', by decide⟩
      · obtain ⟨_, ht', hu', hv', hw'⟩ := h1 (by omega)
        have hmu4 : muSeq 4 = 4 := by simp [muSeq_initial_values]
        rw [show k + 3 = 4 by omega, hmu4]
        exact ⟨ht', hu', hw', hv', by decide⟩
    · intro hB4_eq
      obtain ⟨h2, h3⟩ := hB3 (by omega)
      refine ⟨fun hk4 ↦ ?_, fun hk5 ↦ ?_⟩
      · obtain ⟨_, ht', hu', hv', hw'⟩ := h2 (by omega)
        have hmu5 : muSeq 5 = 6 := by simp [muSeq_initial_values]
        rw [show k + 3 = 5 by omega, hmu5]
        exact ⟨ht', hu', hw', hv', by decide⟩
      · obtain ⟨_, ht', hu', hv', hw'⟩ := h3 (by omega)
        have hmu6 : muSeq 6 = 8 := by simp [muSeq_initial_values]
        rw [show k + 3 = 6 by omega, hmu6]
        exact ⟨ht', hu', hw', hv', by decide⟩
    · intro hB5_ge
      by_cases hB4_eq : B = 4
      · obtain ⟨h4, h5⟩ := hB4 hB4_eq
        rcases hk_bounds with hk4 | hk5
        · have hk_val : k = 4 := by omega
          obtain ⟨_, ht', hu', hv', hw'⟩ := h4 hk_val
          have hmu7 : muSeq 7 = 12 := by
            rw [show (7 : ℕ) = 2 * 3 + 1 by omega, muSeq_two_mul_add_one (by omega)]
            decide
          have hmu9 : muSeq 9 = 24 := by
            rw [show (9 : ℕ) = 2 * 4 + 1 by omega, muSeq_two_mul_add_one (by omega)]
            decide
          rw [show k + 3 = 7 by omega, show k + 2 + 3 = 9 by omega, hmu7, hmu9]
          refine ⟨?_, ?_, ?_, ?_, fun _ ↦ hv', fun h ↦ by omega⟩ <;> omega
        · have hk_val : k = 5 := by omega
          obtain ⟨_, ht', hu', hv', hw'⟩ := h5 hk_val
          have hmu8 : muSeq 8 = 16 := by
            rw [show (8 : ℕ) = 2 * 4 by omega, muSeq_two_mul (by omega)]
            decide
          have hmu10 : muSeq 10 = 32 := by
            rw [show (10 : ℕ) = 2 * 5 by omega, muSeq_two_mul (by omega)]
            decide
          rw [show k + 3 = 8 by omega, show k + 2 + 3 = 10 by omega, hmu8, hmu10]
          refine ⟨?_, ?_, ?_, ?_, fun h ↦ by omega, fun _ ↦ hv'⟩ <;> omega
      · obtain ⟨_, ht', hu', hw', hv_even, hv_odd⟩ := hB5 (by omega)
        rw [hx_step, ht', hu', hw']
        exact ⟨by omega, by omega, by omega, by omega,
          fun hev ↦ hv_even (by omega), fun hodd ↦ hv_odd (by omega)⟩
  · have hmu_next : muSeq ((k + 1) + 4) = 2 * muSeq (k + 3) := by
      rw [show (k + 1) + 4 = (k + 3) + 2 by omega]
      exact muSeq_add_two (by omega)
    have hidx_bnd : 2 * (s + 12 * 2 ^ (B - 1)) - 2 =
        2 * (s + 12 * (2 ^ (B - 1) - 1)) + 22 := by
      have := hpowB1_ge2; omega
    have hb_bnd : 8 * muSeq ((k + 1) + 4) + 1 = 16 * (muSeq (k + 3) - 1) + 17 := by
      rw [hmu_next]; omega
    have ha_bnd : 8 * muSeq ((k + 1) + 4) = 16 * (muSeq (k + 3) - 1) + 16 := by
      rw [hmu_next]; omega
    have hc_bnd : 16 * muSeq ((k + 1) + 4) + 2 = 32 * (muSeq (k + 3) - 1) + 34 := by
      rw [hmu_next]; omega
    rw [hidx_bnd, hb_bnd, ha_bnd, hc_bnd]
    exact hbnd_xu

private theorem halfBlockSpectra_cast {B k₁ k₂ s₁ s₂ : ℕ} (hk : k₁ = k₂) (hs : s₁ = s₂)
    (h : HalfBlockSpectra B k₁ s₁) : HalfBlockSpectra B k₂ s₂ := by
  subst hk hs; exact h

private theorem localBoundaryAt_cast {p₁ p₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (hp : p₁ = p₂) (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (h : LocalBoundaryAt p₁ a₁ b₁ c₁) : LocalBoundaryAt p₂ a₂ b₂ c₂ := by
  subst hp ha hb hc; exact h

/-- Left half of the inductive step `BlockSpectra B → BlockSpectra (B + 1)`. -/
private theorem blockSpectra_step_left {B : ℕ} (hB2 : 2 ≤ B) (ih : BlockSpectra B) :
    HalfBlockSpectra (B + 1) (2 * (B + 1) - 4) (blockRStart (B + 1)) := by
  rw [blockSpectra_def] at ih
  obtain ⟨hL, hR⟩ := ih
  have hv := isValidRBlock hB2
  rw [isValidRBlock_def] at hv
  obtain ⟨hvL, hvR⟩ := hv
  have hpow : 1 ≤ 2 ^ (B - 1) := Nat.one_le_two_pow
  have hpowB : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hpow' : 2 ^ B = 2 * 2 ^ (B - 1) := two_pow_sub_one_mul hB2
  have hs_ge49 : 49 ≤ blockRStart B := by
    rw [blockRStart_def, muSeq_two_mul (by omega)]
    have : 4 ≤ 2 ^ B := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hs_step : 2 * blockRStart B - 1 = blockRStart (B + 1) := by
    rw [blockRStart_def, blockRStart_def, muSeq_two_mul (by omega), muSeq_two_mul (by omega),
      pow_succ', hpow']
    omega
  obtain ⟨hV_L, hW_L, hmid_L, hXU_L, _⟩ :=
    halfBlockSpectra_step hB2 (Or.inl rfl) hs_ge49 hL hvL
  obtain ⟨_, _, _, _, hbnd_L_new⟩ :=
    halfBlockSpectra_step hB2 (Or.inr rfl) (by omega) hR hvR
  have hbnd_L_raw : LocalBoundaryAt (2 * (2 * blockRStart B - 1) - 2)
      (8 * muSeq (((2 * B - 4) + 2) + 4)) (8 * muSeq (((2 * B - 4) + 2) + 4) + 1)
      (16 * muSeq (((2 * B - 4) + 2) + 4) + 2) :=
    localBoundaryAt_cast
      (by have : blockRStart B + 12 * 2 ^ (B - 1) + 12 * 2 ^ (B - 1) =
            blockRStart (B + 1) := by
            rw [blockRStart_def, blockRStart_def, muSeq_two_mul (by omega),
              muSeq_two_mul (by omega), pow_succ', hpow']; ring
          rw [this, hs_step])
      (by congr 2; omega) (by congr 3; omega) (by congr 3; omega) hbnd_L_new
  have hL_raw : HalfBlockSpectra (B + 1) ((2 * B - 4) + 2) (2 * blockRStart B - 1) :=
    ⟨hbnd_L_raw, hV_L, hW_L, hmid_L, hXU_L⟩
  exact halfBlockSpectra_cast (by omega) hs_step hL_raw

/-- Right half of the inductive step `BlockSpectra B → BlockSpectra (B + 1)`. -/
private theorem blockSpectra_step_right {B : ℕ} (hB2 : 2 ≤ B) (ih : BlockSpectra B)
    (hL_new : HalfBlockSpectra (B + 1) (2 * (B + 1) - 4) (blockRStart (B + 1))) :
    HalfBlockSpectra (B + 1) (2 * (B + 1) - 3)
      (blockRStart (B + 1) + 12 * 2 ^ (B + 1 - 1)) := by
  rw [blockSpectra_def] at ih
  obtain ⟨_, hR⟩ := ih
  have hv := isValidRBlock hB2
  have hv_next := isValidRBlock (k := B + 1) (by omega)
  rw [isValidRBlock_def] at hv hv_next
  obtain ⟨_, hvR⟩ := hv
  obtain ⟨hvL_n, _⟩ := hv_next
  have hpow : 1 ≤ 2 ^ (B - 1) := Nat.one_le_two_pow
  have hpowB : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hpow' : 2 ^ B = 2 * 2 ^ (B - 1) := two_pow_sub_one_mul hB2
  have hs_ge49 : 49 ≤ blockRStart B := by
    rw [blockRStart_def, muSeq_two_mul (by omega)]
    have : 4 ≤ 2 ^ B := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hs_step : 2 * blockRStart B - 1 = blockRStart (B + 1) := by
    rw [blockRStart_def, blockRStart_def, muSeq_two_mul (by omega), muSeq_two_mul (by omega),
      pow_succ', hpow']
    omega
  have hs2_step : 2 * (blockRStart B + 12 * 2 ^ (B - 1)) - 1 =
      blockRStart (B + 1) + 12 * 2 ^ (B + 1 - 1) := by
    have hlin : ∀ a b : ℕ, 1 ≤ a → 2 * (a + 12 * b) - 1 = (2 * a - 1) + 12 * (2 * b) :=
      fun a b ha ↦ by omega
    rw [show B + 1 - 1 = B by omega, hlin _ _ (by omega), hs_step, ← hpow']
  obtain ⟨hV_R, hW_R, hmid_R, hXU_R, _⟩ :=
    halfBlockSpectra_step hB2 (Or.inr rfl) (by omega) hR hvR
  obtain ⟨_, _, _, _, hbnd_R_new⟩ :=
    halfBlockSpectra_step (by omega : 2 ≤ B + 1) (Or.inl rfl)
      (by rw [← hs_step]; omega) hL_new hvL_n
  have hbnd_R_raw : LocalBoundaryAt
      (2 * (2 * (blockRStart B + 12 * 2 ^ (B - 1)) - 1) - 2)
      (8 * muSeq (((2 * B - 3) + 2) + 4)) (8 * muSeq (((2 * B - 3) + 2) + 4) + 1)
      (16 * muSeq (((2 * B - 3) + 2) + 4) + 2) :=
    localBoundaryAt_cast
      (by rw [← hs2_step])
      (by congr 2; omega) (by congr 3; omega) (by congr 3; omega) hbnd_R_new
  have hR_raw : HalfBlockSpectra (B + 1) ((2 * B - 3) + 2)
      (2 * (blockRStart B + 12 * 2 ^ (B - 1)) - 1) :=
    ⟨hbnd_R_raw, hV_R, hW_R, hmid_R, hXU_R⟩
  exact halfBlockSpectra_cast (by omega) hs2_step hR_raw

/-- Inductive step advancing `BlockSpectra B` (`B ≥ 2`) to `BlockSpectra (B + 1)`. -/
private theorem blockSpectra_step {B : ℕ} (hB2 : 2 ≤ B) (ih : BlockSpectra B) :
    BlockSpectra (B + 1) :=
  have hL := blockSpectra_step_left hB2 ih
  blockSpectra_def.mpr ⟨hL, blockSpectra_step_right hB2 ih hL⟩

/-- Every block `R(B)` (`B ≥ 2`) satisfies the full inductive spectral invariant
`BlockSpectra B`. -/
theorem blockSpectra {B : ℕ} (hB : 2 ≤ B) : BlockSpectra B :=
  Nat.le_induction blockSpectra_two (fun _ hB' ih ↦ blockSpectra_step hB' ih) B hB

end Papers.arxiv_2209_04108.BinaryTwoUp

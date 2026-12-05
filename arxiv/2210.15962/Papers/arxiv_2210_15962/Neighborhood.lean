module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borko Bošković, Jana Herzog, Janez Brest,
   "Parallel Self-Avoiding Walks for a Low-Autocorrelation Binary Sequences Problem",
   arXiv:2210.15962, https://arxiv.org/abs/2210.15962, DOI:
   https://doi.org/10.1016/j.jocs.2024.102260. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import PaperLib.InformationTheory.Coding.AperiodicAutocorrelation
public import Papers.arxiv_2210_15962.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fast Incremental Neighborhood Evaluation and Sidelobe Updates (`arXiv:2210.15962`, Section 3)

This module formalizes the exact incremental autocorrelation and energy-delta update mechanism
used by `CalculateNeighborhoodDelta` and `UpdateData` inside Algorithm 2 (,
`main.tex:335-343`, `main.tex:371-375`):

* **Single-coordinate flip delta (`singleFlipDelta`)**: flipping spin `r` of any sequence
  `S : Fin L → ℤ` shifts `C_k(S)` by at most two terms (`r` with `r + k`, and `r - k` with `r`).
* **Skew-symmetric coordinate flip (`skewFlipAutocorrDelta`)**: flipping coordinate `p : Fin D`
  in the half-sequence flips the center spin (`p = D - 1`) or the symmetric pair `(p, 2D - 2 - p)`
  (`p < D - 1`), shifting each lag `C_k` in `O(1)` operations (and vanishing on all odd lags).
* **Incremental sidelobe and energy updates (`updatedSidelobeArray`, `neighborhoodEnergyDelta`)**:
  exact correctness proofs showing that updating `C_step` and `E_step + Δ_step(p)` in `O(L)` time
  matches direct recomputation of `sidelobeArray` and `sidelobeEnergy` on
  `skewOfBool (flipBit h p)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_15962

open CodingTheory

/-! ### 1. Single-Coordinate Spin Flip and Autocorrelation Delta -/

/-- Flip the sign of a single coordinate `r : Fin L` in an integer sequence `S : Fin L → ℤ`. -/
def flipAt {L : ℕ} (S : Fin L → ℤ) (r : Fin L) : Fin L → ℤ :=
  Function.update S r (-S r)

@[simp]
theorem flipAt_self {L : ℕ} (S : Fin L → ℤ) (r : Fin L) :
    flipAt S r r = -S r := by
  simp [flipAt]

@[simp]
theorem flipAt_ne {L : ℕ} (S : Fin L → ℤ) {r j : Fin L} (hjr : j ≠ r) :
    flipAt S r j = S j := by
  simp [flipAt, hjr]

/-- Exact change `C_k(flipAt S r) - C_k(S)` at lag `k ≥ 1` caused by negating coordinate `r`. -/
def singleFlipDelta {L : ℕ} (S : Fin L → ℤ) (r : Fin L) (k : ℕ) : ℤ :=
  (if hk : r.1 + k < L then -2 * (S r * S ⟨r.1 + k, hk⟩) else 0) +
  (if hk : k ≤ r.1 then -2 * (S ⟨r.1 - k, by omega⟩ * S r) else 0)

/-- Exact single-coordinate autocorrelation update: for every lag `k ≥ 1`,
`C_k(flipAt S r) = C_k(S) + singleFlipDelta S r k`. -/
theorem aperiodicAutocorr_flipAt {L : ℕ} (S : Fin L → ℤ) (r : Fin L) {k : ℕ} (hk : 1 ≤ k) :
    aperiodicAutocorr (flipAt S r) k = aperiodicAutocorr S k + singleFlipDelta S r k := by
  rw [aperiodicAutocorr_apply, aperiodicAutocorr_apply]
  suffices hdiff :
      ∑ j : Fin (L - k),
        (flipAt S r ⟨j.1, by omega⟩ * flipAt S r ⟨j.1 + k, by omega⟩ -
          S ⟨j.1, by omega⟩ * S ⟨j.1 + k, by omega⟩) =
        singleFlipDelta S r k by
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hterm : ∀ j : Fin (L - k),
      flipAt S r ⟨j.1, by omega⟩ * flipAt S r ⟨j.1 + k, by omega⟩ -
        S ⟨j.1, by omega⟩ * S ⟨j.1 + k, by omega⟩ =
      (if hj : j.1 = r.1 then -2 * (S r * S ⟨r.1 + k, by omega⟩) else 0) +
      (if hj : j.1 + k = r.1 then -2 * (S ⟨r.1 - k, by omega⟩ * S r) else 0) := by
    intro j
    by_cases hj1 : j.1 = r.1
    · have hj2 : j.1 + k ≠ r.1 := by omega
      have hj2' : r.1 + k ≠ r.1 := by omega
      have hidx1 : (⟨j.1, by omega⟩ : Fin L) = r := Fin.ext hj1
      have hidx2 : (⟨j.1 + k, by omega⟩ : Fin L) ≠ r := fun h ↦ hj2 (congrArg Fin.val h)
      have hidx3 : (⟨j.1 + k, by omega⟩ : Fin L) = ⟨r.1 + k, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hidx1, flipAt_self, flipAt_ne S hidx2, hidx3]
      simp only [hj1, hj2', ↓reduceDIte, add_zero]
      ring
    · by_cases hj2 : j.1 + k = r.1
      · have hidx1 : (⟨j.1, by omega⟩ : Fin L) ≠ r := fun h ↦ hj1 (congrArg Fin.val h)
        have hidx2 : (⟨j.1 + k, by omega⟩ : Fin L) = r := Fin.ext hj2
        have hidx3 : (⟨j.1, by omega⟩ : Fin L) = ⟨r.1 - k, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [flipAt_ne S hidx1, hidx2, flipAt_self, hidx3]
        simp only [hj1, hj2, ↓reduceDIte, zero_add]
        ring
      · have hidx1 : (⟨j.1, by omega⟩ : Fin L) ≠ r := fun h ↦ hj1 (congrArg Fin.val h)
        have hidx2 : (⟨j.1 + k, by omega⟩ : Fin L) ≠ r := fun h ↦ hj2 (congrArg Fin.val h)
        rw [flipAt_ne S hidx1, flipAt_ne S hidx2]
        simp [hj1, hj2]
  have hsum1 :
      ∑ j : Fin (L - k), (if hj : j.1 = r.1 then -2 * (S r * S ⟨r.1 + k, by omega⟩) else 0) =
        if h : r.1 + k < L then -2 * (S r * S ⟨r.1 + k, h⟩) else 0 := by
    split_ifs with h
    · let r0 : Fin (L - k) := ⟨r.1, by omega⟩
      rw [Finset.sum_eq_single r0]
      · simp [r0]
      · intro j _ hne
        have hval : j.1 ≠ r.1 := fun heq ↦ hne (Fin.ext heq)
        simp [hval]
      · intro hnot
        exact (hnot (Finset.mem_univ r0)).elim
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.1 ≠ r.1 := by omega
      simp [hne]
  have hsum2 :
      ∑ j : Fin (L - k), (if hj : j.1 + k = r.1 then -2 * (S ⟨r.1 - k, by omega⟩ * S r) else 0) =
        if h : k ≤ r.1 then -2 * (S ⟨r.1 - k, by omega⟩ * S r) else 0 := by
    split_ifs with h
    · let r0 : Fin (L - k) := ⟨r.1 - k, by omega⟩
      rw [Finset.sum_eq_single r0]
      · have heq : r0.1 + k = r.1 := by dsimp [r0]; omega
        simp [heq]
      · intro j _ hne
        have hval : j.1 + k ≠ r.1 := fun heq ↦ hne (Fin.ext (by dsimp [r0]; omega))
        simp [hval]
      · intro hnot
        exact (hnot (Finset.mem_univ r0)).elim
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.1 + k ≠ r.1 := by omega
      simp [hne]
  calc
    ∑ j : Fin (L - k),
        (flipAt S r ⟨j.1, by omega⟩ * flipAt S r ⟨j.1 + k, by omega⟩ -
          S ⟨j.1, by omega⟩ * S ⟨j.1 + k, by omega⟩)
      = ∑ j : Fin (L - k),
          ((if hj : j.1 = r.1 then -2 * (S r * S ⟨r.1 + k, by omega⟩) else 0) +
           (if hj : j.1 + k = r.1 then -2 * (S ⟨r.1 - k, by omega⟩ * S r) else 0)) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (∑ j : Fin (L - k), (if hj : j.1 = r.1 then -2 * (S r * S ⟨r.1 + k, by omega⟩) else 0)) +
        (∑ j : Fin (L - k),
          (if hj : j.1 + k = r.1 then -2 * (S ⟨r.1 - k, by omega⟩ * S r) else 0)) :=
        Finset.sum_add_distrib
    _ = singleFlipDelta S r k := by
        rw [hsum1, hsum2, singleFlipDelta]

/-! ### 2. Skew-Symmetric Coordinate Flip Decomposition -/

/-- Flipping the center coordinate `p = D - 1` of a skew-symmetric half-sequence flips only
the center spin `D - 1` in the full sequence of length `2 * D - 1`. -/
theorem skewOfBool_flipBit_center {D : ℕ} (h : Fin D → Bool) (p : Fin D) (hp : p.1 = D - 1) :
    skewOfBool (flipBit h p) = flipAt (skewOfBool h) ⟨p.1, by omega⟩ := by
  ext j
  by_cases hj : j.1 < D
  · rw [skewOfBool_lt _ hj]
    by_cases hjp : j.1 = p.1
    · have hidx : j = ⟨p.1, by omega⟩ := Fin.ext hjp
      have hidxD : (⟨j.1, hj⟩ : Fin D) = p := Fin.ext hjp
      rw [hidxD, flipBit_self, boolToSign_not, hidx, flipAt_self,
        skewOfBool_lt h (k := ⟨p.1, by omega⟩) p.2]
    · have hne : j ≠ ⟨p.1, by omega⟩ := fun heq ↦ hjp (congrArg Fin.val heq)
      have hneD : (⟨j.1, hj⟩ : Fin D) ≠ p := fun heq ↦ hjp (congrArg Fin.val heq)
      rw [flipAt_ne _ hne, flipBit_ne _ hneD, skewOfBool_lt h hj]
  · have hge : D ≤ j.1 := by omega
    have hne : j ≠ ⟨p.1, by omega⟩ := fun heq ↦ by
      have : j.1 = p.1 := congrArg Fin.val heq
      omega
    have hneD : (⟨2 * D - 2 - j.1, by omega⟩ : Fin D) ≠ p := fun heq ↦ by
      have : 2 * D - 2 - j.1 = p.1 := congrArg Fin.val heq
      omega
    rw [skewOfBool_ge _ hge, flipAt_ne _ hne, skewOfBool_ge h hge, flipBit_ne _ hneD]

/-- Flipping an off-center coordinate `p < D - 1` of a skew-symmetric half-sequence flips
exactly the mirror pair `(p, 2 * D - 2 - p)` in the full sequence of length `2 * D - 1`. -/
theorem skewOfBool_flipBit_offCenter {D : ℕ} (h : Fin D → Bool) (p : Fin D) (hp : p.1 ≠ D - 1) :
    skewOfBool (flipBit h p) =
      flipAt (flipAt (skewOfBool h) ⟨p.1, by omega⟩) ⟨2 * D - 2 - p.1, by omega⟩ := by
  ext j
  let r₁ : Fin (2 * D - 1) := ⟨p.1, by omega⟩
  let r₂ : Fin (2 * D - 1) := ⟨2 * D - 2 - p.1, by omega⟩
  have hr12 : r₁ ≠ r₂ := fun heq ↦ by
    have : p.1 = 2 * D - 2 - p.1 := congrArg Fin.val heq
    omega
  by_cases hj : j.1 < D
  · have hjr2 : j ≠ r₂ := fun heq ↦ by
      have : j.1 = 2 * D - 2 - p.1 := congrArg Fin.val heq
      omega
    rw [skewOfBool_lt _ hj, flipAt_ne _ hjr2]
    by_cases hjp : j.1 = p.1
    · have hjr1 : j = r₁ := Fin.ext hjp
      have hidxD : (⟨j.1, hj⟩ : Fin D) = p := Fin.ext hjp
      rw [hidxD, flipBit_self, boolToSign_not, hjr1, flipAt_self,
        skewOfBool_lt h (k := r₁) p.2]
    · have hjr1 : j ≠ r₁ := fun heq ↦ hjp (congrArg Fin.val heq)
      have hneD : (⟨j.1, hj⟩ : Fin D) ≠ p := fun heq ↦ hjp (congrArg Fin.val heq)
      rw [flipAt_ne _ hjr1, flipBit_ne _ hneD, skewOfBool_lt h hj]
  · have hge : D ≤ j.1 := by omega
    have hjr1 : j ≠ r₁ := fun heq ↦ by
      have : j.1 = p.1 := congrArg Fin.val heq
      omega
    rw [skewOfBool_ge _ hge]
    by_cases hjq : j.1 = 2 * D - 2 - p.1
    · have hjr2 : j = r₂ := Fin.ext hjq
      have hidxD : (⟨2 * D - 2 - j.1, by omega⟩ : Fin D) = p := Fin.ext (by dsimp; omega)
      have hpow : j.1 + 1 - D = r₂.1 + 1 - D := by dsimp [r₂]; omega
      rw [hidxD, hpow, flipBit_self, boolToSign_not, hjr2, flipAt_self, flipAt_ne _ hr12.symm,
        skewOfBool_ge h (k := r₂) (by dsimp [r₂]; omega)]
      have hidxD2 : (⟨2 * D - 2 - r₂.1, by omega⟩ : Fin D) = p := Fin.ext (by dsimp [r₂]; omega)
      rw [hidxD2]
      ring
    · have hjr2 : j ≠ r₂ := fun heq ↦ hjq (congrArg Fin.val heq)
      have hneD : (⟨2 * D - 2 - j.1, by omega⟩ : Fin D) ≠ p := fun heq ↦ by
        have : 2 * D - 2 - j.1 = p.1 := congrArg Fin.val heq
        omega
      rw [flipAt_ne _ hjr2, flipAt_ne _ hjr1, skewOfBool_ge h hge, flipBit_ne _ hneD]

/-! ### 3. Incremental Autocorrelation, Sidelobe Array, and Energy Delta Updates -/

/-- Exact change `C_k(skewOfBool (flipBit h p)) - C_k(skewOfBool h)` at lag `k ≥ 1`, computable
in `O(1)` spin lookups per lag. -/
def skewFlipAutocorrDelta {D : ℕ} (h : Fin D → Bool) (p : Fin D) (k : ℕ) : ℤ :=
  let S := skewOfBool h
  if p.1 = D - 1 then
    singleFlipDelta S ⟨p.1, by omega⟩ k
  else
    let r₁ : Fin (2 * D - 1) := ⟨p.1, by omega⟩
    let r₂ : Fin (2 * D - 1) := ⟨2 * D - 2 - p.1, by omega⟩
    singleFlipDelta S r₁ k + singleFlipDelta (flipAt S r₁) r₂ k

/-- Exact incremental autocorrelation update for any skew-symmetric coordinate flip `p : Fin D`
and any lag `k ≥ 1`. -/
theorem aperiodicAutocorr_skewOfBool_flipBit {D : ℕ} (h : Fin D → Bool) (p : Fin D) {k : ℕ}
    (hk : 1 ≤ k) :
    aperiodicAutocorr (skewOfBool (flipBit h p)) k =
      aperiodicAutocorr (skewOfBool h) k + skewFlipAutocorrDelta h p k := by
  by_cases hp : p.1 = D - 1
  · rw [skewOfBool_flipBit_center h p hp, aperiodicAutocorr_flipAt _ _ hk]
    simp [skewFlipAutocorrDelta, hp]
  · rw [skewOfBool_flipBit_offCenter h p hp, aperiodicAutocorr_flipAt _ _ hk,
      aperiodicAutocorr_flipAt _ _ hk]
    simp only [skewFlipAutocorrDelta, hp, ↓reduceIte]
    ring

/-- Uncoupled closed form of `skewFlipAutocorrDelta` for an off-center flip `p < D - 1`:
it equals the sum of the two independent single-flip deltas at `p` and `2D - 2 - p`, plus the
interaction correction `+4 · S_p · S_{2D - 2 - p}` solely at the mirror lag `k = 2D - 2 - 2p`. -/
theorem skewFlipAutocorrDelta_offCenter_closed_form {D : ℕ} (h : Fin D → Bool) (p : Fin D)
    (hp : p.1 ≠ D - 1) {k : ℕ} (hk : 1 ≤ k) :
    let S := skewOfBool h
    let r₁ : Fin (2 * D - 1) := ⟨p.1, by omega⟩
    let r₂ : Fin (2 * D - 1) := ⟨2 * D - 2 - p.1, by omega⟩
    skewFlipAutocorrDelta h p k =
      singleFlipDelta S r₁ k + singleFlipDelta S r₂ k +
        if k = 2 * D - 2 - 2 * p.1 then 4 * (S r₁ * S r₂) else 0 := by
  intro S r₁ r₂
  have hr12 : r₂ ≠ r₁ := fun heq ↦ by
    have : 2 * D - 2 - p.1 = p.1 := congrArg Fin.val heq
    omega
  simp only [skewFlipAutocorrDelta, hp, ↓reduceIte]
  suffices hsec :
      singleFlipDelta (flipAt S r₁) r₂ k =
        singleFlipDelta S r₂ k + if k = 2 * D - 2 - 2 * p.1 then 4 * (S r₁ * S r₂) else 0 by
    linarith
  rw [singleFlipDelta, singleFlipDelta, flipAt_ne S hr12]
  have hplus : ∀ hlt : r₂.1 + k < 2 * D - 1,
      flipAt S r₁ ⟨r₂.1 + k, hlt⟩ = S ⟨r₂.1 + k, hlt⟩ := by
    intro hlt
    refine flipAt_ne S fun heq ↦ ?_
    have : r₂.1 + k = p.1 := congrArg Fin.val heq
    dsimp [r₂] at this
    omega
  have hfirst :
      (if hlt : r₂.1 + k < 2 * D - 1 then
          -2 * (S r₂ * flipAt S r₁ ⟨r₂.1 + k, hlt⟩) else 0) =
      (if hlt : r₂.1 + k < 2 * D - 1 then
          -2 * (S r₂ * S ⟨r₂.1 + k, hlt⟩) else 0) := by
    split_ifs with hlt
    · rw [hplus hlt]
    · rfl
  rw [hfirst]
  by_cases hle : k ≤ r₂.1
  · simp only [hle, ↓reduceDIte]
    by_cases hmirror : k = 2 * D - 2 - 2 * p.1
    · have hidx : (⟨r₂.1 - k, by omega⟩ : Fin (2 * D - 1)) = r₁ := by
        apply Fin.ext; dsimp [r₁, r₂]; omega
      rw [hidx, flipAt_self]
      simp only [hmirror, ↓reduceIte]
      ring
    · have hne : (⟨r₂.1 - k, by omega⟩ : Fin (2 * D - 1)) ≠ r₁ := fun heq ↦ by
        have : r₂.1 - k = p.1 := congrArg Fin.val heq
        dsimp [r₂] at this
        omega
      rw [flipAt_ne S hne]
      simp [hmirror]
  · have hmirror : k ≠ 2 * D - 2 - 2 * p.1 := by
      dsimp [r₂] at hle
      omega
    simp [hle, hmirror]

/-- All odd-lag autocorrelation deltas vanish identically under skew-symmetric flips. -/
theorem skewFlipAutocorrDelta_eq_zero_of_odd {D : ℕ} (h : Fin D → Bool) (p : Fin D) {k : ℕ}
    (hk : Odd k) : skewFlipAutocorrDelta h p k = 0 := by
  have hD : 1 ≤ D := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 p)
  have hk1 : 1 ≤ k := by rcases hk with ⟨m, rfl⟩; omega
  have h1 := aperiodicAutocorr_skewOfBool_flipBit h p hk1
  have hz1 := (isSkewSymmetricSeq_skewOfBool hD h).aperiodicAutocorr_eq_zero_of_odd hk
  have hz2 := (isSkewSymmetricSeq_skewOfBool hD (flipBit h p)).aperiodicAutocorr_eq_zero_of_odd hk
  linarith

/-- Incremental sidelobe array update (`UpdateData` for `C_{step+1}` in Algorithm 2,
`main.tex:342`, `main.tex:374-375`): updates each sidelobe slot `j < L - 1` by adding
`skewFlipAutocorrDelta h p (L - 1 - j)` and keeps the mainlobe slot `j = L - 1` unchanged. -/
def updatedSidelobeArray {D : ℕ} (C : Fin (2 * D - 1) → ℤ) (h : Fin D → Bool) (p : Fin D) :
    Fin (2 * D - 1) → ℤ :=
  fun j ↦
    if j.1 + 1 < 2 * D - 1 then
      C j + skewFlipAutocorrDelta h p (2 * D - 2 - j.1)
    else
      C j

/-- Correctness of `UpdateData` for the sidelobe array (`main.tex:374-375`):
updating `sidelobeArray (skewOfBool h)` incrementally equals
`sidelobeArray (skewOfBool (flipBit h p))` at every index (both sidelobes and mainlobe). -/
theorem updatedSidelobeArray_eq {D : ℕ} (h : Fin D → Bool) (p : Fin D) :
    updatedSidelobeArray (sidelobeArray (skewOfBool h)) h p =
      sidelobeArray (skewOfBool (flipBit h p)) := by
  ext j
  rw [updatedSidelobeArray, sidelobeArray_apply, sidelobeArray_apply]
  have hsub : 2 * D - 1 - 1 - j.1 = 2 * D - 2 - j.1 := by omega
  rw [hsub]
  by_cases hj : j.1 + 1 < 2 * D - 1
  · simp only [hj, ↓reduceIte]
    have hk : 1 ≤ 2 * D - 2 - j.1 := by omega
    exact (aperiodicAutocorr_skewOfBool_flipBit h p hk).symm
  · simp only [hj, ↓reduceIte]
    have hk0 : 2 * D - 2 - j.1 = 0 := by omega
    rw [hk0, aperiodicAutocorr_zero_of_isBinarySeq (isBinarySeq_skewOfBool h),
      aperiodicAutocorr_zero_of_isBinarySeq (isBinarySeq_skewOfBool (flipBit h p))]

/-- Incremental energy difference `Δ(C, h, p) = E(S') - E(S)` computed in `O(L)` arithmetic from
the current sidelobe array `C` and half-sequence `h` (`CalculateNeighborhoodDelta` in Algorithm 2,
`main.tex:340`, `main.tex:371`). -/
def neighborhoodEnergyDelta {D : ℕ} (C : Fin (2 * D - 1) → ℤ) (h : Fin D → Bool) (p : Fin D) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * D - 1) ↦ j.1 + 1 < 2 * D - 1),
    let δ := skewFlipAutocorrDelta h p (2 * D - 2 - j.1)
    δ * (2 * C j + δ)

/-- Exact energy difference identity for `UpdateData` and `CalculateNeighborhoodDelta`
(`main.tex:371-375`): for any sidelobe array `C`,
`sidelobeEnergyFromArray (updatedSidelobeArray C h p) =
  sidelobeEnergyFromArray C + neighborhoodEnergyDelta C h p`. -/
theorem sidelobeEnergyFromArray_updated {D : ℕ} (C : Fin (2 * D - 1) → ℤ) (h : Fin D → Bool)
    (p : Fin D) :
    sidelobeEnergyFromArray (updatedSidelobeArray C h p) =
      sidelobeEnergyFromArray C + neighborhoodEnergyDelta C h p := by
  rw [sidelobeEnergyFromArray_eq, sidelobeEnergyFromArray_eq, neighborhoodEnergyDelta,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j.1 + 1 < 2 * D - 1 := (Finset.mem_filter.mp hj).2
  simp only [updatedSidelobeArray, hlt, ↓reduceIte]
  ring

/-- Main theorem for `CalculateNeighborhoodDelta` (`main.tex:340, 371`):
for every skew-symmetric binary sequence `S = skewOfBool h` and every neighbor coordinate `p`,
the neighbor's sidelobe energy equals
`E(S) + neighborhoodEnergyDelta (sidelobeArray S) h p`. -/
theorem sidelobeEnergy_skewOfBool_flipBit {D : ℕ} (h : Fin D → Bool) (p : Fin D) :
    sidelobeEnergy (skewOfBool (flipBit h p)) =
      sidelobeEnergy (skewOfBool h) +
        neighborhoodEnergyDelta (sidelobeArray (skewOfBool h)) h p := by
  rw [← sidelobeEnergyFromArray_sidelobeArray (skewOfBool (flipBit h p)),
    ← updatedSidelobeArray_eq h p, sidelobeEnergyFromArray_updated,
    sidelobeEnergyFromArray_sidelobeArray]

/-! ### 4. Concrete Non-Degenerate Witnesses (`L = 5` Barker) -/

/-- Non-degenerate witness on the length-5 skew-symmetric Barker sequence
(`h = ![false, false, false]`, producing `(1, 1, 1, -1, 1)` of energy `2`): flipping coordinate `1`
gives `seqRev barkerFiveSeq` (delta `0`, energy `2`), while flipping coordinate `0` or center
coordinate `2` gives delta `+8` (energy `10`), matching `neighborhoodEnergyDelta` identically. -/
theorem neighborhoodEnergyDelta_barker5_witness :
    let h : Fin 3 → Bool := ![false, false, false]
    sidelobeEnergy (skewOfBool h) = 2 ∧
    neighborhoodEnergyDelta (sidelobeArray (skewOfBool h)) h 1 = 0 ∧
    sidelobeEnergy (skewOfBool (flipBit h 1)) = 2 ∧
    neighborhoodEnergyDelta (sidelobeArray (skewOfBool h)) h 2 = 8 ∧
    sidelobeEnergy (skewOfBool (flipBit h 2)) = 10 := by
  intro h
  have hS : skewOfBool h = barkerFiveSeq := by
    ext k
    rw [barkerFiveSeq_def]
    fin_cases k <;> simp [h, skewOfBool_lt, skewOfBool_ge]
  have hE : sidelobeEnergy (skewOfBool h) = 2 := by
    rw [hS, sidelobeEnergy_barkerFiveSeq]
  have hE1 : sidelobeEnergy (skewOfBool (flipBit h 1)) = 2 := by
    have hrev : skewOfBool (flipBit h 1) = seqRev barkerFiveSeq := by
      ext k
      rw [seqRev_apply, barkerFiveSeq_def]
      fin_cases k <;> simp [h, skewOfBool_lt, skewOfBool_ge]
    rw [hrev, sidelobeEnergy_seqRev, sidelobeEnergy_barkerFiveSeq]
  have hE2 : sidelobeEnergy (skewOfBool (flipBit h 2)) = 10 := by
    rw [sidelobeEnergy_eq_sum_even_lags (isSkewSymmetricSeq_skewOfBool (by decide) _)]
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hIco, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hc2 : aperiodicAutocorr (skewOfBool (flipBit h 2)) 2 = -3 := by
      rw [aperiodicAutocorr_apply, Fin.sum_univ_three]
      simp [h, skewOfBool_lt, skewOfBool_ge]
    have hc4 : aperiodicAutocorr (skewOfBool (flipBit h 2)) 4 = 1 := by
      rw [aperiodicAutocorr_apply, Fin.sum_univ_one]
      simp [h, skewOfBool_lt, skewOfBool_ge]
    rw [hc2, hc4]
    norm_num
  have hd1 : neighborhoodEnergyDelta (sidelobeArray (skewOfBool h)) h 1 = 0 := by
    have := sidelobeEnergy_skewOfBool_flipBit h 1
    linarith
  have hd2 : neighborhoodEnergyDelta (sidelobeArray (skewOfBool h)) h 2 = 8 := by
    have := sidelobeEnergy_skewOfBool_flipBit h 2
    linarith
  exact ⟨hE, hd1, hE1, hd2, hE2⟩

end Papers.arxiv_2210_15962

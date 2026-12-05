module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antal Joós, "Perfect packing of squares",
   arXiv:2212.04121, https://arxiv.org/abs/2212.04121. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04121.Boxes
public import Papers.arxiv_2212_04121.PSeriesBounds

import Mathlib.Tactic

/-!
# Chalcraft's Algorithm `b` and Height Estimate

Formalizes Chalcraft's recursive subroutine (Algorithm `b`) and its height estimate from
Antal Joós, *Perfect packing of squares*.

## Main declarations

- `AlgBResult`, `combinePlaced`, `runAlgB`, `runAlgBLoop`: fuel-indexed deterministic execution of
  Algorithm `b` on `Box` and `squareSide`.
- `runAlgB_mono_fuel`, `runAlgB_progress`: prefix consistency across fuel bounds, uniqueness of
  terminating outputs, and index progress bounds when incomplete.
- `AlgBTerminates`, `algBM`, `algBB`, `algBPlaced`: canonical termination predicate and extracted
  outputs `m_b`, `ℬ_b`, and corner placements.
- `runAlgB_inv`, `algB_terminated_spec`, `lemma2_algB_height_le`, `algB_nonterminating_spec`:
  full geometric containment, open-interior disjointness, area conservation, height bound, and
  infinite-packing behavior.

## Source correspondence

- Section 4 (Chalcraft's Algorithm `b`): `AlgBResult`, `runAlgB`, `runAlgBLoop`, `AlgBTerminates`,
  `algBM`, `algBB`, `algBPlaced`.
- Section 5, Lemma 2: `lemma2_algB_height_le` (and its invariant version in `runAlgB_inv` and
  `algB_terminated_spec`).

## Formalization Notes

None.
-/

public section

open PaperLib

namespace Papers.arxiv_2212_04121

/-! ### Result type and fuel-indexed execution -/

/-- Outcome of running Chalcraft's Algorithm `b` up to a given recursion fuel bound. -/
inductive AlgBResult
  | terminated (m : ℕ) (boxes : Finset Box) (placed : ℕ → ℝ × ℝ)
  | incomplete (nextIdx : ℕ) (placed : ℕ → ℝ × ℝ)

namespace AlgBResult

/-- First unplaced square index after running Algorithm `b`. -/
@[expose] def nextIdx : AlgBResult → ℕ
  | terminated m _ _ => m
  | incomplete nextIdx _ => nextIdx

/-- Square lower-left corner placement function produced by Algorithm `b`. -/
@[expose] def placed : AlgBResult → ℕ → ℝ × ℝ
  | terminated _ _ p => p
  | incomplete _ p => p

/-- Whether execution terminated cleanly before exhausting its fuel bound. -/
@[expose] def isTerminated : AlgBResult → Bool
  | terminated _ _ _ => true
  | incomplete _ _ => false

@[simp] theorem nextIdx_terminated (m : ℕ) (boxes : Finset Box) (p : ℕ → ℝ × ℝ) :
    (terminated m boxes p).nextIdx = m := rfl
@[simp] theorem nextIdx_incomplete (nextIdx : ℕ) (p : ℕ → ℝ × ℝ) :
    (incomplete nextIdx p).nextIdx = nextIdx := rfl
@[simp] theorem placed_terminated (m : ℕ) (boxes : Finset Box) (p : ℕ → ℝ × ℝ) :
    (terminated m boxes p).placed = p := rfl
@[simp] theorem placed_incomplete (nextIdx : ℕ) (p : ℕ → ℝ × ℝ) :
    (incomplete nextIdx p).placed = p := rfl
@[simp] theorem isTerminated_terminated (m : ℕ) (boxes : Finset Box) (p : ℕ → ℝ × ℝ) :
    (terminated m boxes p).isTerminated = true := rfl
@[simp] theorem isTerminated_incomplete (nextIdx : ℕ) (p : ℕ → ℝ × ℝ) :
    (incomplete nextIdx p).isTerminated = false := rfl

end AlgBResult

/-- Combines prefix placements `p₁` for indices `< cutoff` with suffix placements `p₂` for
indices `≥ cutoff`. -/
@[expose] def combinePlaced (cutoff : ℕ) (p₁ p₂ : ℕ → ℝ × ℝ) (j : ℕ) : ℝ × ℝ :=
  if j < cutoff then p₁ j else p₂ j

theorem combinePlaced_def (cutoff : ℕ) (p₁ p₂ : ℕ → ℝ × ℝ) (j : ℕ) :
    combinePlaced cutoff p₁ p₂ j = if j < cutoff then p₁ j else p₂ j := rfl

@[simp] theorem combinePlaced_lt {cutoff : ℕ} (p₁ p₂ : ℕ → ℝ × ℝ) {j : ℕ} (hj : j < cutoff) :
    combinePlaced cutoff p₁ p₂ j = p₁ j := by simp [combinePlaced_def, hj]

@[simp] theorem combinePlaced_ge {cutoff : ℕ} (p₁ p₂ : ℕ → ℝ × ℝ) {j : ℕ} (hj : cutoff ≤ j) :
    combinePlaced cutoff p₁ p₂ j = p₂ j := by simp [combinePlaced_def, not_lt.mpr hj]

mutual
  /-- Fuel-indexed execution of Chalcraft's Algorithm `b` on box `B` starting at index `n`. -/
  noncomputable def runAlgB (t : ℝ) (fuel : ℕ) (n : ℕ) (B : Box) : AlgBResult :=
    match fuel with
    | 0 => .incomplete n (fun _ ↦ (0, 0))
    | fuel' + 1 =>
      let placed₀ : ℕ → ℝ × ℝ := fun j ↦ if j = n then B.snugSquarePos else (0, 0)
      match B.remAfterSnug? with
      | none => .terminated (n + 1) ∅ placed₀
      | some B₁ =>
        let alongX : Bool := decide (B.dy < B.dx)
        runAlgBLoop t fuel' (n + 1) ∅ B₁ alongX placed₀

  /-- Fuel-indexed inner loop of Algorithm `b` cutting strip `Bᵢ` along axis `alongX` from
  square index `nᵢ`. -/
  noncomputable def runAlgBLoop (t : ℝ) (fuel : ℕ) (nᵢ : ℕ) (ℬᵢ : Finset Box) (Bᵢ : Box)
      (alongX : Bool) (placed : ℕ → ℝ × ℝ) : AlgBResult :=
    match fuel with
    | 0 => .incomplete nᵢ placed
    | fuel' + 1 =>
      let xᵢ : ℝ := if alongX then Bᵢ.dx else Bᵢ.dy
      let sᵢ : ℝ := squareSide t nᵢ
      if _hlt : xᵢ < sᵢ then
        .terminated nᵢ (insert Bᵢ ℬᵢ) placed
      else if _heq : xᵢ = sᵢ then
        match runAlgB t fuel' nᵢ Bᵢ with
        | .incomplete m' recPlaced => .incomplete m' (combinePlaced nᵢ placed recPlaced)
        | .terminated nNext 𝒞ᵢ recPlaced =>
          .terminated nNext (ℬᵢ ∪ 𝒞ᵢ) (combinePlaced nᵢ placed recPlaced)
      else if hs : 0 < sᵢ ∧ sᵢ < xᵢ then
        let split := Bᵢ.splitAlongAxis alongX sᵢ hs.1 hs.2
        match runAlgB t fuel' nᵢ split.1 with
        | .incomplete m' recPlaced => .incomplete m' (combinePlaced nᵢ placed recPlaced)
        | .terminated nNext 𝒞ᵢ recPlaced =>
          runAlgBLoop t fuel' nNext (ℬᵢ ∪ 𝒞ᵢ) split.2 alongX
            (combinePlaced nᵢ placed recPlaced)
      else
        .incomplete nᵢ placed
end

theorem runAlgB_zero (t : ℝ) (n : ℕ) (B : Box) :
    runAlgB t 0 n B = .incomplete n (fun _ ↦ (0, 0)) := by rw [runAlgB]

theorem runAlgB_succ (t : ℝ) (fuel n : ℕ) (B : Box) :
    runAlgB t (fuel + 1) n B =
      let placed₀ : ℕ → ℝ × ℝ := fun j ↦ if j = n then B.snugSquarePos else (0, 0)
      match B.remAfterSnug? with
      | none => .terminated (n + 1) ∅ placed₀
      | some B₁ => runAlgBLoop t fuel (n + 1) ∅ B₁ (decide (B.dy < B.dx)) placed₀ := by
  rw [runAlgB]; dsimp only; rfl

theorem runAlgBLoop_zero (t : ℝ) (nᵢ : ℕ) (ℬᵢ : Finset Box) (Bᵢ : Box) (alongX : Bool)
    (placed : ℕ → ℝ × ℝ) :
    runAlgBLoop t 0 nᵢ ℬᵢ Bᵢ alongX placed = .incomplete nᵢ placed := by rw [runAlgBLoop]

theorem runAlgBLoop_succ (t : ℝ) (fuel nᵢ : ℕ) (ℬᵢ : Finset Box) (Bᵢ : Box) (alongX : Bool)
    (placed : ℕ → ℝ × ℝ) :
    runAlgBLoop t (fuel + 1) nᵢ ℬᵢ Bᵢ alongX placed =
      let xᵢ : ℝ := if alongX then Bᵢ.dx else Bᵢ.dy
      let sᵢ : ℝ := squareSide t nᵢ
      if _hlt : xᵢ < sᵢ then .terminated nᵢ (insert Bᵢ ℬᵢ) placed
      else if _heq : xᵢ = sᵢ then
        match runAlgB t fuel nᵢ Bᵢ with
        | .incomplete m' rp => .incomplete m' (combinePlaced nᵢ placed rp)
        | .terminated nNext 𝒞ᵢ rp => .terminated nNext (ℬᵢ ∪ 𝒞ᵢ) (combinePlaced nᵢ placed rp)
      else if hs : 0 < sᵢ ∧ sᵢ < xᵢ then
        let split := Bᵢ.splitAlongAxis alongX sᵢ hs.1 hs.2
        match runAlgB t fuel nᵢ split.1 with
        | .incomplete m' rp => .incomplete m' (combinePlaced nᵢ placed rp)
        | .terminated nNext 𝒞ᵢ rp =>
          runAlgBLoop t fuel nNext (ℬᵢ ∪ 𝒞ᵢ) split.2 alongX (combinePlaced nᵢ placed rp)
      else .incomplete nᵢ placed := by
  rw [runAlgBLoop]; dsimp only; rfl

/-! ### Square regions and box-geometry helpers -/

/-- Closed rectangular region `[pos.1, pos.1 + s] × [pos.2, pos.2 + s]` of the `j`-th square
placed at `pos`. -/
@[expose] noncomputable def squareClosed (t : ℝ) (pos : ℝ × ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc pos.1 (pos.1 + squareSide t j) ×ˢ Set.Icc pos.2 (pos.2 + squareSide t j)

theorem squareClosed_def (t : ℝ) (pos : ℝ × ℝ) (j : ℕ) :
    squareClosed t pos j =
      Set.Icc pos.1 (pos.1 + squareSide t j) ×ˢ Set.Icc pos.2 (pos.2 + squareSide t j) := rfl

@[simp, grind =] theorem squareClosed_eq (t : ℝ) (pos : ℝ × ℝ) (j : ℕ) :
    squareClosed t pos j =
      Set.Icc pos.1 (pos.1 + squareSide t j) ×ˢ Set.Icc pos.2 (pos.2 + squareSide t j) := rfl

/-- Open interior `(pos.1, pos.1 + s) × (pos.2, pos.2 + s)` of the `j`-th square placed at
`pos`. -/
@[expose] noncomputable def squareOpen (t : ℝ) (pos : ℝ × ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  Set.Ioo pos.1 (pos.1 + squareSide t j) ×ˢ Set.Ioo pos.2 (pos.2 + squareSide t j)

theorem squareOpen_def (t : ℝ) (pos : ℝ × ℝ) (j : ℕ) :
    squareOpen t pos j =
      Set.Ioo pos.1 (pos.1 + squareSide t j) ×ˢ Set.Ioo pos.2 (pos.2 + squareSide t j) := rfl

@[simp, grind =] theorem squareOpen_eq (t : ℝ) (pos : ℝ × ℝ) (j : ℕ) :
    squareOpen t pos j =
      Set.Ioo pos.1 (pos.1 + squareSide t j) ×ˢ Set.Ioo pos.2 (pos.2 + squareSide t j) := rfl

theorem squareOpen_subset_squareClosed (t : ℝ) (pos : ℝ × ℝ) (j : ℕ) :
    squareOpen t pos j ⊆ squareClosed t pos j :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

private lemma squareClosed_eq_snugSquare {t : ℝ} {n : ℕ} {B : Box}
    (hBw : B.width = squareSide t n) :
    squareClosed t B.snugSquarePos n = B.snugSquare.closedRegion := by
  rw [squareClosed_eq, Box.snugSquare_closedRegion, Box.snugSquarePos_def, ← hBw]

private lemma squareOpen_eq_snugSquare {t : ℝ} {n : ℕ} {B : Box}
    (hBw : B.width = squareSide t n) :
    squareOpen t B.snugSquarePos n = B.snugSquare.openRegion := by
  rw [squareOpen_eq, Box.snugSquare_openRegion, Box.snugSquarePos_def, ← hBw]

private lemma squareOpen_subset_openRegion_of_closed {t : ℝ} {pos : ℝ × ℝ} {j : ℕ} {B : Box}
    (hsub : squareClosed t pos j ⊆ B.closedRegion) :
    squareOpen t pos j ⊆ B.openRegion := by
  intro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hxle : pos.1 ≤ pos.1 + squareSide t j := (hx1.trans hx2).le
  have hyle : pos.2 ≤ pos.2 + squareSide t j := (hy1.trans hy2).le
  have hlo := hsub (show (pos.1, pos.2) ∈ squareClosed t pos j from
    ⟨⟨le_rfl, hxle⟩, ⟨le_rfl, hyle⟩⟩)
  have hhi := hsub (show (pos.1 + squareSide t j, pos.2 + squareSide t j) ∈
      squareClosed t pos j from ⟨⟨hxle, le_rfl⟩, ⟨hyle, le_rfl⟩⟩)
  rw [Box.closedRegion_def] at hlo hhi; rw [Box.openRegion_def]
  exact ⟨⟨hlo.1.1.trans_lt hx1, hx2.trans_le hhi.1.2⟩,
    ⟨hlo.2.1.trans_lt hy1, hy2.trans_le hhi.2.2⟩⟩

private lemma openRegion_subset_of_closedRegion_subset {b B : Box}
    (hsub : b.closedRegion ⊆ B.closedRegion) : b.openRegion ⊆ B.openRegion := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := (Box.closedRegion_subset_iff b B).mp hsub
  rw [Box.openRegion_def, Box.openRegion_def]
  intro ⟨x, y⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  exact ⟨⟨hx1.trans_lt h1, h2.trans_le hx2⟩, ⟨hy1.trans_lt h3, h4.trans_le hy2⟩⟩

private lemma notMem_of_disjoint_openRegion {ℬ : Finset Box} {B : Box}
    (hdisj : ∀ b ∈ ℬ, Disjoint b.openRegion B.openRegion) : B ∉ ℬ := by
  intro hmem; obtain ⟨p, hp⟩ := B.openRegion_nonempty
  exact Set.disjoint_left.mp (hdisj B hmem) hp hp

private lemma finset_disjoint_of_openRegion_disjoint {ℬ₁ ℬ₂ : Finset Box}
    (hdisj : ∀ b ∈ ℬ₁, ∀ c ∈ ℬ₂, Disjoint b.openRegion c.openRegion) : Disjoint ℬ₁ ℬ₂ := by
  rw [Finset.disjoint_left]; intro b hb1 hb2; obtain ⟨p, hp⟩ := b.openRegion_nonempty
  exact Set.disjoint_left.mp (hdisj b hb1 b hb2) hp hp

private lemma remAfterSnug?_side_eq_width {B B₁ : Box} (hrem : B.remAfterSnug? = some B₁) :
    (if decide (B.dy < B.dx) then B₁.dy else B₁.dx) = B.width := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ :=
    (Box.closedRegion_subset_iff B₁ B).mp (Box.remAfterSnug?_closedRegion_subset hrem)
  have hdisj := (Box.disjoint_openRegion_iff B.snugSquare B₁).mp
    (Box.remAfterSnug?_disjoint_snugSquare hrem)
  have hdims := Box.remAfterSnug?_dims hrem
  have ⟨hdx1, hdy1⟩ : B₁.dx ≤ B.dx ∧ B₁.dy ≤ B.dy := ⟨by linarith, by linarith⟩
  rcases lt_trichotomy B.dx B.dy with hxy | heq | hyx
  · rw [show decide (B.dy < B.dx) = false by simp [not_lt.mpr hxy.le]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hw : B.width = B.dx := by rw [Box.width_eq, min_eq_left hxy.le]
    have hh : B.height = B.dy := by rw [Box.height_eq, max_eq_right hxy.le]
    have hsep : B.y₀ + B.dx ≤ B₁.y₀ := by
      rcases hdisj with h | h | h | h
      · exfalso; change B.snugSquarePos.1 + B.width ≤ B₁.x₀ at h
        rw [Box.snugSquarePos_def, hw] at h; linarith [B₁.dx_pos]
      · exfalso; change B₁.x₀ + B₁.dx ≤ B.snugSquarePos.1 at h
        rw [Box.snugSquarePos_def] at h; linarith [B₁.dx_pos]
      · change B.snugSquarePos.2 + B.width ≤ B₁.y₀ at h
        rwa [Box.snugSquarePos_def, hw] at h
      · exfalso; change B₁.y₀ + B₁.dy ≤ B.snugSquarePos.2 at h
        rw [Box.snugSquarePos_def] at h; linarith [B₁.dy_pos]
    have hdy_le : B₁.dy ≤ B.dy - B.dx := by linarith
    rcases hdims with ⟨hx, _⟩ | ⟨hy, hx⟩
    · exact hx
    · rw [hx, hh, hw]; linarith
  · exfalso; rw [(Box.remAfterSnug?_eq_none_iff B).mpr heq] at hrem; cases hrem
  · rw [show decide (B.dy < B.dx) = true by simp [hyx]]
    simp only [↓reduceIte]
    have hw : B.width = B.dy := by rw [Box.width_eq, min_eq_right hyx.le]
    have hh : B.height = B.dx := by rw [Box.height_eq, max_eq_left hyx.le]
    have hsep : B.x₀ + B.dy ≤ B₁.x₀ := by
      rcases hdisj with h | h | h | h
      · change B.snugSquarePos.1 + B.width ≤ B₁.x₀ at h
        rwa [Box.snugSquarePos_def, hw] at h
      · exfalso; change B₁.x₀ + B₁.dx ≤ B.snugSquarePos.1 at h
        rw [Box.snugSquarePos_def] at h; linarith [B₁.dx_pos]
      · exfalso; change B.snugSquarePos.2 + B.width ≤ B₁.y₀ at h
        rw [Box.snugSquarePos_def, hw] at h; linarith [B₁.dy_pos]
      · exfalso; change B₁.y₀ + B₁.dy ≤ B.snugSquarePos.2 at h
        rw [Box.snugSquarePos_def] at h; linarith [B₁.dy_pos]
    have hdx_le : B₁.dx ≤ B.dx - B.dy := by linarith
    rcases hdims with ⟨hx, hy⟩ | ⟨hy, _⟩
    · rw [hy, hh, hw]; linarith
    · exact hy

private lemma combinePlaced_eq_on {cutoff m : ℕ} {p₁ p₂ rp₁ rp₂ : ℕ → ℝ × ℝ}
    (hp : ∀ j, j < cutoff → p₁ j = p₂ j) (hrp : ∀ j, j < m → rp₁ j = rp₂ j)
    {j : ℕ} (hj : j < m) :
    combinePlaced cutoff p₁ rp₁ j = combinePlaced cutoff p₂ rp₂ j := by
  rcases lt_or_ge j cutoff with h1 | h2
  · rw [combinePlaced_lt p₁ rp₁ h1, combinePlaced_lt p₂ rp₂ h1, hp j h1]
  · rw [combinePlaced_ge p₁ rp₁ h2, combinePlaced_ge p₂ rp₂ h2, hrp j hj]

private lemma combinePlaced_closedRegion_subset {t : ℝ} {n nᵢ m : ℕ} {B S : Box}
    {placed rp : ℕ → ℝ × ℝ}
    (hsq : ∀ j, n ≤ j → j < nᵢ → squareClosed t (placed j) j ⊆ B.closedRegion)
    (hsub_sq : ∀ j, nᵢ ≤ j → j < m → squareClosed t (rp j) j ⊆ S.closedRegion)
    (hS_sub : S.closedRegion ⊆ B.closedRegion) :
    ∀ j, n ≤ j → j < m → squareClosed t (combinePlaced nᵢ placed rp j) j ⊆ B.closedRegion := by
  intro j hj1 hj2; rcases lt_or_ge j nᵢ with hjn | hnj
  · rw [combinePlaced_lt placed rp hjn]; exact hsq j hj1 hjn
  · rw [combinePlaced_ge placed rp hnj]; exact (hsub_sq j hnj hj2).trans hS_sub

private lemma combinePlaced_openRegion_disjoint {t : ℝ} {n nᵢ m : ℕ} {Bᵢ S : Box}
    {placed rp : ℕ → ℝ × ℝ}
    (hsq_disj : ∀ j₁ j₂, n ≤ j₁ → j₁ < nᵢ → n ≤ j₂ → j₂ < nᵢ → j₁ ≠ j₂ →
      Disjoint (squareOpen t (placed j₁) j₁) (squareOpen t (placed j₂) j₂))
    (hsub_sq : ∀ j, nᵢ ≤ j → j < m → squareClosed t (rp j) j ⊆ S.closedRegion)
    (hsub_disj : ∀ j₁ j₂, nᵢ ≤ j₁ → j₁ < m → nᵢ ≤ j₂ → j₂ < m → j₁ ≠ j₂ →
      Disjoint (squareOpen t (rp j₁) j₁) (squareOpen t (rp j₂) j₂))
    (hsq_Bᵢ : ∀ j, n ≤ j → j < nᵢ → Disjoint (squareOpen t (placed j) j) Bᵢ.openRegion)
    (hS_open : S.openRegion ⊆ Bᵢ.openRegion) :
    ∀ j₁ j₂, n ≤ j₁ → j₁ < m → n ≤ j₂ → j₂ < m → j₁ ≠ j₂ →
      Disjoint (squareOpen t (combinePlaced nᵢ placed rp j₁) j₁)
        (squareOpen t (combinePlaced nᵢ placed rp j₂) j₂) := by
  intro j₁ j₂ hj1 hj1' hj2 hj2' hne
  rcases lt_or_ge j₁ nᵢ with hj1n | hnj1 <;> rcases lt_or_ge j₂ nᵢ with hj2n | hnj2
  · rw [combinePlaced_lt placed rp hj1n, combinePlaced_lt placed rp hj2n]
    exact hsq_disj j₁ j₂ hj1 hj1n hj2 hj2n hne
  · rw [combinePlaced_lt placed rp hj1n, combinePlaced_ge placed rp hnj2]
    exact (hsq_Bᵢ j₁ hj1 hj1n).mono_right
      ((squareOpen_subset_openRegion_of_closed (hsub_sq j₂ hnj2 hj2')).trans hS_open)
  · rw [combinePlaced_ge placed rp hnj1, combinePlaced_lt placed rp hj2n]
    exact ((hsq_Bᵢ j₂ hj2 hj2n).mono_right
      ((squareOpen_subset_openRegion_of_closed (hsub_sq j₁ hnj1 hj1')).trans hS_open)).symm
  · rw [combinePlaced_ge placed rp hnj1, combinePlaced_ge placed rp hnj2]
    exact hsub_disj j₁ j₂ hnj1 hj1' hnj2 hj2' hne

private lemma isDisjointBoxSet_union_of_sub {ℬᵢ 𝒞ᵢ : Finset Box} {Bᵢ S : Box}
    (hℬᵢ_disj : IsDisjointBoxSet ℬᵢ) (h𝒞_disj : IsDisjointBoxSet 𝒞ᵢ)
    (hℬᵢ_Bᵢ : ∀ b ∈ ℬᵢ, Disjoint b.openRegion Bᵢ.openRegion)
    (h𝒞_open : ∀ c ∈ 𝒞ᵢ, c.openRegion ⊆ S.openRegion)
    (hS_open : S.openRegion ⊆ Bᵢ.openRegion) : IsDisjointBoxSet (ℬᵢ ∪ 𝒞ᵢ) := by
  rw [isDisjointBoxSet_iff]
  intro b₁ hb₁ b₂ hb₂ hne
  rcases Finset.mem_union.mp hb₁ with hb₁' | hc₁ <;>
    rcases Finset.mem_union.mp hb₂ with hb₂' | hc₂
  · exact isDisjointBoxSet_iff.mp hℬᵢ_disj b₁ hb₁' b₂ hb₂' hne
  · exact (hℬᵢ_Bᵢ b₁ hb₁').mono_right ((h𝒞_open b₂ hc₂).trans hS_open)
  · exact ((hℬᵢ_Bᵢ b₂ hb₂').mono_right ((h𝒞_open b₁ hc₁).trans hS_open)).symm
  · exact isDisjointBoxSet_iff.mp h𝒞_disj b₁ hc₁ b₂ hc₂ hne

private lemma combinePlaced_boxSet_disjoint {t : ℝ} {n nᵢ m : ℕ} {ℬᵢ 𝒞ᵢ : Finset Box}
    {Bᵢ S : Box} {placed rp : ℕ → ℝ × ℝ}
    (hℬᵢ_sq : ∀ b ∈ ℬᵢ, ∀ j, n ≤ j → j < nᵢ → Disjoint b.openRegion (squareOpen t (placed j) j))
    (hℬᵢ_Bᵢ : ∀ b ∈ ℬᵢ, Disjoint b.openRegion Bᵢ.openRegion)
    (hsub_sq : ∀ j, nᵢ ≤ j → j < m → squareClosed t (rp j) j ⊆ S.closedRegion)
    (hsq_Bᵢ : ∀ j, n ≤ j → j < nᵢ → Disjoint (squareOpen t (placed j) j) Bᵢ.openRegion)
    (h𝒞_open : ∀ c ∈ 𝒞ᵢ, c.openRegion ⊆ S.openRegion)
    (hS_open : S.openRegion ⊆ Bᵢ.openRegion)
    (h𝒞_sq : ∀ b ∈ 𝒞ᵢ, ∀ j, nᵢ ≤ j → j < m → Disjoint b.openRegion (squareOpen t (rp j) j)) :
    ∀ b ∈ ℬᵢ ∪ 𝒞ᵢ, ∀ j, n ≤ j → j < m →
      Disjoint b.openRegion (squareOpen t (combinePlaced nᵢ placed rp j) j) := by
  intro b hb j hj1 hj2
  rcases Finset.mem_union.mp hb with hb' | hc <;> rcases lt_or_ge j nᵢ with hjn | hnj
  · rw [combinePlaced_lt placed rp hjn]; exact hℬᵢ_sq b hb' j hj1 hjn
  · rw [combinePlaced_ge placed rp hnj]
    exact (hℬᵢ_Bᵢ b hb').mono_right
      ((squareOpen_subset_openRegion_of_closed (hsub_sq j hnj hj2)).trans hS_open)
  · rw [combinePlaced_lt placed rp hjn]
    exact (hsq_Bᵢ j hj1 hjn).symm.mono_left ((h𝒞_open b hc).trans hS_open)
  · rw [combinePlaced_ge placed rp hnj]; exact h𝒞_sq b hc j hnj hj2

/-! ### Index monotonicity, placement preservation, and fuel monotonicity -/

private lemma combinePlaced_ge_zero {nᵢ m : ℕ} {p rp : ℕ → ℝ × ℝ} (hm : nᵢ ≤ m)
    (hge : ∀ j, m ≤ j → rp j = (0, 0)) : ∀ j, m ≤ j → combinePlaced nᵢ p rp j = (0, 0) := by
  intro j hj; rw [combinePlaced_ge p rp (hm.trans hj)]; exact hge j hj

private lemma nextIdx_and_placed_aux (fuel : ℕ) :
    (∀ t n B,
      let r := runAlgB t fuel n B
      n ≤ r.nextIdx ∧ (1 ≤ fuel → n + 1 ≤ r.nextIdx) ∧
      (∀ j, j < n → r.placed j = (0, 0)) ∧ (∀ j, r.nextIdx ≤ j → r.placed j = (0, 0))) ∧
    (∀ t nᵢ ℬᵢ Bᵢ alongX p,
      let r := runAlgBLoop t fuel nᵢ ℬᵢ Bᵢ alongX p
      nᵢ ≤ r.nextIdx ∧ (∀ j, j < nᵢ → r.placed j = p j) ∧
      ((∀ j, nᵢ ≤ j → p j = (0, 0)) → ∀ j, r.nextIdx ≤ j → r.placed j = (0, 0))) := by
  induction fuel with
  | zero =>
    refine ⟨fun t n B ↦ by simp [runAlgB_zero], fun t nᵢ ℬᵢ Bᵢ alongX p ↦ ?_⟩
    dsimp only; rw [runAlgBLoop_zero]
    exact ⟨le_rfl, fun _ _ ↦ rfl, fun hp j hj ↦ hp j hj⟩
  | succ fuel ih =>
    rcases ih with ⟨ihB, ihLoop⟩
    have hB : ∀ t n B,
        let r := runAlgB t (fuel + 1) n B
        n ≤ r.nextIdx ∧ (1 ≤ fuel + 1 → n + 1 ≤ r.nextIdx) ∧
        (∀ j, j < n → r.placed j = (0, 0)) ∧ (∀ j, r.nextIdx ≤ j → r.placed j = (0, 0)) := by
      intro t n B; dsimp only; rw [runAlgB_succ]
      cases hrem : B.remAfterSnug? with
      | none =>
        simp only [AlgBResult.nextIdx_terminated, AlgBResult.placed_terminated]
        refine ⟨Nat.le_succ n, fun _ ↦ le_rfl, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · simp [hj.ne]
        · simp [(Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hj).ne']
      | some B₁ =>
        dsimp only
        set placed₀ : ℕ → ℝ × ℝ := fun j ↦ if j = n then B.snugSquarePos else (0, 0)
        have hp0 : ∀ j, n + 1 ≤ j → placed₀ j = (0, 0) := fun j hj ↦ by
          simp [placed₀, (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hj).ne']
        obtain ⟨hidx, hlt, hge⟩ := ihLoop t (n + 1) ∅ B₁ (decide (B.dy < B.dx)) placed₀
        refine ⟨(Nat.le_succ n).trans hidx, fun _ ↦ hidx, fun j hj ↦ ?_, hge hp0⟩
        rw [hlt j (hj.trans (Nat.lt_succ_self n))]; simp [placed₀, hj.ne]
    refine ⟨hB, fun t nᵢ ℬᵢ Bᵢ alongX p ↦ ?_⟩
    dsimp only; rw [runAlgBLoop_succ]; dsimp only
    rcases lt_trichotomy (if alongX then Bᵢ.dx else Bᵢ.dy) (squareSide t nᵢ) with hlt | heq | hgt
    · rw [dite_eq_left hlt]; exact ⟨le_rfl, fun _ _ ↦ rfl, fun hp j hj ↦ hp j hj⟩
    · have hnot : ¬ (if alongX then Bᵢ.dx else Bᵢ.dy) < squareSide t nᵢ := not_lt.mpr heq.ge
      rw [dite_eq_right hnot, dite_eq_left heq]
      obtain ⟨hidxB, _, _, hgeB⟩ := ihB t nᵢ Bᵢ
      cases hsub : runAlgB t fuel nᵢ Bᵢ with
      | incomplete m' rp =>
        simp only [hsub, AlgBResult.nextIdx_incomplete, AlgBResult.placed_incomplete]
          at hidxB hgeB
        dsimp only [AlgBResult.nextIdx, AlgBResult.placed]
        exact ⟨hidxB, fun j hj ↦ combinePlaced_lt p rp hj, fun _ ↦ combinePlaced_ge_zero hidxB hgeB⟩
      | terminated nNext 𝒞ᵢ rp =>
        simp only [hsub, AlgBResult.nextIdx_terminated, AlgBResult.placed_terminated]
          at hidxB hgeB
        dsimp only [AlgBResult.nextIdx, AlgBResult.placed]
        exact ⟨hidxB, fun j hj ↦ combinePlaced_lt p rp hj, fun _ ↦ combinePlaced_ge_zero hidxB hgeB⟩
    · have hnot : ¬ (if alongX then Bᵢ.dx else Bᵢ.dy) < squareSide t nᵢ := not_lt.mpr hgt.le
      have hne : (if alongX then Bᵢ.dx else Bᵢ.dy) ≠ squareSide t nᵢ := hgt.ne'
      rw [dite_eq_right hnot, dite_eq_right hne]
      by_cases hs : 0 < squareSide t nᵢ ∧ squareSide t nᵢ < if alongX then Bᵢ.dx else Bᵢ.dy
      · rw [dite_eq_left hs]
        set split := Bᵢ.splitAlongAxis alongX (squareSide t nᵢ) hs.1 hs.2
        obtain ⟨hidxB, _, _, hgeB⟩ := ihB t nᵢ split.1
        cases hsub : runAlgB t fuel nᵢ split.1 with
        | incomplete m' rp =>
          simp only [hsub, AlgBResult.nextIdx_incomplete, AlgBResult.placed_incomplete]
            at hidxB hgeB
          dsimp only [AlgBResult.nextIdx, AlgBResult.placed]
          exact ⟨hidxB, fun j hj ↦ combinePlaced_lt p rp hj,
            fun _ ↦ combinePlaced_ge_zero hidxB hgeB⟩
        | terminated nNext 𝒞ᵢ rp =>
          simp only [hsub, AlgBResult.nextIdx_terminated, AlgBResult.placed_terminated]
            at hidxB hgeB
          dsimp only
          obtain ⟨hidxL, hltL, hgeL⟩ := ihLoop t nNext (ℬᵢ ∪ 𝒞ᵢ) split.2 alongX
            (combinePlaced nᵢ p rp)
          refine ⟨hidxB.trans hidxL, fun j hj ↦ ?_, fun _ ↦ hgeL (combinePlaced_ge_zero hidxB hgeB)⟩
          rw [hltL j (hj.trans_le hidxB), combinePlaced_lt p rp hj]
      · rw [dite_eq_right hs]; exact ⟨le_rfl, fun _ _ ↦ rfl, fun hp j hj ↦ hp j hj⟩

theorem runAlgB_nextIdx_ge (t : ℝ) (fuel n : ℕ) (B : Box) :
    n ≤ (runAlgB t fuel n B).nextIdx := (nextIdx_and_placed_aux fuel).1 t n B |>.1

theorem runAlgB_nextIdx_succ_le {t : ℝ} {fuel n : ℕ} {B : Box} (hf : 1 ≤ fuel) :
    n + 1 ≤ (runAlgB t fuel n B).nextIdx := ((nextIdx_and_placed_aux fuel).1 t n B).2.1 hf

theorem runAlgB_terminated_lt {t : ℝ} {fuel n : ℕ} {B : Box} {m : ℕ} {ℬ : Finset Box}
    {p : ℕ → ℝ × ℝ} (h : runAlgB t fuel n B = .terminated m ℬ p) : n + 1 ≤ m := by
  have hf : 1 ≤ fuel := by
    cases fuel with | zero => rw [runAlgB_zero] at h; cases h | succ k => exact Nat.succ_pos k
  simpa [h] using runAlgB_nextIdx_succ_le (t := t) (n := n) (B := B) hf

theorem runAlgB_placed_lt (t : ℝ) (fuel n : ℕ) (B : Box) {j : ℕ} (hj : j < n) :
    (runAlgB t fuel n B).placed j = (0, 0) := ((nextIdx_and_placed_aux fuel).1 t n B).2.2.1 j hj

theorem runAlgB_placed_ge (t : ℝ) (fuel n : ℕ) (B : Box) {j : ℕ}
    (hj : (runAlgB t fuel n B).nextIdx ≤ j) :
    (runAlgB t fuel n B).placed j = (0, 0) := ((nextIdx_and_placed_aux fuel).1 t n B).2.2.2 j hj

theorem runAlgBLoop_nextIdx_ge (t : ℝ) (fuel nᵢ : ℕ) (ℬᵢ : Finset Box) (Bᵢ : Box) (alongX : Bool)
    (p : ℕ → ℝ × ℝ) :
    nᵢ ≤ (runAlgBLoop t fuel nᵢ ℬᵢ Bᵢ alongX p).nextIdx :=
  ((nextIdx_and_placed_aux fuel).2 t nᵢ ℬᵢ Bᵢ alongX p).1

theorem runAlgBLoop_placed_lt (t : ℝ) (fuel nᵢ : ℕ) (ℬᵢ : Finset Box) (Bᵢ : Box) (alongX : Bool)
    (p : ℕ → ℝ × ℝ) {j : ℕ} (hj : j < nᵢ) :
    (runAlgBLoop t fuel nᵢ ℬᵢ Bᵢ alongX p).placed j = p j :=
  ((nextIdx_and_placed_aux fuel).2 t nᵢ ℬᵢ Bᵢ alongX p).2.1 j hj

private lemma mono_fuel_aux (fuel₂ : ℕ) :
    (∀ fuel₁ t n B, fuel₁ ≤ fuel₂ →
      let r₁ := runAlgB t fuel₁ n B
      let r₂ := runAlgB t fuel₂ n B
      r₁.nextIdx ≤ r₂.nextIdx ∧
      (∀ j, j < r₁.nextIdx → r₁.placed j = r₂.placed j) ∧
      (∀ m ℬ p₁, r₁ = .terminated m ℬ p₁ →
        ∃ p₂, r₂ = .terminated m ℬ p₂ ∧ ∀ j, j < m → p₁ j = p₂ j)) ∧
    (∀ fuel₁ t nᵢ ℬᵢ Bᵢ alongX p₁ p₂, fuel₁ ≤ fuel₂ → (∀ j, j < nᵢ → p₁ j = p₂ j) →
      let r₁ := runAlgBLoop t fuel₁ nᵢ ℬᵢ Bᵢ alongX p₁
      let r₂ := runAlgBLoop t fuel₂ nᵢ ℬᵢ Bᵢ alongX p₂
      r₁.nextIdx ≤ r₂.nextIdx ∧
      (∀ j, j < r₁.nextIdx → r₁.placed j = r₂.placed j) ∧
      (∀ m ℬ q₁, r₁ = .terminated m ℬ q₁ →
        ∃ q₂, r₂ = .terminated m ℬ q₂ ∧ ∀ j, j < m → q₁ j = q₂ j)) := by
  induction fuel₂ with
  | zero =>
    refine ⟨fun fuel₁ t n B hf ↦ ?_, fun fuel₁ t nᵢ ℬᵢ Bᵢ alongX p₁ p₂ hf hp ↦ ?_⟩
    · obtain rfl := Nat.le_zero.mp hf; simp [runAlgB_zero]
    · obtain rfl := Nat.le_zero.mp hf
      simp only [runAlgBLoop_zero, AlgBResult.nextIdx_incomplete, AlgBResult.placed_incomplete]
      exact ⟨le_rfl, fun j hj ↦ hp j hj, fun _ _ _ h ↦ by cases h⟩
  | succ fuel₂ ih =>
    rcases ih with ⟨ihB, ihLoop⟩
    have hB : ∀ fuel₁ t n B, fuel₁ ≤ fuel₂ + 1 →
        let r₁ := runAlgB t fuel₁ n B; let r₂ := runAlgB t (fuel₂ + 1) n B
        r₁.nextIdx ≤ r₂.nextIdx ∧ (∀ j, j < r₁.nextIdx → r₁.placed j = r₂.placed j) ∧
        (∀ m ℬ p₁, r₁ = .terminated m ℬ p₁ →
          ∃ p₂, r₂ = .terminated m ℬ p₂ ∧ ∀ j, j < m → p₁ j = p₂ j) := by
      intro fuel₁ t n B hf
      cases fuel₁ with
      | zero =>
        simp only [runAlgB_zero, AlgBResult.nextIdx_incomplete, AlgBResult.placed_incomplete]
        exact ⟨runAlgB_nextIdx_ge t (fuel₂ + 1) n B,
          fun j hj ↦ (runAlgB_placed_lt t (fuel₂ + 1) n B hj).symm, fun _ _ _ h ↦ by cases h⟩
      | succ fuel₁ =>
        have hf' : fuel₁ ≤ fuel₂ := Nat.succ_le_succ_iff.mp hf
        dsimp only; rw [runAlgB_succ, runAlgB_succ]
        cases hrem : B.remAfterSnug? with
        | none =>
          simp only [AlgBResult.nextIdx_terminated, AlgBResult.placed_terminated]
          refine ⟨le_rfl, fun _ _ ↦ trivial, fun m ℬ p₁ h ↦ ?_⟩
          cases h; exact ⟨_, rfl, fun _ _ ↦ rfl⟩
        | some B₁ =>
          exact ihLoop fuel₁ t (n + 1) ∅ B₁ (decide (B.dy < B.dx)) _ _ hf' fun _ _ ↦ rfl
    refine ⟨hB, fun fuel₁ t nᵢ ℬᵢ Bᵢ alongX p₁ p₂ hf hp ↦ ?_⟩
    cases fuel₁ with
    | zero =>
      simp only [runAlgBLoop_zero, AlgBResult.nextIdx_incomplete, AlgBResult.placed_incomplete]
      refine ⟨runAlgBLoop_nextIdx_ge t (fuel₂ + 1) nᵢ ℬᵢ Bᵢ alongX p₂, fun j hj ↦ ?_,
        fun _ _ _ h ↦ by cases h⟩
      rw [hp j hj, runAlgBLoop_placed_lt t (fuel₂ + 1) nᵢ ℬᵢ Bᵢ alongX p₂ hj]
    | succ fuel₁ =>
      have hf' : fuel₁ ≤ fuel₂ := Nat.succ_le_succ_iff.mp hf
      dsimp only; rw [runAlgBLoop_succ, runAlgBLoop_succ]; dsimp only
      rcases lt_trichotomy (if alongX then Bᵢ.dx else Bᵢ.dy) (squareSide t nᵢ) with
        hlt | heq | hgt
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        simp only [AlgBResult.nextIdx_terminated, AlgBResult.placed_terminated]
        refine ⟨le_rfl, fun j hj ↦ hp j hj, fun m ℬ q₁ h ↦ ?_⟩
        cases h; exact ⟨p₂, rfl, fun j hj ↦ hp j hj⟩
      · have hnot : ¬ (if alongX then Bᵢ.dx else Bᵢ.dy) < squareSide t nᵢ := not_lt.mpr heq.ge
        rw [dite_eq_right hnot, dite_eq_right hnot, dite_eq_left heq, dite_eq_left heq]
        obtain ⟨hsub_idx, hsub_p, hsub_term⟩ := ihB fuel₁ t nᵢ Bᵢ hf'
        cases h1 : runAlgB t fuel₁ nᵢ Bᵢ with
        | incomplete m₁ rp₁ =>
          simp only [h1, AlgBResult.nextIdx_incomplete, AlgBResult.placed_incomplete]
            at hsub_idx hsub_p
          cases h2 : runAlgB t fuel₂ nᵢ Bᵢ with
          | incomplete m₂ rp₂ =>
            simp only [h2, AlgBResult.nextIdx_incomplete, AlgBResult.placed_incomplete]
              at hsub_idx hsub_p
            dsimp only [AlgBResult.nextIdx, AlgBResult.placed]
            exact ⟨hsub_idx, fun j hj ↦ combinePlaced_eq_on hp hsub_p hj, fun _ _ _ h ↦ by cases h⟩
          | terminated m₂ 𝒞₂ rp₂ =>
            simp only [h2, AlgBResult.nextIdx_terminated, AlgBResult.placed_terminated]
              at hsub_idx hsub_p
            dsimp only [AlgBResult.nextIdx, AlgBResult.placed]
            exact ⟨hsub_idx, fun j hj ↦ combinePlaced_eq_on hp hsub_p hj, fun _ _ _ h ↦ by cases h⟩
        | terminated m₁ 𝒞₁ rp₁ =>
          obtain ⟨rp₂, h2, hrp⟩ := hsub_term m₁ 𝒞₁ rp₁ h1
          simp only [h2]; dsimp only [AlgBResult.nextIdx, AlgBResult.placed]
          refine ⟨le_rfl, fun j hj ↦ combinePlaced_eq_on hp hrp hj, fun m ℬ q₁ h ↦ ?_⟩
          cases h; exact ⟨combinePlaced nᵢ p₂ rp₂, rfl, fun j hj ↦ combinePlaced_eq_on hp hrp hj⟩
      · have hnot : ¬ (if alongX then Bᵢ.dx else Bᵢ.dy) < squareSide t nᵢ := not_lt.mpr hgt.le
        have hne : (if alongX then Bᵢ.dx else Bᵢ.dy) ≠ squareSide t nᵢ := hgt.ne'
        rw [dite_eq_right hnot, dite_eq_right hnot, dite_eq_right hne, dite_eq_right hne]
        by_cases hs : 0 < squareSide t nᵢ ∧ squareSide t nᵢ < if alongX then Bᵢ.dx else Bᵢ.dy
        · rw [dite_eq_left hs, dite_eq_left hs]
          set split := Bᵢ.splitAlongAxis alongX (squareSide t nᵢ) hs.1 hs.2
          obtain ⟨hsub_idx, hsub_p, hsub_term⟩ := ihB fuel₁ t nᵢ split.1 hf'
          cases h1 : runAlgB t fuel₁ nᵢ split.1 with
          | incomplete m₁ rp₁ =>
            simp only [h1, AlgBResult.nextIdx_incomplete, AlgBResult.placed_incomplete]
              at hsub_idx hsub_p
            cases h2 : runAlgB t fuel₂ nᵢ split.1 with
            | incomplete m₂ rp₂ =>
              simp only [h2, AlgBResult.nextIdx_incomplete, AlgBResult.placed_incomplete]
                at hsub_idx hsub_p
              dsimp only [AlgBResult.nextIdx, AlgBResult.placed]
              exact ⟨hsub_idx, fun j hj ↦ combinePlaced_eq_on hp hsub_p hj,
                fun _ _ _ h ↦ by cases h⟩
            | terminated nNext 𝒞₂ rp₂ =>
              simp only [h2, AlgBResult.nextIdx_terminated, AlgBResult.placed_terminated]
                at hsub_idx hsub_p
              dsimp only [AlgBResult.nextIdx]
              have hidxL := runAlgBLoop_nextIdx_ge t fuel₂ nNext (ℬᵢ ∪ 𝒞₂) split.2 alongX
                (combinePlaced nᵢ p₂ rp₂)
              refine ⟨hsub_idx.trans hidxL, fun j hj ↦ ?_, fun _ _ _ h ↦ by cases h⟩
              rw [AlgBResult.placed_incomplete]
              change combinePlaced nᵢ p₁ rp₁ j = (runAlgBLoop t fuel₂ nNext (ℬᵢ ∪ 𝒞₂) split.2
                alongX (combinePlaced nᵢ p₂ rp₂)).placed j
              rw [runAlgBLoop_placed_lt t fuel₂ nNext (ℬᵢ ∪ 𝒞₂) split.2 alongX
                (combinePlaced nᵢ p₂ rp₂) (hj.trans_le hsub_idx)]
              exact combinePlaced_eq_on hp hsub_p hj
          | terminated nNext 𝒞₁ rp₁ =>
            obtain ⟨rp₂, h2, hrp⟩ := hsub_term nNext 𝒞₁ rp₁ h1
            simp only [h2]; dsimp only [AlgBResult.nextIdx, AlgBResult.placed]
            exact ihLoop fuel₁ t nNext (ℬᵢ ∪ 𝒞₁) split.2 alongX (combinePlaced nᵢ p₁ rp₁)
              (combinePlaced nᵢ p₂ rp₂) hf' fun j hj ↦ combinePlaced_eq_on hp hrp hj
        · rw [dite_eq_right hs, dite_eq_right hs]
          simp only [AlgBResult.nextIdx_incomplete, AlgBResult.placed_incomplete]
          exact ⟨le_rfl, fun j hj ↦ hp j hj, fun _ _ _ h ↦ by cases h⟩

/-- Prefix consistency and termination uniqueness across increasing fuel bounds. -/
theorem runAlgB_mono_fuel {t : ℝ} {fuel₁ fuel₂ n : ℕ} {B : Box} (hf : fuel₁ ≤ fuel₂) :
    (runAlgB t fuel₁ n B).nextIdx ≤ (runAlgB t fuel₂ n B).nextIdx ∧
    (∀ j, n ≤ j → j < (runAlgB t fuel₁ n B).nextIdx →
      (runAlgB t fuel₁ n B).placed j = (runAlgB t fuel₂ n B).placed j) ∧
    (∀ m ℬ p₁, runAlgB t fuel₁ n B = .terminated m ℬ p₁ →
      ∃ p₂, runAlgB t fuel₂ n B = .terminated m ℬ p₂ ∧ ∀ j, n ≤ j → j < m → p₁ j = p₂ j) := by
  obtain ⟨hidx, hp, hterm⟩ := (mono_fuel_aux fuel₂).1 fuel₁ t n B hf
  refine ⟨hidx, fun j _ hj ↦ hp j hj, fun m ℬ p₁ h ↦ ?_⟩
  obtain ⟨p₂, h2, hp2⟩ := hterm m ℬ p₁ h; exact ⟨p₂, h2, fun j _ hj ↦ hp2 j hj⟩

/-- Stronger prefix consistency for `runAlgB` covering all indices `< nextIdx` and functional
equality of terminating placements. -/
theorem runAlgB_mono_fuel_lt {t : ℝ} {fuel₁ fuel₂ n : ℕ} {B : Box} (hf : fuel₁ ≤ fuel₂) :
    (runAlgB t fuel₁ n B).nextIdx ≤ (runAlgB t fuel₂ n B).nextIdx ∧
    (∀ j, j < (runAlgB t fuel₁ n B).nextIdx →
      (runAlgB t fuel₁ n B).placed j = (runAlgB t fuel₂ n B).placed j) ∧
    (∀ m ℬ p₁, runAlgB t fuel₁ n B = .terminated m ℬ p₁ →
      ∃ p₂, runAlgB t fuel₂ n B = .terminated m ℬ p₂ ∧ p₁ = p₂) := by
  obtain ⟨hidx, hp, hterm⟩ := (mono_fuel_aux fuel₂).1 fuel₁ t n B hf
  refine ⟨hidx, hp, fun m ℬ p₁ h ↦ ?_⟩
  obtain ⟨p₂, h2, hp2⟩ := hterm m ℬ p₁ h
  refine ⟨p₂, h2, funext fun j ↦ ?_⟩
  rcases lt_or_ge j m with hjm | hmj
  · exact hp2 j hjm
  · have h1 := runAlgB_placed_ge t fuel₁ n B (by simpa [h] using hmj)
    have h2' := runAlgB_placed_ge t fuel₂ n B (by simpa [h2] using hmj)
    simpa [h, h2] using h1.trans h2'.symm

private lemma progress_aux (fuel : ℕ) :
    (∀ t n B, 1 ≤ fuel → ∀ nextM p,
      runAlgB t fuel n B = .incomplete nextM p → n + (fuel + 1) / 2 ≤ nextM) ∧
    (∀ t nᵢ ℬᵢ Bᵢ alongX p, 1 ≤ nᵢ → ∀ nextM p',
      runAlgBLoop t fuel nᵢ ℬᵢ Bᵢ alongX p = .incomplete nextM p' → nᵢ + fuel / 2 ≤ nextM) := by
  induction fuel with
  | zero =>
    refine ⟨fun t n B hf ↦ by omega, fun t nᵢ ℬᵢ Bᵢ alongX p _ nextM p' h ↦ ?_⟩
    rw [runAlgBLoop_zero] at h
    cases h
    simp
  | succ fuel ih =>
    rcases ih with ⟨ihB, ihLoop⟩
    have hB : ∀ t n B, 1 ≤ fuel + 1 → ∀ nextM p,
        runAlgB t (fuel + 1) n B = .incomplete nextM p →
        n + ((fuel + 1) + 1) / 2 ≤ nextM := by
      intro t n B _ nextM p h
      rw [runAlgB_succ] at h
      cases hrem : B.remAfterSnug? with
      | none => simp [hrem] at h
      | some B₁ =>
        simp only [hrem] at h
        have hstep := ihLoop t (n + 1) ∅ B₁ (decide (B.dy < B.dx)) _ (Nat.succ_pos n) nextM p h
        omega
    refine ⟨hB, fun t nᵢ ℬᵢ Bᵢ alongX p hnᵢ nextM p' h ↦ ?_⟩
    rw [runAlgBLoop_succ] at h
    dsimp only at h
    rcases lt_trichotomy (if alongX then Bᵢ.dx else Bᵢ.dy) (squareSide t nᵢ) with hlt | heq | hgt
    · rw [dite_eq_left hlt] at h
      cases h
    · have hnot : ¬ (if alongX then Bᵢ.dx else Bᵢ.dy) < squareSide t nᵢ := not_lt.mpr heq.ge
      rw [dite_eq_right hnot, dite_eq_left heq] at h
      cases hsub : runAlgB t fuel nᵢ Bᵢ with
      | terminated _ _ _ => simp [hsub] at h
      | incomplete m' rp =>
        simp only [hsub, AlgBResult.incomplete.injEq] at h; obtain ⟨rfl, _⟩ := h
        cases fuel with
        | zero => rw [runAlgB_zero] at hsub; cases hsub; simp
        | succ k => have hstep := ihB t nᵢ Bᵢ (Nat.succ_pos k) m' rp hsub; omega
    · have hnot : ¬ (if alongX then Bᵢ.dx else Bᵢ.dy) < squareSide t nᵢ := not_lt.mpr hgt.le
      have hne : (if alongX then Bᵢ.dx else Bᵢ.dy) ≠ squareSide t nᵢ := hgt.ne'
      have hs : 0 < squareSide t nᵢ ∧ squareSide t nᵢ < if alongX then Bᵢ.dx else Bᵢ.dy :=
        ⟨squareSide_pos t nᵢ hnᵢ, hgt⟩
      rw [dite_eq_right hnot, dite_eq_right hne, dite_eq_left hs] at h
      set split := Bᵢ.splitAlongAxis alongX (squareSide t nᵢ) hs.1 hs.2
      cases hsub : runAlgB t fuel nᵢ split.1 with
      | incomplete m' rp =>
        simp only [hsub, AlgBResult.incomplete.injEq] at h; obtain ⟨rfl, _⟩ := h
        cases fuel with
        | zero => rw [runAlgB_zero] at hsub; cases hsub; simp
        | succ k => have hstep := ihB t nᵢ split.1 (Nat.succ_pos k) m' rp hsub; omega
      | terminated nNext 𝒞ᵢ rp =>
        simp only [hsub] at h
        have hlt_n := runAlgB_terminated_lt hsub
        have hstep := ihLoop t nNext (ℬᵢ ∪ 𝒞ᵢ) split.2 alongX (combinePlaced nᵢ p rp)
          (hnᵢ.trans (Nat.le_of_succ_le hlt_n)) nextM p' h
        omega

/-- Lower bound on the next unplaced index when `runAlgB` exhausts `fuel ≥ 1`. -/
theorem runAlgB_progress {t : ℝ} {fuel n nextM : ℕ} {B : Box} {p : ℕ → ℝ × ℝ}
    (hf : 1 ≤ fuel) (h : runAlgB t fuel n B = .incomplete nextM p) :
    n + (fuel + 1) / 2 ≤ nextM := (progress_aux fuel).1 t n B hf nextM p h

/-- Lower bound on the next unplaced index when `runAlgBLoop` exhausts `fuel`. -/
theorem runAlgBLoop_progress {t : ℝ} {fuel nᵢ nextM : ℕ} {ℬᵢ : Finset Box} {Bᵢ : Box}
    {alongX : Bool} {p p' : ℕ → ℝ × ℝ} (hnᵢ : 1 ≤ nᵢ)
    (h : runAlgBLoop t fuel nᵢ ℬᵢ Bᵢ alongX p = .incomplete nextM p') :
    nᵢ + fuel / 2 ≤ nextM := (progress_aux fuel).2 t nᵢ ℬᵢ Bᵢ alongX p hnᵢ nextM p' h

/-! ### Canonical termination predicate and extracted outputs -/

/-- Chalcraft's Algorithm `b` terminates on `(t, n, B)` if some finite fuel bound suffices. -/
def AlgBTerminates (t : ℝ) (n : ℕ) (B : Box) : Prop :=
  ∃ fuel, (runAlgB t fuel n B).isTerminated = true

theorem algBTerminates_def (t : ℝ) (n : ℕ) (B : Box) :
    AlgBTerminates t n B = (∃ fuel, (runAlgB t fuel n B).isTerminated = true) :=
  AlgBTerminates.eq_1 t n B

theorem algBTerminates_iff (t : ℝ) (n : ℕ) (B : Box) :
    AlgBTerminates t n B ↔ ∃ fuel m ℬ p, runAlgB t fuel n B = .terminated m ℬ p := by
  constructor
  · rintro ⟨fuel, hf⟩
    cases hres : runAlgB t fuel n B with
    | terminated m ℬ p => exact ⟨fuel, m, ℬ, p, hres⟩
    | incomplete _ _ => simp [hres] at hf
  · rintro ⟨fuel, m, ℬ, p, hres⟩; exact ⟨fuel, by simp [hres]⟩

/-- Fuel witness extracted from a termination proof for Algorithm `b`. -/
noncomputable def chooseTermFuel {t : ℝ} {n : ℕ} {B : Box} (h : AlgBTerminates t n B) : ℕ :=
  Classical.choose (algBTerminates_def t n B ▸ h)

private lemma chooseTermFuel_spec {t : ℝ} {n : ℕ} {B : Box} (h : AlgBTerminates t n B) :
    (runAlgB t (chooseTermFuel h) n B).isTerminated = true :=
  Classical.choose_spec (algBTerminates_def t n B ▸ h)

/-- Terminal index `m_b(n, B)` produced by Algorithm `b` when it terminates (and `n` otherwise). -/
noncomputable def algBM (t : ℝ) (n : ℕ) (B : Box) : ℕ :=
  let _ := Classical.propDecidable (AlgBTerminates t n B)
  if h : AlgBTerminates t n B then (runAlgB t (chooseTermFuel h) n B).nextIdx else n

/-- Remaining box collection `ℬ_b(n, B)` produced by Algorithm `b` when it terminates (and `∅`
otherwise). -/
noncomputable def algBB (t : ℝ) (n : ℕ) (B : Box) : Finset Box :=
  let _ := Classical.propDecidable (AlgBTerminates t n B)
  if h : AlgBTerminates t n B then
    match runAlgB t (chooseTermFuel h) n B with
    | .terminated _ ℬ _ => ℬ
    | .incomplete _ _ => ∅
  else ∅

/-- Canonical corner-placement function `ℕ → ℝ × ℝ` for Algorithm `b`. When Algorithm `b`
terminates, this equals the terminating placement; otherwise at index `j` it takes the placement
at fuel `2 * (j - n) + 1`, by which point `j` has already been placed. -/
noncomputable def algBPlaced (t : ℝ) (n : ℕ) (B : Box) : ℕ → ℝ × ℝ :=
  let _ := Classical.propDecidable (AlgBTerminates t n B)
  if h : AlgBTerminates t n B then (runAlgB t (chooseTermFuel h) n B).placed
  else fun j ↦ (runAlgB t (2 * (j - n) + 1) n B).placed j

theorem algBTerminates_of_runAlgB_terminated {t : ℝ} {fuel n m : ℕ} {B : Box} {ℬ : Finset Box}
    {p : ℕ → ℝ × ℝ} (h : runAlgB t fuel n B = .terminated m ℬ p) : AlgBTerminates t n B :=
  ⟨fuel, by simp [h]⟩

theorem algB_outputs_of_runAlgB_terminated {t : ℝ} {fuel n m : ℕ} {B : Box} {ℬ : Finset Box}
    {p : ℕ → ℝ × ℝ} (h : runAlgB t fuel n B = .terminated m ℬ p) :
    algBM t n B = m ∧ algBB t n B = ℬ ∧ algBPlaced t n B = p := by
  have hterm : AlgBTerminates t n B := algBTerminates_of_runAlgB_terminated h
  let f₀ := chooseTermFuel hterm
  have hf₀ : (runAlgB t f₀ n B).isTerminated = true := chooseTermFuel_spec hterm
  cases h0 : runAlgB t f₀ n B with
  | incomplete _ _ => simp [h0] at hf₀
  | terminated m₀ ℬ₀ p₀ =>
    obtain ⟨pF, hF_eq, rfl⟩ :=
      (runAlgB_mono_fuel_lt (t := t) (n := n) (B := B) (le_max_left fuel f₀)).2.2 m ℬ p h
    obtain ⟨pF', hF_eq', rfl⟩ :=
      (runAlgB_mono_fuel_lt (t := t) (n := n) (B := B) (le_max_right fuel f₀)).2.2 m₀ ℬ₀ p₀ h0
    rw [hF_eq] at hF_eq'; cases hF_eq'
    dsimp only [algBM, algBB, algBPlaced]
    rw [dite_eq_left hterm, dite_eq_left hterm, dite_eq_left hterm]
    change (runAlgB t f₀ n B).nextIdx = m ∧ _ ∧ (runAlgB t f₀ n B).placed = p
    rw [h0]; exact ⟨rfl, rfl, rfl⟩

theorem exists_runAlgB_terminated_of_algBTerminates {t : ℝ} {n : ℕ} {B : Box}
    (hterm : AlgBTerminates t n B) :
    ∃ fuel, runAlgB t fuel n B = .terminated (algBM t n B) (algBB t n B) (algBPlaced t n B) := by
  let f₀ := chooseTermFuel hterm
  have hf₀ : (runAlgB t f₀ n B).isTerminated = true := chooseTermFuel_spec hterm
  cases h0 : runAlgB t f₀ n B with
  | incomplete _ _ => simp [h0] at hf₀
  | terminated m ℬ p =>
    obtain ⟨hm, hℬ, hp⟩ := algB_outputs_of_runAlgB_terminated h0
    subst hm hℬ hp; exact ⟨f₀, h0⟩

private lemma nonterminating_lt_nextIdx {t : ℝ} {n : ℕ} {B : Box}
    (hnt : ¬ AlgBTerminates t n B) {j : ℕ} (hj : n ≤ j) :
    j < (runAlgB t (2 * (j - n) + 1) n B).nextIdx := by
  have hnot : (runAlgB t (2 * (j - n) + 1) n B).isTerminated = false := by
    by_contra ht
    have ht' : (runAlgB t (2 * (j - n) + 1) n B).isTerminated = true := by
      cases hc : (runAlgB t (2 * (j - n) + 1) n B).isTerminated <;> simp_all
    exact hnt ⟨2 * (j - n) + 1, ht'⟩
  cases hres : runAlgB t (2 * (j - n) + 1) n B with
  | terminated _ _ _ => simp [hres] at hnot
  | incomplete nextM p =>
    have hprog := runAlgB_progress (t := t) (n := n) (B := B) (by omega) hres
    rw [AlgBResult.nextIdx_incomplete]; omega

theorem algBPlaced_nonterminating_eq_of_le {t : ℝ} {n : ℕ} {B : Box}
    (hnt : ¬ AlgBTerminates t n B) {j F : ℕ} (hj : n ≤ j) (hF : 2 * (j - n) + 1 ≤ F) :
    algBPlaced t n B j = (runAlgB t F n B).placed j := by
  dsimp only [algBPlaced]; rw [dite_eq_right hnt]
  exact (runAlgB_mono_fuel_lt (t := t) (n := n) (B := B) hF).2.1 j
    (nonterminating_lt_nextIdx hnt hj)

/-! ### Full geometric invariant and Lemma 2 -/

private def LoopInv (t : ℝ) (n : ℕ) (B : Box) (nᵢ : ℕ) (ℬᵢ : Finset Box) (Bᵢ : Box)
    (alongX : Bool) (placed : ℕ → ℝ × ℝ) : Prop :=
  n + 1 ≤ nᵢ ∧ Bᵢ.closedRegion ⊆ B.closedRegion ∧
  (if alongX then Bᵢ.dy else Bᵢ.dx) = squareSide t n ∧ IsDisjointBoxSet ℬᵢ ∧
  (∀ b ∈ ℬᵢ, b.closedRegion ⊆ B.closedRegion) ∧
  (∀ b ∈ ℬᵢ, Disjoint b.openRegion Bᵢ.openRegion) ∧
  (∀ j, n ≤ j → j < nᵢ → squareClosed t (placed j) j ⊆ B.closedRegion) ∧
  (∀ j₁ j₂, n ≤ j₁ → j₁ < nᵢ → n ≤ j₂ → j₂ < nᵢ → j₁ ≠ j₂ →
    Disjoint (squareOpen t (placed j₁) j₁) (squareOpen t (placed j₂) j₂)) ∧
  (∀ j, n ≤ j → j < nᵢ → Disjoint (squareOpen t (placed j) j) Bᵢ.openRegion) ∧
  (∀ b ∈ ℬᵢ, ∀ j, n ≤ j → j < nᵢ → Disjoint b.openRegion (squareOpen t (placed j) j)) ∧
  boxSetArea ℬᵢ + Bᵢ.area + ∑ j ∈ Finset.Ico n nᵢ, (squareSide t j) ^ 2 = B.area ∧
  boxSetHeight ℬᵢ ≤ ∑ j ∈ Finset.Ico (n + 1) nᵢ, squareSide t j

private def AlgBPost (t : ℝ) (fuel n : ℕ) (B : Box) (res : AlgBResult) : Prop :=
  n ≤ res.nextIdx ∧ (1 ≤ fuel → n + 1 ≤ res.nextIdx) ∧
  (∀ j, n ≤ j → j < res.nextIdx → squareClosed t (res.placed j) j ⊆ B.closedRegion) ∧
  (∀ j₁ j₂, n ≤ j₁ → j₁ < res.nextIdx → n ≤ j₂ → j₂ < res.nextIdx → j₁ ≠ j₂ →
    Disjoint (squareOpen t (res.placed j₁) j₁) (squareOpen t (res.placed j₂) j₂)) ∧
  (∀ m ℬ p, res = .terminated m ℬ p →
    n + 1 ≤ m ∧ IsDisjointBoxSet ℬ ∧ (∀ b ∈ ℬ, b.closedRegion ⊆ B.closedRegion) ∧
    (∀ b ∈ ℬ, ∀ j, n ≤ j → j < m → Disjoint b.openRegion (squareOpen t (p j) j)) ∧
    boxSetArea ℬ + ∑ j ∈ Finset.Ico n m, (squareSide t j) ^ 2 = B.area ∧
    boxSetHeight ℬ ≤ ∑ j ∈ Finset.Ico n m, squareSide t j)

private def LoopPost (t : ℝ) (n : ℕ) (B : Box) (nᵢ : ℕ) (res : AlgBResult) : Prop :=
  nᵢ ≤ res.nextIdx ∧
  (∀ j, n ≤ j → j < res.nextIdx → squareClosed t (res.placed j) j ⊆ B.closedRegion) ∧
  (∀ j₁ j₂, n ≤ j₁ → j₁ < res.nextIdx → n ≤ j₂ → j₂ < res.nextIdx → j₁ ≠ j₂ →
    Disjoint (squareOpen t (res.placed j₁) j₁) (squareOpen t (res.placed j₂) j₂)) ∧
  (∀ m ℬ p, res = .terminated m ℬ p →
    nᵢ ≤ m ∧ IsDisjointBoxSet ℬ ∧ (∀ b ∈ ℬ, b.closedRegion ⊆ B.closedRegion) ∧
    (∀ b ∈ ℬ, ∀ j, n ≤ j → j < m → Disjoint b.openRegion (squareOpen t (p j) j)) ∧
    boxSetArea ℬ + ∑ j ∈ Finset.Ico n m, (squareSide t j) ^ 2 = B.area ∧
    boxSetHeight ℬ ≤ ∑ j ∈ Finset.Ico n m, squareSide t j)

private lemma inv_aux (fuel : ℕ) :
    (∀ t n B, 0 ≤ t → 1 ≤ n → B.width = squareSide t n →
      AlgBPost t fuel n B (runAlgB t fuel n B)) ∧
    (∀ t n B nᵢ ℬᵢ Bᵢ alongX placed, 0 ≤ t → 1 ≤ n →
      LoopInv t n B nᵢ ℬᵢ Bᵢ alongX placed →
      LoopPost t n B nᵢ (runAlgBLoop t fuel nᵢ ℬᵢ Bᵢ alongX placed)) := by
  induction fuel with
  | zero =>
    refine ⟨fun t n B _ _ _ ↦ ?_, fun t n B nᵢ ℬᵢ Bᵢ alongX placed _ _ hinv ↦ ?_⟩
    · rw [runAlgB_zero]; simp only [AlgBPost, AlgBResult.nextIdx_incomplete]
      refine ⟨le_rfl, fun h ↦ by omega, fun j hj1 hj2 ↦ by omega,
        fun j₁ j₂ _ hj1 _ _ _ ↦ by omega, fun _ _ _ h ↦ by cases h⟩
    · rw [runAlgBLoop_zero]; rcases hinv with ⟨_, _, _, _, _, _, hsq, hsq_disj, _, _, _, _⟩
      exact ⟨le_rfl, hsq, hsq_disj, fun _ _ _ h ↦ by cases h⟩
  | succ fuel ih =>
    rcases ih with ⟨ihB, ihLoop⟩
    have hB : ∀ t n B, 0 ≤ t → 1 ≤ n → B.width = squareSide t n →
        AlgBPost t (fuel + 1) n B (runAlgB t (fuel + 1) n B) := by
      intro t n B ht hn hBw; rw [runAlgB_succ]
      set placed₀ : ℕ → ℝ × ℝ := fun j ↦ if j = n then B.snugSquarePos else (0, 0)
      have hsnug_sub : squareClosed t (placed₀ n) n ⊆ B.closedRegion := by
        have hpos : placed₀ n = B.snugSquarePos := by simp [placed₀]
        rw [hpos, squareClosed_eq_snugSquare hBw]; exact B.snugSquare_closedRegion_subset
      cases hrem : B.remAfterSnug? with
      | none =>
        simp only [AlgBPost, AlgBResult.nextIdx_terminated, AlgBResult.placed_terminated]
        have hdxdy : B.dx = B.dy := (Box.remAfterSnug?_eq_none_iff B).mp hrem
        have harea : (squareSide t n) ^ 2 = B.area := by
          rw [← hBw, Box.width_eq, Box.area_eq, hdxdy, min_self, sq]
        refine ⟨Nat.le_succ n, fun _ ↦ le_rfl,
          fun j hj1 hj2 ↦ by cases (show j = n by omega); exact hsnug_sub,
          fun j₁ j₂ hj1 hj1' hj2 hj2' hne ↦ by exfalso; omega, fun m ℬ p hm ↦ ?_⟩
        cases hm
        refine ⟨le_rfl, isDisjointBoxSet_iff.mpr fun _ hb ↦ by simp at hb,
          fun _ hb ↦ by simp at hb,
          fun _ hb ↦ by simp at hb,
          by rw [boxSetArea_empty, zero_add, Nat.Ico_succ_singleton, Finset.sum_singleton, harea],
          by simp only [boxSetHeight_empty, Nat.Ico_succ_singleton, Finset.sum_singleton]
             exact (squareSide_pos t n hn).le⟩
      | some B₁ =>
        dsimp only; set alongX : Bool := decide (B.dy < B.dx)
        have hB₁_disj : Disjoint (squareOpen t (placed₀ n) n) B₁.openRegion := by
          have hpos : placed₀ n = B.snugSquarePos := by simp [placed₀]
          rw [hpos, squareOpen_eq_snugSquare hBw]; exact Box.remAfterSnug?_disjoint_snugSquare hrem
        have hB₁_area : boxSetArea ∅ + B₁.area + ∑ j ∈ Finset.Ico n (n + 1), (squareSide t j) ^ 2 =
            B.area := by
          have hadd := Box.remAfterSnug?_area_add hrem
          rw [boxSetArea_empty, zero_add, Nat.Ico_succ_singleton, Finset.sum_singleton, ← hBw]
          exact hadd
        have hloop_inv : LoopInv t n B (n + 1) ∅ B₁ alongX placed₀ :=
          ⟨le_rfl, Box.remAfterSnug?_closedRegion_subset hrem,
            (remAfterSnug?_side_eq_width hrem).trans hBw,
            isDisjointBoxSet_iff.mpr fun _ hb ↦ by simp at hb,
            fun _ hb ↦ by simp at hb, fun _ hb ↦ by simp at hb,
            fun j hj1 hj2 ↦ by cases (show j = n by omega); exact hsnug_sub,
            fun j₁ j₂ hj1 hj1' hj2 hj2' hne ↦ by exfalso; omega,
            fun j hj1 hj2 ↦ by cases (show j = n by omega); exact hB₁_disj,
            fun _ hb ↦ by simp at hb, hB₁_area, by simp⟩
        obtain ⟨hidx, hsq, hsq_disj, hterm⟩ :=
          ihLoop t n B (n + 1) ∅ B₁ alongX placed₀ ht hn hloop_inv
        exact ⟨(Nat.le_succ n).trans hidx, fun _ ↦ hidx, hsq, hsq_disj, hterm⟩
    refine ⟨hB, fun t n B nᵢ ℬᵢ Bᵢ alongX placed ht hn hinv ↦ ?_⟩
    rcases hinv with ⟨hn_le, hBᵢ_sub, hBᵢ_side, hℬᵢ_disj, hℬᵢ_sub, hℬᵢ_Bᵢ, hsq, hsq_disj,
      hsq_Bᵢ, hℬᵢ_sq, harea, hht⟩
    have hnᵢ : 1 ≤ nᵢ := hn.trans (Nat.le_of_succ_le hn_le)
    have hs_le_n : squareSide t nᵢ ≤ squareSide t n :=
      squareSide_antitoneOn t ht (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr (hn.trans (by omega)))
        (by omega)
    rw [runAlgBLoop_succ]; dsimp only
    rcases lt_trichotomy (if alongX then Bᵢ.dx else Bᵢ.dy) (squareSide t nᵢ) with hlt | heq | hgt
    · rw [dite_eq_left hlt]
      simp only [LoopPost, AlgBResult.nextIdx_terminated, AlgBResult.placed_terminated]
      refine ⟨le_rfl, hsq, hsq_disj, fun m ℬ p hm ↦ ?_⟩
      cases hm
      have hBᵢ_notMem : Bᵢ ∉ ℬᵢ := notMem_of_disjoint_openRegion hℬᵢ_Bᵢ
      have hBᵢ_height : Bᵢ.height = squareSide t n := by
        have hx_le : (if alongX then Bᵢ.dx else Bᵢ.dy) ≤ squareSide t n := hlt.le.trans hs_le_n
        cases hal : alongX
        · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hBᵢ_side hx_le
          rw [Box.height_eq, hBᵢ_side, max_eq_left hx_le]
        · simp only [hal, ↓reduceIte] at hBᵢ_side hx_le
          rw [Box.height_eq, hBᵢ_side, max_eq_right hx_le]
      refine ⟨le_rfl, isDisjointBoxSet_iff.mpr fun b₁ hb₁ b₂ hb₂ hne ↦ ?_,
        fun b hb ↦ by rcases Finset.mem_insert.mp hb with rfl | h <;>
          [exact hBᵢ_sub; exact hℬᵢ_sub b h],
        fun b hb j hj1 hj2 ↦ by rcases Finset.mem_insert.mp hb with rfl | h <;>
          [exact (hsq_Bᵢ j hj1 hj2).symm; exact hℬᵢ_sq b h j hj1 hj2],
        by rw [boxSetArea_insert hBᵢ_notMem]; linarith [harea], ?_⟩
      · rcases Finset.mem_insert.mp hb₁ with rfl | h₁ <;>
          rcases Finset.mem_insert.mp hb₂ with rfl | h₂
        · exact absurd rfl hne
        · exact (hℬᵢ_Bᵢ b₂ h₂).symm
        · exact hℬᵢ_Bᵢ b₁ h₁
        · exact isDisjointBoxSet_iff.mp hℬᵢ_disj b₁ h₁ b₂ h₂ hne
      · rw [boxSetHeight_insert hBᵢ_notMem, hBᵢ_height]
        have hsum_split :=
          (Finset.sum_eq_sum_Ico_succ_bot (by omega : n < nᵢ) (fun j ↦ squareSide t j)).symm
        linarith [hht, hsum_split]
    · have hnot : ¬ (if alongX then Bᵢ.dx else Bᵢ.dy) < squareSide t nᵢ := not_lt.mpr heq.ge
      rw [dite_eq_right hnot, dite_eq_left heq]
      have hBᵢ_w : Bᵢ.width = squareSide t nᵢ := by
        cases hal : alongX
        · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hBᵢ_side heq
          rw [Box.width_eq, hBᵢ_side, heq, min_eq_right hs_le_n]
        · simp only [hal, ↓reduceIte] at hBᵢ_side heq
          rw [Box.width_eq, hBᵢ_side, heq, min_eq_left hs_le_n]
      have hsub_post := ihB t nᵢ Bᵢ ht hnᵢ hBᵢ_w
      cases hsub : runAlgB t fuel nᵢ Bᵢ with
      | incomplete m' rp =>
        simp only [AlgBPost, hsub, AlgBResult.nextIdx_incomplete,
          AlgBResult.placed_incomplete] at hsub_post
        dsimp only [LoopPost, AlgBResult.nextIdx, AlgBResult.placed]
        rcases hsub_post with ⟨hidx, _, hsub_sq, hsub_disj, _⟩
        exact ⟨hidx, combinePlaced_closedRegion_subset hsq hsub_sq hBᵢ_sub,
          combinePlaced_openRegion_disjoint hsq_disj hsub_sq hsub_disj hsq_Bᵢ Set.Subset.rfl,
          fun _ _ _ h ↦ by cases h⟩
      | terminated nNext 𝒞ᵢ rp =>
        simp only [AlgBPost, hsub, AlgBResult.nextIdx_terminated,
          AlgBResult.placed_terminated] at hsub_post
        dsimp only [LoopPost, AlgBResult.nextIdx, AlgBResult.placed]
        rcases hsub_post with ⟨hidx, _, hsub_sq, hsub_disj, hsub_term⟩
        obtain ⟨hnNext, h𝒞_disj, h𝒞_sub, h𝒞_sq, h𝒞_area, h𝒞_ht⟩ := hsub_term nNext 𝒞ᵢ rp rfl
        have h𝒞_open_sub : ∀ c ∈ 𝒞ᵢ, c.openRegion ⊆ Bᵢ.openRegion := fun c hc ↦
          openRegion_subset_of_closedRegion_subset (h𝒞_sub c hc)
        have hdisj_fin : Disjoint ℬᵢ 𝒞ᵢ := finset_disjoint_of_openRegion_disjoint fun b hb c hc ↦
          (hℬᵢ_Bᵢ b hb).mono_right (h𝒞_open_sub c hc)
        refine ⟨hidx, combinePlaced_closedRegion_subset hsq hsub_sq hBᵢ_sub,
          combinePlaced_openRegion_disjoint hsq_disj hsub_sq hsub_disj hsq_Bᵢ Set.Subset.rfl,
          fun m ℬ p hm ↦ ?_⟩
        cases hm
        refine ⟨hidx, isDisjointBoxSet_union_of_sub hℬᵢ_disj h𝒞_disj hℬᵢ_Bᵢ h𝒞_open_sub
            Set.Subset.rfl,
          fun b hb ↦ by rcases Finset.mem_union.mp hb with h | h <;>
            [exact hℬᵢ_sub b h; exact (h𝒞_sub b h).trans hBᵢ_sub],
          combinePlaced_boxSet_disjoint hℬᵢ_sq hℬᵢ_Bᵢ hsub_sq hsq_Bᵢ h𝒞_open_sub Set.Subset.rfl
            h𝒞_sq, ?_, ?_⟩
        · rw [boxSetArea_union_disjoint hdisj_fin,
            ← Finset.sum_Ico_consecutive (fun j ↦ (squareSide t j) ^ 2)
              (by omega : n ≤ nᵢ) hidx]
          linarith [harea, h𝒞_area]
        · rw [boxSetHeight_union_disjoint hdisj_fin]
          have hsum_tail := Finset.sum_Ico_consecutive (fun j ↦ squareSide t j)
            (by omega : n + 1 ≤ nᵢ) hidx
          have hsum_all := Finset.sum_eq_sum_Ico_succ_bot
            (by omega : n < nNext) (fun j ↦ squareSide t j)
          have hsn_nonneg : 0 ≤ squareSide t n := (squareSide_pos t n hn).le
          linarith [hht, h𝒞_ht, hsum_tail, hsum_all, hsn_nonneg]
    · have hnot : ¬ (if alongX then Bᵢ.dx else Bᵢ.dy) < squareSide t nᵢ := not_lt.mpr hgt.le
      have hne : (if alongX then Bᵢ.dx else Bᵢ.dy) ≠ squareSide t nᵢ := hgt.ne'
      have hs : 0 < squareSide t nᵢ ∧ squareSide t nᵢ < if alongX then Bᵢ.dx else Bᵢ.dy :=
        ⟨squareSide_pos t nᵢ hnᵢ, hgt⟩
      rw [dite_eq_right hnot, dite_eq_right hne, dite_eq_left hs]
      set split := Bᵢ.splitAlongAxis alongX (squareSide t nᵢ) hs.1 hs.2
      set Cᵢ := split.1; set BNext := split.2
      have hCᵢ_sub := Box.splitAlongAxis_fst_closedRegion_subset Bᵢ alongX (squareSide t nᵢ) hs.1
        hs.2
      have hBNext_sub := Box.splitAlongAxis_snd_closedRegion_subset Bᵢ alongX (squareSide t nᵢ) hs.1
        hs.2
      have hCᵢ_open_sub := openRegion_subset_of_closedRegion_subset hCᵢ_sub
      have hBNext_open_sub := openRegion_subset_of_closedRegion_subset hBNext_sub
      have hsplit_disj := Box.splitAlongAxis_disjoint Bᵢ alongX (squareSide t nᵢ) hs.1 hs.2
      have hsplit_area := Box.splitAlongAxis_area_add Bᵢ alongX (squareSide t nᵢ) hs.1 hs.2
      have hCᵢ_w : Cᵢ.width = squareSide t nᵢ := by
        cases hal : alongX
        · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hBᵢ_side
          have hs_lt : squareSide t nᵢ < Bᵢ.dy := by simpa [hal] using hs.2
          have hCdx : Cᵢ.dx = squareSide t n := by
            simpa [Cᵢ, split, hal] using (Box.splitAlongAxis_false_fst_dx Bᵢ (squareSide t nᵢ)
              hs.1 hs_lt).trans hBᵢ_side
          have hCdy : Cᵢ.dy = squareSide t nᵢ := by simp [Cᵢ, split, hal]
          rw [Box.width_eq, hCdx, hCdy, min_eq_right hs_le_n]
        · simp only [hal, ↓reduceIte] at hBᵢ_side
          have hs_lt : squareSide t nᵢ < Bᵢ.dx := by simpa [hal] using hs.2
          have hCdx : Cᵢ.dx = squareSide t nᵢ := by simp [Cᵢ, split, hal]
          have hCdy : Cᵢ.dy = squareSide t n := by
            simpa [Cᵢ, split, hal] using (Box.splitAlongAxis_true_fst_dy Bᵢ (squareSide t nᵢ)
              hs.1 hs_lt).trans hBᵢ_side
          rw [Box.width_eq, hCdx, hCdy, min_eq_left hs_le_n]
      have hsub_post := ihB t nᵢ Cᵢ ht hnᵢ hCᵢ_w
      cases hsub : runAlgB t fuel nᵢ Cᵢ with
      | incomplete m' rp =>
        simp only [AlgBPost, hsub, AlgBResult.nextIdx_incomplete,
          AlgBResult.placed_incomplete] at hsub_post
        dsimp only [LoopPost, AlgBResult.nextIdx, AlgBResult.placed]
        rcases hsub_post with ⟨hidx, _, hsub_sq, hsub_disj, _⟩
        exact ⟨hidx, combinePlaced_closedRegion_subset hsq hsub_sq (hCᵢ_sub.trans hBᵢ_sub),
          combinePlaced_openRegion_disjoint hsq_disj hsub_sq hsub_disj hsq_Bᵢ hCᵢ_open_sub,
          fun _ _ _ h ↦ by cases h⟩
      | terminated nNext 𝒞ᵢ rp =>
        simp only [AlgBPost, hsub, AlgBResult.nextIdx_terminated,
          AlgBResult.placed_terminated] at hsub_post
        dsimp only [LoopPost]
        rcases hsub_post with ⟨hidx, _, hsub_sq, hsub_disj, hsub_term⟩
        obtain ⟨hnNext, h𝒞_disj, h𝒞_sub, h𝒞_sq, h𝒞_area, h𝒞_ht⟩ := hsub_term nNext 𝒞ᵢ rp rfl
        have h𝒞_open_sub : ∀ c ∈ 𝒞ᵢ, c.openRegion ⊆ Cᵢ.openRegion := fun c hc ↦
          openRegion_subset_of_closedRegion_subset (h𝒞_sub c hc)
        have hdisj_fin : Disjoint ℬᵢ 𝒞ᵢ := finset_disjoint_of_openRegion_disjoint fun b hb c hc ↦
          (hℬᵢ_Bᵢ b hb).mono_right ((h𝒞_open_sub c hc).trans hCᵢ_open_sub)
        have hBNext_side : (if alongX then BNext.dy else BNext.dx) = squareSide t n := by
          cases hal : alongX
          · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hBᵢ_side ⊢
            have hs_lt : squareSide t nᵢ < Bᵢ.dy := by simpa [hal] using hs.2
            simpa [BNext, split, hal] using (Box.splitAlongAxis_false_snd_dx Bᵢ (squareSide t nᵢ)
              hs.1 hs_lt).trans hBᵢ_side
          · simp only [hal, ↓reduceIte] at hBᵢ_side ⊢
            have hs_lt : squareSide t nᵢ < Bᵢ.dx := by simpa [hal] using hs.2
            simpa [BNext, split, hal] using (Box.splitAlongAxis_true_snd_dy Bᵢ (squareSide t nᵢ)
              hs.1 hs_lt).trans hBᵢ_side
        have hnext_inv :
            LoopInv t n B nNext (ℬᵢ ∪ 𝒞ᵢ) BNext alongX (combinePlaced nᵢ placed rp) := by
          refine ⟨by omega, hBNext_sub.trans hBᵢ_sub, hBNext_side,
            isDisjointBoxSet_union_of_sub hℬᵢ_disj h𝒞_disj hℬᵢ_Bᵢ h𝒞_open_sub hCᵢ_open_sub,
            fun b hb ↦ by rcases Finset.mem_union.mp hb with h | h <;>
              [exact hℬᵢ_sub b h; exact (h𝒞_sub b h).trans (hCᵢ_sub.trans hBᵢ_sub)],
            fun b hb ↦ by rcases Finset.mem_union.mp hb with h | h <;>
              [exact (hℬᵢ_Bᵢ b h).mono_right hBNext_open_sub;
               exact hsplit_disj.mono_left (h𝒞_open_sub b h)],
            combinePlaced_closedRegion_subset hsq hsub_sq (hCᵢ_sub.trans hBᵢ_sub),
            combinePlaced_openRegion_disjoint hsq_disj hsub_sq hsub_disj hsq_Bᵢ hCᵢ_open_sub,
            fun j hj1 hj2 ↦ by
              rcases lt_or_ge j nᵢ with hjn | hnj
              · rw [combinePlaced_lt placed rp hjn]
                exact (hsq_Bᵢ j hj1 hjn).mono_right hBNext_open_sub
              · rw [combinePlaced_ge placed rp hnj]
                exact hsplit_disj.mono_left
                  (squareOpen_subset_openRegion_of_closed (hsub_sq j hnj hj2)),
            combinePlaced_boxSet_disjoint hℬᵢ_sq hℬᵢ_Bᵢ hsub_sq hsq_Bᵢ h𝒞_open_sub hCᵢ_open_sub
              h𝒞_sq, ?_, ?_⟩
          · rw [boxSetArea_union_disjoint hdisj_fin, ← Finset.sum_Ico_consecutive
              (fun j ↦ (squareSide t j) ^ 2) (by omega : n ≤ nᵢ) hidx]
            linarith [harea, h𝒞_area, hsplit_area]
          · rw [boxSetHeight_union_disjoint hdisj_fin, ← Finset.sum_Ico_consecutive
              (fun j ↦ squareSide t j) (by omega : n + 1 ≤ nᵢ) hidx]
            linarith [hht, h𝒞_ht]
        obtain ⟨hrec_idx, hrec_sq, hrec_disj, hrec_term⟩ :=
          ihLoop t n B nNext (ℬᵢ ∪ 𝒞ᵢ) BNext alongX (combinePlaced nᵢ placed rp) ht hn hnext_inv
        exact ⟨hidx.trans hrec_idx, hrec_sq, hrec_disj, fun m ℬ p hm ↦ by
          obtain ⟨hm_ge, h1, h2, h3, h4, h5⟩ := hrec_term m ℬ p hm
          exact ⟨hidx.trans hm_ge, h1, h2, h3, h4, h5⟩⟩

/-- Full geometric invariant of `runAlgB` for `0 ≤ t`, `1 ≤ n`, and `B.width = squareSide t n`. -/
theorem runAlgB_inv {t : ℝ} {fuel n : ℕ} {B : Box} (ht : 0 ≤ t) (hn : 1 ≤ n)
    (hBw : B.width = squareSide t n) :
    let res := runAlgB t fuel n B
    n ≤ res.nextIdx ∧
    (1 ≤ fuel → n + 1 ≤ res.nextIdx) ∧
    (∀ j, n ≤ j → j < res.nextIdx → squareClosed t (res.placed j) j ⊆ B.closedRegion) ∧
    (∀ j₁ j₂, n ≤ j₁ → j₁ < res.nextIdx → n ≤ j₂ → j₂ < res.nextIdx → j₁ ≠ j₂ →
      Disjoint (squareOpen t (res.placed j₁) j₁) (squareOpen t (res.placed j₂) j₂)) ∧
    (∀ m ℬ p, res = .terminated m ℬ p →
      n + 1 ≤ m ∧
      IsDisjointBoxSet ℬ ∧
      (∀ b ∈ ℬ, b.closedRegion ⊆ B.closedRegion) ∧
      (∀ b ∈ ℬ, ∀ j, n ≤ j → j < m → Disjoint b.openRegion (squareOpen t (p j) j)) ∧
      boxSetArea ℬ + ∑ j ∈ Finset.Ico n m, (squareSide t j) ^ 2 = B.area ∧
      boxSetHeight ℬ ≤ ∑ j ∈ Finset.Ico n m, squareSide t j) :=
  (inv_aux fuel).1 t n B ht hn hBw

/-! ### Terminating specification, Lemma 2, and non-terminating packing -/

/-- Full specification of Chalcraft's Algorithm `b` in the terminating case, including index
strictness, square containment and open-interior disjointness, remaining-box disjointness and
containment, area conservation, and the height bound. -/
theorem algB_terminated_spec {t : ℝ} {n : ℕ} {B : Box} (hterm : AlgBTerminates t n B)
    (ht : 0 ≤ t) (hn : 1 ≤ n) (hBw : B.width = squareSide t n) :
    n < algBM t n B ∧
    (∀ j, n ≤ j → j < algBM t n B → squareClosed t (algBPlaced t n B j) j ⊆ B.closedRegion) ∧
    (∀ j₁ j₂, n ≤ j₁ → j₁ < algBM t n B → n ≤ j₂ → j₂ < algBM t n B → j₁ ≠ j₂ →
      Disjoint (squareOpen t (algBPlaced t n B j₁) j₁)
        (squareOpen t (algBPlaced t n B j₂) j₂)) ∧
    IsDisjointBoxSet (algBB t n B) ∧
    (∀ b ∈ algBB t n B, b.closedRegion ⊆ B.closedRegion) ∧
    (∀ b ∈ algBB t n B, ∀ j, n ≤ j → j < algBM t n B →
      Disjoint b.openRegion (squareOpen t (algBPlaced t n B j) j)) ∧
    boxSetArea (algBB t n B) + ∑ j ∈ Finset.Ico n (algBM t n B), (squareSide t j) ^ 2 = B.area ∧
    boxSetHeight (algBB t n B) ≤ ∑ j ∈ Finset.Ico n (algBM t n B), squareSide t j := by
  obtain ⟨fuel, hres⟩ := exists_runAlgB_terminated_of_algBTerminates hterm
  obtain ⟨_, _, hsq, hsq_disj, hterm_inv⟩ := runAlgB_inv (fuel := fuel) ht hn hBw
  obtain ⟨hm_ge, hℬ_disj, hℬ_sub, hℬ_sq, harea, hht⟩ :=
    hterm_inv (algBM t n B) (algBB t n B) (algBPlaced t n B) hres
  simp only [hres, AlgBResult.nextIdx_terminated, AlgBResult.placed_terminated] at hsq hsq_disj
  exact ⟨Nat.lt_of_succ_le hm_ge, hsq, hsq_disj, hℬ_disj, hℬ_sub, hℬ_sq, harea, hht⟩

/-- Height estimate for the remaining boxes produced by a terminating run of Algorithm `b`. -/
theorem lemma2_algB_height_le {t : ℝ} {n : ℕ} {B : Box} (hterm : AlgBTerminates t n B)
    (ht : 0 ≤ t) (hn : 1 ≤ n) (hBw : B.width = squareSide t n) :
    boxSetHeight (algBB t n B) ≤ ∑ j ∈ Finset.Ico n (algBM t n B), squareSide t j :=
  (algB_terminated_spec hterm ht hn hBw).2.2.2.2.2.2.2

/-- Area conservation identity for a terminating run of Algorithm `b`. -/
theorem algB_terminated_area_eq {t : ℝ} {n : ℕ} {B : Box} (hterm : AlgBTerminates t n B)
    (ht : 0 ≤ t) (hn : 1 ≤ n) (hBw : B.width = squareSide t n) :
    boxSetArea (algBB t n B) + ∑ j ∈ Finset.Ico n (algBM t n B), (squareSide t j) ^ 2 = B.area :=
  (algB_terminated_spec hterm ht hn hBw).2.2.2.2.2.2.1

/-- Full specification of Chalcraft's Algorithm `b` in the non-terminating case: `algBPlaced`
packs all squares `{S^t_j | j ≥ n}` inside `B` with pairwise disjoint open interiors. -/
theorem algB_nonterminating_spec {t : ℝ} {n : ℕ} {B : Box} (hnt : ¬ AlgBTerminates t n B)
    (ht : 0 ≤ t) (hn : 1 ≤ n) (hBw : B.width = squareSide t n) :
    (∀ j, n ≤ j → squareClosed t (algBPlaced t n B j) j ⊆ B.closedRegion) ∧
    (∀ j₁ j₂, n ≤ j₁ → n ≤ j₂ → j₁ ≠ j₂ →
      Disjoint (squareOpen t (algBPlaced t n B j₁) j₁)
        (squareOpen t (algBPlaced t n B j₂) j₂)) := by
  refine ⟨fun j hj ↦ ?_, fun j₁ j₂ hj₁ hj₂ hne ↦ ?_⟩
  · let F := 2 * (j - n) + 1
    rw [algBPlaced_nonterminating_eq_of_le hnt hj (le_rfl : F ≤ F)]
    exact (runAlgB_inv (fuel := F) ht hn hBw).2.2.1 j hj (nonterminating_lt_nextIdx hnt hj)
  · let F₁ := 2 * (j₁ - n) + 1
    let F₂ := 2 * (j₂ - n) + 1
    let F := max F₁ F₂
    have hj₁_lt : j₁ < (runAlgB t F n B).nextIdx :=
      (nonterminating_lt_nextIdx hnt hj₁).trans_le (runAlgB_mono_fuel (le_max_left F₁ F₂)).1
    have hj₂_lt : j₂ < (runAlgB t F n B).nextIdx :=
      (nonterminating_lt_nextIdx hnt hj₂).trans_le (runAlgB_mono_fuel (le_max_right F₁ F₂)).1
    rw [algBPlaced_nonterminating_eq_of_le hnt hj₁ (le_max_left F₁ F₂),
      algBPlaced_nonterminating_eq_of_le hnt hj₂ (le_max_right F₁ F₂)]
    exact (runAlgB_inv (fuel := F) ht hn hBw).2.2.2.1 j₁ j₂ hj₁ hj₁_lt hj₂ hj₂_lt hne

/-- Rectangle-packing bridge for a terminating run of Algorithm `b` over `{j | n ≤ j < algBM}`. -/
theorem algB_terminated_rectPacking {t : ℝ} {n : ℕ} {B : Box} (hterm : AlgBTerminates t n B)
    (ht : 0 ≤ t) (hn : 1 ≤ n) (hBw : B.width = squareSide t n) :
    EuclideanGeometry.IsAxisParallelRectPackingInBox
      (fun j : {j : ℕ // n ≤ j ∧ j < algBM t n B} ↦ squareSide t j.1)
      (fun j : {j : ℕ // n ≤ j ∧ j < algBM t n B} ↦ squareSide t j.1)
      B.x₀ B.y₀ B.dx B.dy
      (fun j ↦ (algBPlaced t n B j.1).1) (fun j ↦ (algBPlaced t n B j.1).2) := by
  rw [EuclideanGeometry.isAxisParallelRectPackingInBox_iff_Icc_disjoint_Ioo
    B.dx_pos.le B.dy_pos.le]
  have hspec := algB_terminated_spec hterm ht hn hBw
  exact ⟨fun j _ ↦ by
      have hsub := hspec.2.1 j.1 j.2.1 j.2.2
      rwa [squareClosed_eq, Box.closedRegion_def] at hsub,
    fun j₁ j₂ hne _ _ ↦ by
      have hdisj := hspec.2.2.1 j₁.1 j₂.1 j₁.2.1 j₁.2.2 j₂.2.1 j₂.2.2 (fun h ↦ hne (Subtype.ext h))
      rwa [squareOpen_eq, squareOpen_eq] at hdisj⟩

/-- Rectangle-packing bridge for a non-terminating run of Algorithm `b` over `{j | n ≤ j}`. -/
theorem algB_nonterminating_rectPacking {t : ℝ} {n : ℕ} {B : Box}
    (hnt : ¬ AlgBTerminates t n B) (ht : 0 ≤ t) (hn : 1 ≤ n) (hBw : B.width = squareSide t n) :
    EuclideanGeometry.IsAxisParallelRectPackingInBox
      (fun j : {j : ℕ // n ≤ j} ↦ squareSide t j.1)
      (fun j : {j : ℕ // n ≤ j} ↦ squareSide t j.1) B.x₀ B.y₀ B.dx B.dy
      (fun j ↦ (algBPlaced t n B j.1).1) (fun j ↦ (algBPlaced t n B j.1).2) := by
  rw [EuclideanGeometry.isAxisParallelRectPackingInBox_iff_Icc_disjoint_Ioo
    B.dx_pos.le B.dy_pos.le]
  have hspec := algB_nonterminating_spec hnt ht hn hBw
  exact ⟨fun j _ ↦ by
      have hsub := hspec.1 j.1 j.2
      rwa [squareClosed_eq, Box.closedRegion_def] at hsub,
    fun j₁ j₂ hne _ _ ↦ by
      have hdisj := hspec.2 j₁.1 j₂.1 j₁.2 j₂.2 (fun h ↦ hne (Subtype.ext h))
      rwa [squareOpen_eq, squareOpen_eq] at hdisj⟩

end Papers.arxiv_2212_04121

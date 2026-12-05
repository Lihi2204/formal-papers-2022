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
public import Papers.arxiv_2212_04121.AlgorithmB

import Mathlib.Tactic

/-!
# Chalcraft's Algorithm `c`, Lemma 4, and Lemma 5

Formalizes Chalcraft's outer packing procedure (Algorithm `c`), the non-failure criterion
(Lemma 4), and the global invariant and infinite packing theorem (Lemma 5) from Antal Joós,
*Perfect packing of squares*.

## Main declarations

- `defaultBoxPicker`, `defaultBoxPicker_mem`: canonical tie-breaking selector for box sets.
- `AlgCState`, `algCStep`, `runAlgC`, `runAlgCVerbatim`: deterministic step execution of
  Algorithm `c` using `Box.splitPrefix` and `AlgBTerminates`/`algBM`/`algBB`/`algBPlaced`,
  together with `runAlgCVerbatim` recording the literal `(c1)` index `n₁ = n + 1`.
- `runAlgC_absorbed_stable`, `runAlgC_failed_stable`, `runAlgC_mono`, `runAlgC_placed_eq_of_le`,
  `runAlgC_placed_lt`: stabilization and prefix-consistency API across step counts.
- `lemma4_not_fail_of_area_height`: Lemma 4 non-failure bound at step `(c4)`.
- `lemma5_inv`, `algCPlaced`, `lemma5_algC_packs_into_boxSet`, `lemma5_algC_rectPackingInBox`:
  Lemma 5 loop invariant, infinite packing of `{S^t_j | j ≥ n}` into `ℬ`, and
  `EuclideanGeometry.IsAxisParallelRectPackingInBox` bridge.

## Source correspondence

- Section 4 (Chalcraft's Algorithm `c`, `(c1)–(c17)`): `AlgCState`, `algCStep`, `runAlgC`,
  `runAlgCVerbatim`.
- Section 5, Lemma 4: `lemma4_not_fail_of_area_height`.
- Section 5, Lemma 5: `lemma5_inv`, `lemma5_algC_packs_into_boxSet`,
  `lemma5_algC_rectPackingInBox`.

## Formalization Notes

Section 4, step `(c1)` writes `n₁ = n + 1` instead of `n₁ = n`; `runAlgC` starts from the
repaired initial index `n₁ = n`, whereas `runAlgCVerbatim` preserves the literal `n₁ = n + 1`.
-/

public section

open PaperLib

namespace Papers.arxiv_2212_04121

/-! ### Tie-breaking selector and Algorithm `c` state -/

/-- Canonical tie-breaking selector choosing an arbitrary element from a nonempty finite set of
boxes. -/
noncomputable def defaultBoxPicker (S : Finset Box) (hS : S.Nonempty) : Box :=
  hS.choose

/-- The box returned by `defaultBoxPicker` belongs to the nonempty candidate set. -/
theorem defaultBoxPicker_mem (S : Finset Box) (hS : S.Nonempty) :
    defaultBoxPicker S hS ∈ S :=
  hS.choose_spec

/-- Execution state of Chalcraft's Algorithm `c`: still running with next unplaced square index
`nᵢ`, remaining boxes `ℬᵢ`, and accumulated placements `placed`; absorbed into an infinite run of
Algorithm `b`; or failed at `(c4)`. -/
inductive AlgCState
  | running (nᵢ : ℕ) (ℬᵢ : Finset Box) (placed : ℕ → ℝ × ℝ)
  | absorbed (placed : ℕ → ℝ × ℝ)
  | failed (nᵢ : ℕ) (ℬᵢ : Finset Box) (placed : ℕ → ℝ × ℝ)

namespace AlgCState

/-- Square lower-left corner placement function carried by an `AlgCState`. -/
@[expose] def placed : AlgCState → ℕ → ℝ × ℝ
  | running _ _ p => p
  | absorbed p => p
  | failed _ _ p => p

/-- Whether the state is still running. -/
@[expose] def isRunning : AlgCState → Bool
  | running _ _ _ => true
  | absorbed _ => false
  | failed _ _ _ => false

/-- Whether execution has been absorbed by a non-terminating call to Algorithm `b`. -/
@[expose] def isAbsorbed : AlgCState → Bool
  | running _ _ _ => false
  | absorbed _ => true
  | failed _ _ _ => false

/-- Whether execution failed at step `(c4)`. -/
@[expose] def isFailed : AlgCState → Bool
  | running _ _ _ => false
  | absorbed _ => false
  | failed _ _ _ => true

@[simp] theorem placed_running (nᵢ : ℕ) (ℬᵢ : Finset Box) (p : ℕ → ℝ × ℝ) :
    (running nᵢ ℬᵢ p).placed = p := rfl
@[simp] theorem placed_absorbed (p : ℕ → ℝ × ℝ) :
    (absorbed p).placed = p := rfl
@[simp] theorem placed_failed (nᵢ : ℕ) (ℬᵢ : Finset Box) (p : ℕ → ℝ × ℝ) :
    (failed nᵢ ℬᵢ p).placed = p := rfl
@[simp] theorem isRunning_running (nᵢ : ℕ) (ℬᵢ : Finset Box) (p : ℕ → ℝ × ℝ) :
    (running nᵢ ℬᵢ p).isRunning = true := rfl
@[simp] theorem isRunning_absorbed (p : ℕ → ℝ × ℝ) :
    (absorbed p).isRunning = false := rfl
@[simp] theorem isRunning_failed (nᵢ : ℕ) (ℬᵢ : Finset Box) (p : ℕ → ℝ × ℝ) :
    (failed nᵢ ℬᵢ p).isRunning = false := rfl
@[simp] theorem isAbsorbed_running (nᵢ : ℕ) (ℬᵢ : Finset Box) (p : ℕ → ℝ × ℝ) :
    (running nᵢ ℬᵢ p).isAbsorbed = false := rfl
@[simp] theorem isAbsorbed_absorbed (p : ℕ → ℝ × ℝ) :
    (absorbed p).isAbsorbed = true := rfl
@[simp] theorem isAbsorbed_failed (nᵢ : ℕ) (ℬᵢ : Finset Box) (p : ℕ → ℝ × ℝ) :
    (failed nᵢ ℬᵢ p).isAbsorbed = false := rfl
@[simp] theorem isFailed_running (nᵢ : ℕ) (ℬᵢ : Finset Box) (p : ℕ → ℝ × ℝ) :
    (running nᵢ ℬᵢ p).isFailed = false := rfl
@[simp] theorem isFailed_absorbed (p : ℕ → ℝ × ℝ) :
    (absorbed p).isFailed = false := rfl
@[simp] theorem isFailed_failed (nᵢ : ℕ) (ℬᵢ : Finset Box) (p : ℕ → ℝ × ℝ) :
    (failed nᵢ ℬᵢ p).isFailed = true := rfl

end AlgCState

/-! ### Candidate-box selection helpers and step execution -/

private lemma exists_box_width_eq_boxSetWidth {ℬ : Finset Box} (hℬ : ℬ.Nonempty) :
    ∃ b ∈ ℬ, b.width = boxSetWidth ℬ := by
  classical
  induction ℬ using Finset.induction with
  | empty => exact absurd hℬ Finset.not_nonempty_empty
  | @insert a B ha ih =>
    by_cases hB : B.Nonempty
    · obtain ⟨b, hbB, hbw⟩ := ih hB
      rw [boxSetWidth_insert]
      rcases le_total a.width (boxSetWidth B) with hle | hle
      · refine ⟨b, Finset.mem_insert_of_mem hbB, ?_⟩
        rw [hbw, max_eq_right hle]
      · refine ⟨a, Finset.mem_insert_self a B, ?_⟩
        rw [max_eq_left hle]
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
      rw [boxSetWidth_insert, boxSetWidth_empty, max_eq_left a.width_pos.le]

private lemma algC_candW_nonempty {ℬ : Finset Box} {s : ℝ}
    (hs : 0 < s) (hnot : ¬ boxSetWidth ℬ < s) :
    (ℬ.filter (fun C ↦ s ≤ C.width)).Nonempty := by
  have hle : s ≤ boxSetWidth ℬ := not_lt.mp hnot
  have hne : ℬ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, boxSetWidth_empty] at hle
    linarith
  obtain ⟨b, hb, hbw⟩ := exists_box_width_eq_boxSetWidth hne
  exact ⟨b, Finset.mem_filter.mpr ⟨hb, hbw.symm ▸ hle⟩⟩

private lemma algC_candH_nonempty {ℬ : Finset Box} {s : ℝ}
    (hcw : (ℬ.filter (fun C ↦ s ≤ C.width)).Nonempty) :
    (ℬ.filter (fun C ↦
      C.width = ((ℬ.filter (fun C ↦ s ≤ C.width)).image Box.width).min'
        (hcw.image Box.width))).Nonempty := by
  have hmem := Finset.min'_mem _ (hcw.image Box.width)
  rcases Finset.mem_image.mp hmem with ⟨C, hC, hCw⟩
  exact ⟨C, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hC).1, hCw⟩⟩

private lemma algC_min'_candW_ge {ℬ : Finset Box} {s : ℝ}
    (hcw : (ℬ.filter (fun C ↦ s ≤ C.width)).Nonempty) :
    s ≤ ((ℬ.filter (fun C ↦ s ≤ C.width)).image Box.width).min' (hcw.image Box.width) := by
  have hmem := Finset.min'_mem _ (hcw.image Box.width)
  rcases Finset.mem_image.mp hmem with ⟨C, hC, hCw⟩
  rw [← hCw]
  exact (Finset.mem_filter.mp hC).2

private lemma algC_candB_nonempty {candH : Finset Box} (hch : candH.Nonempty) :
    (candH.filter (fun C ↦
      C.height = (candH.image Box.height).min' (hch.image Box.height))).Nonempty := by
  have hmem := Finset.min'_mem _ (hch.image Box.height)
  rcases Finset.mem_image.mp hmem with ⟨C, hC, hCh⟩
  exact ⟨C, Finset.mem_filter.mpr ⟨hC, hCh⟩⟩

private lemma candB_mem_ℬ {ℬ : Finset Box} {wᵢ hᵢ : ℝ} {Bᵢ : Box}
    (hBᵢ : Bᵢ ∈ (ℬ.filter (fun C ↦ C.width = wᵢ)).filter (fun C ↦ C.height = hᵢ)) :
    Bᵢ ∈ ℬ :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hBᵢ).1).1

private lemma algC_candB_width_eq {ℬ : Finset Box} {wᵢ hᵢ : ℝ} {Bᵢ : Box}
    (hBᵢ : Bᵢ ∈ (ℬ.filter (fun C ↦ C.width = wᵢ)).filter (fun C ↦ C.height = hᵢ)) :
    Bᵢ.width = wᵢ :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hBᵢ).1).2

private lemma algC_candB_height_eq {ℬ : Finset Box} {wᵢ hᵢ : ℝ} {Bᵢ : Box}
    (hBᵢ : Bᵢ ∈ (ℬ.filter (fun C ↦ C.width = wᵢ)).filter (fun C ↦ C.height = hᵢ)) :
    Bᵢ.height = hᵢ :=
  (Finset.mem_filter.mp hBᵢ).2

private lemma algC_height_gt_of_ne {B : Box} {s w h : ℝ}
    (hsw : s ≤ B.width) (hBw : B.width = w) (hBh : B.height = h) (hne : ¬ (w = s ∧ h = s)) :
    s < B.height := by
  have hwh : B.width ≤ B.height := B.width_le_height
  by_contra hle
  push Not at hle
  exact hne ⟨by linarith, by linarith⟩

private lemma box_dx_dy_eq_of_width_height {B : Box} {s : ℝ}
    (hw : B.width = s) (hh : B.height = s) : B.dx = s ∧ B.dy = s := by
  have h1 : s ≤ B.dx := hw ▸ B.width_le_dx
  have h2 : B.dx ≤ s := hh ▸ B.dx_le_height
  have h3 : s ≤ B.dy := hw ▸ B.width_le_dy
  have h4 : B.dy ≤ s := hh ▸ B.dy_le_height
  exact ⟨le_antisymm h2 h1, le_antisymm h4 h3⟩

/-- One step of Chalcraft's Algorithm `c`, implementing `(c4)–(c15)` deterministically using
tie-breaking selector `pick`, `Box.splitPrefix`, and Algorithm `b`. -/
noncomputable def algCStep (t : ℝ)
    (pick : (S : Finset Box) → S.Nonempty → Box) : AlgCState → AlgCState
  | .absorbed placed => .absorbed placed
  | .failed nᵢ ℬᵢ placed => .failed nᵢ ℬᵢ placed
  | .running nᵢ ℬᵢ placed =>
    let sᵢ : ℝ := squareSide t nᵢ
    if hfail : boxSetWidth ℬᵢ < sᵢ then
      .failed nᵢ ℬᵢ placed
    else if hs_pos : 0 < sᵢ then
      let candW := ℬᵢ.filter (fun C ↦ sᵢ ≤ C.width)
      let hcw : candW.Nonempty := algC_candW_nonempty hs_pos hfail
      let wᵢ := (candW.image Box.width).min' (hcw.image Box.width)
      let candH := ℬᵢ.filter (fun C ↦ C.width = wᵢ)
      let hch : candH.Nonempty := algC_candH_nonempty hcw
      let hᵢ := (candH.image Box.height).min' (hch.image Box.height)
      let candB := candH.filter (fun C ↦ C.height = hᵢ)
      let hcb : candB.Nonempty := algC_candB_nonempty hch
      let Bᵢ := pick candB hcb
      if hBᵢ : Bᵢ ∈ candB then
        let hBᵢ_w : Bᵢ.width = wᵢ := algC_candB_width_eq hBᵢ
        let hBᵢ_h : Bᵢ.height = hᵢ := algC_candB_height_eq hBᵢ
        let hsw : sᵢ ≤ Bᵢ.width := hBᵢ_w.symm ▸ algC_min'_candW_ge hcw
        if hsq : wᵢ = sᵢ ∧ hᵢ = sᵢ then
          .running (nᵢ + 1) (ℬᵢ.erase Bᵢ) (fun j ↦ if j = nᵢ then Bᵢ.snugSquarePos else placed j)
        else
          let hs_lt : sᵢ < Bᵢ.height := algC_height_gt_of_ne hsw hBᵢ_w hBᵢ_h hsq
          let split := Bᵢ.splitPrefix sᵢ hs_pos hsw hs_lt
          let Cᵢ := split.1
          let Dᵢ := split.2
          let placed' := combinePlaced nᵢ placed (algBPlaced t nᵢ Cᵢ)
          let _ := Classical.propDecidable (AlgBTerminates t nᵢ Cᵢ)
          if _hterm : AlgBTerminates t nᵢ Cᵢ then
            .running (algBM t nᵢ Cᵢ) (insert Dᵢ ((ℬᵢ.erase Bᵢ) ∪ algBB t nᵢ Cᵢ)) placed'
          else
            .absorbed placed'
      else
        .failed nᵢ ℬᵢ placed
    else
      .failed nᵢ ℬᵢ placed

@[simp] theorem algCStep_absorbed (t : ℝ)
    (pick : (S : Finset Box) → S.Nonempty → Box) (placed : ℕ → ℝ × ℝ) :
    algCStep t pick (.absorbed placed) = .absorbed placed := by
  rw [algCStep]

@[simp] theorem algCStep_failed (t : ℝ)
    (pick : (S : Finset Box) → S.Nonempty → Box) (nᵢ : ℕ) (ℬᵢ : Finset Box)
    (placed : ℕ → ℝ × ℝ) :
    algCStep t pick (.failed nᵢ ℬᵢ placed) = .failed nᵢ ℬᵢ placed := by
  rw [algCStep]

/-- Deterministic execution of Chalcraft's Algorithm `c` for `steps` iterations starting from
repaired initial index `n₁ = n` and initial box set `ℬ`. -/
noncomputable def runAlgC (t : ℝ) (pick : (S : Finset Box) → S.Nonempty → Box)
    (n : ℕ) (ℬ : Finset Box) : ℕ → AlgCState
  | 0 => .running n ℬ (fun _ ↦ (0, 0))
  | k + 1 => algCStep t pick (runAlgC t pick n ℬ k)

@[simp] theorem runAlgC_zero (t : ℝ) (pick : (S : Finset Box) → S.Nonempty → Box)
    (n : ℕ) (ℬ : Finset Box) :
    runAlgC t pick n ℬ 0 = .running n ℬ (fun _ ↦ (0, 0)) := by
  rw [runAlgC]

@[simp] theorem runAlgC_succ (t : ℝ) (pick : (S : Finset Box) → S.Nonempty → Box)
    (n : ℕ) (ℬ : Finset Box) (k : ℕ) :
    runAlgC t pick n ℬ (k + 1) = algCStep t pick (runAlgC t pick n ℬ k) := by
  rw [runAlgC]

/-- Verbatim execution of Chalcraft's Algorithm `c` starting from the literal `(c1)` index
`n₁ = n + 1`. -/
noncomputable def runAlgCVerbatim (t : ℝ) (pick : (S : Finset Box) → S.Nonempty → Box)
    (n : ℕ) (ℬ : Finset Box) (steps : ℕ) : AlgCState :=
  runAlgC t pick (n + 1) ℬ steps

theorem runAlgCVerbatim_def (t : ℝ) (pick : (S : Finset Box) → S.Nonempty → Box)
    (n : ℕ) (ℬ : Finset Box) (steps : ℕ) :
    runAlgCVerbatim t pick n ℬ steps = runAlgC t pick (n + 1) ℬ steps := by
  rw [runAlgCVerbatim]

@[simp] theorem runAlgCVerbatim_zero (t : ℝ) (pick : (S : Finset Box) → S.Nonempty → Box)
    (n : ℕ) (ℬ : Finset Box) :
    runAlgCVerbatim t pick n ℬ 0 = .running (n + 1) ℬ (fun _ ↦ (0, 0)) := by
  rw [runAlgCVerbatim_def, runAlgC_zero]

/-! ### Stabilization and prefix consistency -/

theorem runAlgC_absorbed_stable {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n : ℕ} {ℬ : Finset Box} {k₁ k₂ : ℕ} {p : ℕ → ℝ × ℝ}
    (hk : k₁ ≤ k₂) (habs : runAlgC t pick n ℬ k₁ = .absorbed p) :
    runAlgC t pick n ℬ k₂ = .absorbed p := by
  induction k₂, hk using Nat.le_induction with
  | base => exact habs
  | succ k _ ih => rw [runAlgC_succ, ih, algCStep_absorbed]

theorem runAlgC_failed_stable {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n : ℕ} {ℬ : Finset Box} {k₁ k₂ n₁ : ℕ} {ℬ₁ : Finset Box} {p : ℕ → ℝ × ℝ}
    (hk : k₁ ≤ k₂) (hfail : runAlgC t pick n ℬ k₁ = .failed n₁ ℬ₁ p) :
    runAlgC t pick n ℬ k₂ = .failed n₁ ℬ₁ p := by
  induction k₂, hk using Nat.le_induction with
  | base => exact hfail
  | succ k _ ih => rw [runAlgC_succ, ih, algCStep_failed]

private lemma algCStep_running_mono {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n₁ : ℕ} {ℬ₁ : Finset Box} {p₁ : ℕ → ℝ × ℝ} :
    (∀ n₂ ℬ₂ p₂, algCStep t pick (.running n₁ ℬ₁ p₁) = .running n₂ ℬ₂ p₂ →
      n₁ + 1 ≤ n₂ ∧ ∀ j, j < n₁ → p₁ j = p₂ j) ∧
    (∀ p₂, algCStep t pick (.running n₁ ℬ₁ p₁) = .absorbed p₂ →
      ∀ j, j < n₁ → p₁ j = p₂ j) ∧
    (∀ n₂ ℬ₂ p₂, algCStep t pick (.running n₁ ℬ₁ p₁) = .failed n₂ ℬ₂ p₂ →
      n₁ ≤ n₂ ∧ ∀ j, j < n₁ → p₁ j = p₂ j) := by
  classical
  have hstep : ∃ n₂ ℬ₂ p₂,
      (algCStep t pick (.running n₁ ℬ₁ p₁) = .running n₂ ℬ₂ p₂ ∧ n₁ + 1 ≤ n₂ ∧
        ∀ j, j < n₁ → p₁ j = p₂ j) ∨
      (algCStep t pick (.running n₁ ℬ₁ p₁) = .absorbed p₂ ∧
        ∀ j, j < n₁ → p₁ j = p₂ j) ∨
      (algCStep t pick (.running n₁ ℬ₁ p₁) = .failed n₂ ℬ₂ p₂ ∧ n₁ ≤ n₂ ∧
        ∀ j, j < n₁ → p₁ j = p₂ j) := by
    dsimp only [algCStep]
    by_cases hfail : boxSetWidth ℬ₁ < squareSide t n₁
    · rw [dite_eq_left hfail]
      exact ⟨n₁, ℬ₁, p₁, Or.inr (Or.inr ⟨rfl, le_rfl, fun _ _ ↦ rfl⟩)⟩
    · rw [dite_eq_right hfail]
      by_cases hs_pos : 0 < squareSide t n₁
      · rw [dite_eq_left hs_pos]
        set hcw := algC_candW_nonempty hs_pos hfail
        set candW := ℬ₁.filter (fun C ↦ squareSide t n₁ ≤ C.width)
        set wᵢ := (candW.image Box.width).min' (hcw.image Box.width)
        set candH := ℬ₁.filter (fun C ↦ C.width = wᵢ)
        set hch := algC_candH_nonempty hcw
        set hᵢ := (candH.image Box.height).min' (hch.image Box.height)
        set candB := candH.filter (fun C ↦ C.height = hᵢ)
        set hcb := algC_candB_nonempty hch
        set Bᵢ := pick candB hcb
        by_cases hBᵢ : Bᵢ ∈ candB
        · rw [dite_eq_left hBᵢ]
          by_cases hsq : wᵢ = squareSide t n₁ ∧ hᵢ = squareSide t n₁
          · rw [dite_eq_left hsq]
            refine ⟨n₁ + 1, ℬ₁.erase Bᵢ, _, Or.inl ⟨rfl, le_rfl, fun j hj ↦ ?_⟩⟩
            simp [hj.ne]
          · rw [dite_eq_right hsq]
            set hsw := (algC_min'_candW_ge hcw).trans_eq (algC_candB_width_eq hBᵢ).symm
            set hs_lt := algC_height_gt_of_ne hsw (algC_candB_width_eq hBᵢ)
              (algC_candB_height_eq hBᵢ) hsq
            set split := Bᵢ.splitPrefix (squareSide t n₁) hs_pos hsw hs_lt
            by_cases hterm : AlgBTerminates t n₁ split.1
            · rw [dite_eq_left hterm]
              obtain ⟨fuel, hres⟩ := exists_runAlgB_terminated_of_algBTerminates hterm
              refine ⟨algBM t n₁ split.1, _, _, Or.inl ⟨rfl, runAlgB_terminated_lt hres,
                fun j hj ↦ (combinePlaced_lt p₁ _ hj).symm⟩⟩
            · rw [dite_eq_right hterm]
              exact ⟨n₁, ℬ₁, _, Or.inr (Or.inl ⟨rfl, fun j hj ↦ (combinePlaced_lt p₁ _ hj).symm⟩)⟩
        · rw [dite_eq_right hBᵢ]
          exact ⟨n₁, ℬ₁, p₁, Or.inr (Or.inr ⟨rfl, le_rfl, fun _ _ ↦ rfl⟩)⟩
      · rw [dite_eq_right hs_pos]
        exact ⟨n₁, ℬ₁, p₁, Or.inr (Or.inr ⟨rfl, le_rfl, fun _ _ ↦ rfl⟩)⟩
  rcases hstep with ⟨n₂, ℬ₂, p₂, ⟨h, hn, hp⟩ | ⟨h, hp⟩ | ⟨h, hn, hp⟩⟩
  · refine ⟨fun n' ℬ' p' h' ↦ ?_, fun p' h' ↦ ?_, fun n' ℬ' p' h' ↦ ?_⟩
    · rw [h] at h'; cases h'; exact ⟨hn, hp⟩
    · rw [h] at h'; cases h'
    · rw [h] at h'; cases h'
  · refine ⟨fun n' ℬ' p' h' ↦ ?_, fun p' h' ↦ ?_, fun n' ℬ' p' h' ↦ ?_⟩
    · rw [h] at h'; cases h'
    · rw [h] at h'; cases h'; exact hp
    · rw [h] at h'; cases h'
  · refine ⟨fun n' ℬ' p' h' ↦ ?_, fun p' h' ↦ ?_, fun n' ℬ' p' h' ↦ ?_⟩
    · rw [h] at h'; cases h'
    · rw [h] at h'; cases h'
    · rw [h] at h'; cases h'; exact ⟨hn, hp⟩

theorem runAlgC_mono {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n : ℕ} {ℬ : Finset Box} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (∀ n₁ ℬ₁ p₁, runAlgC t pick n ℬ k₁ = .running n₁ ℬ₁ p₁ →
      (∀ n₂ ℬ₂ p₂, runAlgC t pick n ℬ k₂ = .running n₂ ℬ₂ p₂ →
        n₁ ≤ n₂ ∧ ∀ j, j < n₁ → p₁ j = p₂ j) ∧
      (∀ p₂, runAlgC t pick n ℬ k₂ = .absorbed p₂ →
        ∀ j, j < n₁ → p₁ j = p₂ j) ∧
      (∀ n₂ ℬ₂ p₂, runAlgC t pick n ℬ k₂ = .failed n₂ ℬ₂ p₂ →
        n₁ ≤ n₂ ∧ ∀ j, j < n₁ → p₁ j = p₂ j)) ∧
    (∀ p₁, runAlgC t pick n ℬ k₁ = .absorbed p₁ →
      runAlgC t pick n ℬ k₂ = .absorbed p₁) ∧
    (∀ n₁ ℬ₁ p₁, runAlgC t pick n ℬ k₁ = .failed n₁ ℬ₁ p₁ →
      runAlgC t pick n ℬ k₂ = .failed n₁ ℬ₁ p₁) := by
  refine ⟨fun n₁ ℬ₁ p₁ h1 ↦ ?_, fun p₁ h1 ↦ runAlgC_absorbed_stable hk h1,
    fun n₁ ℬ₁ p₁ h1 ↦ runAlgC_failed_stable hk h1⟩
  induction k₂, hk using Nat.le_induction with
  | base =>
    refine ⟨fun n₂ ℬ₂ p₂ h2 ↦ ?_, fun p₂ h2 ↦ ?_, fun n₂ ℬ₂ p₂ h2 ↦ ?_⟩
    · rw [h1] at h2; cases h2; exact ⟨le_rfl, fun _ _ ↦ rfl⟩
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
  | succ k hk' ih =>
    rcases ih with ⟨ihR, ihA, ihF⟩
    rw [runAlgC_succ]
    cases hk_eq : runAlgC t pick n ℬ k with
    | running nm ℬm pm =>
      obtain ⟨hnm, hpm⟩ := ihR nm ℬm pm hk_eq
      obtain ⟨hsR, hsA, hsF⟩ := @algCStep_running_mono t pick nm ℬm pm
      refine ⟨fun n₂ ℬ₂ p₂ h2 ↦ ?_, fun p₂ h2 ↦ ?_, fun n₂ ℬ₂ p₂ h2 ↦ ?_⟩
      · obtain ⟨hm2, hp2⟩ := hsR n₂ ℬ₂ p₂ h2
        exact ⟨hnm.trans (Nat.le_of_succ_le hm2),
          fun j hj ↦ (hpm j hj).trans (hp2 j (hj.trans_le hnm))⟩
      · obtain hp2 := hsA p₂ h2
        exact fun j hj ↦ (hpm j hj).trans (hp2 j (hj.trans_le hnm))
      · obtain ⟨hm2, hp2⟩ := hsF n₂ ℬ₂ p₂ h2
        exact ⟨hnm.trans hm2, fun j hj ↦ (hpm j hj).trans (hp2 j (hj.trans_le hnm))⟩
    | absorbed pm =>
      have hp := ihA pm hk_eq
      rw [algCStep_absorbed]
      refine ⟨fun _ _ _ h ↦ ?_, fun p₂ h ↦ ?_, fun _ _ _ h ↦ ?_⟩
      · cases h
      · cases h; exact hp
      · cases h
    | failed nm ℬm pm =>
      obtain ⟨hnm, hpm⟩ := ihF nm ℬm pm hk_eq
      rw [algCStep_failed]
      refine ⟨fun _ _ _ h ↦ ?_, fun _ h ↦ ?_, fun n₂ ℬ₂ p₂ h ↦ ?_⟩
      · cases h
      · cases h
      · cases h; exact ⟨hnm, hpm⟩

theorem runAlgC_placed_eq_of_le {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n : ℕ} {ℬ : Finset Box} {k₁ k₂ n₁ : ℕ} {ℬ₁ : Finset Box} {p₁ : ℕ → ℝ × ℝ}
    (hk : k₁ ≤ k₂) (h1 : runAlgC t pick n ℬ k₁ = .running n₁ ℬ₁ p₁)
    {j : ℕ} (hj : j < n₁) :
    p₁ j = (runAlgC t pick n ℬ k₂).placed j := by
  obtain ⟨hR, hA, hF⟩ := (runAlgC_mono hk).1 n₁ ℬ₁ p₁ h1
  cases h2 : runAlgC t pick n ℬ k₂ with
  | running n₂ ℬ₂ p₂ => exact (hR n₂ ℬ₂ p₂ h2).2 j hj
  | absorbed p₂ => exact hA p₂ h2 j hj
  | failed n₂ ℬ₂ p₂ => exact (hF n₂ ℬ₂ p₂ h2).2 j hj

theorem runAlgC_placed_lt {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n : ℕ} {ℬ : Finset Box} (k : ℕ) {j : ℕ} (hj : j < n) :
    (runAlgC t pick n ℬ k).placed j = (0, 0) := by
  rw [← runAlgC_placed_eq_of_le (Nat.zero_le k) (runAlgC_zero t pick n ℬ) hj]

/-! ### Lemma 4: Non-failure criterion at step `(c4)` -/

/-- **Lemma 4 of Joós**: Under area lower bound `∑_{k ≥ 0} (nᵢ + k)^(-2t) ≤ a(ℬᵢ)` and height
upper bound `h(ℬᵢ) ≤ nᵢ^(1 - t) / (2t - 1)`, step `(c4)` does not fail (`¬ w(ℬᵢ) < nᵢ^(-t)`). -/
theorem lemma4_not_fail_of_area_height {t : ℝ} {nᵢ : ℕ} {ℬᵢ : Finset Box}
    (ht : 1 / 2 < t) (hnᵢ : 1 ≤ nᵢ)
    (harea : ∑' k : ℕ, ((nᵢ + k : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea ℬᵢ)
    (hht : boxSetHeight ℬᵢ ≤ (nᵢ : ℝ) ^ (1 - t) / (2 * t - 1)) :
    ¬ boxSetWidth ℬᵢ < squareSide t nᵢ := by
  intro hfail
  have hn_pos : (0 : ℝ) < nᵢ := Nat.cast_pos.mpr hnᵢ
  have h2t_pos : 0 < 2 * t - 1 := by linarith
  have htail := (tail_rpow_ge_of_one_le t ht hnᵢ).trans harea
  have htail_pos : 0 < (nᵢ : ℝ) ^ (1 - 2 * t) / (2 * t - 1) :=
    div_pos (Real.rpow_pos_of_pos hn_pos _) h2t_pos
  have harea_pos : 0 < boxSetArea ℬᵢ := htail_pos.trans_le htail
  have h1 := lemma1_boxSetArea_le_width_mul_height ℬᵢ
  have hht_pos : 0 < boxSetHeight ℬᵢ := by
    by_contra hle
    have h0 : boxSetHeight ℬᵢ = 0 := le_antisymm (not_lt.mp hle) (boxSetHeight_nonneg ℬᵢ)
    rw [h0, mul_zero] at h1
    linarith
  have hmul_lt : boxSetWidth ℬᵢ * boxSetHeight ℬᵢ < squareSide t nᵢ * boxSetHeight ℬᵢ :=
    mul_lt_mul_of_pos_right hfail hht_pos
  have hmul_le : squareSide t nᵢ * boxSetHeight ℬᵢ ≤
      squareSide t nᵢ * ((nᵢ : ℝ) ^ (1 - t) / (2 * t - 1)) :=
    mul_le_mul_of_nonneg_left hht (squareSide_pos t nᵢ hnᵢ).le
  have hprod_eq : squareSide t nᵢ * ((nᵢ : ℝ) ^ (1 - t) / (2 * t - 1)) =
      (nᵢ : ℝ) ^ (1 - 2 * t) / (2 * t - 1) := by
    rw [squareSide_apply, mul_div_assoc', ← Real.rpow_add hn_pos]
    ring_nf
  linarith

/-! ### Geometric helpers and Lemma 5 -/

/-- If a square's closed region is contained in `B.closedRegion`, then its open interior is
contained in `B.openRegion`. -/
theorem squareOpen_subset_box_openRegion {t : ℝ} {pos : ℝ × ℝ} {j : ℕ} {B : Box}
    (hsub : squareClosed t pos j ⊆ B.closedRegion) :
    squareOpen t pos j ⊆ B.openRegion := by
  intro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hxle : pos.1 ≤ pos.1 + squareSide t j := (hx1.trans hx2).le
  have hyle : pos.2 ≤ pos.2 + squareSide t j := (hy1.trans hy2).le
  have hlo := hsub (show (pos.1, pos.2) ∈ squareClosed t pos j from
    ⟨⟨le_rfl, hxle⟩, ⟨le_rfl, hyle⟩⟩)
  have hhi := hsub (show (pos.1 + squareSide t j, pos.2 + squareSide t j) ∈
      squareClosed t pos j from ⟨⟨hxle, le_rfl⟩, ⟨hyle, le_rfl⟩⟩)
  rw [Box.closedRegion_def] at hlo hhi
  rw [Box.openRegion_def]
  exact ⟨⟨hlo.1.1.trans_lt hx1, hx2.trans_le hhi.1.2⟩,
    ⟨hlo.2.1.trans_lt hy1, hy2.trans_le hhi.2.2⟩⟩

private lemma openRegion_subset_of_closedRegion_sub {b B : Box}
    (hsub : b.closedRegion ⊆ B.closedRegion) : b.openRegion ⊆ B.openRegion := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := (Box.closedRegion_subset_iff b B).mp hsub
  rw [Box.openRegion_def, Box.openRegion_def]
  intro ⟨x, y⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  exact ⟨⟨hx1.trans_lt h1, h2.trans_le hx2⟩, ⟨hy1.trans_lt h3, h4.trans_le hy2⟩⟩

private lemma notMem_of_disjoint_open {ℬ : Finset Box} {B : Box}
    (hdisj : ∀ b ∈ ℬ, Disjoint b.openRegion B.openRegion) : B ∉ ℬ := by
  intro hmem
  obtain ⟨p, hp⟩ := B.openRegion_nonempty
  exact Set.disjoint_left.mp (hdisj B hmem) hp hp

private lemma finset_disjoint_of_open_disjoint {ℬ₁ ℬ₂ : Finset Box}
    (hdisj : ∀ b ∈ ℬ₁, ∀ c ∈ ℬ₂, Disjoint b.openRegion c.openRegion) : Disjoint ℬ₁ ℬ₂ := by
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  obtain ⟨p, hp⟩ := b.openRegion_nonempty
  exact Set.disjoint_left.mp (hdisj b hb1 b hb2) hp hp

private lemma tail_rpow_split_Ico {t : ℝ} (ht : 1 / 2 < t) {n nᵢ : ℕ} (hn : n ≤ nᵢ) :
    (∑ j ∈ Finset.Ico n nᵢ, (squareSide t j) ^ 2) +
      ∑' m : ℕ, ((nᵢ + m : ℕ) : ℝ) ^ (-2 * t) =
      ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-2 * t) := by
  have hs : 1 < 2 * t := by linarith
  have hsum : Summable (fun m : ℕ ↦ ((n + m : ℕ) : ℝ) ^ (-2 * t)) := by
    simpa [neg_mul] using summable_tail_rpow_neg (2 * t) hs n
  have hsplit := hsum.sum_add_tsum_nat_add (nᵢ - n)
  have hfin : ∑ i ∈ Finset.range (nᵢ - n), ((n + i : ℕ) : ℝ) ^ (-2 * t) =
      ∑ j ∈ Finset.Ico n nᵢ, (squareSide t j) ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [squareSide_sq]
  have htail : (∑' m : ℕ, ((n + (m + (nᵢ - n)) : ℕ) : ℝ) ^ (-2 * t)) =
      ∑' m : ℕ, ((nᵢ + m : ℕ) : ℝ) ^ (-2 * t) := by
    refine tsum_congr fun m ↦ ?_
    have : n + (m + (nᵢ - n)) = nᵢ + m := by omega
    rw [this]
  rw [hfin, htail] at hsplit
  exact hsplit

private lemma boxSetHeight_lt_of_eq9 {t : ℝ} {n nᵢ : ℕ} {ℬ ℬᵢ : Finset Box}
    (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) (hn : 1 ≤ n) (hn_le : n ≤ nᵢ) (hn2 : 2 ≤ n)
    (hht : boxSetHeight ℬ ≤ (1 / (1 - t)) * ((n - 1 : ℕ) : ℝ) ^ (1 - t))
    (heq9 : boxSetHeight ℬᵢ ≤ boxSetHeight ℬ + ∑ j ∈ Finset.Ico n nᵢ, squareSide t j) :
    boxSetHeight ℬᵢ < (nᵢ : ℝ) ^ (1 - t) / (2 * t - 1) := by
  have h1mt_pos : 0 < 1 - t := by linarith
  have h2tm1_pos : 0 < 2 * t - 1 := by linarith
  have hinv_le : 1 / (1 - t) ≤ 1 / (2 * t - 1) :=
    one_div_le_one_div_of_le h2tm1_pos (by linarith)
  have hle_nm1 : boxSetHeight ℬᵢ ≤ (1 / (1 - t)) * ((nᵢ - 1 : ℕ) : ℝ) ^ (1 - t) := by
    rcases eq_or_lt_of_le hn_le with rfl | hlt
    · simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at heq9
      exact heq9.trans hht
    · have h1 := lemma3_eq1 t (by linarith) (by linarith) hn (by omega : n ≤ nᵢ - 1)
      have hIco : Finset.Ico n nᵢ = Finset.Icc n (nᵢ - 1) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      rw [hIco] at heq9
      have hsum_le : ∑ j ∈ Finset.Icc n (nᵢ - 1), squareSide t j <
          (1 / (1 - t)) * (((nᵢ - 1 : ℕ) : ℝ) ^ (1 - t) - ((n - 1 : ℕ) : ℝ) ^ (1 - t)) := by
        have hsum_eq : ∑ j ∈ Finset.Icc n (nᵢ - 1), squareSide t j =
            ∑ j ∈ Finset.Icc n (nᵢ - 1), (j : ℝ) ^ (-t) := by
          refine Finset.sum_congr rfl fun j _ ↦ squareSide_apply t j
        rw [hsum_eq, one_div, inv_mul_eq_div, lt_div_iff₀' h1mt_pos]
        exact h1.2
      linarith
  have hrpow_nonneg : 0 ≤ ((nᵢ - 1 : ℕ) : ℝ) ^ (1 - t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hinv_mul : (1 / (1 - t)) * ((nᵢ - 1 : ℕ) : ℝ) ^ (1 - t) ≤
      (1 / (2 * t - 1)) * ((nᵢ - 1 : ℕ) : ℝ) ^ (1 - t) :=
    mul_le_mul_of_nonneg_right hinv_le hrpow_nonneg
  have hrpow_lt : ((nᵢ - 1 : ℕ) : ℝ) ^ (1 - t) < (nᵢ : ℝ) ^ (1 - t) := by
    refine Real.rpow_lt_rpow (Nat.cast_nonneg _) ?_ h1mt_pos
    exact_mod_cast Nat.sub_lt (by omega : 0 < nᵢ) zero_lt_one
  have hlt_final : (1 / (2 * t - 1)) * ((nᵢ - 1 : ℕ) : ℝ) ^ (1 - t) <
      (1 / (2 * t - 1)) * (nᵢ : ℝ) ^ (1 - t) :=
    mul_lt_mul_of_pos_left hrpow_lt (one_div_pos.mpr h2tm1_pos)
  linarith [hle_nm1, hinv_mul, hlt_final, show (nᵢ : ℝ) ^ (1 - t) / (2 * t - 1) =
    (1 / (2 * t - 1)) * (nᵢ : ℝ) ^ (1 - t) by ring]

private lemma two_le_of_height_bound {t : ℝ} {n : ℕ} {ℬ : Finset Box}
    (ht1 : t ≤ 2 / 3) (hn : 1 ≤ n) (hℬ_ne : ℬ.Nonempty)
    (hht : boxSetHeight ℬ ≤ (1 / (1 - t)) * ((n - 1 : ℕ) : ℝ) ^ (1 - t)) :
    2 ≤ n := by
  by_contra hlt
  have hn1 : n = 1 := by omega
  subst hn1
  have h0 : ((1 - 1 : ℕ) : ℝ) ^ (1 - t) = 0 := by
    rw [Nat.sub_self, Nat.cast_zero, Real.zero_rpow (by linarith)]
  rw [h0, mul_zero] at hht
  obtain ⟨b, hb⟩ := hℬ_ne
  have hle : b.height ≤ boxSetHeight ℬ := by
    rw [boxSetHeight_def]
    exact Finset.single_le_sum (fun x _ ↦ x.height_pos.le) hb
  linarith [b.height_pos]

private def Lemma5RunningInv (t : ℝ) (n : ℕ) (ℬ : Finset Box) (k nₖ : ℕ)
    (ℬₖ : Finset Box) (p : ℕ → ℝ × ℝ) : Prop :=
  n + k ≤ nₖ ∧
  ℬₖ.Nonempty ∧
  IsDisjointBoxSet ℬₖ ∧
  (∀ b ∈ ℬₖ, ∃ b₀ ∈ ℬ, b.closedRegion ⊆ b₀.closedRegion) ∧
  (boxSetArea ℬₖ + ∑ j ∈ Finset.Ico n nₖ, (squareSide t j) ^ 2 = boxSetArea ℬ) ∧
  (∑' m : ℕ, ((nₖ + m : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea ℬₖ) ∧
  (boxSetHeight ℬₖ ≤ boxSetHeight ℬ + ∑ j ∈ Finset.Ico n nₖ, squareSide t j) ∧
  (∀ j, n ≤ j → j < nₖ → ∃ b₀ ∈ ℬ, squareClosed t (p j) j ⊆ b₀.closedRegion) ∧
  (∀ j₁ j₂, n ≤ j₁ → j₁ < nₖ → n ≤ j₂ → j₂ < nₖ → j₁ ≠ j₂ →
    Disjoint (squareOpen t (p j₁) j₁) (squareOpen t (p j₂) j₂)) ∧
  (∀ b ∈ ℬₖ, ∀ j, n ≤ j → j < nₖ → Disjoint b.openRegion (squareOpen t (p j) j))

private lemma lemma5_inv_step {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n : ℕ} {ℬ : Finset Box} {k nₖ : ℕ} {ℬₖ : Finset Box} {p : ℕ → ℝ × ℝ}
    (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) (hn : 1 ≤ n) (hn2 : 2 ≤ n)
    (harea : ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea ℬ)
    (hht : boxSetHeight ℬ ≤ (1 / (1 - t)) * ((n - 1 : ℕ) : ℝ) ^ (1 - t))
    (hpick : ∀ S hS, pick S hS ∈ S)
    (hinv : Lemma5RunningInv t n ℬ k nₖ ℬₖ p) :
    let res := algCStep t pick (.running nₖ ℬₖ p)
    res.isFailed = false ∧
    (∀ n' ℬ' p', res = .running n' ℬ' p' → Lemma5RunningInv t n ℬ (k + 1) n' ℬ' p') ∧
    (∀ p', res = .absorbed p' →
      (∀ j, n ≤ j → ∃ b₀ ∈ ℬ, squareClosed t (p' j) j ⊆ b₀.closedRegion) ∧
      (∀ j₁ j₂, n ≤ j₁ → n ≤ j₂ → j₁ ≠ j₂ →
        Disjoint (squareOpen t (p' j₁) j₁) (squareOpen t (p' j₂) j₂))) := by
  classical
  rcases hinv with ⟨hn_k, hℬₖ_ne, hℬₖ_disj, hℬₖ_sub, harea_eq, htail_le, hht_eq9,
    hsq_sub, hsq_disj, hℬₖ_sq⟩
  have hn_le : n ≤ nₖ := by omega
  have hnₖ1 : 1 ≤ nₖ := hn.trans hn_le
  have hs_pos : 0 < squareSide t nₖ := squareSide_pos t nₖ hnₖ1
  have hht_bound : boxSetHeight ℬₖ < (nₖ : ℝ) ^ (1 - t) / (2 * t - 1) :=
    boxSetHeight_lt_of_eq9 ht0 ht1 hn hn_le hn2 hht hht_eq9
  have hnot_fail : ¬ boxSetWidth ℬₖ < squareSide t nₖ :=
    lemma4_not_fail_of_area_height ht0 hnₖ1 htail_le hht_bound.le
  dsimp only [algCStep]
  rw [dite_eq_right hnot_fail, dite_eq_left hs_pos]
  set hcw := algC_candW_nonempty hs_pos hnot_fail
  set candW := ℬₖ.filter (fun C ↦ squareSide t nₖ ≤ C.width)
  set wᵢ := (candW.image Box.width).min' (hcw.image Box.width)
  set candH := ℬₖ.filter (fun C ↦ C.width = wᵢ)
  set hch := algC_candH_nonempty hcw
  set hᵢ := (candH.image Box.height).min' (hch.image Box.height)
  set candB := candH.filter (fun C ↦ C.height = hᵢ)
  set hcb := algC_candB_nonempty hch
  set Bᵢ := pick candB hcb
  have hBᵢ : Bᵢ ∈ candB := hpick candB hcb
  rw [dite_eq_left hBᵢ]
  have hBᵢ_mem : Bᵢ ∈ ℬₖ := candB_mem_ℬ hBᵢ
  have hBᵢ_w : Bᵢ.width = wᵢ := algC_candB_width_eq hBᵢ
  have hBᵢ_h : Bᵢ.height = hᵢ := algC_candB_height_eq hBᵢ
  have hsw : squareSide t nₖ ≤ Bᵢ.width := hBᵢ_w.symm ▸ algC_min'_candW_ge hcw
  have hℬ_sub_Bᵢ : ∃ b₀ ∈ ℬ, Bᵢ.closedRegion ⊆ b₀.closedRegion := hℬₖ_sub Bᵢ hBᵢ_mem
  have hdisj_erase : ∀ b ∈ ℬₖ.erase Bᵢ, Disjoint b.openRegion Bᵢ.openRegion := fun b hb ↦
    isDisjointBoxSet_iff.mp hℬₖ_disj b (Finset.mem_of_mem_erase hb) Bᵢ hBᵢ_mem
      (Finset.ne_of_mem_erase hb)
  by_cases hsq : wᵢ = squareSide t nₖ ∧ hᵢ = squareSide t nₖ
  · rw [dite_eq_left hsq]
    refine ⟨rfl, fun n' ℬ' p' hres ↦ ?_, fun _ h ↦ by cases h⟩
    cases hres
    have hBᵢ_w_s : Bᵢ.width = squareSide t nₖ := hBᵢ_w.trans hsq.1
    have hBᵢ_h_s : Bᵢ.height = squareSide t nₖ := hBᵢ_h.trans hsq.2
    have ⟨hdx, hdy⟩ := box_dx_dy_eq_of_width_height hBᵢ_w_s hBᵢ_h_s
    have hBᵢ_area : Bᵢ.area = (squareSide t nₖ) ^ 2 := by
      rw [Box.area_eq, hdx, hdy, sq]
    have harea_next : boxSetArea (ℬₖ.erase Bᵢ) +
        ∑ j ∈ Finset.Ico n (nₖ + 1), (squareSide t j) ^ 2 = boxSetArea ℬ := by
      have h1 := boxSetArea_erase hBᵢ_mem
      have h2 := Finset.sum_Ico_succ_top hn_le (fun j ↦ (squareSide t j) ^ 2)
      linarith
    have htail_next : ∑' m : ℕ, ((nₖ + 1 + m : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea (ℬₖ.erase Bᵢ) := by
      have hsp := tail_rpow_split_Ico ht0 (by omega : n ≤ nₖ + 1)
      linarith
    have hne_next : (ℬₖ.erase Bᵢ).Nonempty := by
      have hs1 : 1 < 2 * t := by linarith
      have hsum : Summable (fun m : ℕ ↦ ((nₖ + 1 + m : ℕ) : ℝ) ^ (-2 * t)) := by
        simpa [neg_mul] using summable_tail_rpow_neg (2 * t) hs1 (nₖ + 1)
      have hpos : 0 < ∑' m : ℕ, ((nₖ + 1 + m : ℕ) : ℝ) ^ (-2 * t) :=
        hsum.tsum_pos (fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) 0
          (Real.rpow_pos_of_pos (by positivity) _)
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, boxSetArea_empty] at htail_next
      linarith
    have hht_next : boxSetHeight (ℬₖ.erase Bᵢ) ≤
        boxSetHeight ℬ + ∑ j ∈ Finset.Ico n (nₖ + 1), squareSide t j := by
      have h1 := boxSetHeight_erase hBᵢ_mem
      have h2 := Finset.sum_Ico_succ_top hn_le (fun j ↦ squareSide t j)
      linarith [hs_pos]
    have hsq_eq_Bᵢ : squareClosed t Bᵢ.snugSquarePos nₖ = Bᵢ.closedRegion := by
      rw [squareClosed_eq, Box.closedRegion_def, Box.snugSquarePos_def, hdx, hdy]
    have hsq_open_Bᵢ : squareOpen t Bᵢ.snugSquarePos nₖ = Bᵢ.openRegion := by
      rw [squareOpen_eq, Box.openRegion_def, Box.snugSquarePos_def, hdx, hdy]
    refine ⟨by omega, hne_next,
      isDisjointBoxSet_iff.mpr fun b₁ hb₁ b₂ hb₂ hne ↦ isDisjointBoxSet_iff.mp hℬₖ_disj b₁
        (Finset.mem_of_mem_erase hb₁) b₂ (Finset.mem_of_mem_erase hb₂) hne,
      fun b hb ↦ hℬₖ_sub b (Finset.mem_of_mem_erase hb),
      harea_next, htail_next, hht_next, fun j hj1 hj2 ↦ ?_, fun j₁ j₂ hj1 hj1' hj2 hj2' hne ↦ ?_,
      fun b hb j hj1 hj2 ↦ ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hlt | heq
      · simpa [hlt.ne] using hsq_sub j hj1 hlt
      · rw [heq]
        simp only [↓reduceIte]
        change ∃ b₀ ∈ ℬ, squareClosed t Bᵢ.snugSquarePos nₖ ⊆ b₀.closedRegion
        rw [hsq_eq_Bᵢ]
        exact hℬ_sub_Bᵢ
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj1') with h1 | h1 <;>
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2') with h2 | h2
      · simpa [h1.ne, h2.ne] using hsq_disj j₁ j₂ hj1 h1 hj2 h2 hne
      · rw [h2]
        simp only [h1.ne, ↓reduceIte]
        change Disjoint (squareOpen t (p j₁) j₁) (squareOpen t Bᵢ.snugSquarePos nₖ)
        rw [hsq_open_Bᵢ]
        exact (hℬₖ_sq Bᵢ hBᵢ_mem j₁ hj1 h1).symm
      · rw [h1]
        simp only [h2.ne, ↓reduceIte]
        change Disjoint (squareOpen t Bᵢ.snugSquarePos nₖ) (squareOpen t (p j₂) j₂)
        rw [hsq_open_Bᵢ]
        exact hℬₖ_sq Bᵢ hBᵢ_mem j₂ hj2 h2
      · exact absurd (h1.trans h2.symm) hne
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hlt | heq
      · simpa [hlt.ne] using hℬₖ_sq b (Finset.mem_of_mem_erase hb) j hj1 hlt
      · rw [heq]
        simp only [↓reduceIte]
        change Disjoint b.openRegion (squareOpen t Bᵢ.snugSquarePos nₖ)
        rw [hsq_open_Bᵢ]
        exact hdisj_erase b hb
  · rw [dite_eq_right hsq]
    set hs_lt := algC_height_gt_of_ne hsw hBᵢ_w hBᵢ_h hsq
    set split := Bᵢ.splitPrefix (squareSide t nₖ) hs_pos hsw hs_lt
    set Cᵢ := split.1
    set Dᵢ := split.2
    have hCᵢ_sub : Cᵢ.closedRegion ⊆ Bᵢ.closedRegion :=
      Box.splitPrefix_fst_closedRegion_subset Bᵢ (squareSide t nₖ) hs_pos hsw hs_lt
    have hDᵢ_sub : Dᵢ.closedRegion ⊆ Bᵢ.closedRegion :=
      Box.splitPrefix_snd_closedRegion_subset Bᵢ (squareSide t nₖ) hs_pos hsw hs_lt
    have hCᵢ_open : Cᵢ.openRegion ⊆ Bᵢ.openRegion := openRegion_subset_of_closedRegion_sub hCᵢ_sub
    have hDᵢ_open : Dᵢ.openRegion ⊆ Bᵢ.openRegion := openRegion_subset_of_closedRegion_sub hDᵢ_sub
    have hsplit_disj : Disjoint Cᵢ.openRegion Dᵢ.openRegion :=
      Box.splitPrefix_disjoint Bᵢ (squareSide t nₖ) hs_pos hsw hs_lt
    have hCᵢ_w : Cᵢ.width = squareSide t nₖ :=
      Box.splitPrefix_fst_width Bᵢ (squareSide t nₖ) hs_pos hsw hs_lt
    have ht_nonneg : 0 ≤ t := by linarith
    by_cases hterm : AlgBTerminates t nₖ Cᵢ
    · rw [dite_eq_left hterm]
      refine ⟨rfl, fun n' ℬ' p' hres ↦ ?_, fun _ h ↦ by cases h⟩
      cases hres
      obtain ⟨hnNext, hsub_sq, hsub_disj, h𝒞_disj, h𝒞_sub, h𝒞_sq, h𝒞_area, h𝒞_ht⟩ :=
        algB_terminated_spec hterm ht_nonneg hnₖ1 hCᵢ_w
      have h𝒞_open : ∀ c ∈ algBB t nₖ Cᵢ, c.openRegion ⊆ Cᵢ.openRegion := fun c hc ↦
        openRegion_subset_of_closedRegion_sub (h𝒞_sub c hc)
      have hdisj_fin : Disjoint (ℬₖ.erase Bᵢ) (algBB t nₖ Cᵢ) :=
        finset_disjoint_of_open_disjoint fun b hb c hc ↦
          (hdisj_erase b hb).mono_right ((h𝒞_open c hc).trans hCᵢ_open)
      have hDᵢ_notMem : Dᵢ ∉ (ℬₖ.erase Bᵢ) ∪ algBB t nₖ Cᵢ := by
        refine Finset.notMem_union.mpr ⟨notMem_of_disjoint_open fun b hb ↦
          (hdisj_erase b hb).mono_right hDᵢ_open, notMem_of_disjoint_open fun c hc ↦ ?_⟩
        exact hsplit_disj.mono_left (h𝒞_open c hc)
      have hdisj_next : IsDisjointBoxSet (insert Dᵢ ((ℬₖ.erase Bᵢ) ∪ algBB t nₖ Cᵢ)) := by
        rw [isDisjointBoxSet_iff]
        intro b₁ hb₁ b₂ hb₂ hne
        rcases Finset.mem_insert.mp hb₁ with rfl | hb₁' <;>
          rcases Finset.mem_insert.mp hb₂ with rfl | hb₂'
        · exact absurd rfl hne
        · rcases Finset.mem_union.mp hb₂' with h2 | h2
          · exact ((hdisj_erase b₂ h2).mono_right hDᵢ_open).symm
          · exact (hsplit_disj.mono_left (h𝒞_open b₂ h2)).symm
        · rcases Finset.mem_union.mp hb₁' with h1 | h1
          · exact (hdisj_erase b₁ h1).mono_right hDᵢ_open
          · exact hsplit_disj.mono_left (h𝒞_open b₁ h1)
        · rcases Finset.mem_union.mp hb₁' with h1 | h1 <;>
            rcases Finset.mem_union.mp hb₂' with h2 | h2
          · exact isDisjointBoxSet_iff.mp hℬₖ_disj b₁ (Finset.mem_of_mem_erase h1) b₂
              (Finset.mem_of_mem_erase h2) hne
          · exact (hdisj_erase b₁ h1).mono_right ((h𝒞_open b₂ h2).trans hCᵢ_open)
          · exact ((hdisj_erase b₂ h2).mono_right ((h𝒞_open b₁ h1).trans hCᵢ_open)).symm
          · exact isDisjointBoxSet_iff.mp h𝒞_disj b₁ h1 b₂ h2 hne
      have hsub_next : ∀ b ∈ insert Dᵢ ((ℬₖ.erase Bᵢ) ∪ algBB t nₖ Cᵢ),
          ∃ b₀ ∈ ℬ, b.closedRegion ⊆ b₀.closedRegion := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · obtain ⟨b₀, hb₀, hsub⟩ := hℬ_sub_Bᵢ
          exact ⟨b₀, hb₀, hDᵢ_sub.trans hsub⟩
        · rcases Finset.mem_union.mp hb' with h1 | h1
          · exact hℬₖ_sub b (Finset.mem_of_mem_erase h1)
          · obtain ⟨b₀, hb₀, hsub⟩ := hℬ_sub_Bᵢ
            exact ⟨b₀, hb₀, (h𝒞_sub b h1).trans (hCᵢ_sub.trans hsub)⟩
      have harea_next : boxSetArea (insert Dᵢ ((ℬₖ.erase Bᵢ) ∪ algBB t nₖ Cᵢ)) +
          ∑ j ∈ Finset.Ico n (algBM t nₖ Cᵢ), (squareSide t j) ^ 2 = boxSetArea ℬ := by
        rw [boxSetArea_insert hDᵢ_notMem, boxSetArea_union_disjoint hdisj_fin]
        have h1 := boxSetArea_erase hBᵢ_mem
        have h2 := Box.splitPrefix_area_add Bᵢ (squareSide t nₖ) hs_pos hsw hs_lt
        have h3 := Finset.sum_Ico_consecutive (fun j ↦ (squareSide t j) ^ 2) hn_le hnNext.le
        linarith [h1, h2, h3, h𝒞_area, harea_eq]
      have htail_next : ∑' m : ℕ, ((algBM t nₖ Cᵢ + m : ℕ) : ℝ) ^ (-2 * t) ≤
          boxSetArea (insert Dᵢ ((ℬₖ.erase Bᵢ) ∪ algBB t nₖ Cᵢ)) := by
        have hsp := tail_rpow_split_Ico ht0 (hn_le.trans hnNext.le)
        linarith
      have hht_next : boxSetHeight (insert Dᵢ ((ℬₖ.erase Bᵢ) ∪ algBB t nₖ Cᵢ)) ≤
          boxSetHeight ℬ + ∑ j ∈ Finset.Ico n (algBM t nₖ Cᵢ), squareSide t j := by
        rw [boxSetHeight_insert hDᵢ_notMem, boxSetHeight_union_disjoint hdisj_fin]
        have h1 := boxSetHeight_erase hBᵢ_mem
        have h2 := Box.splitPrefix_snd_height_le Bᵢ (squareSide t nₖ) hs_pos hsw hs_lt
        have h3 := Finset.sum_Ico_consecutive (fun j ↦ squareSide t j) hn_le hnNext.le
        linarith [h1, h2, h3, h𝒞_ht, hht_eq9]
      refine ⟨by omega, Finset.insert_nonempty _ _, hdisj_next, hsub_next,
        harea_next, htail_next, hht_next, fun j hj1 hj2 ↦ ?_, fun j₁ j₂ hj1 hj1' hj2 hj2' hne ↦ ?_,
        fun b hb j hj1 hj2 ↦ ?_⟩
      · rcases lt_or_ge j nₖ with hjn | hnj
        · rw [combinePlaced_lt p _ hjn]; exact hsq_sub j hj1 hjn
        · rw [combinePlaced_ge p _ hnj]
          obtain ⟨b₀, hb₀, hsub⟩ := hℬ_sub_Bᵢ
          exact ⟨b₀, hb₀, (hsub_sq j hnj hj2).trans (hCᵢ_sub.trans hsub)⟩
      · rcases lt_or_ge j₁ nₖ with h1 | h1 <;> rcases lt_or_ge j₂ nₖ with h2 | h2
        · rw [combinePlaced_lt p _ h1, combinePlaced_lt p _ h2]
          exact hsq_disj j₁ j₂ hj1 h1 hj2 h2 hne
        · rw [combinePlaced_lt p _ h1, combinePlaced_ge p _ h2]
          exact (hℬₖ_sq Bᵢ hBᵢ_mem j₁ hj1 h1).symm.mono_right
            ((squareOpen_subset_box_openRegion (hsub_sq j₂ h2 hj2')).trans hCᵢ_open)
        · rw [combinePlaced_ge p _ h1, combinePlaced_lt p _ h2]
          exact (hℬₖ_sq Bᵢ hBᵢ_mem j₂ hj2 h2).mono_left
            ((squareOpen_subset_box_openRegion (hsub_sq j₁ h1 hj1')).trans hCᵢ_open)
        · rw [combinePlaced_ge p _ h1, combinePlaced_ge p _ h2]
          exact hsub_disj j₁ j₂ h1 hj1' h2 hj2' hne
      · rcases Finset.mem_insert.mp hb with rfl | hb' <;> rcases lt_or_ge j nₖ with hjn | hnj
        · rw [combinePlaced_lt p _ hjn]
          exact (hℬₖ_sq Bᵢ hBᵢ_mem j hj1 hjn).mono_left hDᵢ_open
        · rw [combinePlaced_ge p _ hnj]
          exact hsplit_disj.symm.mono_right
            (squareOpen_subset_box_openRegion (hsub_sq j hnj hj2))
        · rcases Finset.mem_union.mp hb' with h1 | h1
          · rw [combinePlaced_lt p _ hjn]
            exact hℬₖ_sq b (Finset.mem_of_mem_erase h1) j hj1 hjn
          · rw [combinePlaced_lt p _ hjn]
            exact (hℬₖ_sq Bᵢ hBᵢ_mem j hj1 hjn).mono_left ((h𝒞_open b h1).trans hCᵢ_open)
        · rcases Finset.mem_union.mp hb' with h1 | h1
          · rw [combinePlaced_ge p _ hnj]
            exact (hdisj_erase b h1).mono_right
              ((squareOpen_subset_box_openRegion (hsub_sq j hnj hj2)).trans hCᵢ_open)
          · rw [combinePlaced_ge p _ hnj]
            exact h𝒞_sq b h1 j hnj hj2
    · rw [dite_eq_right hterm]
      refine ⟨rfl, fun _ _ _ h ↦ ?_, fun p' hres ↦ ?_⟩
      · cases h
      · cases hres
        obtain ⟨hnt_sub, hnt_disj⟩ := algB_nonterminating_spec hterm ht_nonneg hnₖ1 hCᵢ_w
        refine ⟨fun j hj ↦ ?_, fun j₁ j₂ hj1 hj2 hne ↦ ?_⟩
        · rcases lt_or_ge j nₖ with hjn | hnj
          · rw [combinePlaced_lt p _ hjn]; exact hsq_sub j hj hjn
          · rw [combinePlaced_ge p _ hnj]
            obtain ⟨b₀, hb₀, hsub⟩ := hℬ_sub_Bᵢ
            exact ⟨b₀, hb₀, (hnt_sub j hnj).trans (hCᵢ_sub.trans hsub)⟩
        · rcases lt_or_ge j₁ nₖ with h1 | h1 <;> rcases lt_or_ge j₂ nₖ with h2 | h2
          · rw [combinePlaced_lt p _ h1, combinePlaced_lt p _ h2]
            exact hsq_disj j₁ j₂ hj1 h1 hj2 h2 hne
          · rw [combinePlaced_lt p _ h1, combinePlaced_ge p _ h2]
            exact (hℬₖ_sq Bᵢ hBᵢ_mem j₁ hj1 h1).symm.mono_right
              ((squareOpen_subset_box_openRegion (hnt_sub j₂ h2)).trans hCᵢ_open)
          · rw [combinePlaced_ge p _ h1, combinePlaced_lt p _ h2]
            exact (hℬₖ_sq Bᵢ hBᵢ_mem j₂ hj2 h2).mono_left
              ((squareOpen_subset_box_openRegion (hnt_sub j₁ h1)).trans hCᵢ_open)
          · rw [combinePlaced_ge p _ h1, combinePlaced_ge p _ h2]
            exact hnt_disj j₁ j₂ h1 h2 hne

private lemma lemma5_inv_aux {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n : ℕ} {ℬ : Finset Box} (k : ℕ)
    (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) (hn : 1 ≤ n) (hℬ_ne : ℬ.Nonempty)
    (hℬ_disj : IsDisjointBoxSet ℬ)
    (harea : ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea ℬ)
    (hht : boxSetHeight ℬ ≤ (1 / (1 - t)) * ((n - 1 : ℕ) : ℝ) ^ (1 - t))
    (hpick : ∀ S hS, pick S hS ∈ S) :
    let res := runAlgC t pick n ℬ k
    res.isFailed = false ∧
    (∀ nₖ ℬₖ p, res = .running nₖ ℬₖ p → Lemma5RunningInv t n ℬ k nₖ ℬₖ p) ∧
    (∀ p, res = .absorbed p →
      (∀ j, n ≤ j → ∃ b₀ ∈ ℬ, squareClosed t (p j) j ⊆ b₀.closedRegion) ∧
      (∀ j₁ j₂, n ≤ j₁ → n ≤ j₂ → j₁ ≠ j₂ →
        Disjoint (squareOpen t (p j₁) j₁) (squareOpen t (p j₂) j₂))) := by
  have hn2 : 2 ≤ n := two_le_of_height_bound ht1 hn hℬ_ne hht
  induction k with
  | zero =>
    rw [runAlgC_zero]
    refine ⟨rfl, fun n₀ ℬ₀ p₀ h ↦ ?_, fun _ h ↦ ?_⟩
    · cases h
      refine ⟨le_rfl, hℬ_ne, hℬ_disj, fun b hb ↦ ⟨b, hb, Set.Subset.rfl⟩,
        by simp, harea, by simp, fun j hj1 hj2 ↦ by omega,
        fun j₁ j₂ _ hj1 _ _ _ ↦ by omega, fun b hb j hj1 hj2 ↦ by omega⟩
    · cases h
  | succ k ih =>
    rcases ih with ⟨ih_nf, ih_run, ih_abs⟩
    rw [runAlgC_succ]
    cases hres : runAlgC t pick n ℬ k with
    | running nₖ ℬₖ pₖ =>
      exact lemma5_inv_step ht0 ht1 hn hn2 harea hht hpick (ih_run nₖ ℬₖ pₖ hres)
    | absorbed pₖ =>
      rw [algCStep_absorbed]
      refine ⟨rfl, fun _ _ _ h ↦ ?_, fun p' h ↦ ?_⟩
      · cases h
      · cases h; exact ih_abs pₖ hres
    | failed nₖ ℬₖ pₖ =>
      simp [hres] at ih_nf

/-- **Lemma 5 of Joós** (inductive invariant): Under `1 / 2 < t ≤ 2 / 3`, `1 ≤ n`, nonempty
interior-disjoint `ℬ`, total area `∑_{k ≥ 0} (n + k)^(-2t) ≤ a(ℬ)`, height bound
`h(ℬ) ≤ (1 / (1 - t)) * (n - 1)^(1 - t)`, and valid tie-breaking selector `pick`, `runAlgC`
never fails, preserves the running invariants `(8)` and `(9)` with `n + k ≤ nₖ`, and upon
absorption packs all squares `{S^t_j | j ≥ n}` into `ℬ` with pairwise disjoint open interiors. -/
theorem lemma5_inv {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n : ℕ} {ℬ : Finset Box} (k : ℕ)
    (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) (hn : 1 ≤ n) (hℬ_ne : ℬ.Nonempty)
    (hℬ_disj : IsDisjointBoxSet ℬ)
    (harea : ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea ℬ)
    (hht : boxSetHeight ℬ ≤ (1 / (1 - t)) * ((n - 1 : ℕ) : ℝ) ^ (1 - t))
    (hpick : ∀ S hS, pick S hS ∈ S) :
    let res := runAlgC t pick n ℬ k
    res.isFailed = false ∧
    (∀ nₖ ℬₖ p, res = .running nₖ ℬₖ p →
      n + k ≤ nₖ ∧
      ℬₖ.Nonempty ∧
      IsDisjointBoxSet ℬₖ ∧
      (∀ b ∈ ℬₖ, ∃ b₀ ∈ ℬ, b.closedRegion ⊆ b₀.closedRegion) ∧
      (∑' m : ℕ, ((nₖ + m : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea ℬₖ) ∧
      (boxSetHeight ℬₖ ≤ boxSetHeight ℬ + ∑ j ∈ Finset.Ico n nₖ, squareSide t j) ∧
      (∀ j, n ≤ j → j < nₖ → ∃ b₀ ∈ ℬ, squareClosed t (p j) j ⊆ b₀.closedRegion) ∧
      (∀ j₁ j₂, n ≤ j₁ → j₁ < nₖ → n ≤ j₂ → j₂ < nₖ → j₁ ≠ j₂ →
        Disjoint (squareOpen t (p j₁) j₁) (squareOpen t (p j₂) j₂)) ∧
      (∀ b ∈ ℬₖ, ∀ j, n ≤ j → j < nₖ → Disjoint b.openRegion (squareOpen t (p j) j))) ∧
    (∀ p, res = .absorbed p →
      (∀ j, n ≤ j → ∃ b₀ ∈ ℬ, squareClosed t (p j) j ⊆ b₀.closedRegion) ∧
      (∀ j₁ j₂, n ≤ j₁ → n ≤ j₂ → j₁ ≠ j₂ →
        Disjoint (squareOpen t (p j₁) j₁) (squareOpen t (p j₂) j₂))) := by
  obtain ⟨hnf, hrun, habs⟩ := lemma5_inv_aux k ht0 ht1 hn hℬ_ne hℬ_disj harea hht hpick
  refine ⟨hnf, fun nₖ ℬₖ p h ↦ ?_, habs⟩
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10⟩ := hrun nₖ ℬₖ p h
  exact ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10⟩

/-! ### Canonical placement function and infinite packing theorems -/

/-- Canonical corner-placement function `ℕ → ℝ × ℝ` produced by Chalcraft's Algorithm `c`. When
execution is absorbed at some finite step, it equals the absorbed placement function; otherwise at
index `j` it reads the placement at step `j - n + 1`, by which point `j` has been placed. -/
noncomputable def algCPlaced (t : ℝ) (pick : (S : Finset Box) → S.Nonempty → Box)
    (n : ℕ) (ℬ : Finset Box) (j : ℕ) : ℝ × ℝ :=
  let _ := Classical.propDecidable (∃ k p, runAlgC t pick n ℬ k = .absorbed p)
  if h : ∃ k p, runAlgC t pick n ℬ k = .absorbed p then
    h.choose_spec.choose j
  else
    (runAlgC t pick n ℬ (j - n + 1)).placed j

theorem algCPlaced_of_absorbed {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n : ℕ} {ℬ : Finset Box} {k : ℕ} {p : ℕ → ℝ × ℝ}
    (habs : runAlgC t pick n ℬ k = .absorbed p) :
    algCPlaced t pick n ℬ = p := by
  have hex : ∃ k' p', runAlgC t pick n ℬ k' = .absorbed p' := ⟨k, p, habs⟩
  funext j
  dsimp only [algCPlaced]
  rw [dite_eq_left hex]
  have h1 := runAlgC_absorbed_stable (le_max_left k hex.choose) habs
  have h2 := runAlgC_absorbed_stable (le_max_right k hex.choose) hex.choose_spec.choose_spec
  rw [h1] at h2
  cases h2
  rfl

theorem algCPlaced_not_absorbed {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box}
    {n : ℕ} {ℬ : Finset Box} (hnab : ∀ k p, runAlgC t pick n ℬ k ≠ .absorbed p) (j : ℕ) :
    algCPlaced t pick n ℬ j = (runAlgC t pick n ℬ (j - n + 1)).placed j := by
  have hnot : ¬ ∃ k p, runAlgC t pick n ℬ k = .absorbed p := by
    rintro ⟨k, p, h⟩; exact hnab k p h
  dsimp only [algCPlaced]
  rw [dite_eq_right hnot]

/-- Under the hypotheses of Joós's fifth lemma, `algCPlaced` packs all squares `{S^t_j | j ≥ n}`
into the boxes of `ℬ` with pairwise disjoint open interiors. -/
theorem lemma5_algC_packs_into_boxSet
    {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box} {n : ℕ} {ℬ : Finset Box}
    (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) (hn : 1 ≤ n) (hℬ_ne : ℬ.Nonempty)
    (hℬ_disj : IsDisjointBoxSet ℬ)
    (harea : ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea ℬ)
    (hht : boxSetHeight ℬ ≤ (1 / (1 - t)) * ((n - 1 : ℕ) : ℝ) ^ (1 - t))
    (hpick : ∀ S hS, pick S hS ∈ S) :
    (∀ j, n ≤ j → ∃ b₀ ∈ ℬ, squareClosed t (algCPlaced t pick n ℬ j) j ⊆ b₀.closedRegion) ∧
    (∀ j₁ j₂, n ≤ j₁ → n ≤ j₂ → j₁ ≠ j₂ →
      Disjoint (squareOpen t (algCPlaced t pick n ℬ j₁) j₁)
        (squareOpen t (algCPlaced t pick n ℬ j₂) j₂)) := by
  by_cases habs : ∃ k p, runAlgC t pick n ℬ k = .absorbed p
  · obtain ⟨k, p, hk⟩ := habs
    rw [algCPlaced_of_absorbed hk]
    exact (lemma5_inv k ht0 ht1 hn hℬ_ne hℬ_disj harea hht hpick).2.2 p hk
  · have hnab : ∀ k p, runAlgC t pick n ℬ k ≠ .absorbed p := fun k p h ↦ habs ⟨k, p, h⟩
    have running_at (k : ℕ) : ∃ nₖ ℬₖ pₖ, runAlgC t pick n ℬ k = .running nₖ ℬₖ pₖ := by
      obtain ⟨hnf, _, _⟩ := lemma5_inv k ht0 ht1 hn hℬ_ne hℬ_disj harea hht hpick
      cases hres : runAlgC t pick n ℬ k with
      | running nₖ ℬₖ pₖ => exact ⟨nₖ, ℬₖ, pₖ, rfl⟩
      | absorbed pₖ => exact absurd hres (hnab k pₖ)
      | failed nₖ ℬₖ pₖ => simp [hres] at hnf
    refine ⟨fun j hj ↦ ?_, fun j₁ j₂ hj1 hj2 hne ↦ ?_⟩
    · let k := j - n + 1
      obtain ⟨nₖ, ℬₖ, pₖ, hk⟩ := running_at k
      have hinv := (lemma5_inv k ht0 ht1 hn hℬ_ne hℬ_disj harea hht hpick).2.1 nₖ ℬₖ pₖ hk
      have hj_lt : j < nₖ := by omega
      have hpeq : algCPlaced t pick n ℬ j = pₖ j := by
        rw [algCPlaced_not_absorbed hnab j]
        change (runAlgC t pick n ℬ k).placed j = pₖ j
        rw [hk, AlgCState.placed_running]
      rw [hpeq]
      exact hinv.2.2.2.2.2.2.1 j hj hj_lt
    · let k₁ := j₁ - n + 1
      let k₂ := j₂ - n + 1
      let k := max k₁ k₂
      obtain ⟨n₁, ℬ₁, p₁, hk1⟩ := running_at k₁
      obtain ⟨n₂, ℬ₂, p₂, hk2⟩ := running_at k₂
      obtain ⟨nₖ, ℬₖ, pₖ, hk⟩ := running_at k
      have hinv1 := (lemma5_inv k₁ ht0 ht1 hn hℬ_ne hℬ_disj harea hht hpick).2.1 n₁ ℬ₁ p₁ hk1
      have hinv2 := (lemma5_inv k₂ ht0 ht1 hn hℬ_ne hℬ_disj harea hht hpick).2.1 n₂ ℬ₂ p₂ hk2
      have hinvk := (lemma5_inv k ht0 ht1 hn hℬ_ne hℬ_disj harea hht hpick).2.1 nₖ ℬₖ pₖ hk
      have hj1_lt : j₁ < n₁ := by omega
      have hj2_lt : j₂ < n₂ := by omega
      have hm1 := ((runAlgC_mono (le_max_left k₁ k₂)).1 n₁ ℬ₁ p₁ hk1).1 nₖ ℬₖ pₖ hk
      have hm2 := ((runAlgC_mono (le_max_right k₁ k₂)).1 n₂ ℬ₂ p₂ hk2).1 nₖ ℬₖ pₖ hk
      have hp1_eq : algCPlaced t pick n ℬ j₁ = pₖ j₁ := by
        rw [algCPlaced_not_absorbed hnab j₁]
        change (runAlgC t pick n ℬ k₁).placed j₁ = pₖ j₁
        rw [hk1, AlgCState.placed_running, hm1.2 j₁ hj1_lt]
      have hp2_eq : algCPlaced t pick n ℬ j₂ = pₖ j₂ := by
        rw [algCPlaced_not_absorbed hnab j₂]
        change (runAlgC t pick n ℬ k₂).placed j₂ = pₖ j₂
        rw [hk2, AlgCState.placed_running, hm2.2 j₂ hj2_lt]
      rw [hp1_eq, hp2_eq]
      exact hinvk.2.2.2.2.2.2.2.1 j₁ j₂ hj1 (hj1_lt.trans_le hm1.1) hj2
        (hj2_lt.trans_le hm2.1) hne

/-- Rectangle-packing bridge showing that when every box of `ℬ` lies inside `Ω`, `algCPlaced`
produces an `EuclideanGeometry.IsAxisParallelRectPackingInBox` for `{S^t_j | j ≥ n}` in `Ω`. -/
theorem lemma5_algC_rectPackingInBox
    {t : ℝ} {pick : (S : Finset Box) → S.Nonempty → Box} {n : ℕ} {ℬ : Finset Box} {Ω : Box}
    (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) (hn : 1 ≤ n) (hℬ_ne : ℬ.Nonempty)
    (hℬ_disj : IsDisjointBoxSet ℬ)
    (harea : ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea ℬ)
    (hht : boxSetHeight ℬ ≤ (1 / (1 - t)) * ((n - 1 : ℕ) : ℝ) ^ (1 - t))
    (hpick : ∀ S hS, pick S hS ∈ S)
    (hΩ : ∀ b ∈ ℬ, b.closedRegion ⊆ Ω.closedRegion) :
    EuclideanGeometry.IsAxisParallelRectPackingInBox
      (fun j : {j : ℕ // n ≤ j} ↦ squareSide t j.1)
      (fun j : {j : ℕ // n ≤ j} ↦ squareSide t j.1) Ω.x₀ Ω.y₀ Ω.dx Ω.dy
      (fun j ↦ (algCPlaced t pick n ℬ j.1).1)
      (fun j ↦ (algCPlaced t pick n ℬ j.1).2) := by
  rw [EuclideanGeometry.isAxisParallelRectPackingInBox_iff_Icc_disjoint_Ioo
    Ω.dx_pos.le Ω.dy_pos.le]
  obtain ⟨hsub, hdisj⟩ :=
    lemma5_algC_packs_into_boxSet ht0 ht1 hn hℬ_ne hℬ_disj harea hht hpick
  refine ⟨fun j _ ↦ ?_, fun j₁ j₂ hne _ _ ↦ ?_⟩
  · obtain ⟨b₀, hb₀, hsub_j⟩ := hsub j.1 j.2
    simpa [squareClosed_eq, Box.closedRegion_def] using hsub_j.trans (hΩ b₀ hb₀)
  · simpa [squareOpen_eq] using
      hdisj j₁.1 j₂.1 j₁.2 j₂.2 (fun h ↦ hne (Subtype.ext h))

end Papers.arxiv_2212_04121

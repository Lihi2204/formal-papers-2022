module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Escoffier, Olivier Spanjaard,
   Magdaléna Tydrichová, "Euclidean preferences in the plane under $\ell_1$, $\ell_2$ and
   $\ell_\infty$ norms", arXiv:2202.03185 (v2), https://arxiv.org/abs/2202.03185. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03185.Defs

/-!
# Explicit $\Theta(m^4)$ Planar $\ell_1$ Candidate Construction

Formalization of the iterative planar $\ell_1$ candidate construction and lower bound from
Appendix B.1 (, lines 2385–2439) of `arXiv:2202.03185v2` under standard Lean
axioms:
* Recursive candidate sequence `appendixBCandidate : ℕ → PlaneL1` starting at `(0, 0)` and `(1, 2)`
  with alternating horizontal and vertical pairwise classification
  (`isHorizontalPair_appendixBCandidate_of_odd`, `isVerticalPair_appendixBCandidate_of_even`,
  `isType1Pair_appendixBCandidate`).
* Hypersurface counts `horizCount` and `vertCount`, closed forms `horizCount_eq_sq_div_two` and
  `vertCount_eq_mul_div_two`, exact pair cardinalities (`horizCount_eq_card_horizontalPairs`,
  `vertCount_eq_card_verticalPairs`), and inductive realization of `(horizCount m + 1) *
  (vertCount m + 1)` distinct rankings (`exists_isCandidateRep_appendixB_card_ge`).

## Main declarations

- `Papers.arxiv_2202_03185.appendixBCandidate`, `appendixBCandidate_add_two`.
- `isHorizontalPair_appendixBCandidate_of_odd`, `isVerticalPair_appendixBCandidate_of_even`,
  `isType1Pair_appendixBCandidate`.
- `horizCount`, `vertCount`, `horizCount_eq_sq_div_two`, `vertCount_eq_mul_div_two`,
  `horizCount_eq_card_horizontalPairs`, `vertCount_eq_card_verticalPairs`.
- `exists_isCandidateRep_appendixB_card_ge`.

## Source correspondence

- `main.tex` (, lines 2385–2439):
  - Lines 2392–2426: `appendixBCandidate`, `appendixBCandidate_add_two`,
    `isHorizontalPair_appendixBCandidate_of_odd`, `isVerticalPair_appendixBCandidate_of_even`,
    `isType1Pair_appendixBCandidate`.
  - Lines 2428–2438: `horizCount`, `vertCount`, `horizCount_eq_card_horizontalPairs`,
    `vertCount_eq_card_verticalPairs`, `horizCount_eq_sq_div_two`, `vertCount_eq_mul_div_two`,
    `exists_isCandidateRep_appendixB_card_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03185

/-! ### Recursive Candidate Sequence and Pell Closed Form -/

/-- Iterative planar candidate sequence $(c_1, c_2, c_3, \dots)$ (0-indexed on `ℕ`) whose new
candidate at step `n + 2` (1-indexed $c_{n+3}$) forms horizontal hypersurfaces with all previous
candidates when `n + 3` is even, and vertical hypersurfaces when `n + 3` is odd. -/
noncomputable def appendixBCandidate : ℕ → PlaneL1
  | 0 => planeL1Pt 0 0
  | 1 => planeL1Pt 1 2
  | n + 2 =>
    let xMax := (Finset.range (n + 2)).attach.sup'
      (Finset.attach_nonempty_iff.mpr (Finset.nonempty_range_iff.mpr (by omega)))
      fun i ↦ appendixBCandidate i.1 0
    let xMin := (Finset.range (n + 2)).attach.inf'
      (Finset.attach_nonempty_iff.mpr (Finset.nonempty_range_iff.mpr (by omega)))
      fun i ↦ appendixBCandidate i.1 0
    let yMax := (Finset.range (n + 2)).attach.sup'
      (Finset.attach_nonempty_iff.mpr (Finset.nonempty_range_iff.mpr (by omega)))
      fun i ↦ appendixBCandidate i.1 1
    let yMin := (Finset.range (n + 2)).attach.inf'
      (Finset.attach_nonempty_iff.mpr (Finset.nonempty_range_iff.mpr (by omega)))
      fun i ↦ appendixBCandidate i.1 1
    if Even (n + 3) then
      planeL1Pt ((xMax + xMin) / 2) (yMax + 2 * (xMax - xMin))
    else
      planeL1Pt (xMax + 2 * (yMax - yMin)) ((yMax + yMin) / 2)
termination_by k => k
decreasing_by
  all_goals exact Finset.mem_range.mp i.2

@[simp] theorem appendixBCandidate_zero : appendixBCandidate 0 = planeL1Pt 0 0 := by
  rw [appendixBCandidate]

@[simp] theorem appendixBCandidate_one : appendixBCandidate 1 = planeL1Pt 1 2 := by
  rw [appendixBCandidate]

/-- Recursive formula for `appendixBCandidate (n + 2)` in terms of coordinate extrema over
`Finset.range (n + 2)`. -/
theorem appendixBCandidate_add_two (n : ℕ) :
    let hne : (Finset.range (n + 2)).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    let xMax := (Finset.range (n + 2)).sup' hne fun i ↦ appendixBCandidate i 0
    let xMin := (Finset.range (n + 2)).inf' hne fun i ↦ appendixBCandidate i 0
    let yMax := (Finset.range (n + 2)).sup' hne fun i ↦ appendixBCandidate i 1
    let yMin := (Finset.range (n + 2)).inf' hne fun i ↦ appendixBCandidate i 1
    appendixBCandidate (n + 2) =
      if Even (n + 3) then planeL1Pt ((xMax + xMin) / 2) (yMax + 2 * (xMax - xMin))
      else planeL1Pt (xMax + 2 * (yMax - yMin)) ((yMax + yMin) / 2) := by
  dsimp only
  have hsup (c : Fin 2) : ((Finset.range (n + 2)).attach.sup' (Finset.attach_nonempty_iff.mpr
        (Finset.nonempty_range_iff.mpr (by omega))) fun i ↦ appendixBCandidate i.1 c) =
      (Finset.range (n + 2)).sup' (Finset.nonempty_range_iff.mpr (by omega))
        fun i ↦ appendixBCandidate i c :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' (fun j ↦ appendixBCandidate j c) i.2)
      (Finset.sup'_le _ _ fun i hi ↦ Finset.le_sup' (fun j : {x // x ∈ Finset.range (n + 2)} ↦
        appendixBCandidate j.1 c) (Finset.mem_attach _ ⟨i, hi⟩))
  have hinf (c : Fin 2) : ((Finset.range (n + 2)).attach.inf' (Finset.attach_nonempty_iff.mpr
        (Finset.nonempty_range_iff.mpr (by omega))) fun i ↦ appendixBCandidate i.1 c) =
      (Finset.range (n + 2)).inf' (Finset.nonempty_range_iff.mpr (by omega))
        fun i ↦ appendixBCandidate i c :=
    le_antisymm (Finset.le_inf' _ _ fun i hi ↦ Finset.inf'_le
        (fun j : {x // x ∈ Finset.range (n + 2)} ↦ appendixBCandidate j.1 c)
        (Finset.mem_attach _ ⟨i, hi⟩))
      (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le (fun j ↦ appendixBCandidate j c) i.2)
  conv_lhs => rw [appendixBCandidate]
  dsimp only; simp_rw [hsup 0, hsup 1, hinf 0, hinf 1]

private def pell : ℕ → ℕ | 0 => 0 | 1 => 1 | k + 2 => 2 * pell (k + 1) + pell k
private lemma pell_one : pell 1 = 1 := rfl
private lemma pell_two : pell 2 = 2 := rfl
private lemma pell_add_two (k : ℕ) : pell (k + 2) = 2 * pell (k + 1) + pell k := rfl

private lemma pell_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < pell k
  | 1, _ => by decide | 2, _ => by decide
  | k + 3, _ => by
    have := pell_pos (k := k + 2) (by omega); change 0 < 2 * pell (k + 2) + pell (k + 1); omega

private lemma pell_strictMono : StrictMono pell := strictMono_nat_of_lt_succ fun
  | 0 => by decide | 1 => by decide
  | m + 2 => by
    have := pell_pos (k := m + 2) (by omega); change pell (m + 2) < 2 * pell (m + 2) + pell (m + 1)
    omega

private lemma two_mul_pell_le : ∀ k : ℕ, 2 * pell k ≤ pell (k + 1)
  | 0 => by decide | 1 => by decide
  | k + 2 => by change 2 * pell (k + 2) ≤ 2 * pell (k + 2) + pell (k + 1); omega

private noncomputable def candClosed (k : ℕ) : PlaneL1 :=
  if k = 0 then planeL1Pt 0 0 else if k = 1 then planeL1Pt 1 2
  else if Even k then planeL1Pt (pell (k + 1)) ((pell k : ℝ) / 2)
  else planeL1Pt ((pell k : ℝ) / 2) (pell (k + 1))

private lemma candClosed_nonneg (i : ℕ) : 0 ≤ candClosed i 0 ∧ 0 ≤ candClosed i 1 := by
  dsimp only [candClosed]
  split_ifs <;> simp only [planeL1Pt_zero, planeL1Pt_one] <;> exact ⟨by positivity, by positivity⟩

private lemma candClosed_le_bounds {k i : ℕ} (hk : 2 ≤ k) (hi : i < k) :
    candClosed i 0 ≤ (if Even k then (pell (k - 1) : ℝ) else (pell k : ℝ)) ∧
    candClosed i 1 ≤ (if Even k then (pell k : ℝ) else (pell (k - 1) : ℝ)) := by
  have monoR : ∀ {a b : ℕ}, a ≤ b → (pell a : ℝ) ≤ (pell b : ℝ) :=
    fun hab ↦ Nat.cast_le.mpr (pell_strictMono.monotone hab)
  have hhalf : ∀ n : ℕ, (pell n : ℝ) / 2 ≤ pell n := fun n ↦ half_le_self (by positivity)
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [candClosed, ↓reduceIte, planeL1Pt_zero, planeL1Pt_one]
    split_ifs <;> exact ⟨by positivity, by positivity⟩
  · rcases eq_or_ne i 1 with rfl | hi1
    · simp only [candClosed, one_ne_zero, ↓reduceIte, planeL1Pt_zero, planeL1Pt_one]
      by_cases hk_ev : Even k <;> simp only [hk_ev, ↓reduceIte]
      · exact ⟨by simpa [pell_one] using monoR (by omega : 1 ≤ k - 1),
          by simpa [pell_two] using monoR hk⟩
      · have hk3 : 3 ≤ k := (eq_or_lt_of_le hk).elim (fun h ↦ absurd (h ▸ by decide) hk_ev) id
        exact ⟨by simpa [pell_one] using monoR (by omega : 1 ≤ k),
          by simpa [pell_two] using monoR (by omega : 2 ≤ k - 1)⟩
    · by_cases hi_ev : Even i <;> by_cases hk_ev : Even k <;>
        simp only [candClosed, hi0, hi1, hi_ev, hk_ev, ↓reduceIte, planeL1Pt_zero, planeL1Pt_one]
      · have hne : i + 1 ≠ k := fun h ↦ ((Nat.even_add_one (n := i)).mp (h ▸ hk_ev)) hi_ev
        exact ⟨monoR (by omega), (hhalf i).trans (monoR (by omega))⟩
      · exact ⟨monoR (by omega), (hhalf i).trans (monoR (by omega))⟩
      · exact ⟨(hhalf i).trans (monoR (by omega)), monoR (by omega)⟩
      · have hne : i + 1 ≠ k := fun h ↦ hk_ev (h ▸ (Nat.even_add_one (n := i)).mpr hi_ev)
        exact ⟨(hhalf i).trans (monoR (by omega)), monoR (by omega)⟩

private lemma candClosed_attain {k : ℕ} (hk : 2 ≤ k) :
    (∃ i < k, candClosed i 0 = if Even k then (pell (k - 1) : ℝ) else (pell k : ℝ)) ∧
    (∃ i < k, candClosed i 1 = if Even k then (pell k : ℝ) else (pell (k - 1) : ℝ)) := by
  have hcc : ∀ j, 2 ≤ j →
      (Even j → candClosed j 0 = pell (j + 1) ∧ candClosed j 1 = (pell j : ℝ) / 2) ∧
      (¬ Even j → candClosed j 0 = (pell j : ℝ) / 2 ∧ candClosed j 1 = pell (j + 1)) := by
    intro j hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp [candClosed, h0, h1, h]
  by_cases hk_ev : Even k <;> simp only [hk_ev, ↓reduceIte]
  · rcases eq_or_lt_of_le hk with rfl | hk3
    · exact ⟨⟨1, by omega, by simp [candClosed, pell_one]⟩,
        ⟨1, by omega, by simp [candClosed, pell_two]⟩⟩
    · rcases hk_ev with ⟨r, rfl⟩
      have hev2 : Even (r + r - 2) := ⟨r - 1, by omega⟩
      have hnot1 : ¬ Even (r + r - 1) := by
        rw [show r + r - 1 = 2 * (r - 1) + 1 by omega]; exact Nat.not_even_bit1 _
      refine ⟨⟨r + r - 2, by omega, ?_⟩, ⟨r + r - 1, by omega, ?_⟩⟩
      · rw [(hcc _ (by omega)).1 hev2 |>.1, show r + r - 2 + 1 = r + r - 1 by omega]
      · rw [(hcc _ (by omega)).2 hnot1 |>.2, show r + r - 1 + 1 = r + r by omega]
  · rcases Nat.not_even_iff_odd.mp hk_ev with ⟨r, rfl⟩
    have hr : 1 ≤ r := by omega
    have hev1 : Even (2 * r + 1 - 1) := ⟨r, by omega⟩
    refine ⟨⟨2 * r + 1 - 1, by omega, ?_⟩, ?_⟩
    · rw [(hcc _ (by omega)).1 hev1 |>.1, show 2 * r + 1 - 1 + 1 = 2 * r + 1 by omega]
    · rcases eq_or_lt_of_le hr with rfl | hr2
      · exact ⟨1, by omega, by simp [candClosed, pell_two]⟩
      · have hnot2 : ¬ Even (2 * r + 1 - 2) := by
          rw [show 2 * r + 1 - 2 = 2 * (r - 1) + 1 by omega]; exact Nat.not_even_bit1 _
        refine ⟨2 * r + 1 - 2, by omega, ?_⟩
        rw [(hcc _ (by omega)).2 hnot2 |>.2, show 2 * r + 1 - 2 + 1 = 2 * r + 1 - 1 by omega]

private lemma appendixBCandidate_eq_candClosed (k : ℕ) :
    appendixBCandidate k = candClosed k := by
  refine Nat.strongRecOn k fun k ih ↦ ?_
  match k with
  | 0 | 1 => simp [candClosed]
  | n + 2 =>
    rw [appendixBCandidate_add_two]; dsimp only
    let hne : (Finset.range (n + 2)).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    let xMax := (Finset.range (n + 2)).sup' hne fun i ↦ appendixBCandidate i 0
    let xMin := (Finset.range (n + 2)).inf' hne fun i ↦ appendixBCandidate i 0
    let yMax := (Finset.range (n + 2)).sup' hne fun i ↦ appendixBCandidate i 1
    let yMin := (Finset.range (n + 2)).inf' hne fun i ↦ appendixBCandidate i 1
    have hmin : ∀ c : Fin 2,
        ((Finset.range (n + 2)).inf' hne fun i ↦ appendixBCandidate i c) = 0 := fun c ↦ by
      refine le_antisymm ((Finset.inf'_le (fun i ↦ appendixBCandidate i c)
          (Finset.mem_range.mpr (by omega : 0 < n + 2))).trans_eq (by fin_cases c <;> simp))
        ((Finset.le_inf'_iff _ _).mpr fun i hi ↦ ?_)
      rw [ih i (Finset.mem_range.mp hi)]
      fin_cases c <;> [exact (candClosed_nonneg i).1; exact (candClosed_nonneg i).2]
    have hX_max : xMax = if Even (n + 2) then (pell (n + 1) : ℝ) else (pell (n + 2) : ℝ) := by
      refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i hi ↦ ih i (Finset.mem_range.mp hi) ▸
        (candClosed_le_bounds (by omega) (Finset.mem_range.mp hi)).1) ?_
      obtain ⟨i, hi, hval⟩ := (candClosed_attain (k := n + 2) (by omega)).1
      simpa only [Nat.add_sub_cancel_right] using
        (hval ▸ ih i hi ▸ Finset.le_sup' (fun j ↦ appendixBCandidate j 0) (Finset.mem_range.mpr hi))
    have hY_max : yMax = if Even (n + 2) then (pell (n + 2) : ℝ) else (pell (n + 1) : ℝ) := by
      refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i hi ↦ ih i (Finset.mem_range.mp hi) ▸
        (candClosed_le_bounds (by omega) (Finset.mem_range.mp hi)).2) ?_
      obtain ⟨i, hi, hval⟩ := (candClosed_attain (k := n + 2) (by omega)).2
      simpa only [Nat.add_sub_cancel_right] using
        (hval ▸ ih i hi ▸ Finset.le_sup' (fun j ↦ appendixBCandidate j 1) (Finset.mem_range.mpr hi))
    change (if Even (n + 3) then planeL1Pt ((xMax + xMin) / 2) (yMax + 2 * (xMax - xMin))
      else planeL1Pt (xMax + 2 * (yMax - yMin)) ((yMax + yMin) / 2)) = candClosed (n + 2)
    have hxMin : xMin = 0 := hmin 0
    have hyMin : yMin = 0 := hmin 1
    rw [hxMin, hyMin, hX_max, hY_max]; dsimp only [candClosed]
    have h0 : n + 2 ≠ 0 := by omega
    have h1 : n + 2 ≠ 1 := by omega
    have hpell : (pell (n + 2 + 1) : ℝ) = 2 * (pell (n + 2) : ℝ) + (pell (n + 1) : ℝ) := by
      exact_mod_cast pell_add_two (n + 1)
    by_cases hev2 : Even (n + 2)
    · have hnot3 : ¬ Even (n + 3) := (Nat.even_add_one (n := n + 2)).not.mpr (not_not.mpr hev2)
      simp only [hnot3, h0, h1, hev2, ↓reduceIte]; congr 1 <;> linarith
    · have hev3 : Even (n + 3) := (Nat.even_add_one (n := n + 2)).mpr hev2
      simp only [hev3, h0, h1, hev2, ↓reduceIte]; congr 1 <;> linarith

/-! ### Pairwise Horizontal, Vertical, and Type 1 Properties -/

private lemma appendixBCandidate_odd_eq {r : ℕ} (hr : 1 ≤ r) :
    appendixBCandidate (2 * r + 1) = planeL1Pt ((pell (2 * r + 1) : ℝ) / 2) (pell (2 * r + 2)) := by
  rw [appendixBCandidate_eq_candClosed]; dsimp only [candClosed]
  have h0 : 2 * r + 1 ≠ 0 := by omega
  have h1 : 2 * r + 1 ≠ 1 := by omega
  simp only [h0, h1, Nat.not_even_bit1 r, ↓reduceIte]

private lemma appendixBCandidate_even_eq {r : ℕ} (hr : 1 ≤ r) :
    appendixBCandidate (2 * r) = planeL1Pt (pell (2 * r + 1)) ((pell (2 * r) : ℝ) / 2) := by
  rw [appendixBCandidate_eq_candClosed]; dsimp only [candClosed]
  have h0 : 2 * r ≠ 0 := by omega
  have h1 : 2 * r ≠ 1 := by omega
  have hev : Even (2 * r) := ⟨r, by ring⟩
  simp only [h0, h1, hev, ↓reduceIte]

private lemma appendixBCandidate_odd_pair_ineq {i n : ℕ} (hi : i < 2 * n + 1) :
    0 < |appendixBCandidate (2 * n + 1) 0 - appendixBCandidate i 0| ∧
      |appendixBCandidate (2 * n + 1) 0 - appendixBCandidate i 0| <
        appendixBCandidate (2 * n + 1) 1 - appendixBCandidate i 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : i = 0 := by omega
    subst this; norm_num [appendixBCandidate_zero, appendixBCandidate_one]
  · rw [appendixBCandidate_odd_eq hn]; simp only [planeL1Pt_zero, planeL1Pt_one]
    have hbounds := candClosed_le_bounds (k := 2 * n + 1) (by omega) hi
    simp only [Nat.not_even_bit1 n, ↓reduceIte, Nat.add_sub_cancel,
      ← appendixBCandidate_eq_candClosed] at hbounds
    have hnn := candClosed_nonneg i; rw [← appendixBCandidate_eq_candClosed] at hnn
    have habs_le : |(pell (2 * n + 1) : ℝ) / 2 - appendixBCandidate i 0| ≤
        (pell (2 * n + 1) : ℝ) / 2 := abs_le.mpr ⟨by linarith [hbounds.1], by linarith [hnn.1]⟩
    have hp_pos : (0 : ℝ) < pell (2 * n + 1) := Nat.cast_pos.mpr (pell_pos (by omega))
    have hp_rec : (pell (2 * n + 2) : ℝ) = 2 * (pell (2 * n + 1) : ℝ) + (pell (2 * n) : ℝ) := by
      exact_mod_cast pell_add_two (2 * n)
    refine ⟨abs_pos.mpr fun heq ↦ ?_, by linarith [hbounds.2, habs_le]⟩
    have hx_eq : candClosed i 0 = (pell (2 * n + 1) : ℝ) / 2 := by
      rw [← appendixBCandidate_eq_candClosed]; linarith
    dsimp only [candClosed] at hx_eq
    split_ifs at hx_eq with hi0 hi1 hi_ev <;> simp only [planeL1Pt_zero] at hx_eq
    · linarith
    · have hp3 : (5 : ℝ) ≤ pell (2 * n + 1) := by
        exact_mod_cast (by
          rw [← (by decide : pell 3 = 5)]; exact pell_strictMono.monotone (by omega) :
            5 ≤ pell (2 * n + 1))
      linarith
    · rcases hi_ev with ⟨s, rfl⟩
      rcases eq_or_lt_of_le (by omega : s ≤ n) with rfl | hsn
      · rw [show s + s + 1 = 2 * s + 1 by omega] at hx_eq; linarith
      · have hltR : 2 * (pell (s + s + 1) : ℝ) < pell (2 * n + 1) := by
          exact_mod_cast (two_mul_pell_le (s + s + 1)).trans_lt (pell_strictMono (by omega))
        linarith
    · have hltR : (pell i : ℝ) < pell (2 * n + 1) := Nat.cast_lt.mpr (pell_strictMono hi); linarith

private lemma appendixBCandidate_even_pair_ineq {i n : ℕ} (hn : 1 ≤ n) (hi : i < 2 * n) :
    0 < |appendixBCandidate (2 * n) 1 - appendixBCandidate i 1| ∧
      |appendixBCandidate (2 * n) 1 - appendixBCandidate i 1| <
        appendixBCandidate (2 * n) 0 - appendixBCandidate i 0 := by
  rw [appendixBCandidate_even_eq hn]; simp only [planeL1Pt_zero, planeL1Pt_one]
  have hbounds := candClosed_le_bounds (k := 2 * n) (by omega) hi
  have hev : Even (2 * n) := ⟨n, by ring⟩
  simp only [hev, ↓reduceIte, ← appendixBCandidate_eq_candClosed] at hbounds
  have hnn := candClosed_nonneg i; rw [← appendixBCandidate_eq_candClosed] at hnn
  have habs_le : |(pell (2 * n) : ℝ) / 2 - appendixBCandidate i 1| ≤
      (pell (2 * n) : ℝ) / 2 := abs_le.mpr ⟨by linarith [hbounds.2], by linarith [hnn.2]⟩
  have hp_pos : (0 : ℝ) < pell (2 * n) := Nat.cast_pos.mpr (pell_pos (by omega))
  have hp_rec : (pell (2 * n + 1) : ℝ) = 2 * (pell (2 * n) : ℝ) + (pell (2 * n - 1) : ℝ) := by
    conv_lhs => rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega]
    rw [pell_add_two, show (2 * n - 1) + 1 = 2 * n by omega]; push_cast; ring
  refine ⟨abs_pos.mpr fun heq ↦ ?_, by linarith [hbounds.1, habs_le]⟩
  have hy_eq : candClosed i 1 = (pell (2 * n) : ℝ) / 2 := by
    rw [← appendixBCandidate_eq_candClosed]; linarith
  dsimp only [candClosed] at hy_eq
  split_ifs at hy_eq with hi0 hi1 hi_ev <;> simp only [planeL1Pt_one] at hy_eq
  · linarith
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num [pell_two] at hy_eq
    · have hp4 : (12 : ℝ) ≤ pell (2 * n) := by
        exact_mod_cast (by
          rw [← (by decide : pell 4 = 12)]; exact pell_strictMono.monotone (by omega) :
            12 ≤ pell (2 * n))
      linarith
  · have hltR : (pell i : ℝ) < pell (2 * n) := Nat.cast_lt.mpr (pell_strictMono hi); linarith
  · rcases Nat.not_even_iff_odd.mp hi_ev with ⟨s, rfl⟩
    rcases eq_or_lt_of_le (by omega : s + 1 ≤ n) with hsn | hsn
    · rw [show 2 * n = 2 * s + 1 + 1 by omega] at hy_eq hp_pos; linarith
    · have hltR : 2 * (pell (2 * s + 1 + 1) : ℝ) < pell (2 * n) := by
        exact_mod_cast (two_mul_pell_le (2 * s + 2)).trans_lt (pell_strictMono (by omega))
      linarith

/-- Every candidate at an odd 0-based index `2 * n + 1` (1-indexed $c_{2(n+1)}$) forms a
horizontal $\ell_1$-hypersurface with every preceding candidate `i < 2 * n + 1`. -/
theorem isHorizontalPair_appendixBCandidate_of_odd {i n : ℕ} (hi : i < 2 * n + 1) :
    IsHorizontalPair (appendixBCandidate i) (appendixBCandidate (2 * n + 1)) := by
  have ⟨_, hlt⟩ := appendixBCandidate_odd_pair_ineq hi
  rw [isHorizontalPair_iff, abs_sub_comm (appendixBCandidate i 0),
    abs_sub_comm (appendixBCandidate i 1)]
  exact hlt.trans_le (le_abs_self _)

/-- Every candidate at an even 0-based index `2 * n` (`n ≥ 1`, 1-indexed $c_{2n+1}$) forms a
vertical $\ell_1$-hypersurface with every preceding candidate `i < 2 * n`. -/
theorem isVerticalPair_appendixBCandidate_of_even {i n : ℕ} (hn : 1 ≤ n) (hi : i < 2 * n) :
    IsVerticalPair (appendixBCandidate i) (appendixBCandidate (2 * n)) := by
  have ⟨_, hlt⟩ := appendixBCandidate_even_pair_ineq hn hi
  rw [isVerticalPair_iff, abs_sub_comm (appendixBCandidate i 1),
    abs_sub_comm (appendixBCandidate i 0)]
  exact hlt.trans_le (le_abs_self _)

/-- Any two distinct candidates in `appendixBCandidate` form a Type 1 pair. -/
theorem isType1Pair_appendixBCandidate {i j : ℕ} (hij : i ≠ j) :
    IsType1Pair (appendixBCandidate i) (appendixBCandidate j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rcases Nat.even_or_odd j with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [show n + n = 2 * n by ring] at hlt ⊢
    have ⟨hpos, _⟩ := appendixBCandidate_even_pair_ineq (by omega) hlt
    have hv := isVerticalPair_appendixBCandidate_of_even (by omega) hlt
    rw [abs_sub_comm] at hpos; rw [isVerticalPair_iff] at hv; rw [isType1Pair_iff]
    exact ⟨hpos.trans hv, hpos, hv.ne'⟩
  · have ⟨hpos, _⟩ := appendixBCandidate_odd_pair_ineq hlt
    have hh := isHorizontalPair_appendixBCandidate_of_odd hlt
    rw [abs_sub_comm] at hpos; rw [isHorizontalPair_iff] at hh; rw [isType1Pair_iff]
    exact ⟨hpos, hpos.trans hh, hh.ne⟩

/-! ### Horizontal and Vertical Hypersurface Counts -/

/-- Number of horizontal pairwise $\ell_1$-hypersurfaces among the first `m` candidates of
`appendixBCandidate`. -/
def horizCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => if Even (k + 1) then horizCount k + k else horizCount k

/-- Number of vertical pairwise $\ell_1$-hypersurfaces among the first `m` candidates of
`appendixBCandidate`. -/
def vertCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => if Even (k + 1) then vertCount k else vertCount k + k

@[simp] theorem horizCount_zero : horizCount 0 = 0 := by rfl

@[simp] theorem horizCount_succ (k : ℕ) :
    horizCount (k + 1) = if Even (k + 1) then horizCount k + k else horizCount k := by rfl

@[simp] theorem vertCount_zero : vertCount 0 = 0 := by rfl

@[simp] theorem vertCount_succ (k : ℕ) :
    vertCount (k + 1) = if Even (k + 1) then vertCount k else vertCount k + k := by rfl

/-- Closed-form formula `horizCount m = (m / 2) ^ 2`. -/
theorem horizCount_eq_sq_div_two (m : ℕ) : horizCount m = (m / 2) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [horizCount_succ, ih]
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hnot : ¬ Even (r + r + 1) := by
        rw [show r + r + 1 = 2 * r + 1 by ring]; exact Nat.not_even_bit1 r
      simp only [hnot, ↓reduceIte, show (r + r) / 2 = r by omega, show (r + r + 1) / 2 = r by omega]
    · have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by ring⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h,
        show (2 * r + 1) / 2 = r by omega, show (2 * r + 1 + 1) / 2 = r + 1 by omega]; ring

/-- Closed-form formula `vertCount m = ((m - 1) / 2) * ((m - 1) / 2 + 1)`. -/
theorem vertCount_eq_mul_div_two (m : ℕ) :
    vertCount m = ((m - 1) / 2) * ((m - 1) / 2 + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [vertCount_succ, ih]
    match k with
    | 0 => simp
    | n + 1 =>
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hev : Even (r + r + 1 + 1) := ⟨r + 1, by ring⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, show (r + r + 1 - 1) / 2 = r by omega,
          show (r + r + 1 + 1 - 1) / 2 = r by omega]
      · have hnot : ¬ Even (2 * r + 1 + 1 + 1) := by
          rw [show 2 * r + 1 + 1 + 1 = 2 * (r + 1) + 1 by ring]; exact Nat.not_even_bit1 (r + 1)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, show (2 * r + 1 + 1 - 1) / 2 = r by omega,
          show (2 * r + 1 + 1 + 1 - 1) / 2 = r + 1 by omega]; ring

private lemma natCard_pairs_succ {m : ℕ} (P : ℕ → ℕ → Prop) :
    Nat.card { p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2 ∧ P p.1.1 p.2.1 } =
      Nat.card { p : Fin m × Fin m // p.1 < p.2 ∧ P p.1.1 p.2.1 } +
        Nat.card { i : Fin m // P i.1 m } := by
  classical
  let e : { p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2 ∧ P p.1.1 p.2.1 } ≃
      { p : Fin m × Fin m // p.1 < p.2 ∧ P p.1.1 p.2.1 } ⊕ { i : Fin m // P i.1 m } :=
    { toFun := fun p ↦ if h : p.1.2 = Fin.last m then
          Sum.inr ⟨⟨p.1.1.1, by have h1 := p.2.1; rw [h] at h1; exact h1⟩,
            by have h2 := p.2.2; rw [h] at h2; exact h2⟩
        else
          have h2 : p.1.2.1 < m :=
            lt_of_le_of_ne (Nat.le_of_lt_succ p.1.2.isLt) (Fin.val_ne_of_ne h)
          Sum.inl ⟨(⟨p.1.1.1, lt_trans p.2.1 h2⟩, ⟨p.1.2.1, h2⟩), p.2.1, p.2.2⟩
      invFun := Sum.elim
        (fun q ↦ ⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2.1, q.2.2⟩)
        (fun i ↦ ⟨(i.1.castSucc, Fin.last m), Fin.castSucc_lt_last i.1, i.2⟩)
      left_inv := fun p ↦ by
        by_cases h : p.1.2 = Fin.last m
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext <;> simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inl]; ext <;> rfl
      right_inv := by
        rintro (q | i)
        · simp only [Sum.elim_inl, Fin.castSucc_ne_last, ↓reduceDIte]; rfl
        · simp only [Sum.elim_inr, ↓reduceDIte]; rfl }
  rw [Nat.card_congr e, Nat.card_sum]

private lemma natCard_pairs_of_last (P : ℕ → ℕ → Prop) (onEven : Bool)
    (hodd : ∀ k, Even (k + 1) → ∀ i < k, if onEven then P i k else ¬ P i k)
    (hev : ∀ k, ¬ Even (k + 1) → ∀ i < k, if onEven then ¬ P i k else P i k) : ∀ m : ℕ,
    Nat.card { p : Fin m × Fin m // p.1 < p.2 ∧ P p.1.1 p.2.1 } =
      Nat.rec 0 (fun n r ↦ if Even (n + 1) then (if onEven then r + n else r)
        else (if onEven then r else r + n)) m
  | 0 => by simp
  | k + 1 => by
    classical
    rw [natCard_pairs_succ P, natCard_pairs_of_last P onEven hodd hev k]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    cases onEven <;> by_cases h : Even (k + 1) <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
    · rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ by simpa using hodd k h i.1 i.isLt,
        Finset.card_empty, add_zero]
    · rw [Finset.filter_eq_self.mpr fun i _ ↦ by simpa using hev k h i.1 i.isLt,
        Finset.card_univ, Fintype.card_fin]
    · rw [Finset.filter_eq_self.mpr fun i _ ↦ by simpa using hodd k h i.1 i.isLt,
        Finset.card_univ, Fintype.card_fin]
    · rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ by simpa using hev k h i.1 i.isLt,
        Finset.card_empty, add_zero]

private lemma natCard_horizontalPairs (m : ℕ) :
    Nat.card { p : Fin m × Fin m // p.1 < p.2 ∧
      IsHorizontalPair (appendixBCandidate p.1.1) (appendixBCandidate p.2.1) } = horizCount m := by
  have h1 := natCard_pairs_of_last
    (fun a b ↦ IsHorizontalPair (appendixBCandidate a) (appendixBCandidate b)) true
    (fun k ⟨n, _⟩ i hi ↦ (by omega : k = 2 * (n - 1) + 1) ▸
      isHorizontalPair_appendixBCandidate_of_odd (by omega))
    (fun k hnot i hi ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | _
      · omega
      · rcases Nat.even_add_one.not_left.mp hnot with ⟨n, rfl⟩
        have hv := isVerticalPair_appendixBCandidate_of_even (by omega) (i := i) (n := n) (by omega)
        rw [isVerticalPair_iff, ← show n + n = 2 * n by ring] at hv
        intro hh; rw [isHorizontalPair_iff] at hh; linarith) m
  have hrec : ∀ k, Nat.rec 0 (fun n r ↦ if Even (n + 1) then r + n else r) k = horizCount k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun r ↦ if Even (k + 1) then r + k else r) ih
  simpa only [↓reduceIte] using h1.trans (hrec m)

private lemma natCard_verticalPairs (m : ℕ) :
    Nat.card { p : Fin m × Fin m // p.1 < p.2 ∧
      IsVerticalPair (appendixBCandidate p.1.1) (appendixBCandidate p.2.1) } = vertCount m := by
  have h1 := natCard_pairs_of_last
    (fun a b ↦ IsVerticalPair (appendixBCandidate a) (appendixBCandidate b)) false
    (fun k ⟨n, _⟩ i hi ↦ by
      have hk : k = 2 * (n - 1) + 1 := by omega
      have hh := isHorizontalPair_appendixBCandidate_of_odd (i := i) (n := n - 1) (by omega)
      rw [← hk, isHorizontalPair_iff] at hh
      intro hv; rw [isVerticalPair_iff] at hv; linarith)
    (fun k hnot i hi ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | _
      · omega
      · rcases Nat.even_add_one.not_left.mp hnot with ⟨n, rfl⟩
        have hv := isVerticalPair_appendixBCandidate_of_even (by omega) (i := i) (n := n) (by omega)
        rwa [← show n + n = 2 * n by ring] at hv) m
  have hrec : ∀ k, Nat.rec 0 (fun n r ↦ if Even (n + 1) then r else r + n) k = vertCount k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun r ↦ if Even (k + 1) then r else r + k) ih
  simpa only [Bool.false_eq_true, ↓reduceIte] using h1.trans (hrec m)

/-- `horizCount m` equals the number of ordered candidate pairs `(i, j)` (`i < j`) in `Fin m`
whose `appendixBCandidate` bisector is horizontal. -/
theorem horizCount_eq_card_horizontalPairs (m : ℕ)
    [DecidablePred fun p : Fin m × Fin m ↦
      p.1 < p.2 ∧ IsHorizontalPair (appendixBCandidate p.1.1) (appendixBCandidate p.2.1)] :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
      p.1 < p.2 ∧ IsHorizontalPair (appendixBCandidate p.1.1) (appendixBCandidate p.2.1)).card =
      horizCount m := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using natCard_horizontalPairs m

/-- `vertCount m` equals the number of ordered candidate pairs `(i, j)` (`i < j`) in `Fin m`
whose `appendixBCandidate` bisector is vertical. -/
theorem vertCount_eq_card_verticalPairs (m : ℕ)
    [DecidablePred fun p : Fin m × Fin m ↦
      p.1 < p.2 ∧ IsVerticalPair (appendixBCandidate p.1.1) (appendixBCandidate p.2.1)] :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
      p.1 < p.2 ∧ IsVerticalPair (appendixBCandidate p.1.1) (appendixBCandidate p.2.1)).card =
      vertCount m := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using natCard_verticalPairs m

/-! ### Inductive Voter Realization of `(horizCount m + 1) * (vertCount m + 1)` Rankings -/

private noncomputable def nextMid (U : Finset ℝ) (b u : ℝ) : ℝ :=
  if h : ((insert b U).filter fun v ↦ u < v).Nonempty then
    (u + ((insert b U).filter fun v ↦ u < v).min' h) / 2
  else u

private lemma nextMid_spec {U : Finset ℝ} {b u : ℝ} (huU : u ∈ U) (hu : u < b) :
    u < nextMid U b u ∧ nextMid U b u < b ∧ nextMid U b u ∉ U ∧
    (∀ u' ∈ U, u' < b → nextMid U b u < nextMid U b u' → nextMid U b u < u') := by
  have hne : ((insert b U).filter fun v ↦ u < v).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_insert_self b U, hu⟩⟩
  have hdef : nextMid U b u = (u + ((insert b U).filter fun v ↦ u < v).min' hne) / 2 := by
    dsimp only [nextMid]; split_ifs; rfl
  set v := ((insert b U).filter fun s ↦ u < s).min' hne
  have hv_gt : u < v := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hv_le_b : v ≤ b :=
    Finset.min'_le _ b (Finset.mem_filter.mpr ⟨Finset.mem_insert_self b U, hu⟩)
  have hlt1 : u < nextMid U b u := by rw [hdef]; linarith
  have hlt2 : nextMid U b u < v := by rw [hdef]; linarith
  refine ⟨hlt1, hlt2.trans_le hv_le_b, fun hmem ↦ ?_, fun u' hu'U hu'b hmid ↦ ?_⟩
  · have hv_le := Finset.min'_le _ _
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (b := b) hmem, hlt1⟩)
    linarith
  · have hne' : ((insert b U).filter fun s ↦ u' < s).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_insert_self b U, hu'b⟩⟩
    have hdef' : nextMid U b u' =
        (u' + ((insert b U).filter fun s ↦ u' < s).min' hne') / 2 := by
      dsimp only [nextMid]; split_ifs; rfl
    set v' := ((insert b U).filter fun s ↦ u' < s).min' hne'
    have hu_lt_u' : u < u' := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact lt_irrefl _ hmid
      · have hv'_le_u := Finset.min'_le _ u
          (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (b := b) huU, hgt⟩)
        have hv'_gt := (Finset.mem_filter.mp (Finset.min'_mem _ hne')).2
        linarith
    exact hlt2.trans_le (Finset.min'_le _ u'
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (b := b) hu'U, hu_lt_u'⟩))

private lemma nextMid_injOn {U : Finset ℝ} {b : ℝ} (hb : ∀ u ∈ U, u < b) :
    Set.InjOn (nextMid U b) ↑U := by
  intro u₁ hu₁ u₂ hu₂ heq; wlog hlt : u₁ < u₂ generalizing u₁ u₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · exact rfl
    · exact (this hu₂ hu₁ heq.symm hgt).symm
  have hne1 : ((insert b U).filter fun s ↦ u₁ < s).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_insert_self b U, hb u₁ hu₁⟩⟩
  have hdef1 : nextMid U b u₁ = (u₁ + ((insert b U).filter fun s ↦ u₁ < s).min' hne1) / 2 := by
    dsimp only [nextMid]; split_ifs; rfl
  have hv1_le := Finset.min'_le _ u₂
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (b := b) hu₂, hlt⟩)
  linarith [(nextMid_spec hu₂ (hb u₂ hu₂)).1]

private def ValidVoterSet {m : ℕ} (f : Fin m → PlaneL1) (X Y : ℝ) (W : Finset PlaneL1) : Prop :=
  (∀ w ∈ W, 0 ≤ w 0 ∧ w 0 ≤ X ∧ 0 ≤ w 1 ∧ w 1 ≤ Y) ∧
  (∀ w ∈ W, Function.Injective fun i : Fin m ↦ ‖w - f i‖) ∧
  (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∃ i j : Fin m,
    ‖w₁ - f i‖ < ‖w₁ - f j‖ ∧ ‖w₂ - f j‖ < ‖w₂ - f i‖)

private noncomputable def swapPt (p : PlaneL1) : PlaneL1 := planeL1Pt (p 1) (p 0)
private lemma swapPt_zero (p : PlaneL1) : swapPt p 0 = p 1 := rfl
private lemma swapPt_one (p : PlaneL1) : swapPt p 1 = p 0 := rfl
@[simp] private lemma swapPt_swapPt (p : PlaneL1) : swapPt (swapPt p) = p :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
private lemma norm_sub_swapPt (p q : PlaneL1) : ‖swapPt p - swapPt q‖ = ‖p - q‖ := by
  simp only [norm_sub_planeL1, swapPt_zero, swapPt_one, add_comm]

private lemma validVoterSet_swap_bounds {m : ℕ} {f : Fin m → PlaneL1} {X Y : ℝ}
    {W : Finset PlaneL1} (hW : ValidVoterSet f X Y W) :
    ValidVoterSet (swapPt ∘ f) Y X (W.image swapPt) := by
  rcases hW with ⟨hBox, hInj, hSep⟩; refine ⟨?_, ?_, ?_⟩
  · intro z hz; rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    exact ⟨(hBox w hw).2.2.1, (hBox w hw).2.2.2, (hBox w hw).1, (hBox w hw).2.1⟩
  · intro z hz i j heq; rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    exact hInj w hw (by simpa only [Function.comp_apply, norm_sub_swapPt] using heq)
  · intro z₁ hz₁ z₂ hz₂ hne
    rcases Finset.mem_image.mp hz₁ with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨w₂, hw₂, rfl⟩
    obtain ⟨i, j, h1, h2⟩ := hSep w₁ hw₁ w₂ hw₂ (fun h ↦ hne (congrArg swapPt h))
    refine ⟨i, j, ?_, ?_⟩ <;> simpa only [Function.comp_apply, norm_sub_swapPt]

private lemma topEdge_vert_cmp {p q : PlaneL1} (hv : |q 1 - p 1| < q 0 - p 0) (x : ℝ) :
    let r := (q 0 - q 1 + p 0 + p 1) / 2
    p 0 < r ∧ r < q 0 ∧ (|x - p 0| - p 1 < |x - q 0| - q 1 ↔ x < r) ∧
    (|x - p 0| - p 1 = |x - q 0| - q 1 ↔ x = r) ∧
    (|x - q 0| - q 1 < |x - p 0| - p 1 ↔ r < x) := by
  intro r; have hlt := abs_lt.mp hv
  have hp_lt_r : p 0 < r := by dsimp only [r]; linarith [hlt.2]
  have hr_lt_q : r < q 0 := by dsimp only [r]; linarith [hlt.1]
  have htrich : (x < r → |x - p 0| - p 1 < |x - q 0| - q 1) ∧
      (x = r → |x - p 0| - p 1 = |x - q 0| - q 1) ∧
      (r < x → |x - q 0| - q 1 < |x - p 0| - p 1) := by
    rcases le_total x (p 0) with hxp | hxp
    · rw [abs_of_nonpos (sub_nonpos.mpr hxp), abs_of_nonpos (sub_nonpos.mpr (by linarith))]
      exact ⟨fun _ ↦ by linarith [hlt.2], fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rcases le_total x (q 0) with hxq | hxq
      · rw [abs_of_nonneg (sub_nonneg.mpr hxp), abs_of_nonpos (sub_nonpos.mpr hxq)]
        dsimp only [r]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr (by linarith)), abs_of_nonneg (sub_nonneg.mpr hxq)]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith, fun _ ↦ by linarith [hlt.1]⟩
  refine ⟨hp_lt_r, hr_lt_q, ⟨fun h ↦ ?_, htrich.1⟩, ⟨fun h ↦ ?_, htrich.2.1⟩,
    ⟨fun h ↦ ?_, htrich.2.2⟩⟩ <;> rcases lt_trichotomy x r with h1 | rfl | h2 <;>
    first | exact h1 | exact h2 | rfl | linarith [htrich.1 h1] |
      linarith [htrich.2.1 rfl] | linarith [htrich.2.2 h2]

private lemma extend_voters_top {m : ℕ} (_hm : 1 ≤ m) (f : Fin m → PlaneL1) (X Y : ℝ)
    (W : Finset PlaneL1) (hX_pos : 0 < X) (_hY_nn : 0 ≤ Y) (_hYX : Y < X)
    (hfBox : ∀ i : Fin m, 0 ≤ f i 0 ∧ f i 0 ≤ X ∧ 0 ≤ f i 1 ∧ f i 1 ≤ Y)
    (hSumMono : StrictMono fun i : Fin m ↦ f i 0 + f i 1)
    (hPairs : ∀ {i j : Fin m}, i < j →
      (|f j 0 - f i 0| < f j 1 - f i 1) ∨ (|f j 1 - f i 1| < f j 0 - f i 0))
    (hRootSep : ∀ {i₁ j₁ i₂ j₂ : Fin m}, i₁ < j₁ → i₂ < j₂ →
      |f j₁ 1 - f i₁ 1| < f j₁ 0 - f i₁ 0 → |f j₂ 1 - f i₂ 1| < f j₂ 0 - f i₂ 0 →
      j₁ < j₂ → f j₁ 0 < (f j₂ 0 - f j₂ 1) / 2)
    (hW : ValidVoterSet f X Y W) :
    let cNew : PlaneL1 := planeL1Pt (X / 2) (Y + 2 * X)
    let fExt : Fin (m + 1) → PlaneL1 := Fin.snoc f cNew
    ∃ W' : Finset PlaneL1, ValidVoterSet fExt X (Y + 2 * X) W' ∧ W'.card = W.card +
      (Nat.card { p : Fin m × Fin m // p.1 < p.2 ∧ IsVerticalPair (f p.1) (f p.2) } + 1) * m := by
  classical
  intro cNew fExt
  let vPairs := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
    p.1 < p.2 ∧ IsVerticalPair (f p.1) (f p.2)
  suffices h : ∃ W' : Finset PlaneL1,
      ValidVoterSet fExt X (Y + 2 * X) W' ∧ W'.card = W.card + (vPairs.card + 1) * m by
    simpa only [vPairs, Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  rcases hW with ⟨hWBox, hWInj, hWSep⟩
  have hv_ineq : ∀ p ∈ vPairs, |f p.2 1 - f p.1 1| < f p.2 0 - f p.1 0 := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨_, hlt, hv⟩
    rw [isVerticalPair_iff, abs_sub_comm (f p.1 1), abs_sub_comm (f p.1 0)] at hv
    exact (hPairs hlt).resolve_left fun hh ↦ by linarith [le_abs_self (f p.2 1 - f p.1 1)]
  let rootOf (p : Fin m × Fin m) : ℝ := (f p.2 0 - f p.2 1 + f p.1 0 + f p.1 1) / 2
  have hroot_bounds : ∀ p ∈ vPairs, 0 < rootOf p ∧ rootOf p < X := fun p hp ↦
    let ⟨h1, h2, _⟩ := topEdge_vert_cmp (hv_ineq p hp) 0
    ⟨(hfBox p.1).1.trans_lt h1, h2.trans_le (hfBox p.2).2.1⟩
  have hroot_inj : Set.InjOn rootOf ↑vPairs := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hv1 := hv_ineq p₁ hp₁; have hv2 := hv_ineq p₂ hp₂
    have hlt1 := (Finset.mem_filter.mp hp₁).2.1; have hlt2 := (Finset.mem_filter.mp hp₂).2.1
    rcases lt_trichotomy p₁.2 p₂.2 with hjlt | hjeq | hjgt
    · have hr1_lt : rootOf p₁ < f p₁.2 0 := (topEdge_vert_cmp hv1 0).2.1
      have hsep := hRootSep hlt1 hlt2 hv1 hv2 hjlt
      have hr2_ge : (f p₂.2 0 - f p₂.2 1) / 2 ≤ rootOf p₂ := by
        dsimp only [rootOf]; linarith [(hfBox p₂.1).1, (hfBox p₂.1).2.2.1]
      linarith
    · have hsum_eq : f p₁.1 0 + f p₁.1 1 = f p₂.1 0 + f p₂.1 1 := by
        dsimp only [rootOf] at heq; rw [hjeq] at heq; linarith
      exact Prod.ext (hSumMono.injective hsum_eq) hjeq
    · have hr2_lt : rootOf p₂ < f p₂.2 0 := (topEdge_vert_cmp hv2 0).2.1
      have hsep := hRootSep hlt2 hlt1 hv2 hv1 hjgt
      have hr1_ge : (f p₁.2 0 - f p₁.2 1) / 2 ≤ rootOf p₁ := by
        dsimp only [rootOf]; linarith [(hfBox p₁.1).1, (hfBox p₁.1).2.2.1]
      linarith
  let Rset : Finset ℝ := vPairs.image rootOf
  have hRset_bounds : ∀ u ∈ Rset, 0 < u ∧ u < X := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩; exact hroot_bounds p hp
  let sampleX : Finset ℝ := insert 0 (Rset.image (nextMid Rset X))
  have h0_not_img : (0 : ℝ) ∉ Rset.image (nextMid Rset X) := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨u, hu, _⟩
    linarith [(hRset_bounds u hu).1, (nextMid_spec hu (hRset_bounds u hu).2).1]
  have hsampleX_card : sampleX.card = vPairs.card + 1 := by
    rw [Finset.card_insert_of_notMem h0_not_img,
      Finset.card_image_of_injOn (nextMid_injOn fun u hu ↦ (hRset_bounds u hu).2),
      Finset.card_image_of_injOn hroot_inj]
  have hsampleX_props : ∀ x ∈ sampleX, 0 ≤ x ∧ x ≤ X ∧ x ∉ Rset := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨le_rfl, hX_pos.le, fun h0R ↦ (hRset_bounds 0 h0R).1.false⟩
    · rcases Finset.mem_image.mp hx' with ⟨u, hu, rfl⟩
      have ⟨h1, h2, h3, _⟩ := nextMid_spec hu (hRset_bounds u hu).2
      exact ⟨(hRset_bounds u hu).1.le.trans h1.le, h2.le, h3⟩
  let φ (i : Fin m) (x : ℝ) : ℝ := |x - f i 0| - f i 1
  have hφ_inj : ∀ x ∈ sampleX, Function.Injective fun i : Fin m ↦ φ i x := fun x hx ↦ by
    intro i j heq; by_contra hne
    wlog hij : i < j generalizing i j
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm hne))
    rcases hPairs hij with hh | hv
    · have htri : |x - f j 0| - |x - f i 0| ≤ |f j 0 - f i 0| := by
        simpa only [sub_sub_sub_cancel_left, abs_sub_comm (f i 0)] using
          abs_sub_abs_le_abs_sub (x - f j 0) (x - f i 0)
      dsimp only [φ] at heq; linarith
    · have hp_mem : (i, j) ∈ vPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, by
        rw [isVerticalPair_iff, abs_sub_comm (f i 1), abs_sub_comm (f i 0)]
        exact hv.trans_le (le_abs_self _)⟩
      exact (hsampleX_props x hx).2.2
        (((topEdge_vert_cmp hv x).2.2.2.1.mp heq) ▸ Finset.mem_image_of_mem rootOf hp_mem)
  have hsampleX_sep : ∀ x₁ ∈ sampleX, ∀ x₂ ∈ sampleX, x₁ < x₂ →
      ∃ i j : Fin m, φ i x₁ < φ j x₁ ∧ φ j x₂ < φ i x₂ := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    rcases Finset.mem_insert.mp hx₂ with rfl | hx₂_img
    · exfalso; linarith [(hsampleX_props x₁ hx₁).1]
    · rcases Finset.mem_image.mp hx₂_img with ⟨u₂, hu₂R, rfl⟩
      rcases Finset.mem_image.mp hu₂R with ⟨p₂, hp₂V, hu₂_eq⟩
      have hu₂_gt_x₁ : x₁ < u₂ := by
        rcases Finset.mem_insert.mp hx₁ with rfl | hx₁_img
        · exact (hRset_bounds u₂ hu₂R).1
        · rcases Finset.mem_image.mp hx₁_img with ⟨u₁, hu₁R, rfl⟩
          exact (nextMid_spec hu₁R (hRset_bounds u₁ hu₁R).2).2.2.2 u₂ hu₂R
            (hRset_bounds u₂ hu₂R).2 hlt
      have hu₂_lt_x₂ := (nextMid_spec hu₂R (hRset_bounds u₂ hu₂R).2).1
      have hv := hv_ineq p₂ hp₂V; dsimp only [rootOf] at hu₂_eq
      exact ⟨p₂.1, p₂.2, (topEdge_vert_cmp hv x₁).2.2.1.mpr (by linarith),
        (topEdge_vert_cmp hv (nextMid Rset X u₂)).2.2.2.2.mpr (by linarith)⟩
  let τ (x : ℝ) (i : Fin m) : ℝ := (Y + 2 * X + |x - X / 2| - φ i x) / 2
  have hτ_bounds : ∀ x ∈ sampleX, ∀ i : Fin m, Y < τ x i ∧ τ x i < Y + 2 * X := fun x hx i ↦ by
    have ⟨hx0, hxX, _⟩ := hsampleX_props x hx; have ⟨hfi0, hfiX, hfi10, hfi1Y⟩ := hfBox i
    have habs_i : |x - f i 0| ≤ X := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs_half : |x - X / 2| ≤ X / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnn_half : 0 ≤ |x - X / 2| := abs_nonneg _; have hnn_i : 0 ≤ |x - f i 0| := abs_nonneg _
    dsimp only [τ, φ]; constructor <;> linarith
  have hτ_inj : ∀ x ∈ sampleX, Function.Injective (τ x) := fun x hx _ _ heq ↦
    hφ_inj x hx (by dsimp only [τ] at heq; linarith)
  let Tset (x : ℝ) : Finset ℝ := Finset.univ.image (τ x)
  let sampleY (x : ℝ) : Finset ℝ := (Tset x).image (nextMid (Tset x) (Y + 2 * X))
  have hTb_of : ∀ x ∈ sampleX, ∀ t ∈ Tset x, t < Y + 2 * X := fun x hx t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩; exact (hτ_bounds x hx i).2
  have hsampleY_props : ∀ x ∈ sampleX, ∀ y ∈ sampleY x,
      Y < y ∧ y < Y + 2 * X ∧ y ∉ Tset x ∧ ∃ i : Fin m, τ x i < y := fun x hx y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
    have ⟨h1, h2, h3, _⟩ := nextMid_spec ht (hTb_of x hx _ ht)
    exact ⟨(hτ_bounds x hx i).1.trans h1, h2, h3, i, h1⟩
  have hsampleY_sep : ∀ x ∈ sampleX, ∀ y₁ ∈ sampleY x, ∀ y₂ ∈ sampleY x, y₁ < y₂ →
      ∃ i : Fin m, y₁ < τ x i ∧ τ x i < y₂ := fun x hx y₁ hy₁ y₂ hy₂ hlt ↦ by
    rcases Finset.mem_image.mp hy₁ with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨t₂, ht₂, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨i₂, _, ht₂_eq⟩
    exact ⟨i₂, ht₂_eq ▸ (nextMid_spec ht₁ (hTb_of x hx t₁ ht₁)).2.2.2 t₂ ht₂
      (hTb_of x hx t₂ ht₂) hlt, ht₂_eq ▸ (nextMid_spec ht₂ (hTb_of x hx t₂ ht₂)).1⟩
  let newPts : Finset PlaneL1 := sampleX.biUnion fun x ↦ (sampleY x).image (planeL1Pt x)
  let W' : Finset PlaneL1 := W ∪ newPts
  have hdisj_W_new : Disjoint W newPts := Finset.disjoint_left.mpr fun w hwW hwN ↦ by
    rcases Finset.mem_biUnion.mp hwN with ⟨x, hx, hwY⟩
    rcases Finset.mem_image.mp hwY with ⟨y, hy, rfl⟩
    have h1 := (hWBox _ hwW).2.2.2; simp only [planeL1Pt_one] at h1
    linarith [(hsampleY_props x hx y hy).1]
  have hcard_new : newPts.card = (vPairs.card + 1) * m := by
    rw [Finset.card_biUnion]
    · have hconst : ∀ x ∈ sampleX, ((sampleY x).image (planeL1Pt x)).card = m := fun x hx ↦ by
        rw [Finset.card_image_of_injective _ fun y₁ y₂ h ↦ by
          simpa only [planeL1Pt_one] using congrArg (fun z : PlaneL1 ↦ z 1) h,
          Finset.card_image_of_injOn (nextMid_injOn (hTb_of x hx)),
          Finset.card_image_of_injective _ (hτ_inj x hx), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hsampleX_card]
    · intro x₁ _ x₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
      exact hne (by simpa only [planeL1Pt_zero] using congrArg (fun z : PlaneL1 ↦ z 0) heq.symm)
  have hw_old_lt_cNew : ∀ w ∈ W, ∀ i : Fin m, ‖w - f i‖ < ‖w - cNew‖ := fun w hw i ↦ by
    have ⟨hw0, hwX, hw10, hw1Y⟩ := hWBox w hw; have ⟨hf0, hfX, hf10, hf1Y⟩ := hfBox i
    rw [norm_sub_planeL1, norm_sub_planeL1]; simp only [cNew, planeL1Pt_zero, planeL1Pt_one]
    have hx_le : |w 0 - f i 0| ≤ X := abs_le.mpr ⟨by linarith, by linarith⟩
    have hy_le : |w 1 - f i 1| ≤ Y := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_nn : 0 ≤ |w 0 - X / 2| := abs_nonneg _
    rw [abs_of_nonpos (by linarith : w 1 - (Y + 2 * X) ≤ 0)]; linarith
  have hnorm_above : ∀ x y : ℝ, Y ≤ y → y ≤ Y + 2 * X →
      (∀ i : Fin m, ‖planeL1Pt x y - f i‖ = φ i x + y) ∧
      ‖planeL1Pt x y - cNew‖ = |x - X / 2| + Y + 2 * X - y := fun x y hy1 hy2 ↦
    ⟨fun i ↦ by
      rw [norm_sub_planeL1, planeL1Pt_zero, planeL1Pt_one,
        abs_of_nonneg (sub_nonneg.mpr ((hfBox i).2.2.2.trans hy1))]; dsimp only [φ]; ring,
    by rw [norm_sub_planeL1, planeL1Pt_zero, planeL1Pt_one];
        simp only [cNew, planeL1Pt_zero, planeL1Pt_one]; rw [abs_of_nonpos (sub_nonpos.mpr hy2)];
        ring⟩
  refine ⟨W', ⟨?_, ?_, ?_⟩, by rw [Finset.card_union_of_disjoint hdisj_W_new, hcard_new]⟩
  · intro w hw; rcases Finset.mem_union.mp hw with hwW | hwN
    · exact ⟨(hWBox w hwW).1, (hWBox w hwW).2.1, (hWBox w hwW).2.2.1,
        by linarith [(hWBox w hwW).2.2.2]⟩
    · rcases Finset.mem_biUnion.mp hwN with ⟨x, hx, hwY⟩
      rcases Finset.mem_image.mp hwY with ⟨y, hy, rfl⟩
      have ⟨hx0, hxX, _⟩ := hsampleX_props x hx; have ⟨hy1, hy2, _, _⟩ := hsampleY_props x hx y hy
      simp only [planeL1Pt_zero, planeL1Pt_one]; exact ⟨hx0, hxX, by linarith, hy2.le⟩
  · intro w hw a b heq; dsimp only at heq
    rcases Finset.mem_union.mp hw with hwW | hwN
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl <;>
        simp only [fExt, Fin.snoc_castSucc, Fin.snoc_last] at heq
      · exact congrArg Fin.castSucc (hWInj w hwW heq)
      · exact absurd heq (hw_old_lt_cNew w hwW i).ne
      · exact absurd heq.symm (hw_old_lt_cNew w hwW j).ne
      · rfl
    · rcases Finset.mem_biUnion.mp hwN with ⟨x, hx, hwY⟩
      rcases Finset.mem_image.mp hwY with ⟨y, hy, rfl⟩
      have ⟨hy1, hy2, hy_notT, _⟩ := hsampleY_props x hx y hy
      have ⟨hfn, hcn⟩ := hnorm_above x y hy1.le hy2.le
      rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl <;>
        simp only [fExt, Fin.snoc_castSucc, Fin.snoc_last] at heq
      · rw [hfn i, hfn j] at heq; exact congrArg Fin.castSucc (hφ_inj x hx (by linarith))
      · rw [hfn i, hcn] at heq
        exact absurd ((by dsimp only [τ]; linarith : y = τ x i) ▸
          Finset.mem_image_of_mem (τ x) (Finset.mem_univ i)) hy_notT
      · rw [hfn j, hcn] at heq
        exact absurd ((by dsimp only [τ]; linarith : y = τ x j) ▸
          Finset.mem_image_of_mem (τ x) (Finset.mem_univ j)) hy_notT
      · rfl
  · have hsep_ord : ∀ u₁ ∈ W', ∀ u₂ ∈ W', u₁ ≠ u₂ →
        (u₁ ∈ W ∧ u₂ ∈ newPts → ∃ a b : Fin (m + 1),
          ‖u₁ - fExt a‖ < ‖u₁ - fExt b‖ ∧ ‖u₂ - fExt b‖ < ‖u₂ - fExt a‖) ∧
        (u₁ ∈ newPts ∧ u₂ ∈ newPts → u₁ 0 ≤ u₂ 0 → ∃ a b : Fin (m + 1),
          ‖u₁ - fExt a‖ < ‖u₁ - fExt b‖ ∧ ‖u₂ - fExt b‖ < ‖u₂ - fExt a‖) := by
      intro u₁ _ u₂ _ hne; refine ⟨fun ⟨hu₁W, hu₂N⟩ ↦ ?_, fun ⟨hu₁N, hu₂N⟩ hxle ↦ ?_⟩
      · rcases Finset.mem_biUnion.mp hu₂N with ⟨x₂, hx₂, hu₂Y⟩
        rcases Finset.mem_image.mp hu₂Y with ⟨y₂, hy₂, rfl⟩
        obtain ⟨hy21, hy22, _, i₂, hi₂⟩ := hsampleY_props x₂ hx₂ y₂ hy₂
        have ⟨hfn2, hcn2⟩ := hnorm_above x₂ y₂ hy21.le hy22.le
        refine ⟨i₂.castSucc, Fin.last m,
          by simpa only [fExt, Fin.snoc_castSucc, Fin.snoc_last] using hw_old_lt_cNew u₁ hu₁W i₂,
          ?_⟩
        simp only [fExt, Fin.snoc_castSucc, Fin.snoc_last, hfn2 i₂, hcn2]
        dsimp only [τ] at hi₂; linarith
      · rcases Finset.mem_biUnion.mp hu₁N with ⟨x₁, hx₁, hu₁Y⟩
        rcases Finset.mem_image.mp hu₁Y with ⟨y₁, hy₁, rfl⟩
        rcases Finset.mem_biUnion.mp hu₂N with ⟨x₂, hx₂, hu₂Y⟩
        rcases Finset.mem_image.mp hu₂Y with ⟨y₂, hy₂, rfl⟩
        simp only [planeL1Pt_zero] at hxle
        have ⟨hy11, hy12, _, _⟩ := hsampleY_props x₁ hx₁ y₁ hy₁
        have ⟨hy21, hy22, _, _⟩ := hsampleY_props x₂ hx₂ y₂ hy₂
        have ⟨hfn1, hcn1⟩ := hnorm_above x₁ y₁ hy11.le hy12.le
        have ⟨hfn2, hcn2⟩ := hnorm_above x₂ y₂ hy21.le hy22.le
        rcases eq_or_lt_of_le hxle with rfl | hxlt
        · rcases lt_or_gt_of_ne (fun hyeq ↦ hne (congrArg (planeL1Pt x₁) hyeq)) with hylt | hygt
          · obtain ⟨i₂, h1, h2⟩ := hsampleY_sep x₁ hx₁ y₁ hy₁ y₂ hy₂ hylt
            refine ⟨i₂.castSucc, Fin.last m, ?_, ?_⟩ <;>
              (simp only [fExt, Fin.snoc_castSucc, Fin.snoc_last, hfn1 i₂, hcn1, hfn2 i₂, hcn2];
                dsimp only [τ] at h1 h2; linarith)
          · obtain ⟨i₁, h1, h2⟩ := hsampleY_sep x₁ hx₁ y₂ hy₂ y₁ hy₁ hygt
            refine ⟨Fin.last m, i₁.castSucc, ?_, ?_⟩ <;>
              (simp only [fExt, Fin.snoc_castSucc, Fin.snoc_last, hfn1 i₁, hcn1, hfn2 i₁, hcn2];
                dsimp only [τ] at h1 h2; linarith)
        · obtain ⟨i₀, j₀, h1, h2⟩ := hsampleX_sep x₁ hx₁ x₂ hx₂ hxlt
          refine ⟨i₀.castSucc, j₀.castSucc, ?_, ?_⟩ <;>
            (simp only [fExt, Fin.snoc_castSucc, hfn1 i₀, hfn1 j₀, hfn2 i₀, hfn2 j₀]; linarith)
    intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_union.mp hw₁ with hw₁W | hw₁N <;>
      rcases Finset.mem_union.mp hw₂ with hw₂W | hw₂N
    · obtain ⟨i, j, h1, h2⟩ := hWSep w₁ hw₁W w₂ hw₂W hne
      refine ⟨i.castSucc, j.castSucc, ?_, ?_⟩ <;> simpa only [fExt, Fin.snoc_castSucc]
    · exact (hsep_ord w₁ hw₁ w₂ hw₂ hne).1 ⟨hw₁W, hw₂N⟩
    · obtain ⟨a, b, h1, h2⟩ := (hsep_ord w₂ hw₂ w₁ hw₁ hne.symm).1 ⟨hw₂W, hw₁N⟩
      exact ⟨b, a, h2, h1⟩
    · rcases le_total (w₁ 0) (w₂ 0) with hxle | hxge
      · exact (hsep_ord w₁ hw₁ w₂ hw₂ hne).2 ⟨hw₁N, hw₂N⟩ hxle
      · obtain ⟨a, b, h1, h2⟩ := (hsep_ord w₂ hw₂ w₁ hw₁ hne.symm).2 ⟨hw₂N, hw₁N⟩ hxge
        exact ⟨b, a, h2, h1⟩

private lemma appendixBCandidate_sum_strictMono :
    StrictMono fun i : ℕ ↦ appendixBCandidate i 0 + appendixBCandidate i 1 := by
  refine strictMono_nat_of_lt_succ fun
    | 0 => by norm_num [appendixBCandidate_zero, appendixBCandidate_one]
    | 1 => by
      rw [appendixBCandidate_one, appendixBCandidate_even_eq (r := 1) le_rfl]
      have hp3 : pell 3 = 5 := by decide
      norm_num [pell_two, hp3]
    | n + 2 => by
      rw [appendixBCandidate_eq_candClosed, appendixBCandidate_eq_candClosed]
      dsimp only [candClosed]
      have h0a : n + 2 ≠ 0 := by omega
      have h1a : n + 2 ≠ 1 := by omega
      have h0b : n + 3 ≠ 0 := by omega
      have h1b : n + 3 ≠ 1 := by omega
      have hp_pos1 : (0 : ℝ) < pell (n + 2) := Nat.cast_pos.mpr (pell_pos (by omega))
      have hp_pos2 : (0 : ℝ) < pell (n + 3) := Nat.cast_pos.mpr (pell_pos (by omega))
      have hp_rec : (pell (n + 3 + 1) : ℝ) = 2 * (pell (n + 3) : ℝ) + (pell (n + 2) : ℝ) := by
        exact_mod_cast pell_add_two (n + 2)
      by_cases hev : Even (n + 2)
      · have hnot : ¬ Even (n + 3) := (Nat.even_add_one (n := n + 2)).not.mpr (not_not.mpr hev)
        simp only [h0a, h1a, h0b, h1b, hev, hnot, ↓reduceIte, planeL1Pt_zero, planeL1Pt_one]
        linarith
      · have hev3 : Even (n + 3) := (Nat.even_add_one (n := n + 2)).mpr hev
        simp only [h0a, h1a, h0b, h1b, hev, hev3, ↓reduceIte, planeL1Pt_zero, planeL1Pt_one]
        linarith

private lemma appendixBCandidate_pairs_dichotomy {i j : ℕ} (hij : i < j) :
    (|appendixBCandidate j 0 - appendixBCandidate i 0| <
      appendixBCandidate j 1 - appendixBCandidate i 1) ∨
    (|appendixBCandidate j 1 - appendixBCandidate i 1| <
      appendixBCandidate j 0 - appendixBCandidate i 0) := by
  rcases Nat.even_or_odd j with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [show n + n = 2 * n by ring] at hij ⊢
    exact Or.inr (appendixBCandidate_even_pair_ineq (by omega) hij).2
  · exact Or.inl (appendixBCandidate_odd_pair_ineq hij).2

private lemma appendixBCandidate_vert_root_sep {i₁ j₁ i₂ j₂ : ℕ}
    (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (hv1 : |appendixBCandidate j₁ 1 - appendixBCandidate i₁ 1| <
      appendixBCandidate j₁ 0 - appendixBCandidate i₁ 0)
    (hv2 : |appendixBCandidate j₂ 1 - appendixBCandidate i₂ 1| <
      appendixBCandidate j₂ 0 - appendixBCandidate i₂ 0) (hjlt : j₁ < j₂) :
    appendixBCandidate j₁ 0 < (appendixBCandidate j₂ 0 - appendixBCandidate j₂ 1) / 2 := by
  have hj_ev : ∀ {i j : ℕ}, i < j → |appendixBCandidate j 1 - appendixBCandidate i 1| <
      appendixBCandidate j 0 - appendixBCandidate i 0 → Even j := fun {i j} hij hv ↦ by
    rcases Nat.even_or_odd j with h | ⟨n, rfl⟩
    · exact h
    · have hh := (appendixBCandidate_odd_pair_ineq hij).2
      linarith [le_abs_self (appendixBCandidate (2 * n + 1) 0 - appendixBCandidate i 0),
        le_abs_self (appendixBCandidate (2 * n + 1) 1 - appendixBCandidate i 1)]
  rcases hj_ev h1 hv1 with ⟨s₁, rfl⟩; rcases hj_ev h2 hv2 with ⟨s₂, rfl⟩
  rw [show s₁ + s₁ = 2 * s₁ by ring, show s₂ + s₂ = 2 * s₂ by ring] at hjlt ⊢
  rw [appendixBCandidate_even_eq (by omega), appendixBCandidate_even_eq (by omega)]
  simp only [planeL1Pt_zero, planeL1Pt_one]
  have hmono : (pell (2 * s₁ + 1) : ℝ) ≤ pell (2 * s₂ - 1) :=
    Nat.cast_le.mpr (pell_strictMono.monotone (by omega))
  have h2le : 2 * (pell (2 * s₂ - 1) : ℝ) ≤ pell (2 * s₂) := by
    exact_mod_cast (by rw [show 2 * s₂ = (2 * s₂ - 1) + 1 by omega]; exact two_mul_pell_le _)
  have hp_pos : (0 : ℝ) < pell (2 * s₂ - 1) := Nat.cast_pos.mpr (pell_pos (by omega))
  have hp_rec : (pell (2 * s₂ + 1) : ℝ) = 2 * (pell (2 * s₂) : ℝ) + (pell (2 * s₂ - 1) : ℝ) := by
    conv_lhs => rw [show 2 * s₂ + 1 = (2 * s₂ - 1) + 2 by omega]
    rw [pell_add_two, show (2 * s₂ - 1) + 1 = 2 * s₂ by omega]; push_cast; ring
  linarith

private lemma appendixBCandidate_horiz_root_sep {i₁ j₁ i₂ j₂ : ℕ}
    (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (hh1 : |appendixBCandidate j₁ 0 - appendixBCandidate i₁ 0| <
      appendixBCandidate j₁ 1 - appendixBCandidate i₁ 1)
    (hh2 : |appendixBCandidate j₂ 0 - appendixBCandidate i₂ 0| <
      appendixBCandidate j₂ 1 - appendixBCandidate i₂ 1) (hjlt : j₁ < j₂) :
    appendixBCandidate j₁ 1 < (appendixBCandidate j₂ 1 - appendixBCandidate j₂ 0) / 2 := by
  have hj_odd : ∀ {i j : ℕ}, i < j → |appendixBCandidate j 0 - appendixBCandidate i 0| <
      appendixBCandidate j 1 - appendixBCandidate i 1 → Odd j := fun {i j} hij hh ↦ by
    rcases Nat.even_or_odd j with ⟨n, rfl⟩ | h
    · have hv := (appendixBCandidate_even_pair_ineq (by omega : 1 ≤ n) (by omega : i < 2 * n)).2
      rw [show n + n = 2 * n by ring] at hh
      linarith [le_abs_self (appendixBCandidate (2 * n) 0 - appendixBCandidate i 0),
        le_abs_self (appendixBCandidate (2 * n) 1 - appendixBCandidate i 1)]
    · exact h
  rcases hj_odd h1 hh1 with ⟨s₁, rfl⟩; rcases hj_odd h2 hh2 with ⟨s₂, rfl⟩
  have hj1_y : appendixBCandidate (2 * s₁ + 1) 1 = pell (2 * s₁ + 2) := by
    rcases Nat.eq_zero_or_pos s₁ with rfl | hs1
    · simp [appendixBCandidate_one, pell_two]
    · rw [appendixBCandidate_odd_eq hs1, planeL1Pt_one]
  rw [hj1_y, appendixBCandidate_odd_eq (by omega)]; simp only [planeL1Pt_zero, planeL1Pt_one]
  have hmono : (pell (2 * s₁ + 2) : ℝ) ≤ pell (2 * s₂) :=
    Nat.cast_le.mpr (pell_strictMono.monotone (by omega))
  have h2le : 2 * (pell (2 * s₂) : ℝ) ≤ pell (2 * s₂ + 1) := by
    exact_mod_cast two_mul_pell_le (2 * s₂)
  have hp_pos : (0 : ℝ) < pell (2 * s₂) := Nat.cast_pos.mpr (pell_pos (by omega))
  have hp_rec : (pell (2 * s₂ + 2) : ℝ) = 2 * (pell (2 * s₂ + 1) : ℝ) + (pell (2 * s₂) : ℝ) := by
    exact_mod_cast pell_add_two (2 * s₂)
  linarith

private lemma exists_validVoterSet_appendixB :
    ∀ k : ℕ, let m := k + 2
      let X : ℝ := if Even m then pell (m - 1) else pell m
      let Y : ℝ := if Even m then pell m else pell (m - 1)
      ∃ W : Finset PlaneL1, ValidVoterSet (fun i : Fin m ↦ appendixBCandidate i.1) X Y W ∧
        W.card = (horizCount m + 1) * (vertCount m + 1)
  | 0 => by
    dsimp only; simp only [(by decide : Even 2), ↓reduceIte]
    let p0 : PlaneL1 := planeL1Pt 0 0; let p1 : PlaneL1 := planeL1Pt 1 2
    have hp_ne : p0 ≠ p1 := fun h ↦ by
      have := congrArg (fun z : PlaneL1 ↦ z 0) h; norm_num [p0, p1] at this
    refine ⟨{p0, p1}, ⟨?_, ?_, ?_⟩, by rw [Finset.card_pair hp_ne]; decide⟩
    · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw1
      · norm_num [p0, pell_one, pell_two]
      · rw [Finset.mem_singleton.mp hw1]; norm_num [p1, pell_one, pell_two]
    · intro w hw i j heq; by_contra hne
      rcases Finset.mem_insert.mp hw with rfl | hw1
      · fin_cases i <;> fin_cases j <;> try exact absurd rfl hne
        all_goals dsimp only at heq; rw [norm_sub_planeL1, norm_sub_planeL1] at heq
        all_goals norm_num [p0, appendixBCandidate_zero, appendixBCandidate_one] at heq
      · rw [Finset.mem_singleton.mp hw1] at heq
        fin_cases i <;> fin_cases j <;> try exact absurd rfl hne
        all_goals dsimp only at heq; rw [norm_sub_planeL1, norm_sub_planeL1] at heq
        all_goals norm_num [p1, appendixBCandidate_zero, appendixBCandidate_one] at heq
    · intro w₁ hw₁ w₂ hw₂ hne
      rcases Finset.mem_insert.mp hw₁ with rfl | hw1 <;>
        rcases Finset.mem_insert.mp hw₂ with rfl | hw2
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp hw2]; refine ⟨0, 1, ?_, ?_⟩ <;>
          (rw [norm_sub_planeL1, norm_sub_planeL1]; norm_num [p0, p1])
      · rw [Finset.mem_singleton.mp hw1]; refine ⟨1, 0, ?_, ?_⟩ <;>
          (rw [norm_sub_planeL1, norm_sub_planeL1]; norm_num [p0, p1])
      · rw [Finset.mem_singleton.mp hw1, Finset.mem_singleton.mp hw2] at hne; exact absurd rfl hne
  | k + 1 => by
    classical
    obtain ⟨W, hW, hW_card⟩ := exists_validVoterSet_appendixB k
    set m := k + 2; let f : Fin m → PlaneL1 := fun i ↦ appendixBCandidate i.1
    let X : ℝ := if Even m then pell (m - 1) else pell m
    let Y : ℝ := if Even m then pell m else pell (m - 1)
    have hfBox : ∀ i : Fin m, 0 ≤ f i 0 ∧ f i 0 ≤ X ∧ 0 ≤ f i 1 ∧ f i 1 ≤ Y := fun i ↦ by
      have hnn := candClosed_nonneg i.1; have hle := candClosed_le_bounds (k := m) (by omega) i.isLt
      rw [← appendixBCandidate_eq_candClosed] at hnn hle; exact ⟨hnn.1, hle.1, hnn.2, hle.2⟩
    have hSumMono : StrictMono fun i : Fin m ↦ f i 0 + f i 1 :=
      fun _ _ hlt ↦ appendixBCandidate_sum_strictMono hlt
    have hp_rec_m : (pell (m + 1) : ℝ) = 2 * (pell m : ℝ) + (pell (m - 1) : ℝ) := by
      conv_lhs => rw [show m + 1 = (m - 1) + 2 by omega]
      rw [pell_add_two, show (m - 1) + 1 = m by omega]; push_cast; ring
    by_cases hev_next : Even (m + 1)
    · have hnot_m : ¬ Even m := (Nat.even_add_one (n := m)).mp hev_next
      have hX_eq : X = pell m := by simp [X, hnot_m]
      have hY_eq : Y = pell (m - 1) := by simp [Y, hnot_m]
      obtain ⟨W', hW', hW'_card⟩ := extend_voters_top (by omega) f X Y W
        (hX_eq ▸ Nat.cast_pos.mpr (pell_pos (by omega))) (hY_eq ▸ Nat.cast_nonneg _)
        (by rw [hY_eq, hX_eq]; exact Nat.cast_lt.mpr (pell_strictMono (by omega))) hfBox hSumMono
        (fun hij ↦ appendixBCandidate_pairs_dichotomy hij)
        (fun h1 h2 hv1 hv2 hjlt ↦ appendixBCandidate_vert_root_sep h1 h2 hv1 hv2 hjlt) hW
      have hcNew_eq : planeL1Pt (X / 2) (Y + 2 * X) = appendixBCandidate m := by
        rw [appendixBCandidate_eq_candClosed]; dsimp only [candClosed]
        simp only [hnot_m, ↓reduceIte, hX_eq, hY_eq, show m ≠ 0 by omega, show m ≠ 1 by omega]
        congr 1; linarith
      have hfExt_eq : Fin.snoc f (planeL1Pt (X / 2) (Y + 2 * X)) =
          fun i : Fin (m + 1) ↦ appendixBCandidate i.1 := by
        ext i idx; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp [f, hcNew_eq]
      have hX_next : (if Even (m + 1) then (pell (m + 1 - 1) : ℝ) else pell (m + 1)) = X := by
        simp [hev_next, hX_eq]
      have hY_next : (if Even (m + 1) then (pell (m + 1) : ℝ) else pell (m + 1 - 1)) =
          Y + 2 * X := by simp only [hev_next, ↓reduceIte, hX_eq, hY_eq]; linarith
      refine ⟨W', ?_, ?_⟩
      · change ValidVoterSet (fun i : Fin (m + 1) ↦ appendixBCandidate i.1)
          (if Even (m + 1) then (pell (m + 1 - 1) : ℝ) else pell (m + 1))
          (if Even (m + 1) then (pell (m + 1) : ℝ) else pell (m + 1 - 1)) W'
        rw [← hfExt_eq, hX_next, hY_next]; exact hW'
      · change W'.card = (horizCount (m + 1) + 1) * (vertCount (m + 1) + 1)
        have hH : horizCount (m + 1) = horizCount m + m := by
          rw [horizCount_succ, ite_eq_left_iff.mpr fun h ↦ absurd hev_next h]
        have hV : vertCount (m + 1) = vertCount m := by
          rw [vertCount_succ, ite_eq_left_iff.mpr fun h ↦ absurd hev_next h]
        rw [hW'_card, hW_card, natCard_verticalPairs m, hH, hV]; ring
    · have hev_m : Even m := Nat.even_add_one.not_left.mp hev_next
      have hX_eq : X = pell (m - 1) := by simp [X, hev_m]
      have hY_eq : Y = pell m := by simp [Y, hev_m]
      have hSumMono_sw : StrictMono fun i : Fin m ↦ (swapPt ∘ f) i 0 + (swapPt ∘ f) i 1 :=
        fun a b hlt ↦ by
          simpa only [Function.comp_apply, swapPt_zero, swapPt_one,
            add_comm (f a 1) (f a 0), add_comm (f b 1) (f b 0)] using hSumMono hlt
      obtain ⟨W'_sw, hW'_sw, hW'_sw_card⟩ := extend_voters_top (by omega)
        (swapPt ∘ f) Y X (W.image swapPt) (hY_eq ▸ Nat.cast_pos.mpr (pell_pos (by omega)))
        (hX_eq ▸ Nat.cast_nonneg _)
        (by rw [hX_eq, hY_eq]; exact Nat.cast_lt.mpr (pell_strictMono (by omega)))
        (fun i ↦ ⟨(hfBox i).2.2.1, (hfBox i).2.2.2, (hfBox i).1, (hfBox i).2.1⟩) hSumMono_sw
        (fun hij ↦ (appendixBCandidate_pairs_dichotomy hij).symm)
        (fun h1 h2 hv1 hv2 hjlt ↦ appendixBCandidate_horiz_root_sep h1 h2 hv1 hv2 hjlt)
        (validVoterSet_swap_bounds hW)
      have hcNew_sw : swapPt (planeL1Pt (Y / 2) (X + 2 * Y)) = appendixBCandidate m := by
        rw [appendixBCandidate_eq_candClosed]; dsimp only [candClosed, swapPt]
        simp only [hev_m, ↓reduceIte, hX_eq, hY_eq, planeL1Pt_zero, planeL1Pt_one,
          show m ≠ 0 by omega, show m ≠ 1 by omega]
        congr 1; linarith
      have hfExt_back : swapPt ∘ Fin.snoc (swapPt ∘ f) (planeL1Pt (Y / 2) (X + 2 * Y)) =
          fun i : Fin (m + 1) ↦ appendixBCandidate i.1 := by
        ext i idx; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simp only [Function.comp_apply, Fin.snoc_castSucc, swapPt_swapPt, Fin.val_castSucc, f]
        · simp only [Function.comp_apply, Fin.snoc_last, hcNew_sw, Fin.val_last]
      have hX_next : (if Even (m + 1) then (pell (m + 1 - 1) : ℝ) else pell (m + 1)) =
          X + 2 * Y := by simp only [hev_next, ↓reduceIte, hX_eq, hY_eq]; linarith
      have hY_next : (if Even (m + 1) then (pell (m + 1) : ℝ) else pell (m + 1 - 1)) = Y := by
        simp [hev_next, hY_eq]
      have hvPairs_sw :
          Nat.card { p : Fin m × Fin m //
            p.1 < p.2 ∧ IsVerticalPair ((swapPt ∘ f) p.1) ((swapPt ∘ f) p.2) } =
          Nat.card { p : Fin m × Fin m // p.1 < p.2 ∧
            IsHorizontalPair (appendixBCandidate p.1.1) (appendixBCandidate p.2.1) } :=
        Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun p ↦ by
          simp only [Equiv.refl_apply, Function.comp_apply, isVerticalPair_iff,
            isHorizontalPair_iff, swapPt_zero, swapPt_one, f])
      refine ⟨W'_sw.image swapPt, ?_, ?_⟩
      · change ValidVoterSet (fun i : Fin (m + 1) ↦ appendixBCandidate i.1)
          (if Even (m + 1) then (pell (m + 1 - 1) : ℝ) else pell (m + 1))
          (if Even (m + 1) then (pell (m + 1) : ℝ) else pell (m + 1 - 1)) (W'_sw.image swapPt)
        rw [← hfExt_back, hX_next, hY_next]; exact validVoterSet_swap_bounds hW'_sw
      · change (W'_sw.image swapPt).card = (horizCount (m + 1) + 1) * (vertCount (m + 1) + 1)
        have hH : horizCount (m + 1) = horizCount m := by
          rw [horizCount_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hev_next]
        have hV : vertCount (m + 1) = vertCount m + m := by
          rw [vertCount_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hev_next]
        rw [Finset.card_image_of_injective _ (Function.Involutive.injective swapPt_swapPt),
          hW'_sw_card,
          Finset.card_image_of_injective _ (Function.Involutive.injective swapPt_swapPt),
          hW_card, hvPairs_sw, natCard_horizontalPairs m, hH, hV]; ring

/-- For every `m ≥ 1`, the first `m` points of `appendixBCandidate` form a Type 1 representation in
`PlaneL1` of a profile of cardinality `(horizCount m + 1) * (vertCount m + 1)`. -/
theorem exists_isCandidateRep_appendixB_card_ge (m : ℕ) (hm : 1 ≤ m) :
    ∃ R : Finset (StrictRanking (Fin m)),
      IsType1Rep R (fun i : Fin m ↦ appendixBCandidate i.1) ∧
        R.card = (horizCount m + 1) * (vertCount m + 1) := by
  classical
  rcases eq_or_lt_of_le hm with rfl | hm2
  · let f1 : Fin 1 → PlaneL1 := fun i ↦ appendixBCandidate i.1
    have hinj1 : Function.Injective fun i : Fin 1 ↦ ‖planeL1Pt 0 0 - f1 i‖ :=
      fun i j _ ↦ Subsingleton.elim i j
    refine ⟨{rankingOfDist f1 (planeL1Pt 0 0) hinj1}, ⟨fun r hr ↦ ?_,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩, by rw [Finset.card_singleton]; decide⟩
    rw [Finset.mem_singleton.mp hr]
    exact ⟨planeL1Pt 0 0, mem_rankingArea_rankingOfDist f1 (planeL1Pt 0 0) hinj1⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    obtain ⟨W, ⟨_, hInj, hSep⟩, hW_card⟩ := exists_validVoterSet_appendixB k
    let f : Fin (k + 2) → PlaneL1 := fun i ↦ appendixBCandidate i.1
    let rk (w : W) : StrictRanking (Fin (k + 2)) := rankingOfDist f w.1 (hInj w.1 w.2)
    have hrk_inj : Function.Injective rk := fun w₁ w₂ heq ↦ by
      by_contra hne
      obtain ⟨i, j, h1, h2⟩ := hSep w₁.1 w₁.2 w₂.1 w₂.2 (Subtype.coe_ne_coe.mpr hne)
      exact (rk w₂).prefers_asymm (heq ▸ (h1 : (rk w₁).prefers i j)) h2
    refine ⟨Finset.univ.image rk,
      ⟨fun r hr ↦ ?_, fun i j hij ↦ isType1Pair_appendixBCandidate (Fin.val_ne_of_ne hij)⟩, ?_⟩
    · rcases Finset.mem_image.mp hr with ⟨w, _, rfl⟩
      exact ⟨w.1, mem_rankingArea_rankingOfDist f w.1 (hInj w.1 w.2)⟩
    · rw [Finset.card_image_of_injective _ hrk_inj, Finset.card_univ, Fintype.card_coe, hW_card]

end Papers.arxiv_2202_03185

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović and Dragan Stevanović,
   "Greedy trees have minimum Sombor indices", arXiv:2211.05559v1,
   https://arxiv.org/abs/2211.05559v1 (Publ. Inst. Math. 113 (2023) 57-65;
   DOI: 10.2298/PIM2327057D). Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05559.Defs

/-!
# Vertex Score and Pseudo-Sombor Index on Degree-Prescribed Trees

This module formalizes Section 2 of Ivan Damnjanović and Dragan Stevanović,
*"Greedy trees have minimum Sombor indices"* (`arXiv:2211.05559`), under standard Lean axioms.
Given a prescribed degree sequence `d : Fin n → ℕ` on `Fin n` (modeling `{1, ..., n}` via
`u.val + 1`), we establish the properties of the perturbed vertex score and auxiliary
pseudo-Sombor index defined in `Papers.«arxiv-2211.05559».Defs` that lift degree ties while
preserving global minimizers of the Sombor index across `treesWithDegreeSeq d`:

1. **Sombor value spectrum $Z_D$ (`Papers.«arxiv-2211.05559».somborValues`)**: nonemptiness of
   `somborValues d` when `treesWithDegreeSeq d` is nonempty, and the order lower bound `2 ≤ n`
   whenever `2 ≤ #(somborValues d)`.
2. **Minimum, second-smallest value, and perturbation step $q_D$
   (`Papers.«arxiv-2211.05559».minSomborValue`, `Papers.«arxiv-2211.05559».secondMinSomborValue`,
   `Papers.«arxiv-2211.05559».scoreStep`)**: smallest value $z_D^{(1)}$, second-smallest value
   $z_D^{(2)}$, strict separation $z_D^{(1)} < z_D^{(2)}$ when $|Z_D| \ge 2$, and positivity and
   upper bounds on $q_D = \min\{1/(2n),\, (z_D^{(2)} - z_D^{(1)}) / (4 n^3 \sqrt{2})\}$.
3. **Vertex score $\mathrm{scr}(u)$ (`Papers.«arxiv-2211.05559».vertexScore`)**: strict antitone
   ordering `StrictAnti (vertexScore d T)` for nonincreasing `d` and uniform positivity
   `1 / 2 ≤ vertexScore d T u` (hence `0 < vertexScore d T u`) when `2 ≤ n`.
4. **Pseudo-Sombor index $\mathrm{pSO}(T)$ (`Papers.«arxiv-2211.05559».pseudoSomborIndex`)**:
   two-sided gap approximation
   $\mathrm{SO}(T) - (z_D^{(2)} - z_D^{(1)}) / 2 < \mathrm{pSO}(T) < \mathrm{SO}(T)$ whenever
   `2 ≤ #(somborValues d)`, and transfer of global minimality from `pseudoSomborIndex` to
   `somborIndex` over `treesWithDegreeSeq d`.

## Main declarations

- `Papers.«arxiv-2211.05559».somborValues_nonempty`,
  `Papers.«arxiv-2211.05559».two_le_of_two_le_card_somborValues`
- `Papers.«arxiv-2211.05559».minSomborValue_mem`, `Papers.«arxiv-2211.05559».minSomborValue_le`,
  `Papers.«arxiv-2211.05559».isLeast_minSomborValue`,
  `Papers.«arxiv-2211.05559».secondMinSomborValue_mem_erase`,
  `Papers.«arxiv-2211.05559».minSomborValue_lt_secondMinSomborValue`,
  `Papers.«arxiv-2211.05559».eq_minSomborValue_of_lt_secondMinSomborValue`,
  `Papers.«arxiv-2211.05559».scoreStep_of_lt_two`, `Papers.«arxiv-2211.05559».scoreStep_of_two_le`,
  `Papers.«arxiv-2211.05559».scoreStep_pos`,
  `Papers.«arxiv-2211.05559».scoreStep_le_one_div_two_mul`,
  `Papers.«arxiv-2211.05559».scoreStep_le_gap_div`
- `Papers.«arxiv-2211.05559».vertexScore_eq_of_mem_treesWithDegreeSeq`,
  `Papers.«arxiv-2211.05559».vertexScore_eq_vertexScore_of_mem`,
  `Papers.«arxiv-2211.05559».strictAnti_vertexScore`,
  `Papers.«arxiv-2211.05559».vertexScore_lt_vertexScore_iff`,
  `Papers.«arxiv-2211.05559».half_le_vertexScore`, `Papers.«arxiv-2211.05559».vertexScore_pos`,
  `Papers.«arxiv-2211.05559».strictAnti_and_pos_vertexScore`
- `Papers.«arxiv-2211.05559».pseudoSomborValues_nonempty`,
  `Papers.«arxiv-2211.05559».isLeast_somborValues_iff`,
  `Papers.«arxiv-2211.05559».isLeast_pseudoSomborValues_iff`,
  `Papers.«arxiv-2211.05559».pseudoSomborIndex_lt_somborIndex`,
  `Papers.«arxiv-2211.05559».somborIndex_sub_half_gap_lt_pseudoSomborIndex`,
  `Papers.«arxiv-2211.05559».somborIndex_approx_pseudoSomborIndex`,
  `Papers.«arxiv-2211.05559».isLeast_somborValues_of_isLeast_pseudoSomborValues`,
  `Papers.«arxiv-2211.05559».somborIndex_le_of_forall_pseudoSomborIndex_le`

## Source correspondence

Corresponds to Section 2 (`\label{pseudo}`, lines 184–309) of `arXiv:2211.05559`:
- `\label{pseudo}` (lines 191–201): `somborValues` ($Z_D$), `minSomborValue` ($z_D^{(1)}$),
  `secondMinSomborValue` ($z_D^{(2)}$), and `scoreStep` ($q_D$).
- `\label{score_def}` (Eq. (1), line 205): `vertexScore` ($\mathrm{scr}(u) = \deg(u) - u\,q_D$,
  with 1-based vertex index $u$ represented as `(u : ℕ) + 1` for `u : Fin n`).
- `\label{monotonicity}` (Lemma 2, lines 211–232): `strictAnti_vertexScore`,
  `vertexScore_lt_vertexScore_iff`, `half_le_vertexScore`, `vertexScore_pos`, and
  `strictAnti_and_pos_vertexScore`.
- `\label{approx_lemma}` (Lemma 3, lines 240–286): `pseudoSomborIndex` ($\mathrm{pSO}(T)$),
  `pseudoSomborIndex_lt_somborIndex`, `somborIndex_sub_half_gap_lt_pseudoSomborIndex`, and
  `somborIndex_approx_pseudoSomborIndex`.
- `\label{cool_lemma}` (Lemma 4, lines 289–309):
  `isLeast_somborValues_of_isLeast_pseudoSomborValues` and
  `somborIndex_le_of_forall_pseudoSomborIndex_le`.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2211_05559

/-! ### 1. Properties of the Sombor Value Finset $Z_D$ -/

section SomborValues

/-- If `treesWithDegreeSeq d` is nonempty, then `somborValues d` is nonempty. -/
theorem somborValues_nonempty {n : ℕ} {d : Fin n → ℕ}
    (hne : (treesWithDegreeSeq d).Nonempty) : (somborValues d).Nonempty := by
  obtain ⟨T, hT⟩ := hne
  let _ := Classical.decRel T.Adj
  exact ⟨T.somborIndex, somborIndex_mem_somborValues hT⟩

/-- If `somborValues d` contains at least two distinct values, then `2 ≤ n`. -/
theorem two_le_of_two_le_card_somborValues {n : ℕ} {d : Fin n → ℕ}
    (h2 : 2 ≤ #(somborValues d)) : 2 ≤ n := by
  rcases n with _ | _ | n
  · have hemp : somborValues d = ∅ := by
      ext x
      simp [treesWithDegreeSeq_eq_empty_of_isEmpty]
    rw [hemp] at h2
    simp at h2
  · have _ : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have hsub : somborValues d ⊆ {0} := by
      intro x hx
      rw [mem_somborValues_iff] at hx
      obtain ⟨T, inst, -, rfl⟩ := hx
      rw [Finset.mem_singleton, somborIndex_def]
      exact T.edgeDegreeSum_eq_zero_of_subsingleton _ _
    have hle : #(somborValues d) ≤ #({0} : Finset ℝ) := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  · omega

end SomborValues

/-! ### 2. Smallest and Second-Smallest Sombor Values and Step Constant $q_D$ -/

section StepConstant

/-- When `treesWithDegreeSeq d` is nonempty, `minSomborValue d` belongs to `somborValues d`. -/
theorem minSomborValue_mem {n : ℕ} {d : Fin n → ℕ} (hne : (treesWithDegreeSeq d).Nonempty) :
    minSomborValue d ∈ somborValues d := by
  have hs : (somborValues d).Nonempty := somborValues_nonempty hne
  simp only [minSomborValue_def, hs, ↓reduceDIte]
  exact Finset.min'_mem _ hs

/-- `minSomborValue d` is a lower bound for every element of `somborValues d`. -/
theorem minSomborValue_le {n : ℕ} {d : Fin n → ℕ} {x : ℝ} (hx : x ∈ somborValues d) :
    minSomborValue d ≤ x := by
  have hs : (somborValues d).Nonempty := ⟨x, hx⟩
  simp only [minSomborValue_def, hs, ↓reduceDIte]
  exact Finset.min'_le _ x hx

/-- When `treesWithDegreeSeq d` is nonempty, `minSomborValue d` is the least element of
`somborValues d`. -/
theorem isLeast_minSomborValue {n : ℕ} {d : Fin n → ℕ} (hne : (treesWithDegreeSeq d).Nonempty) :
    IsLeast (somborValues d : Set ℝ) (minSomborValue d) :=
  ⟨minSomborValue_mem hne, fun _ hx ↦ minSomborValue_le hx⟩

/-- When `2 ≤ #(somborValues d)`, `secondMinSomborValue d` belongs to
`(somborValues d).erase (minSomborValue d)`. -/
theorem secondMinSomborValue_mem_erase {n : ℕ} {d : Fin n → ℕ} (h2 : 2 ≤ #(somborValues d)) :
    secondMinSomborValue d ∈ (somborValues d).erase (minSomborValue d) := by
  have hcard : 0 < #((somborValues d).erase (minSomborValue d)) := by
    have hpred := Finset.pred_card_le_card_erase (s := somborValues d) (a := minSomborValue d)
    omega
  have hs : ((somborValues d).erase (minSomborValue d)).Nonempty := Finset.card_pos.mp hcard
  simp only [secondMinSomborValue_def, hs, ↓reduceDIte]
  exact Finset.min'_mem _ hs

/-- When `2 ≤ #(somborValues d)`, `minSomborValue d < secondMinSomborValue d`. -/
theorem minSomborValue_lt_secondMinSomborValue {n : ℕ} {d : Fin n → ℕ}
    (h2 : 2 ≤ #(somborValues d)) : minSomborValue d < secondMinSomborValue d := by
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (secondMinSomborValue_mem_erase h2)
  exact lt_of_le_of_ne (minSomborValue_le hmem) hne.symm

/-- Any element of `somborValues d` strictly smaller than `secondMinSomborValue d` equals
`minSomborValue d`. -/
theorem eq_minSomborValue_of_lt_secondMinSomborValue {n : ℕ} {d : Fin n → ℕ} {x : ℝ}
    (hx : x ∈ somborValues d) (hlt : x < secondMinSomborValue d) :
    x = minSomborValue d := by
  by_contra hne
  have hmem : x ∈ (somborValues d).erase (minSomborValue d) := Finset.mem_erase.mpr ⟨hne, hx⟩
  have hs : ((somborValues d).erase (minSomborValue d)).Nonempty := ⟨x, hmem⟩
  have hle : secondMinSomborValue d ≤ x := by
    simp only [secondMinSomborValue_def, hs, ↓reduceDIte]
    exact Finset.min'_le _ x hmem
  linarith

/-- Evaluation of `scoreStep d` when `#(somborValues d) < 2`. -/
theorem scoreStep_of_lt_two {n : ℕ} {d : Fin n → ℕ} (h : #(somborValues d) < 2) :
    scoreStep d = 1 / (2 * (n : ℝ)) := by
  simp [scoreStep_def, not_le.mpr h]

/-- Evaluation of `scoreStep d` when `2 ≤ #(somborValues d)`. -/
theorem scoreStep_of_two_le {n : ℕ} {d : Fin n → ℕ} (h2 : 2 ≤ #(somborValues d)) :
    scoreStep d =
      min (1 / (2 * (n : ℝ)))
        ((secondMinSomborValue d - minSomborValue d) / (4 * (n : ℝ) ^ 3 * Real.sqrt 2)) := by
  simp [scoreStep_def, h2]

/-- For `0 < n`, the step constant `scoreStep d` is strictly positive. -/
theorem scoreStep_pos {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) : 0 < scoreStep d := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  rw [scoreStep_def]
  split_ifs with h2
  · refine lt_min h1 (div_pos ?_ ?_)
    · linarith [minSomborValue_lt_secondMinSomborValue h2]
    · positivity
  · exact h1

/-- `scoreStep d` never exceeds `1 / (2 * (n : ℝ))`. -/
theorem scoreStep_le_one_div_two_mul {n : ℕ} (d : Fin n → ℕ) :
    scoreStep d ≤ 1 / (2 * (n : ℝ)) := by
  rw [scoreStep_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- When `2 ≤ #(somborValues d)`, `scoreStep d` is at most
`(secondMinSomborValue d - minSomborValue d) / (4 * n ^ 3 * √2)`. -/
theorem scoreStep_le_gap_div {n : ℕ} {d : Fin n → ℕ} (h2 : 2 ≤ #(somborValues d)) :
    scoreStep d ≤
      (secondMinSomborValue d - minSomborValue d) / (4 * (n : ℝ) ^ 3 * Real.sqrt 2) := by
  rw [scoreStep_of_two_le h2]
  exact min_le_right _ _

end StepConstant

/-! ### 3. Vertex Score $\mathrm{scr}(u)$ and Strict Antitonicity -/

section VertexScore

/-- For any tree `T ∈ treesWithDegreeSeq d`, `vertexScore d T u` depends only on `d` and `u`. -/
theorem vertexScore_eq_of_mem_treesWithDegreeSeq {n : ℕ} {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) (u : Fin n) :
    vertexScore d T u = (d u : ℝ) - ((u : ℕ) + 1 : ℝ) * scoreStep d := by
  rw [vertexScore_def, (mem_treesWithDegreeSeq_iff_degree.mp hT).2 u]

/-- Any two trees in `treesWithDegreeSeq d` assign identical vertex scores to every vertex `u`. -/
theorem vertexScore_eq_vertexScore_of_mem {n : ℕ} {d : Fin n → ℕ}
    {T₁ T₂ : SimpleGraph (Fin n)} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h₁ : T₁ ∈ treesWithDegreeSeq d) (h₂ : T₂ ∈ treesWithDegreeSeq d) (u : Fin n) :
    vertexScore d T₁ u = vertexScore d T₂ u := by
  rw [vertexScore_eq_of_mem_treesWithDegreeSeq h₁, vertexScore_eq_of_mem_treesWithDegreeSeq h₂]

/-- For any nonincreasing degree sequence `d` and any `T ∈ treesWithDegreeSeq d`, the vertex score
`vertexScore d T` is strictly antitone on `Fin n`. -/
theorem strictAnti_vertexScore {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) :
    StrictAnti (vertexScore d T) := by
  intro u v huv
  have hn : 0 < n := Nat.zero_lt_of_lt v.isLt
  have hq : 0 < scoreStep d := scoreStep_pos hn d
  have hdeg : (d v : ℝ) ≤ (d u : ℝ) := Nat.cast_le.mpr (hd huv.le)
  have hidx : ((u : ℕ) + 1 : ℝ) < ((v : ℕ) + 1 : ℝ) := by
    have hlt : (u : ℕ) < (v : ℕ) := huv
    exact_mod_cast Nat.add_lt_add_right hlt 1
  have hmul : ((u : ℕ) + 1 : ℝ) * scoreStep d < ((v : ℕ) + 1 : ℝ) * scoreStep d :=
    mul_lt_mul_of_pos_right hidx hq
  rw [vertexScore_eq_of_mem_treesWithDegreeSeq hT u, vertexScore_eq_of_mem_treesWithDegreeSeq hT v]
  linarith

@[simp]
theorem vertexScore_lt_vertexScore_iff {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d)
    {u v : Fin n} :
    vertexScore d T v < vertexScore d T u ↔ u < v :=
  (strictAnti_vertexScore hd hT).lt_iff_gt

/-- When `2 ≤ n`, every vertex `u` of `T ∈ treesWithDegreeSeq d` has vertex score at least `1 / 2`.
-/
theorem half_le_vertexScore {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) (u : Fin n) :
    (1 / 2 : ℝ) ≤ vertexScore d T u := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hd1 : 1 ≤ d u := ((treesWithDegreeSeq_nonempty_iff_of_two_le hcard d).mp ⟨T, hT⟩).1 u
  have hdR : (1 : ℝ) ≤ (d u : ℝ) := Nat.one_le_cast.mpr hd1
  have hu_le : ((u : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt u.isLt
  have hq0 : 0 ≤ scoreStep d := (scoreStep_pos (by omega) d).le
  have hq_le : scoreStep d ≤ 1 / (2 * (n : ℝ)) := scoreStep_le_one_div_two_mul d
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : ((u : ℕ) + 1 : ℝ) * scoreStep d ≤ 1 / 2 := by
    calc ((u : ℕ) + 1 : ℝ) * scoreStep d
        ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) :=
          mul_le_mul hu_le hq_le hq0 (Nat.cast_nonneg n)
      _ = 1 / 2 := by field_simp
  rw [vertexScore_eq_of_mem_treesWithDegreeSeq hT u]
  linarith

/-- When `2 ≤ n`, every vertex `u` of `T ∈ treesWithDegreeSeq d` has strictly positive vertex score.
-/
theorem vertexScore_pos {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) (u : Fin n) :
    0 < vertexScore d T u := by
  linarith [half_le_vertexScore hn hT u]

/-- Combined strict antitonicity and positivity of vertex scores on `treesWithDegreeSeq d` for
`2 ≤ n` and nonincreasing `d`: $\mathrm{scr}(1) > \dots > \mathrm{scr}(n) > 0$. -/
theorem strictAnti_and_pos_vertexScore {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ} (hd : Antitone d)
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) :
    StrictAnti (vertexScore d T) ∧ 0 < vertexScore d T ⟨n - 1, by omega⟩ :=
  ⟨strictAnti_vertexScore hd hT, vertexScore_pos hn hT ⟨n - 1, by omega⟩⟩

end VertexScore

/-! ### 4. Pseudo-Sombor Index, Gap Approximation, and Minimizer Transfer -/

section PseudoSombor

/-- If `treesWithDegreeSeq d` is nonempty, then `pseudoSomborValues d` is nonempty. -/
theorem pseudoSomborValues_nonempty {n : ℕ} {d : Fin n → ℕ}
    (hne : (treesWithDegreeSeq d).Nonempty) : (pseudoSomborValues d).Nonempty := by
  obtain ⟨T, hT⟩ := hne
  let _ := Classical.decRel T.Adj
  exact ⟨pseudoSomborIndex d T, pseudoSomborIndex_mem_pseudoSomborValues hT⟩

/-- Characterization of attaining the minimum Sombor index across `treesWithDegreeSeq d`. -/
theorem isLeast_somborValues_iff {n : ℕ} {d : Fin n → ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) :
    IsLeast (somborValues d : Set ℝ) T.somborIndex ↔
      ∀ (T' : SimpleGraph (Fin n)) [DecidableRel T'.Adj],
        T' ∈ treesWithDegreeSeq d → T.somborIndex ≤ T'.somborIndex := by
  refine ⟨fun h T' _ hT' ↦ h.2 (somborIndex_mem_somborValues hT'),
    fun h ↦ ⟨somborIndex_mem_somborValues hT, fun x hx ↦ ?_⟩⟩
  rw [Finset.mem_coe, mem_somborValues_iff] at hx
  obtain ⟨T', inst', hT', rfl⟩ := hx
  exact h T' hT'

/-- Characterization of attaining the minimum pseudo-Sombor index across `treesWithDegreeSeq d`. -/
theorem isLeast_pseudoSomborValues_iff {n : ℕ} {d : Fin n → ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) :
    IsLeast (pseudoSomborValues d : Set ℝ) (pseudoSomborIndex d T) ↔
      ∀ (T' : SimpleGraph (Fin n)) [DecidableRel T'.Adj],
        T' ∈ treesWithDegreeSeq d → pseudoSomborIndex d T ≤ pseudoSomborIndex d T' := by
  refine ⟨fun h T' _ hT' ↦ h.2 (pseudoSomborIndex_mem_pseudoSomborValues hT'),
    fun h ↦ ⟨pseudoSomborIndex_mem_pseudoSomborValues hT, fun x hx ↦ ?_⟩⟩
  rw [Finset.mem_coe, mem_pseudoSomborValues_iff] at hx
  obtain ⟨T', inst', hT', rfl⟩ := hx
  exact h T' hT'

private lemma vertexScore_lt_degree {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (u : Fin n) :
    vertexScore d T u < (T.degree u : ℝ) := by
  rw [vertexScore_def]
  have hq : 0 < scoreStep d := scoreStep_pos hn d
  have hu : (0 : ℝ) < ((u : ℕ) + 1 : ℝ) := by positivity
  linarith [mul_pos hu hq]

private lemma edge_pseudoSombor_lt_sombor {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) (u v : Fin n) :
    Real.sqrt (vertexScore d T u ^ 2 + vertexScore d T v ^ 2) <
      Real.sqrt ((T.degree u : ℝ) ^ 2 + (T.degree v : ℝ) ^ 2) := by
  have hu_pos : 0 < vertexScore d T u := vertexScore_pos hn hT u
  have hv_pos : 0 < vertexScore d T v := vertexScore_pos hn hT v
  have hu_lt : vertexScore d T u < (T.degree u : ℝ) := vertexScore_lt_degree (by omega) T u
  have hv_lt : vertexScore d T v < (T.degree v : ℝ) := vertexScore_lt_degree (by omega) T v
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  nlinarith

/-- For `2 ≤ n` and any tree `T ∈ treesWithDegreeSeq d`, `pseudoSomborIndex d T < T.somborIndex`.
-/
theorem pseudoSomborIndex_lt_somborIndex {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) :
    pseudoSomborIndex d T < T.somborIndex := by
  rw [pseudoSomborIndex_def, somborIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    edgeWeightSum_def]
  have hcard : #T.edgeFinset + 1 = n := by simpa using hT.1.card_edgeFinset
  have hne : T.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  refine Finset.sum_lt_sum_of_nonempty hne fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact edge_pseudoSombor_lt_sombor hn hT u v

private lemma degree_sq_sub_vertexScore_sq_lt {n : ℕ} {d : Fin n → ℕ}
    (h2 : 2 ≤ #(somborValues d)) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T ∈ treesWithDegreeSeq d) (u : Fin n) :
    (T.degree u : ℝ) ^ 2 - vertexScore d T u ^ 2 <
      (secondMinSomborValue d - minSomborValue d) / (2 * (n : ℝ) * Real.sqrt 2) := by
  have hn : 2 ≤ n := two_le_of_two_le_card_somborValues h2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let Δ : ℝ := secondMinSomborValue d - minSomborValue d
  have hΔ : 0 < Δ := sub_pos.mpr (minSomborValue_lt_secondMinSomborValue h2)
  have hq0 : 0 < scoreStep d := scoreStep_pos (by omega) d
  have hq_gap : scoreStep d ≤ Δ / (4 * (n : ℝ) ^ 3 * Real.sqrt 2) := scoreStep_le_gap_div h2
  have hu_le : ((u : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt u.isLt
  have hdiff_pos : 0 < (T.degree u : ℝ) - vertexScore d T u := by
    linarith [vertexScore_lt_degree (by omega) (d := d) T u]
  have hdiff_le : (T.degree u : ℝ) - vertexScore d T u ≤ Δ / (4 * (n : ℝ) ^ 2 * Real.sqrt 2) := by
    have heq : (T.degree u : ℝ) - vertexScore d T u = ((u : ℕ) + 1 : ℝ) * scoreStep d := by
      rw [vertexScore_def]; ring
    rw [heq]
    calc ((u : ℕ) + 1 : ℝ) * scoreStep d
        ≤ (n : ℝ) * (Δ / (4 * (n : ℝ) ^ 3 * Real.sqrt 2)) :=
          mul_le_mul hu_le hq_gap hq0.le hnR.le
      _ = Δ / (4 * (n : ℝ) ^ 2 * Real.sqrt 2) := by
          have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
          have hs0 : Real.sqrt 2 ≠ 0 := hsqrt2.ne'
          field_simp
  have hdeg_lt : (T.degree u : ℝ) < (n : ℝ) :=
    Nat.cast_lt.mpr (by simpa using T.degree_lt_card_verts u)
  have hscr_pos : 0 < vertexScore d T u := vertexScore_pos hn hT u
  have hscr_lt : vertexScore d T u < (T.degree u : ℝ) := vertexScore_lt_degree (by omega) T u
  have hsum_pos : 0 < (T.degree u : ℝ) + vertexScore d T u := by linarith
  have hsum_lt : (T.degree u : ℝ) + vertexScore d T u < 2 * (n : ℝ) := by linarith
  have hgap_pos : 0 < Δ / (4 * (n : ℝ) ^ 2 * Real.sqrt 2) := by positivity
  calc (T.degree u : ℝ) ^ 2 - vertexScore d T u ^ 2
      = ((T.degree u : ℝ) - vertexScore d T u) * ((T.degree u : ℝ) + vertexScore d T u) := by ring
    _ < (Δ / (4 * (n : ℝ) ^ 2 * Real.sqrt 2)) * (2 * (n : ℝ)) :=
        mul_lt_mul_of_nonneg_of_pos' hdiff_le hsum_lt hsum_pos.le hgap_pos
    _ = Δ / (2 * (n : ℝ) * Real.sqrt 2) := by
        have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
        have hs0 : Real.sqrt 2 ≠ 0 := hsqrt2.ne'
        field_simp
        ring

private lemma edge_sombor_sub_pseudoSombor_lt {n : ℕ} {d : Fin n → ℕ}
    (h2 : 2 ≤ #(somborValues d)) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T ∈ treesWithDegreeSeq d) {u v : Fin n} (huv : T.Adj u v) :
    Real.sqrt ((T.degree u : ℝ) ^ 2 + (T.degree v : ℝ) ^ 2) -
        Real.sqrt (vertexScore d T u ^ 2 + vertexScore d T v ^ 2) <
      (secondMinSomborValue d - minSomborValue d) / (2 * (n : ℝ)) := by
  have hn : 2 ≤ n := two_le_of_two_le_card_somborValues h2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let A : ℝ := Real.sqrt ((T.degree u : ℝ) ^ 2 + (T.degree v : ℝ) ^ 2)
  let B : ℝ := Real.sqrt (vertexScore d T u ^ 2 + vertexScore d T v ^ 2)
  let Δ : ℝ := secondMinSomborValue d - minSomborValue d
  have hBA : B < A := edge_pseudoSombor_lt_sombor hn hT u v
  have hdu1 : 1 ≤ T.degree u := by
    rw [← T.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v, (T.mem_neighborFinset u v).mpr huv⟩
  have hdv1 : 1 ≤ T.degree v := by
    rw [← T.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u, (T.mem_neighborFinset v u).mpr huv.symm⟩
  have hduR : (1 : ℝ) ≤ (T.degree u : ℝ) := Nat.one_le_cast.mpr hdu1
  have hdvR : (1 : ℝ) ≤ (T.degree v : ℝ) := Nat.one_le_cast.mpr hdv1
  have hA_ge : Real.sqrt 2 ≤ A :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hAB_ge : Real.sqrt 2 ≤ A + B := by linarith
  have hsq : (A - B) * (A + B) =
      ((T.degree u : ℝ) ^ 2 - vertexScore d T u ^ 2) +
        ((T.degree v : ℝ) ^ 2 - vertexScore d T v ^ 2) := by
    have hA2 : A ^ 2 = (T.degree u : ℝ) ^ 2 + (T.degree v : ℝ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hB2 : B ^ 2 = vertexScore d T u ^ 2 + vertexScore d T v ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hu_sq := degree_sq_sub_vertexScore_sq_lt h2 hT u
  have hv_sq := degree_sq_sub_vertexScore_sq_lt h2 hT v
  have hprod_lt : (A - B) * Real.sqrt 2 < Δ / ((n : ℝ) * Real.sqrt 2) := by
    have hle : (A - B) * Real.sqrt 2 ≤ (A - B) * (A + B) :=
      mul_le_mul_of_nonneg_left hAB_ge (by linarith)
    have hsum : Δ / (2 * (n : ℝ) * Real.sqrt 2) + Δ / (2 * (n : ℝ) * Real.sqrt 2) =
        Δ / ((n : ℝ) * Real.sqrt 2) := by ring
    linarith
  have hmul2 : ((A - B) * Real.sqrt 2) * Real.sqrt 2 <
      (Δ / ((n : ℝ) * Real.sqrt 2)) * Real.sqrt 2 :=
    mul_lt_mul_of_pos_right hprod_lt hsqrt2
  have h2eq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hrhs : (Δ / ((n : ℝ) * Real.sqrt 2)) * Real.sqrt 2 = Δ / (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
    have hs0 : Real.sqrt 2 ≠ 0 := hsqrt2.ne'
    field_simp
  have hlhs : ((A - B) * Real.sqrt 2) * Real.sqrt 2 = 2 * (A - B) := by
    calc ((A - B) * Real.sqrt 2) * Real.sqrt 2
        = (A - B) * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 2 * (A - B) := by rw [h2eq]; ring
  rw [hlhs, hrhs] at hmul2
  change A - B < Δ / (2 * (n : ℝ))
  have hdiv2 : Δ / (2 * (n : ℝ)) = (Δ / (n : ℝ)) / 2 := by ring
  rw [hdiv2]
  linarith

/-- When `2 ≤ #(somborValues d)`, for every `T ∈ treesWithDegreeSeq d`,
`T.somborIndex - (secondMinSomborValue d - minSomborValue d) / 2 < pseudoSomborIndex d T`. -/
theorem somborIndex_sub_half_gap_lt_pseudoSomborIndex {n : ℕ} {d : Fin n → ℕ}
    (h2 : 2 ≤ #(somborValues d)) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T ∈ treesWithDegreeSeq d) :
    T.somborIndex - (secondMinSomborValue d - minSomborValue d) / 2 < pseudoSomborIndex d T := by
  have hn : 2 ≤ n := two_le_of_two_le_card_somborValues h2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Δ : ℝ := secondMinSomborValue d - minSomborValue d
  have hΔ : 0 < Δ := sub_pos.mpr (minSomborValue_lt_secondMinSomborValue h2)
  have hcard : #T.edgeFinset + 1 = n := by simpa using hT.1.card_edgeFinset
  have hne : T.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hdiff : T.somborIndex - pseudoSomborIndex d T < Δ / 2 := by
    rw [somborIndex_def, edgeDegreeSum_def, pseudoSomborIndex_def, edgeWeightSum_def,
      edgeWeightSum_def, ← Finset.sum_sub_distrib]
    calc ∑ e ∈ T.edgeFinset,
          (Sym2.lift ⟨fun u v ↦ Real.sqrt ((T.degree u : ℝ) ^ 2 + (T.degree v : ℝ) ^ 2),
              fun u v ↦ by dsimp only; rw [add_comm]⟩ e -
            Sym2.lift ⟨fun u v ↦ Real.sqrt (vertexScore d T u ^ 2 + vertexScore d T v ^ 2),
              fun u v ↦ by dsimp only; rw [add_comm]⟩ e)
        < ∑ _e ∈ T.edgeFinset, (Δ / (2 * (n : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty hne fun e he ↦ by
            induction e using Sym2.ind with
            | _ u v => exact edge_sombor_sub_pseudoSombor_lt h2 hT (T.mem_edgeFinset.mp he)
      _ = (#T.edgeFinset : ℝ) * (Δ / (2 * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < (n : ℝ) * (Δ / (2 * (n : ℝ))) := by
          have hcard_lt : (#T.edgeFinset : ℝ) < (n : ℝ) :=
            Nat.cast_lt.mpr (by omega : #T.edgeFinset < n)
          exact mul_lt_mul_of_pos_right hcard_lt (by positivity)
      _ = Δ / 2 := by
          have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
          field_simp
  linarith

/-- Two-sided approximation of `pseudoSomborIndex` by `somborIndex` when `2 ≤ #(somborValues d)`.
-/
theorem somborIndex_approx_pseudoSomborIndex {n : ℕ} {d : Fin n → ℕ}
    (h2 : 2 ≤ #(somborValues d)) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T ∈ treesWithDegreeSeq d) :
    T.somborIndex - (secondMinSomborValue d - minSomborValue d) / 2 < pseudoSomborIndex d T ∧
      pseudoSomborIndex d T < T.somborIndex :=
  ⟨somborIndex_sub_half_gap_lt_pseudoSomborIndex h2 hT,
    pseudoSomborIndex_lt_somborIndex (two_le_of_two_le_card_somborValues h2) hT⟩

/-- Any tree `T ∈ treesWithDegreeSeq d` attaining the minimum `pseudoSomborIndex` across
`treesWithDegreeSeq d` also attains the minimum `somborIndex` across `treesWithDegreeSeq d`. -/
theorem isLeast_somborValues_of_isLeast_pseudoSomborValues {n : ℕ} {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d)
    (hmin : IsLeast (pseudoSomborValues d : Set ℝ) (pseudoSomborIndex d T)) :
    IsLeast (somborValues d : Set ℝ) T.somborIndex := by
  have hmem : T.somborIndex ∈ somborValues d := somborIndex_mem_somborValues hT
  by_cases h2 : 2 ≤ #(somborValues d)
  · have hne : (treesWithDegreeSeq d).Nonempty := ⟨T, hT⟩
    obtain ⟨T', inst', hT', hSO'⟩ := mem_somborValues_iff.mp (minSomborValue_mem hne)
    have hn : 2 ≤ n := two_le_of_two_le_card_somborValues h2
    have hpSO_lt : @pseudoSomborIndex n d T' inst' < minSomborValue d := by
      rw [← hSO']
      exact @pseudoSomborIndex_lt_somborIndex n hn d T' inst' hT'
    have hpSO_le : pseudoSomborIndex d T ≤ @pseudoSomborIndex n d T' inst' :=
      hmin.2 (@pseudoSomborIndex_mem_pseudoSomborValues n d T' inst' hT')
    have hlow := somborIndex_sub_half_gap_lt_pseudoSomborIndex h2 hT
    have hgap := minSomborValue_lt_secondMinSomborValue h2
    have hlt2 : T.somborIndex < secondMinSomborValue d := by linarith
    have heq : T.somborIndex = minSomborValue d :=
      eq_minSomborValue_of_lt_secondMinSomborValue hmem hlt2
    rw [heq]
    exact isLeast_minSomborValue hne
  · refine ⟨hmem, fun x hx ↦ ?_⟩
    have hle1 : #(somborValues d) ≤ 1 := by omega
    have heq : T.somborIndex = x := Finset.card_le_one_iff.mp hle1 hmem hx
    exact heq.le

/-- Pairwise formulation of minimizer transfer: if `T ∈ treesWithDegreeSeq d` minimizes
`pseudoSomborIndex` over `treesWithDegreeSeq d`, then `T.somborIndex ≤ T'.somborIndex` for every
`T' ∈ treesWithDegreeSeq d`. -/
theorem somborIndex_le_of_forall_pseudoSomborIndex_le {n : ℕ} {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d)
    (hmin : ∀ (T' : SimpleGraph (Fin n)) [DecidableRel T'.Adj],
      T' ∈ treesWithDegreeSeq d → pseudoSomborIndex d T ≤ pseudoSomborIndex d T')
    {T' : SimpleGraph (Fin n)} [DecidableRel T'.Adj] (hT' : T' ∈ treesWithDegreeSeq d) :
    T.somborIndex ≤ T'.somborIndex := by
  have hLeastP : IsLeast (pseudoSomborValues d : Set ℝ) (pseudoSomborIndex d T) :=
    (isLeast_pseudoSomborValues_iff hT).mpr hmin
  have hLeastS : IsLeast (somborValues d : Set ℝ) T.somborIndex :=
    isLeast_somborValues_of_isLeast_pseudoSomborValues hT hLeastP
  exact (isLeast_somborValues_iff hT).mp hLeastS T' hT'

end PseudoSombor

end Papers.arxiv_2211_05559

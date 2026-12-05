module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Igor Z. Milovanovic,
   Zahid Raza, Akbar Ali, Amjad E. Hamza, "On the Vertex-Degree-Function Indices of Connected
   (n,m)-Graphs of Maximum Degree at Most Four", arXiv:2207.00353,
   https://arxiv.org/abs/2207.00353. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Bounds for Chemical $(n, m)$-Graphs (`arXiv:2207.00353`, Section 2)

Formalization of the chemical `(1, 4)`-elimination identity, the remainder bound, the sharp upper
and lower bounds on the vertex-degree-function index `H_f(G)` in terms of order `n` and size `m`,
the repaired degree-set equality characterization, and the sum-plus-coindex theorem for connected
finite graphs of maximum degree at most `4`.

## Main declarations

- `Papers.arxiv_2207_00353.xiOne`, `Papers.arxiv_2207_00353.xiTwo`,
  `Papers.arxiv_2207_00353.gammaIndex`,
  `Papers.arxiv_2207_00353.chemical_degreeCount_relations`,
  `Papers.arxiv_2207_00353.chemical_vertexDegreeFunctionIndex_eq_sum`,
  `Papers.arxiv_2207_00353.chemical_vertexDegreeFunctionIndex_eq`,
  `Papers.arxiv_2207_00353.degreeCount_two_add_two_mul_three_mod_three`.
- `Papers.arxiv_2207_00353.gammaIndex_lt_min_of_two_le`,
  `Papers.arxiv_2207_00353.max_lt_gammaIndex_of_two_le`.
- `Papers.arxiv_2207_00353.chemicalBound`,
  `Papers.arxiv_2207_00353.IsExtremalChemicalDegreeSet`,
  `Papers.arxiv_2207_00353.isExtremalChemicalDegreeSet_iff_degreeCount`,
  `Papers.arxiv_2207_00353.vertexDegreeFunctionIndex_le_chemicalBound`,
  `Papers.arxiv_2207_00353.chemicalBound_le_vertexDegreeFunctionIndex`.
- `Papers.arxiv_2207_00353.vertexDegreeSumIndex_add_coindex_le`,
  `Papers.arxiv_2207_00353.le_vertexDegreeSumIndex_add_coindex`.

## Source correspondence

- `main.tex` (Section 2):
  - Eqs. `\eqref{MT-Eq-1}`–`\eqref{MT-Eq-7}`, `\eqref{MT-Eq-rev-1}`:
    `chemical_vertexDegreeFunctionIndex_eq_sum`, `chemical_degreeCount_relations`,
    `xiOne`, `xiTwo`, `gammaIndex`, `chemical_vertexDegreeFunctionIndex_eq`,
    `degreeCount_two_add_two_mul_three_mod_three`.
  - Lemma `\label{MT-Lem-1}`: `gammaIndex_lt_min_of_two_le`, `max_lt_gammaIndex_of_two_le`.
  - Theorem `\label{thm-main-01}`: `chemicalBound`, `IsExtremalChemicalDegreeSet`,
    `vertexDegreeFunctionIndex_le_chemicalBound`, `chemicalBound_le_vertexDegreeFunctionIndex`.
  - Theorem `\label{t3}`: `vertexDegreeSumIndex_add_coindex_le`,
    `le_vertexDegreeSumIndex_add_coindex`.

## Formalization Notes

- In Theorem `\label{thm-main-01}` and Theorem `\label{t3}`, the published equality
  characterizations omit the `1 ∉ degreeSet` boundary families `{4}` (when `2m - n ≡ 0 (mod 3)`
  and `2m = 4n`, e.g. `K₅`) and `{2, 4}` (when `2m - n ≡ 1 (mod 3)` and `2m = 4n - 2`).
  `IsExtremalChemicalDegreeSet` includes both boundary degree sets alongside `{1, 4}` and
  `{1, 2, 4}`.
-/

public section

namespace Papers.arxiv_2207_00353

open SimpleGraph
open scoped Finset

section Elimination

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The degree-2 elimination coefficient $\xi_1(f) = f(2) - \frac{2}{3}f(1) - \frac{1}{3}f(4)$. -/
noncomputable def xiOne (f : ℕ → ℝ) : ℝ :=
  f 2 - 2 / 3 * f 1 - 1 / 3 * f 4

/-- Definitional unfolding of `xiOne`. -/
theorem xiOne_def (f : ℕ → ℝ) : xiOne f = f 2 - 2 / 3 * f 1 - 1 / 3 * f 4 := by rfl

/-- The degree-3 elimination coefficient $\xi_2(f) = f(3) - \frac{1}{3}f(1) - \frac{2}{3}f(4)$. -/
noncomputable def xiTwo (f : ℕ → ℝ) : ℝ :=
  f 3 - 1 / 3 * f 1 - 2 / 3 * f 4

/-- Definitional unfolding of `xiTwo`. -/
theorem xiTwo_def (f : ℕ → ℝ) : xiTwo f = f 3 - 1 / 3 * f 1 - 2 / 3 * f 4 := by rfl

/-- The chemical remainder functional $\Gamma_f(G) = \xi_1(f)\,n_2(G) + \xi_2(f)\,n_3(G)$. -/
noncomputable def gammaIndex (f : ℕ → ℝ) : ℝ :=
  xiOne f * (G.degreeCount 2 : ℝ) + xiTwo f * (G.degreeCount 3 : ℝ)

/-- Definitional unfolding of `gammaIndex`. -/
theorem gammaIndex_def (f : ℕ → ℝ) :
    gammaIndex G f = xiOne f * (G.degreeCount 2 : ℝ) + xiTwo f * (G.degreeCount 3 : ℝ) := by rfl

private lemma sum_Icc_one_four_nat (g : ℕ → ℕ) :
    ∑ r ∈ Finset.Icc 1 4, g r = g 1 + g 2 + g 3 + g 4 := by
  have h : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [h]
  simp [add_assoc]

private lemma sum_Icc_one_four_real (g : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 1 4, g r = g 1 + g 2 + g 3 + g 4 := by
  have h : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [h]
  simp [add_assoc]

/-- Degree-count order and handshaking identities for connected finite chemical graphs on at
least `2` vertices: `n_1 + n_2 + n_3 + n_4 = n` and `n_1 + 2 n_2 + 3 n_3 + 4 n_4 = 2 m`. -/
theorem chemical_degreeCount_relations (hn : 2 ≤ Fintype.card V) (hconn : G.Connected)
    (hmax : G.maxDegree ≤ 4) :
    G.degreeCount 1 + G.degreeCount 2 + G.degreeCount 3 + G.degreeCount 4 = Fintype.card V ∧
      G.degreeCount 1 + 2 * G.degreeCount 2 + 3 * G.degreeCount 3 + 4 * G.degreeCount 4 =
        2 * #G.edgeFinset := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcard := G.sum_Icc_degreeCount_eq_card hconn hmax
  have hedge := G.sum_Icc_mul_degreeCount_eq_twice_card_edges hmax
  rw [sum_Icc_one_four_nat] at hcard hedge
  simpa only [one_mul] using And.intro hcard hedge

/-- Degree-count expansion of the vertex-degree-function index for connected finite chemical
graphs on at least `2` vertices:
`H_f(G) = n_1 f(1) + n_2 f(2) + n_3 f(3) + n_4 f(4)`. -/
theorem chemical_vertexDegreeFunctionIndex_eq_sum (hn : 2 ≤ Fintype.card V) (hconn : G.Connected)
    (hmax : G.maxDegree ≤ 4) (f : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex f =
      (G.degreeCount 1 : ℝ) * f 1 + (G.degreeCount 2 : ℝ) * f 2 +
        (G.degreeCount 3 : ℝ) * f 3 + (G.degreeCount 4 : ℝ) * f 4 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsum := G.vertexDegreeFunctionIndex_eq_sum_Icc_degreeCount hconn hmax f
  rw [sum_Icc_one_four_real] at hsum
  exact hsum

/-- Exact `(1, 4)`-elimination identity for connected finite chemical graphs on at least `2`
vertices:
`H_f(G) = (4f(1) - f(4))/3 * n + 2(f(4) - f(1))/3 * m + \Gamma_f(G)`. -/
theorem chemical_vertexDegreeFunctionIndex_eq (hn : 2 ≤ Fintype.card V) (hconn : G.Connected)
    (hmax : G.maxDegree ≤ 4) (f : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex f =
      (4 * f 1 - f 4) / 3 * (Fintype.card V : ℝ) +
        2 * (f 4 - f 1) / 3 * (#G.edgeFinset : ℝ) + gammaIndex G f := by
  obtain ⟨hcard, hedge⟩ := chemical_degreeCount_relations G hn hconn hmax
  have hcardR : (G.degreeCount 1 : ℝ) + (G.degreeCount 2 : ℝ) + (G.degreeCount 3 : ℝ) +
      (G.degreeCount 4 : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hedgeR : (G.degreeCount 1 : ℝ) + 2 * (G.degreeCount 2 : ℝ) + 3 * (G.degreeCount 3 : ℝ) +
      4 * (G.degreeCount 4 : ℝ) = 2 * (#G.edgeFinset : ℝ) := by exact_mod_cast hedge
  have hmR : (#G.edgeFinset : ℝ) =
      ((G.degreeCount 1 : ℝ) + 2 * (G.degreeCount 2 : ℝ) + 3 * (G.degreeCount 3 : ℝ) +
        4 * (G.degreeCount 4 : ℝ)) / 2 := by linarith
  have hsum := chemical_vertexDegreeFunctionIndex_eq_sum G hn hconn hmax f
  rw [hsum, gammaIndex_def, xiOne_def, xiTwo_def, ← hcardR, hmR]
  ring

/-- Congruence relation `n_2 + 2 n_3 ≡ 2m - n [ZMOD 3]` for connected finite chemical graphs on at
least `2` vertices. -/
theorem degreeCount_two_add_two_mul_three_mod_three (hn : 2 ≤ Fintype.card V) (hconn : G.Connected)
    (hmax : G.maxDegree ≤ 4) :
    ((G.degreeCount 2 : ℤ) + 2 * (G.degreeCount 3 : ℤ)) % 3 =
      (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 := by
  obtain ⟨hcard, hedge⟩ := chemical_degreeCount_relations G hn hconn hmax
  have hdiff : (G.degreeCount 2 : ℤ) + 2 * (G.degreeCount 3 : ℤ) +
      3 * (G.degreeCount 4 : ℤ) = 2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ) := by
    omega
  rw [← hdiff]
  omega

end Elimination

section Lemma1

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Remainder upper bound when `2 ≤ n_2 + n_3`, `ξ₁ < 0`, `ξ₂ < 0`, and `2 ξ₂ < ξ₁ < ξ₂ / 2`:
`Γ_f(G) < min ξ₁ ξ₂`. -/
theorem gammaIndex_lt_min_of_two_le (f : ℕ → ℝ) (h23 : 2 ≤ G.degreeCount 2 + G.degreeCount 3)
    (h1neg : xiOne f < 0) (h2neg : xiTwo f < 0)
    (hleft : 2 * xiTwo f < xiOne f) (hright : xiOne f < xiTwo f / 2) :
    gammaIndex G f < min (xiOne f) (xiTwo f) := by
  have hmax_neg : max (xiOne f) (xiTwo f) < 0 := max_lt h1neg h2neg
  have h23R : (2 : ℝ) ≤ (G.degreeCount 2 : ℝ) + (G.degreeCount 3 : ℝ) := by exact_mod_cast h23
  have hn2 : (0 : ℝ) ≤ G.degreeCount 2 := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ G.degreeCount 3 := Nat.cast_nonneg _
  have hle1 : gammaIndex G f ≤
      ((G.degreeCount 2 : ℝ) + (G.degreeCount 3 : ℝ)) * max (xiOne f) (xiTwo f) := by
    rw [gammaIndex_def]
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (xiOne f) (xiTwo f)) hn2
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (xiOne f) (xiTwo f)) hn3
    linarith
  have hle2 : ((G.degreeCount 2 : ℝ) + (G.degreeCount 3 : ℝ)) * max (xiOne f) (xiTwo f) ≤
      2 * max (xiOne f) (xiTwo f) :=
    mul_le_mul_of_nonpos_right h23R hmax_neg.le
  have hlt : 2 * max (xiOne f) (xiTwo f) < min (xiOne f) (xiTwo f) := by
    rcases le_total (xiOne f) (xiTwo f) with h | h
    · rw [max_eq_right h, min_eq_left h]; exact hleft
    · rw [max_eq_left h, min_eq_right h]; linarith
  exact (hle1.trans hle2).trans_lt hlt

/-- Remainder lower bound when `2 ≤ n_2 + n_3`, `0 < ξ₁`, `0 < ξ₂`, and `ξ₂ / 2 < ξ₁ < 2 ξ₂`:
`max ξ₁ ξ₂ < Γ_f(G)`. -/
theorem max_lt_gammaIndex_of_two_le (f : ℕ → ℝ) (h23 : 2 ≤ G.degreeCount 2 + G.degreeCount 3)
    (h1pos : 0 < xiOne f) (h2pos : 0 < xiTwo f)
    (hleft : xiTwo f / 2 < xiOne f) (hright : xiOne f < 2 * xiTwo f) :
    max (xiOne f) (xiTwo f) < gammaIndex G f := by
  have hmin_pos : 0 < min (xiOne f) (xiTwo f) := lt_min h1pos h2pos
  have h23R : (2 : ℝ) ≤ (G.degreeCount 2 : ℝ) + (G.degreeCount 3 : ℝ) := by exact_mod_cast h23
  have hn2 : (0 : ℝ) ≤ G.degreeCount 2 := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ G.degreeCount 3 := Nat.cast_nonneg _
  have hge1 : ((G.degreeCount 2 : ℝ) + (G.degreeCount 3 : ℝ)) * min (xiOne f) (xiTwo f) ≤
      gammaIndex G f := by
    rw [gammaIndex_def]
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (xiOne f) (xiTwo f)) hn2
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (xiOne f) (xiTwo f)) hn3
    linarith
  have hge2 : 2 * min (xiOne f) (xiTwo f) ≤
      ((G.degreeCount 2 : ℝ) + (G.degreeCount 3 : ℝ)) * min (xiOne f) (xiTwo f) :=
    mul_le_mul_of_nonneg_right h23R hmin_pos.le
  have hlt : max (xiOne f) (xiTwo f) < 2 * min (xiOne f) (xiTwo f) := by
    rcases le_total (xiOne f) (xiTwo f) with h | h
    · rw [max_eq_right h, min_eq_left h]; linarith
    · rw [max_eq_left h, min_eq_right h]; exact hright
  exact hlt.trans_le (hge2.trans hge1)

end Lemma1

section MainTheorems

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The chemical `(n, m)`-graph bound expression:
`(4f(1) - f(4))/3 * n + 2(f(4) - f(1))/3 * m + rem`, where `rem` is `ξ₁(f)`, `ξ₂(f)`, or `0`
according as `2m - n ≡ 1, 2, 0 (mod 3)`. -/
noncomputable def chemicalBound (n m : ℕ) (f : ℕ → ℝ) : ℝ :=
  let r : ℤ := (2 * (m : ℤ) - (n : ℤ)) % 3
  (4 * f 1 - f 4) / 3 * (n : ℝ) + 2 * (f 4 - f 1) / 3 * (m : ℝ) +
    if r = 1 then xiOne f else if r = 2 then xiTwo f else 0

/-- Definitional unfolding of `chemicalBound`. -/
theorem chemicalBound_def (n m : ℕ) (f : ℕ → ℝ) :
    chemicalBound n m f =
      (4 * f 1 - f 4) / 3 * (n : ℝ) + 2 * (f 4 - f 1) / 3 * (m : ℝ) +
        if (2 * (m : ℤ) - (n : ℤ)) % 3 = 1 then xiOne f
        else if (2 * (m : ℤ) - (n : ℤ)) % 3 = 2 then xiTwo f else 0 := by rfl

@[simp]
theorem chemicalBound_of_mod_one {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 1) (f : ℕ → ℝ) :
    chemicalBound n m f =
      (4 * f 1 - f 4) / 3 * (n : ℝ) + 2 * (f 4 - f 1) / 3 * (m : ℝ) + xiOne f := by
  simp [chemicalBound_def, hr]

@[simp]
theorem chemicalBound_of_mod_two {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 2) (f : ℕ → ℝ) :
    chemicalBound n m f =
      (4 * f 1 - f 4) / 3 * (n : ℝ) + 2 * (f 4 - f 1) / 3 * (m : ℝ) + xiTwo f := by
  simp [chemicalBound_def, hr]

@[simp]
theorem chemicalBound_of_mod_zero {n m : ℕ} (hr : (2 * (m : ℤ) - (n : ℤ)) % 3 = 0) (f : ℕ → ℝ) :
    chemicalBound n m f =
      (4 * f 1 - f 4) / 3 * (n : ℝ) + 2 * (f 4 - f 1) / 3 * (m : ℝ) := by
  simp [chemicalBound_def, hr]

/-- The sharp extremal degree-set condition for connected chemical `(n, m)`-graphs with `n ≥ 5`:
- if `2m - n ≡ 1 (mod 3)`: `degreeSet` is `{1, 2, 4}` or `{2, 4}`, and `degreeCount 2 = 1`;
- if `2m - n ≡ 2 (mod 3)`: `degreeSet = {1, 3, 4}` and `degreeCount 3 = 1`;
- if `2m - n ≡ 0 (mod 3)`: `degreeSet` is `{1, 4}` or `{4}`. -/
def IsExtremalChemicalDegreeSet : Prop :=
  let r : ℤ := (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3
  if r = 1 then (G.degreeSet = {1, 2, 4} ∨ G.degreeSet = {2, 4}) ∧ G.degreeCount 2 = 1
  else if r = 2 then G.degreeSet = {1, 3, 4} ∧ G.degreeCount 3 = 1
  else G.degreeSet = {1, 4} ∨ G.degreeSet = {4}

/-- Definitional unfolding of `IsExtremalChemicalDegreeSet`. -/
theorem isExtremalChemicalDegreeSet_def :
    IsExtremalChemicalDegreeSet G =
      let r : ℤ := (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3
      if r = 1 then (G.degreeSet = {1, 2, 4} ∨ G.degreeSet = {2, 4}) ∧ G.degreeCount 2 = 1
      else if r = 2 then G.degreeSet = {1, 3, 4} ∧ G.degreeCount 3 = 1
      else G.degreeSet = {1, 4} ∨ G.degreeSet = {4} := by rfl

theorem isExtremalChemicalDegreeSet_iff_mod_one
    (hr : (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 1) :
    IsExtremalChemicalDegreeSet G ↔
      (G.degreeSet = {1, 2, 4} ∨ G.degreeSet = {2, 4}) ∧ G.degreeCount 2 = 1 := by
  simp [isExtremalChemicalDegreeSet_def, hr]

theorem isExtremalChemicalDegreeSet_iff_mod_two
    (hr : (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 2) :
    IsExtremalChemicalDegreeSet G ↔ G.degreeSet = {1, 3, 4} ∧ G.degreeCount 3 = 1 := by
  simp [isExtremalChemicalDegreeSet_def, hr]

theorem isExtremalChemicalDegreeSet_iff_mod_zero
    (hr : (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 0) :
    IsExtremalChemicalDegreeSet G ↔ G.degreeSet = {1, 4} ∨ G.degreeSet = {4} := by
  simp [isExtremalChemicalDegreeSet_def, hr]

private lemma degreeCount_four_pos_of_le_one (hn : 5 ≤ Fintype.card V) (hconn : G.Connected)
    (hmax : G.maxDegree ≤ 4) (h23 : G.degreeCount 2 + G.degreeCount 3 ≤ 1) :
    1 ≤ G.degreeCount 4 := by
  obtain ⟨hcard, hedge⟩ := chemical_degreeCount_relations G (by omega) hconn hmax
  have hm := hconn.card_sub_one_le_card_edgeFinset
  omega

private lemma mem_degreeSet_iff_pos_count (r : ℕ) :
    r ∈ G.degreeSet ↔ 1 ≤ G.degreeCount r :=
  (G.degreeCount_pos_iff_mem_degreeSet r).symm

private lemma degreeSet_subset_one_four_of_connected (hn : 2 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) :
    ∀ d ∈ G.degreeSet, d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro d hd
  obtain ⟨v, hv⟩ := (G.mem_degreeSet_iff d).mp hd
  have h1 := hconn.one_le_degree_of_nontrivial v
  have h4 := (G.maxDegree_le_iff_forall_degree_le 4).mp hmax v
  omega

/-- For connected chemical `(n, m)`-graphs with `5 ≤ n`, `IsExtremalChemicalDegreeSet G` is
equivalent to `G.degreeCount 2 + G.degreeCount 3 ≤ 1`. -/
theorem isExtremalChemicalDegreeSet_iff_degreeCount (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) :
    IsExtremalChemicalDegreeSet G ↔ G.degreeCount 2 + G.degreeCount 3 ≤ 1 := by
  have hmod := degreeCount_two_add_two_mul_three_mod_three G (by omega) hconn hmax
  obtain ⟨hcard, hedge⟩ := chemical_degreeCount_relations G (by omega) hconn hmax
  have hsub := degreeSet_subset_one_four_of_connected G (by omega) hconn hmax
  set r : ℤ := (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr | hr | hr
  · rw [isExtremalChemicalDegreeSet_iff_mod_zero G hr]
    constructor
    · rintro (hd | hd)
      · have h2 : G.degreeCount 2 = 0 :=
          (G.degreeCount_eq_zero_iff_notMem_degreeSet 2).mpr (by rw [hd]; decide)
        have h3 : G.degreeCount 3 = 0 :=
          (G.degreeCount_eq_zero_iff_notMem_degreeSet 3).mpr (by rw [hd]; decide)
        omega
      · have h2 : G.degreeCount 2 = 0 :=
          (G.degreeCount_eq_zero_iff_notMem_degreeSet 2).mpr (by rw [hd]; decide)
        have h3 : G.degreeCount 3 = 0 :=
          (G.degreeCount_eq_zero_iff_notMem_degreeSet 3).mpr (by rw [hd]; decide)
        omega
    · intro hle
      have hn2 : G.degreeCount 2 = 0 := by omega
      have hn3 : G.degreeCount 3 = 0 := by omega
      have hn4 : 1 ≤ G.degreeCount 4 := degreeCount_four_pos_of_le_one G hn hconn hmax hle
      have h4mem : 4 ∈ G.degreeSet := (mem_degreeSet_iff_pos_count G 4).mpr hn4
      have h2not : 2 ∉ G.degreeSet := (G.degreeCount_eq_zero_iff_notMem_degreeSet 2).mp hn2
      have h3not : 3 ∉ G.degreeSet := (G.degreeCount_eq_zero_iff_notMem_degreeSet 3).mp hn3
      by_cases h1mem : 1 ∈ G.degreeSet
      · left; ext d; constructor
        · intro hd
          rcases hsub d hd with rfl | rfl | rfl | rfl <;> simp_all
        · intro hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl <;> assumption
      · right; ext d; constructor
        · intro hd
          rcases hsub d hd with rfl | rfl | rfl | rfl <;> simp_all
        · intro hd
          simp only [Finset.mem_singleton] at hd
          exact hd ▸ h4mem
  · rw [isExtremalChemicalDegreeSet_iff_mod_one G hr]
    constructor
    · rintro ⟨hd | hd, hn2⟩
      · have h3 : G.degreeCount 3 = 0 :=
          (G.degreeCount_eq_zero_iff_notMem_degreeSet 3).mpr (by rw [hd]; decide)
        omega
      · have h3 : G.degreeCount 3 = 0 :=
          (G.degreeCount_eq_zero_iff_notMem_degreeSet 3).mpr (by rw [hd]; decide)
        omega
    · intro hle
      have hn2 : G.degreeCount 2 = 1 := by omega
      have hn3 : G.degreeCount 3 = 0 := by omega
      have hn4 : 1 ≤ G.degreeCount 4 := degreeCount_four_pos_of_le_one G hn hconn hmax hle
      have h2mem : 2 ∈ G.degreeSet := (mem_degreeSet_iff_pos_count G 2).mpr (by omega)
      have h4mem : 4 ∈ G.degreeSet := (mem_degreeSet_iff_pos_count G 4).mpr hn4
      have h3not : 3 ∉ G.degreeSet := (G.degreeCount_eq_zero_iff_notMem_degreeSet 3).mp hn3
      refine ⟨?_, hn2⟩
      by_cases h1mem : 1 ∈ G.degreeSet
      · left; ext d; constructor
        · intro hd
          rcases hsub d hd with rfl | rfl | rfl | rfl <;> simp_all
        · intro hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl <;> assumption
      · right; ext d; constructor
        · intro hd
          rcases hsub d hd with rfl | rfl | rfl | rfl <;> simp_all
        · intro hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl <;> assumption
  · rw [isExtremalChemicalDegreeSet_iff_mod_two G hr]
    constructor
    · rintro ⟨hd, hn3⟩
      have h2 : G.degreeCount 2 = 0 :=
        (G.degreeCount_eq_zero_iff_notMem_degreeSet 2).mpr (by rw [hd]; decide)
      omega
    · intro hle
      have hn2 : G.degreeCount 2 = 0 := by omega
      have hn3 : G.degreeCount 3 = 1 := by omega
      have hn1 : 1 ≤ G.degreeCount 1 := by omega
      have hn4 : 1 ≤ G.degreeCount 4 := degreeCount_four_pos_of_le_one G hn hconn hmax hle
      have h1mem : 1 ∈ G.degreeSet := (mem_degreeSet_iff_pos_count G 1).mpr hn1
      have h3mem : 3 ∈ G.degreeSet := (mem_degreeSet_iff_pos_count G 3).mpr (by omega)
      have h4mem : 4 ∈ G.degreeSet := (mem_degreeSet_iff_pos_count G 4).mpr hn4
      have h2not : 2 ∉ G.degreeSet := (G.degreeCount_eq_zero_iff_notMem_degreeSet 2).mp hn2
      refine ⟨?_, hn3⟩
      ext d; constructor
      · intro hd
        rcases hsub d hd with rfl | rfl | rfl | rfl <;> simp_all
      · intro hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl <;> assumption

/-- Whenever `1 ∈ G.degreeSet` (in particular whenever `G` is not `4`-regular and does not have
all but one vertex of degree `4`), `IsExtremalChemicalDegreeSet G` takes the `{1, 2, 4}`,
`{1, 3, 4}`, `{1, 4}` form. -/
theorem isExtremalChemicalDegreeSet_of_one_mem_degreeSet (h1 : 1 ∈ G.degreeSet) :
    IsExtremalChemicalDegreeSet G ↔
      let r : ℤ := (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3
      if r = 1 then G.degreeSet = {1, 2, 4} ∧ G.degreeCount 2 = 1
      else if r = 2 then G.degreeSet = {1, 3, 4} ∧ G.degreeCount 3 = 1
      else G.degreeSet = {1, 4} := by
  rw [isExtremalChemicalDegreeSet_def]
  set r : ℤ := (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3
  dsimp only
  split_ifs with h1r h2r
  · refine ⟨fun ⟨hset, hc⟩ ↦ ⟨hset.resolve_right fun h24 ↦ by
      have : (1 : ℕ) ∈ ({2, 4} : Finset ℕ) := h24 ▸ h1
      simp at this, hc⟩, fun ⟨hset, hc⟩ ↦ ⟨Or.inl hset, hc⟩⟩
  · exact Iff.rfl
  · refine ⟨fun hset ↦ hset.resolve_right fun h4 ↦ by
      have : (1 : ℕ) ∈ ({4} : Finset ℕ) := h4 ▸ h1
      simp at this, fun hset ↦ Or.inl hset⟩

private lemma gammaIndex_eq_rem_of_le_one (hn : 2 ≤ Fintype.card V) (hconn : G.Connected)
    (hmax : G.maxDegree ≤ 4) (h23 : G.degreeCount 2 + G.degreeCount 3 ≤ 1) (f : ℕ → ℝ) :
    gammaIndex G f =
      if (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 1 then xiOne f
      else if (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 2 then xiTwo f else 0 := by
  have hmod := degreeCount_two_add_two_mul_three_mod_three G hn hconn hmax
  set r : ℤ := (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr | hr | hr
  · have hn2 : G.degreeCount 2 = 0 := by omega
    have hn3 : G.degreeCount 3 = 0 := by omega
    simp [gammaIndex_def, hn2, hn3, hr]
  · have hn2 : G.degreeCount 2 = 1 := by omega
    have hn3 : G.degreeCount 3 = 0 := by omega
    simp [gammaIndex_def, hn2, hn3, hr]
  · have hn2 : G.degreeCount 2 = 0 := by omega
    have hn3 : G.degreeCount 3 = 1 := by omega
    simp [gammaIndex_def, hn2, hn3, hr]

/-- Sharp upper bound on `H_f(G)` for any connected chemical `(n, m)`-graph `G` with `5 ≤ n` when
`ξ₁(f) < 0`, `ξ₂(f) < 0`, and `2 ξ₂(f) < ξ₁(f) < ξ₂(f) / 2`:
`H_f(G) ≤ chemicalBound n m f`, with equality iff `IsExtremalChemicalDegreeSet G`. -/
theorem vertexDegreeFunctionIndex_le_chemicalBound (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) (f : ℕ → ℝ)
    (h1neg : xiOne f < 0) (h2neg : xiTwo f < 0)
    (hleft : 2 * xiTwo f < xiOne f) (hright : xiOne f < xiTwo f / 2) :
    G.vertexDegreeFunctionIndex f ≤ chemicalBound (Fintype.card V) #G.edgeFinset f ∧
      (G.vertexDegreeFunctionIndex f = chemicalBound (Fintype.card V) #G.edgeFinset f ↔
        IsExtremalChemicalDegreeSet G) := by
  have heq := chemical_vertexDegreeFunctionIndex_eq G (by omega) hconn hmax f
  have hiff := isExtremalChemicalDegreeSet_iff_degreeCount G hn hconn hmax
  rw [heq, chemicalBound_def, hiff]
  by_cases h23 : 2 ≤ G.degreeCount 2 + G.degreeCount 3
  · have hlt := gammaIndex_lt_min_of_two_le G f h23 h1neg h2neg hleft hright
    have hrem : min (xiOne f) (xiTwo f) ≤
        if (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 1 then xiOne f
        else if (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 2 then xiTwo f else 0 := by
      split_ifs
      · exact min_le_left _ _
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans h1neg.le
    have hstrict := hlt.trans_le hrem
    refine ⟨by linarith, ⟨fun h ↦ ?_, fun h ↦ by omega⟩⟩
    linarith
  · have hle : G.degreeCount 2 + G.degreeCount 3 ≤ 1 := by omega
    have hgam := gammaIndex_eq_rem_of_le_one G (by omega) hconn hmax hle f
    rw [hgam]
    exact ⟨le_rfl, ⟨fun _ ↦ hle, fun _ ↦ rfl⟩⟩

/-- Sharp lower bound on `H_f(G)` for any connected chemical `(n, m)`-graph `G` with `5 ≤ n` when
`0 < ξ₁(f)`, `0 < ξ₂(f)`, and `ξ₂(f) / 2 < ξ₁(f) < 2 ξ₂(f)`:
`chemicalBound n m f ≤ H_f(G)`, with equality iff `IsExtremalChemicalDegreeSet G`. -/
theorem chemicalBound_le_vertexDegreeFunctionIndex (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) (f : ℕ → ℝ)
    (h1pos : 0 < xiOne f) (h2pos : 0 < xiTwo f)
    (hleft : xiTwo f / 2 < xiOne f) (hright : xiOne f < 2 * xiTwo f) :
    chemicalBound (Fintype.card V) #G.edgeFinset f ≤ G.vertexDegreeFunctionIndex f ∧
      (G.vertexDegreeFunctionIndex f = chemicalBound (Fintype.card V) #G.edgeFinset f ↔
        IsExtremalChemicalDegreeSet G) := by
  have heq := chemical_vertexDegreeFunctionIndex_eq G (by omega) hconn hmax f
  have hiff := isExtremalChemicalDegreeSet_iff_degreeCount G hn hconn hmax
  rw [heq, chemicalBound_def, hiff]
  by_cases h23 : 2 ≤ G.degreeCount 2 + G.degreeCount 3
  · have hlt := max_lt_gammaIndex_of_two_le G f h23 h1pos h2pos hleft hright
    have hrem : (if (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 1 then xiOne f
        else if (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 2 then xiTwo f else 0) ≤
        max (xiOne f) (xiTwo f) := by
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
      · exact h1pos.le.trans (le_max_left _ _)
    have hstrict := hrem.trans_lt hlt
    refine ⟨by linarith, ⟨fun h ↦ ?_, fun h ↦ by omega⟩⟩
    linarith
  · have hle : G.degreeCount 2 + G.degreeCount 3 ≤ 1 := by omega
    have hgam := gammaIndex_eq_rem_of_le_one G (by omega) hconn hmax hle f
    rw [hgam]
    exact ⟨le_rfl, ⟨fun _ ↦ hle, fun _ ↦ rfl⟩⟩

/-- Sharp upper bound on `TI_f(G) + \overline{TI}_f(G)` when `5 ≤ n`, `ξ₁(f) < 0`, `ξ₂(f) < 0`,
and `2 ξ₂(f) < ξ₁(f) < ξ₂(f) / 2`: `TI_f(G) + \overline{TI}_f(G) ≤ (n - 1) * chemicalBound n m f`,
with equality iff `IsExtremalChemicalDegreeSet G`. -/
theorem vertexDegreeSumIndex_add_coindex_le (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) (f : ℕ → ℝ)
    (h1neg : xiOne f < 0) (h2neg : xiTwo f < 0)
    (hleft : 2 * xiTwo f < xiOne f) (hright : xiOne f < xiTwo f / 2) :
    G.vertexDegreeSumIndex f + G.vertexDegreeCoindex f ≤
        ((Fintype.card V : ℝ) - 1) * chemicalBound (Fintype.card V) #G.edgeFinset f ∧
      (G.vertexDegreeSumIndex f + G.vertexDegreeCoindex f =
          ((Fintype.card V : ℝ) - 1) * chemicalBound (Fintype.card V) #G.edgeFinset f ↔
        IsExtremalChemicalDegreeSet G) := by
  have ⟨hle, heq⟩ := vertexDegreeFunctionIndex_le_chemicalBound G hn hconn hmax f
    h1neg h2neg hleft hright
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  rw [G.vertexDegreeSumIndex_add_vertexDegreeCoindex f]
  exact ⟨mul_le_mul_of_nonneg_left hle hn1.le,
    (mul_right_inj' hn1.ne').trans heq⟩

/-- Sharp lower bound on `TI_f(G) + \overline{TI}_f(G)` when `5 ≤ n`, `0 < ξ₁(f)`, `0 < ξ₂(f)`,
and `ξ₂(f) / 2 < ξ₁(f) < 2 ξ₂(f)`: `(n - 1) * chemicalBound n m f ≤ TI_f(G) + \overline{TI}_f(G)`,
with equality iff `IsExtremalChemicalDegreeSet G`. -/
theorem le_vertexDegreeSumIndex_add_coindex (hn : 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hmax : G.maxDegree ≤ 4) (f : ℕ → ℝ)
    (h1pos : 0 < xiOne f) (h2pos : 0 < xiTwo f)
    (hleft : xiTwo f / 2 < xiOne f) (hright : xiOne f < 2 * xiTwo f) :
    ((Fintype.card V : ℝ) - 1) * chemicalBound (Fintype.card V) #G.edgeFinset f ≤
        G.vertexDegreeSumIndex f + G.vertexDegreeCoindex f ∧
      (G.vertexDegreeSumIndex f + G.vertexDegreeCoindex f =
          ((Fintype.card V : ℝ) - 1) * chemicalBound (Fintype.card V) #G.edgeFinset f ↔
        IsExtremalChemicalDegreeSet G) := by
  have ⟨hle, heq⟩ := chemicalBound_le_vertexDegreeFunctionIndex G hn hconn hmax f
    h1pos h2pos hleft hright
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  rw [G.vertexDegreeSumIndex_add_vertexDegreeCoindex f]
  exact ⟨mul_le_mul_of_nonneg_left hle hn1.le,
    (mul_right_inj' hn1.ne').trans heq⟩

end MainTheorems

end Papers.arxiv_2207_00353

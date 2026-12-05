module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Keleti, Stephen Lacina, Changshuo
   Liu, Mengzhen Liu, José Ramón Tuirán Rangel, "Tiling of rectangles with squares via
   Diophantine approximation", arXiv:2201.11545, https://arxiv.org/abs/2201.11545. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11545.GridAndDirichlet
public import Papers.arxiv_2201_11545.BoxTilingAPI
public import Papers.arxiv_2201_11545.ObliqueTriangleAPI
import Mathlib.Tactic

/-!
# Counterexamples for Strengthened Tiling and Approximation Hypotheses

Formal counterexamples showing that three literal statements in *Tiling of rectangles with
squares and related problems via Diophantine approximation* (`arXiv:2201.11545`) fail without
corrected or additional hypotheses, all proved under standard Lean axioms:

1. `Theorem varieddirichlet` (`main.tex:1179`): the upper bound is typeset with `m_0^{|S_1|}`
   instead of `m_0^{|S_0|}` (`errata_varied_dirichlet_literal_false`, witnessed by
   `S 0 = {1 / 2}`, `S 1 = ∅`, `m 0 = 3`, `m 1 = 2`).
2. `Theorem rectangletheorem` (`main.tex:1105-1118`): omitting the hypothesis that no tile
   `x`-coordinate has fractional part `1 / 2` makes both the open-interval and closed-interval
   interpretations fail (`errata_rectangle_theorem_open_false_without_x_nohalf` on
   `[3 / 8, 21 / 8] × [0, 3]`, `errata_rectangle_theorem_closed_false_without_x_nohalf` on
   `[-1 / 4, 2] × [0, 3]`).
3. `Corollary triangcorollary` (`main.tex:1478-1488`): omitting the boundary-integrality
   hypothesis allows non-integer tile side lengths
   (`errata_triangle_corollary_four_tile_counterexample` on `T(0, 0, 1 / 5)`,
   `errata_triangle_corollary_one_tile_counterexample` on `T(0, 0, 1 / 8)`, and
   `errata_triangle_corollary_false_without_int_y`).
-/

namespace Papers.arxiv_2201_11545

public section

open BoxIntegral

/-! ### Shared Private Helpers -/

private def mkRect2 (a b c d : ℝ) (hab : a < b) (hcd : c < d) : Box (Fin 2) where
  lower := ![a, c]
  upper := ![b, d]
  lower_lt_upper i := by fin_cases i <;> assumption

private lemma mkRect2_lower (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    (mkRect2 a b c d hab hcd).lower = ![a, c] := rfl

private lemma mkRect2_upper (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    (mkRect2 a b c d hab hcd).upper = ![b, d] := rfl

private lemma mem_Icc_mkRect2_iff {a b c d : ℝ} {hab : a < b} {hcd : c < d} {p : Fin 2 → ℝ} :
    p ∈ Box.Icc (mkRect2 a b c d hab hcd) ↔ a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨hlo 0, hhi 0, hlo 1, hhi 1⟩, fun ⟨ha, hb, hc, hd⟩ ↦ ⟨?_, ?_⟩⟩ <;>
    intro i <;> fin_cases i <;> assumption

private lemma disjoint_Ioo_of_sep {ι : Type*} {B₁ B₂ : Box ι} (i : ι)
    (h : B₁.upper i ≤ B₂.lower i ∨ B₂.upper i ≤ B₁.lower i) :
    Disjoint (Box.Ioo B₁) (Box.Ioo B₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases hx₁ i trivial with ⟨_, _⟩; rcases hx₂ i trivial with ⟨_, _⟩
  rcases h with h | h <;> linarith

private lemma hasAspectRatio_mkRect2 {a b c d : ℝ} {hab : a < b} {hcd : c < d} {p q : ℕ}
    (h : (q : ℝ) * (d - c) = (p : ℝ) * (b - a)) :
    HasAspectRatio (mkRect2 a b c d hab hcd) p q :=
  (hasAspectRatio_def _ p q).mpr h

private lemma halfIntOpenCount_Icc (a b : ℝ) (lo hi : ℤ)
    (hba : (lo : ℝ) - 1 / 2 ≤ a) (hlo : a < (lo : ℝ) + 1 / 2)
    (hhi : (hi : ℝ) + 1 / 2 < b) (hbb : b ≤ (hi : ℝ) + 3 / 2) :
    halfIntOpenCount a b = (hi + 1 - lo).toNat := by
  have hs : halfIntOpenSet a b = ((Finset.Icc lo hi : Finset ℤ) : Set ℤ) := by
    ext k
    rw [mem_halfIntOpenSet, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩
    · have hk1 : lo - 1 < k := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
      have hk2 : k < hi + 1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
      omega
    · have hk1r : (lo : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hk1
      have hk2r : (k : ℝ) ≤ (hi : ℝ) := Int.cast_le.mpr hk2
      exact ⟨by linarith, by linarith⟩
  rw [halfIntOpenCount_def, hs, Set.ncard_coe_finset, Int.card_Icc]

private lemma halfIntClosedCount_Icc (a b : ℝ) (lo hi : ℤ)
    (hba : (lo : ℝ) - 1 / 2 < a) (hlo : a ≤ (lo : ℝ) + 1 / 2)
    (hhi : (hi : ℝ) + 1 / 2 ≤ b) (hbb : b < (hi : ℝ) + 3 / 2) :
    halfIntClosedCount a b = (hi + 1 - lo).toNat := by
  have hs : halfIntClosedSet a b = ((Finset.Icc lo hi : Finset ℤ) : Set ℤ) := by
    ext k
    rw [mem_halfIntClosedSet, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩
    · have hk1 : lo - 1 < k := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
      have hk2 : k < hi + 1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
      omega
    · have hk1r : (lo : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hk1
      have hk2r : (k : ℝ) ≤ (hi : ℝ) := Int.cast_le.mpr hk2
      exact ⟨by linarith, by linarith⟩
  rw [halfIntClosedCount_def, hs, Set.ncard_coe_finset, Int.card_Icc]

private lemma fract_three_quarters_ne_half : Int.fract (3 / 4 : ℝ) ≠ 1 / 2 := by
  rw [Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]; norm_num

private lemma distToInt_lt_quarter_of_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / 4) :
    Real.distToInt c < 1 / 4 := by
  rw [Real.distToInt_eq_of_mem_Icc_zero_half ⟨hc0, by linarith⟩]; exact hc1

private lemma ne_natCast_of_pos_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    c ≠ (k : ℝ) := by
  intro hk
  rcases k with _ | n
  · norm_num at hk; linarith
  · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n); linarith

private lemma mem_tri_pos {T : ObliqueTriangle} (h : 0 < T.side) {p : ℝ × ℝ} :
    p ∈ T.coordsSet ↔ T.x ≤ p.1 ∧ T.y ≤ p.2 ∧ p.1 + p.2 ≤ T.x + T.y + T.side := by
  rw [T.coordsSet_pos h, Set.mem_ofPred_eq]

private lemma mem_tri_neg {T : ObliqueTriangle} (h : T.side < 0) {p : ℝ × ℝ} :
    p ∈ T.coordsSet ↔ p.1 ≤ T.x ∧ p.2 ≤ T.y ∧ T.x + T.y + T.side ≤ p.1 + p.2 := by
  rw [T.coordsSet_neg h, Set.mem_ofPred_eq]

private lemma mem_itri_pos {T : ObliqueTriangle} (h : 0 < T.side) {p : ℝ × ℝ} :
    p ∈ T.interiorCoordsSet ↔ T.x < p.1 ∧ T.y < p.2 ∧ p.1 + p.2 < T.x + T.y + T.side := by
  rw [T.interiorCoordsSet_pos h, Set.mem_ofPred_eq]

private lemma mem_itri_neg {T : ObliqueTriangle} (h : T.side < 0) {p : ℝ × ℝ} :
    p ∈ T.interiorCoordsSet ↔ p.1 < T.x ∧ p.2 < T.y ∧ T.x + T.y + T.side < p.1 + p.2 := by
  rw [T.interiorCoordsSet_neg h, Set.mem_ofPred_eq]

/-! ### Counterexample 1: Varied Simultaneous Dirichlet Approximation (`Theorem varieddirichlet`) -/

/-- Literal negation of `Theorem varieddirichlet` (`main.tex:1179`), where the exponent on
`m_0` is typeset as `|S_1|` rather than `|S_0|`, witnessed by `S 0 = {1 / 2}`, `S 1 = ∅`,
`m 0 = 3`, `m 1 = 2`. -/
theorem errata_varied_dirichlet_literal_false :
    ¬ (∀ (S : Fin 2 → Finset ℝ) (m : Fin 2 → ℕ),
      (∀ i, 0 < m i) →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ (m 0) ^ (S 1).card * (m 1) ^ (S 1).card ∧
        ∀ i a, a ∈ S i → Real.distToInt ((q : ℝ) * a) < 1 / (m i : ℝ)) := by
  intro h
  let S : Fin 2 → Finset ℝ := ![{1 / 2}, ∅]
  let m : Fin 2 → ℕ := ![3, 2]
  obtain ⟨q, hq1, hq2, hqdist⟩ := h S m (fun i ↦ by fin_cases i <;> decide)
  have hS1 : (S 1).card = 0 := by simp [S]
  rw [hS1, pow_zero, pow_zero, one_mul] at hq2
  have hqeq : q = 1 := by omega
  have hlt := hqdist 0 (1 / 2) (by simp [S])
  rw [hqeq] at hlt
  simp only [Nat.cast_one, one_mul, m, Matrix.cons_val_zero, Nat.cast_ofNat,
    Real.distToInt_half] at hlt
  norm_num at hlt

/-! ### Counterexample 2: Rectangle Grid-Counting Without `x`-Nohalf (`Theorem rectangletheorem`) -/

/-- Literal negation of the open-interval interpretation of `Theorem rectangletheorem`
(`main.tex:1105-1118`) when the omitted hypothesis `Int.fract (B.lower 0) ≠ 1 / 2 ∧
Int.fract (B.upper 0) ≠ 1 / 2` is not assumed, witnessed by a `3`-tile partition of
`[3 / 8, 21 / 8] × [0, 3]`. -/
theorem errata_rectangle_theorem_open_false_without_x_nohalf :
    ¬ (∀ (R : Box (Fin 2)) (π : Prepartition R) (p q : Box (Fin 2) → ℕ),
      π.IsPartition →
      (∀ B ∈ π.boxes, 0 < p B ∧ 0 < q B) →
      (∀ B ∈ π.boxes, HasAspectRatio B (p B) (q B)) →
      (∃ m n : ℤ, R.lower 1 = (m : ℝ) ∧ R.upper 1 = (n : ℝ)) →
      (∀ B ∈ π.boxes, Int.fract (B.lower 1) ≠ 1 / 2 ∧ Int.fract (B.upper 1) ≠ 1 / 2) →
      (∀ B ∈ π.boxes,
        0 < halfIntOpenCount (B.lower 0) (B.upper 0) ∧
        0 < halfIntOpenCount (B.lower 1) (B.upper 1)) →
      (∀ B ∈ π.boxes,
        (q B : ℝ) * (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) =
          (p B : ℝ) * (halfIntOpenCount (B.lower 0) (B.upper 0) : ℝ)) →
      ∀ B ∈ π.boxes, B.upper 0 - B.lower 0 = (halfIntOpenCount (B.lower 0) (B.upper 0) : ℝ)) := by
  classical
  intro hthm
  let R : Box (Fin 2) := mkRect2 (3 / 8) (21 / 8) 0 3 (by norm_num) (by norm_num)
  let B₁ : Box (Fin 2) := mkRect2 (3 / 8) (21 / 8) 0 (3 / 4) (by norm_num) (by norm_num)
  let B₂ : Box (Fin 2) := mkRect2 (3 / 8) (3 / 2) (3 / 4) 3 (by norm_num) (by norm_num)
  let B₃ : Box (Fin 2) := mkRect2 (3 / 2) (21 / 8) (3 / 4) 3 (by norm_num) (by norm_num)
  let s : Finset (Box (Fin 2)) := {B₁, B₂, B₃}
  have hB₁₂ : B₁ ≠ B₂ := fun h ↦ by
    have := congr_arg (fun B : Box (Fin 2) ↦ B.lower 1) h; norm_num [B₁, B₂, mkRect2_lower] at this
  have hB₁₃ : B₁ ≠ B₃ := fun h ↦ by
    have := congr_arg (fun B : Box (Fin 2) ↦ B.lower 1) h; norm_num [B₁, B₃, mkRect2_lower] at this
  have hcov : (⋃ B ∈ s, Box.Icc B) = Box.Icc R := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun B hB x hx ↦ ?_) fun x hx ↦ ?_
    · simp only [s, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl <;> rw [mem_Icc_mkRect2_iff] at hx ⊢
      · exact ⟨hx.1, hx.2.1, hx.2.2.1, by linarith [hx.2.2.2]⟩
      · exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2.1], hx.2.2.2⟩
      · exact ⟨by linarith [hx.1], hx.2.1, by linarith [hx.2.2.1], hx.2.2.2⟩
    · rw [mem_Icc_mkRect2_iff] at hx
      by_cases hy : x 1 ≤ 3 / 4
      · exact Set.mem_iUnion₂.mpr ⟨B₁, by simp [s],
          mem_Icc_mkRect2_iff.mpr ⟨hx.1, hx.2.1, hx.2.2.1, hy⟩⟩
      · by_cases hx0 : x 0 ≤ 3 / 2
        · exact Set.mem_iUnion₂.mpr ⟨B₂, by simp [s],
            mem_Icc_mkRect2_iff.mpr ⟨hx.1, hx0, le_of_not_ge hy, hx.2.2.2⟩⟩
        · exact Set.mem_iUnion₂.mpr ⟨B₃, by simp [s],
            mem_Icc_mkRect2_iff.mpr ⟨le_of_not_ge hx0, hx.2.1, le_of_not_ge hy, hx.2.2.2⟩⟩
  have hdisj : Set.Pairwise (s : Set (Box (Fin 2))) (Function.onFun Disjoint Box.Ioo) := by
    intro A hA B hB hne
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> try exact absurd rfl hne
    · exact disjoint_Ioo_of_sep 1 (.inl (by norm_num [B₁, B₂, mkRect2_upper, mkRect2_lower]))
    · exact disjoint_Ioo_of_sep 1 (.inl (by norm_num [B₁, B₃, mkRect2_upper, mkRect2_lower]))
    · exact disjoint_Ioo_of_sep 1 (.inr (by norm_num [B₁, B₂, mkRect2_upper, mkRect2_lower]))
    · exact disjoint_Ioo_of_sep 0 (.inl (by norm_num [B₂, B₃, mkRect2_upper, mkRect2_lower]))
    · exact disjoint_Ioo_of_sep 1 (.inr (by norm_num [B₁, B₃, mkRect2_upper, mkRect2_lower]))
    · exact disjoint_Ioo_of_sep 0 (.inr (by norm_num [B₂, B₃, mkRect2_upper, mkRect2_lower]))
  obtain ⟨π, hboxes, hpart⟩ := prepartitionOfClosedTiling s hcov hdisj
  let p : Box (Fin 2) → ℕ := fun B ↦ if B = B₁ then 1 else 2
  let q : Box (Fin 2) → ℕ := fun B ↦ if B = B₁ then 3 else 1
  have hpq : ∀ B ∈ π.boxes, 0 < p B ∧ 0 < q B := fun B _ ↦ by dsimp [p, q]; split_ifs <;> omega
  have hy : ∃ m n : ℤ, R.lower 1 = (m : ℝ) ∧ R.upper 1 = (n : ℝ) :=
    ⟨0, 3, by simp [R, mkRect2_lower], by simp [R, mkRect2_upper]⟩
  have hcB₁x : halfIntOpenCount (B₁.lower 0) (B₁.upper 0) = 3 :=
    (halfIntOpenCount_Icc (3 / 8) (21 / 8) 0 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hcB₁y : halfIntOpenCount (B₁.lower 1) (B₁.upper 1) = 1 :=
    (halfIntOpenCount_Icc 0 (3 / 4) 0 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hcB₂x : halfIntOpenCount (B₂.lower 0) (B₂.upper 0) = 1 :=
    (halfIntOpenCount_Icc (3 / 8) (3 / 2) 0 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hcB₂y : halfIntOpenCount (B₂.lower 1) (B₂.upper 1) = 2 :=
    (halfIntOpenCount_Icc (3 / 4) 3 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hcB₃x : halfIntOpenCount (B₃.lower 0) (B₃.upper 0) = 1 :=
    (halfIntOpenCount_Icc (3 / 2) (21 / 8) 2 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hcB₃y : halfIntOpenCount (B₃.lower 1) (B₃.upper 1) = 2 := hcB₂y
  have htile : ∀ B ∈ π.boxes, HasAspectRatio B (p B) (q B) ∧
      (Int.fract (B.lower 1) ≠ 1 / 2 ∧ Int.fract (B.upper 1) ≠ 1 / 2) ∧
      (0 < halfIntOpenCount (B.lower 0) (B.upper 0) ∧
        0 < halfIntOpenCount (B.lower 1) (B.upper 1)) ∧
      (q B : ℝ) * (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) =
        (p B : ℝ) * (halfIntOpenCount (B.lower 0) (B.upper 0) : ℝ) := fun B hB ↦ by
    rw [hboxes] at hB; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · refine ⟨?_, ⟨by simp [B₁, mkRect2_lower], ?_⟩, by rw [hcB₁x, hcB₁y]; omega, ?_⟩
      · simp only [p, q, ↓reduceIte]; exact hasAspectRatio_mkRect2 (by norm_num)
      · rw [show B₁.upper 1 = 3 / 4 from rfl]; exact fract_three_quarters_ne_half
      · simp only [p, q, ↓reduceIte, hcB₁x, hcB₁y]; norm_num
    · refine ⟨?_, ⟨?_, by simp [B₂, mkRect2_upper]⟩, by rw [hcB₂x, hcB₂y]; omega, ?_⟩
      · simp only [p, q, hB₁₂.symm, ↓reduceIte]; exact hasAspectRatio_mkRect2 (by norm_num)
      · rw [show B₂.lower 1 = 3 / 4 from rfl]; exact fract_three_quarters_ne_half
      · simp only [p, q, hB₁₂.symm, ↓reduceIte, hcB₂x, hcB₂y]; norm_num
    · refine ⟨?_, ⟨?_, by simp [B₃, mkRect2_upper]⟩, by rw [hcB₃x, hcB₃y]; omega, ?_⟩
      · simp only [p, q, hB₁₃.symm, ↓reduceIte]; exact hasAspectRatio_mkRect2 (by norm_num)
      · rw [show B₃.lower 1 = 3 / 4 from rfl]; exact fract_three_quarters_ne_half
      · simp only [p, q, hB₁₃.symm, ↓reduceIte, hcB₃x, hcB₃y]; norm_num
  have hbad := hthm R π p q hpart hpq (fun B hB ↦ (htile B hB).1) hy
    (fun B hB ↦ (htile B hB).2.1) (fun B hB ↦ (htile B hB).2.2.1)
    (fun B hB ↦ (htile B hB).2.2.2) B₁ (by rw [hboxes]; simp [s])
  rw [hcB₁x] at hbad
  norm_num [B₁, mkRect2_upper, mkRect2_lower] at hbad

/-- Literal negation of the closed-interval interpretation of `Theorem rectangletheorem`
(`main.tex:1105-1118`) when the omitted hypothesis `Int.fract (B.lower 0) ≠ 1 / 2 ∧
Int.fract (B.upper 0) ≠ 1 / 2` is not assumed, witnessed by a `3`-tile partition of
`[-1 / 4, 2] × [0, 3]`. -/
theorem errata_rectangle_theorem_closed_false_without_x_nohalf :
    ¬ (∀ (R : Box (Fin 2)) (π : Prepartition R) (p q : Box (Fin 2) → ℕ),
      π.IsPartition →
      (∀ B ∈ π.boxes, 0 < p B ∧ 0 < q B) →
      (∀ B ∈ π.boxes, HasAspectRatio B (p B) (q B)) →
      (∃ m n : ℤ, R.lower 1 = (m : ℝ) ∧ R.upper 1 = (n : ℝ)) →
      (∀ B ∈ π.boxes, Int.fract (B.lower 1) ≠ 1 / 2 ∧ Int.fract (B.upper 1) ≠ 1 / 2) →
      (∀ B ∈ π.boxes,
        0 < halfIntClosedCount (B.lower 0) (B.upper 0) ∧
        0 < halfIntClosedCount (B.lower 1) (B.upper 1)) →
      (∀ B ∈ π.boxes,
        (q B : ℝ) * (halfIntClosedCount (B.lower 1) (B.upper 1) : ℝ) =
          (p B : ℝ) * (halfIntClosedCount (B.lower 0) (B.upper 0) : ℝ)) →
      ∀ B ∈ π.boxes,
        B.upper 0 - B.lower 0 = (halfIntClosedCount (B.lower 0) (B.upper 0) : ℝ)) := by
  classical
  intro hthm
  let R : Box (Fin 2) := mkRect2 (-1 / 4) 2 0 3 (by norm_num) (by norm_num)
  let C₁ : Box (Fin 2) := mkRect2 (-1 / 4) (1 / 2) 0 (3 / 4) (by norm_num) (by norm_num)
  let C₂ : Box (Fin 2) := mkRect2 (1 / 2) 2 0 (3 / 4) (by norm_num) (by norm_num)
  let C₃ : Box (Fin 2) := mkRect2 (-1 / 4) 2 (3 / 4) 3 (by norm_num) (by norm_num)
  let s : Finset (Box (Fin 2)) := {C₁, C₂, C₃}
  have hC₁₂ : C₁ ≠ C₂ := fun h ↦ by
    have := congr_arg (fun B : Box (Fin 2) ↦ B.lower 0) h; norm_num [C₁, C₂, mkRect2_lower] at this
  have hC₃₂ : C₃ ≠ C₂ := fun h ↦ by
    have := congr_arg (fun B : Box (Fin 2) ↦ B.lower 0) h; norm_num [C₃, C₂, mkRect2_lower] at this
  have hcov : (⋃ B ∈ s, Box.Icc B) = Box.Icc R := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun B hB x hx ↦ ?_) fun x hx ↦ ?_
    · simp only [s, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl <;> rw [mem_Icc_mkRect2_iff] at hx ⊢
      · exact ⟨hx.1, by linarith [hx.2.1], hx.2.2.1, by linarith [hx.2.2.2]⟩
      · exact ⟨by linarith [hx.1], hx.2.1, hx.2.2.1, by linarith [hx.2.2.2]⟩
      · exact ⟨hx.1, hx.2.1, by linarith [hx.2.2.1], hx.2.2.2⟩
    · rw [mem_Icc_mkRect2_iff] at hx
      by_cases hy : x 1 ≤ 3 / 4
      · by_cases hx0 : x 0 ≤ 1 / 2
        · exact Set.mem_iUnion₂.mpr ⟨C₁, by simp [s],
            mem_Icc_mkRect2_iff.mpr ⟨hx.1, hx0, hx.2.2.1, hy⟩⟩
        · exact Set.mem_iUnion₂.mpr ⟨C₂, by simp [s],
            mem_Icc_mkRect2_iff.mpr ⟨le_of_not_ge hx0, hx.2.1, hx.2.2.1, hy⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨C₃, by simp [s],
          mem_Icc_mkRect2_iff.mpr ⟨hx.1, hx.2.1, le_of_not_ge hy, hx.2.2.2⟩⟩
  have hdisj : Set.Pairwise (s : Set (Box (Fin 2))) (Function.onFun Disjoint Box.Ioo) := by
    intro A hA B hB hne
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> try exact absurd rfl hne
    · exact disjoint_Ioo_of_sep 0 (.inl (by norm_num [C₁, C₂, mkRect2_upper, mkRect2_lower]))
    · exact disjoint_Ioo_of_sep 1 (.inl (by norm_num [C₁, C₃, mkRect2_upper, mkRect2_lower]))
    · exact disjoint_Ioo_of_sep 0 (.inr (by norm_num [C₁, C₂, mkRect2_upper, mkRect2_lower]))
    · exact disjoint_Ioo_of_sep 1 (.inl (by norm_num [C₂, C₃, mkRect2_upper, mkRect2_lower]))
    · exact disjoint_Ioo_of_sep 1 (.inr (by norm_num [C₁, C₃, mkRect2_upper, mkRect2_lower]))
    · exact disjoint_Ioo_of_sep 1 (.inr (by norm_num [C₂, C₃, mkRect2_upper, mkRect2_lower]))
  obtain ⟨π, hboxes, hpart⟩ := prepartitionOfClosedTiling s hcov hdisj
  let p : Box (Fin 2) → ℕ := fun _ ↦ 1
  let q : Box (Fin 2) → ℕ := fun B ↦ if B = C₂ then 2 else 1
  have hpq : ∀ B ∈ π.boxes, 0 < p B ∧ 0 < q B := fun B _ ↦ by dsimp [p, q]; split_ifs <;> omega
  have hy : ∃ m n : ℤ, R.lower 1 = (m : ℝ) ∧ R.upper 1 = (n : ℝ) :=
    ⟨0, 3, by simp [R, mkRect2_lower], by simp [R, mkRect2_upper]⟩
  have hcC₁x : halfIntClosedCount (C₁.lower 0) (C₁.upper 0) = 1 :=
    (halfIntClosedCount_Icc (-1 / 4) (1 / 2) 0 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hcC₁y : halfIntClosedCount (C₁.lower 1) (C₁.upper 1) = 1 :=
    (halfIntClosedCount_Icc 0 (3 / 4) 0 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hcC₂x : halfIntClosedCount (C₂.lower 0) (C₂.upper 0) = 2 :=
    (halfIntClosedCount_Icc (1 / 2) 2 0 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hcC₂y : halfIntClosedCount (C₂.lower 1) (C₂.upper 1) = 1 := hcC₁y
  have hcC₃x : halfIntClosedCount (C₃.lower 0) (C₃.upper 0) = 2 :=
    (halfIntClosedCount_Icc (-1 / 4) 2 0 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hcC₃y : halfIntClosedCount (C₃.lower 1) (C₃.upper 1) = 2 :=
    (halfIntClosedCount_Icc (3 / 4) 3 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have htile : ∀ B ∈ π.boxes, HasAspectRatio B (p B) (q B) ∧
      (Int.fract (B.lower 1) ≠ 1 / 2 ∧ Int.fract (B.upper 1) ≠ 1 / 2) ∧
      (0 < halfIntClosedCount (B.lower 0) (B.upper 0) ∧
        0 < halfIntClosedCount (B.lower 1) (B.upper 1)) ∧
      (q B : ℝ) * (halfIntClosedCount (B.lower 1) (B.upper 1) : ℝ) =
        (p B : ℝ) * (halfIntClosedCount (B.lower 0) (B.upper 0) : ℝ) := fun B hB ↦ by
    rw [hboxes] at hB; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · refine ⟨?_, ⟨by simp [C₁, mkRect2_lower], ?_⟩, by rw [hcC₁x, hcC₁y]; omega, ?_⟩
      · simp only [p, q, hC₁₂, ↓reduceIte]; exact hasAspectRatio_mkRect2 (by norm_num)
      · rw [show C₁.upper 1 = 3 / 4 from rfl]; exact fract_three_quarters_ne_half
      · simp only [p, q, hC₁₂, ↓reduceIte, hcC₁x, hcC₁y]
    · refine ⟨?_, ⟨by simp [C₂, mkRect2_lower], ?_⟩, by rw [hcC₂x, hcC₂y]; omega, ?_⟩
      · simp only [p, q, ↓reduceIte]; exact hasAspectRatio_mkRect2 (by norm_num)
      · rw [show C₂.upper 1 = 3 / 4 from rfl]; exact fract_three_quarters_ne_half
      · simp only [p, q, ↓reduceIte, hcC₂x, hcC₂y]; norm_num
    · refine ⟨?_, ⟨?_, by simp [C₃, mkRect2_upper]⟩, by rw [hcC₃x, hcC₃y]; omega, ?_⟩
      · simp only [p, q, hC₃₂, ↓reduceIte]; exact hasAspectRatio_mkRect2 (by norm_num)
      · rw [show C₃.lower 1 = 3 / 4 from rfl]; exact fract_three_quarters_ne_half
      · simp only [p, q, hC₃₂, ↓reduceIte, hcC₃x, hcC₃y]
  have hbad := hthm R π p q hpart hpq (fun B hB ↦ (htile B hB).1) hy
    (fun B hB ↦ (htile B hB).2.1) (fun B hB ↦ (htile B hB).2.2.1)
    (fun B hB ↦ (htile B hB).2.2.2) C₁ (by rw [hboxes]; simp [s])
  rw [hcC₁x] at hbad
  norm_num [C₁, mkRect2_upper, mkRect2_lower] at hbad

/-! ### Counterexample 3: Triangle Corollary Without Boundary Integrality (`Corollary
triangcorollary`) -/

/-- Non-trivial `4`-tile counterexample to the literal statement of `Corollary triangcorollary`
(`main.tex:1478-1488`) without boundary integrality: `T(0, 0, 1 / 5)` is tiled by
`{T(0, 0, 1 / 10), T(1 / 10, 0, 1 / 10), T(0, 1 / 10, 1 / 10), T(1 / 10, 1 / 10, -1 / 10)}`,
whose vertex `Ψ`-coordinates are within `< 1 / 4` of an integer, yet none has integer side. -/
theorem errata_triangle_corollary_four_tile_counterexample :
    let T₀ : ObliqueTriangle := ⟨0, 0, 1 / 5, by norm_num⟩
    ∃ tiles : Finset ObliqueTriangle,
      IsEquilateralTiling T₀.toSet tiles ∧
      tiles.card = 4 ∧
      (∀ T ∈ tiles,
        Real.distToInt T.x < 1 / 4 ∧ Real.distToInt (T.x + T.side) < 1 / 4 ∧
        Real.distToInt T.y < 1 / 4 ∧ Real.distToInt (T.y + T.side) < 1 / 4) ∧
      (∀ T ∈ tiles, ∀ k : ℕ, |T.side| ≠ (k : ℝ)) := by
  classical
  dsimp only
  let T₀ : ObliqueTriangle := ⟨0, 0, 1 / 5, by norm_num⟩
  let T₁ : ObliqueTriangle := ⟨0, 0, 1 / 10, by norm_num⟩
  let T₂ : ObliqueTriangle := ⟨1 / 10, 0, 1 / 10, by norm_num⟩
  let T₃ : ObliqueTriangle := ⟨0, 1 / 10, 1 / 10, by norm_num⟩
  let T₄ : ObliqueTriangle := ⟨1 / 10, 1 / 10, -1 / 10, by norm_num⟩
  have hT₀ : (0 : ℝ) < T₀.side := by norm_num [T₀]
  have hT₁ : (0 : ℝ) < T₁.side := by norm_num [T₁]
  have hT₂ : (0 : ℝ) < T₂.side := by norm_num [T₂]
  have hT₃ : (0 : ℝ) < T₃.side := by norm_num [T₃]
  have hT₄ : T₄.side < 0 := by norm_num [T₄]
  let tiles : Finset ObliqueTriangle := {T₁, T₂, T₃, T₄}
  have hcard : tiles.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ObliqueTriangle.ext_iff, T₃, T₄]
    · simp [ObliqueTriangle.ext_iff, T₂, T₃, T₄]
    · simp [ObliqueTriangle.ext_iff, T₁, T₂, T₃, T₄]
  have hcov : (⋃ T ∈ tiles, T.toSet) = T₀.toSet := by
    ext v
    simp only [Set.mem_iUnion, ObliqueTriangle.mem_toSet_iff, tiles, Finset.mem_insert,
      Finset.mem_singleton, exists_prop]
    set p := obliqueEquiv.symm v
    rw [mem_tri_pos hT₀]
    constructor
    · rintro ⟨T, rfl | rfl | rfl | rfl, hp⟩
      all_goals
        first | rw [mem_tri_pos hT₁] at hp | rw [mem_tri_pos hT₂] at hp |
          rw [mem_tri_pos hT₃] at hp | rw [mem_tri_neg hT₄] at hp
        dsimp [T₀, T₁, T₂, T₃, T₄] at hp ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
    · intro ⟨h1, h2, h3⟩
      dsimp [T₀] at h1 h2 h3
      by_cases hs : p.1 + p.2 ≤ 1 / 10
      · exact ⟨T₁, .inl rfl, (mem_tri_pos hT₁).mpr ⟨h1, h2, by dsimp [T₁]; linarith⟩⟩
      · by_cases hu : 1 / 10 ≤ p.1
        · exact ⟨T₂, .inr (.inl rfl), (mem_tri_pos hT₂).mpr ⟨hu, h2, by dsimp [T₂]; linarith⟩⟩
        · by_cases hv : 1 / 10 ≤ p.2
          · exact ⟨T₃, .inr (.inr (.inl rfl)),
              (mem_tri_pos hT₃).mpr ⟨h1, hv, by dsimp [T₃]; linarith⟩⟩
          · exact ⟨T₄, .inr (.inr (.inr rfl)), (mem_tri_neg hT₄).mpr
              ⟨le_of_not_ge hu, le_of_not_ge hv, by dsimp [T₄]; linarith⟩⟩
  have hdisj : Set.Pairwise (tiles : Set ObliqueTriangle)
      (Function.onFun Disjoint ObliqueTriangle.interiorSet) := by
    intro A hA B hB hne
    rw [Function.onFun, Set.disjoint_left]
    intro v hvA hvB
    rw [ObliqueTriangle.mem_interiorSet_iff] at hvA hvB
    simp only [tiles, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
      try exact absurd rfl hne
    all_goals
      first | rw [mem_itri_pos hT₁] at hvA | rw [mem_itri_pos hT₂] at hvA |
        rw [mem_itri_pos hT₃] at hvA | rw [mem_itri_neg hT₄] at hvA
      first | rw [mem_itri_pos hT₁] at hvB | rw [mem_itri_pos hT₂] at hvB |
        rw [mem_itri_pos hT₃] at hvB | rw [mem_itri_neg hT₄] at hvB
      dsimp [T₁, T₂, T₃, T₄] at hvA hvB; linarith
  refine ⟨tiles, (isEquilateralTiling_def _ _).mpr ⟨hcov, hdisj⟩, hcard, ?_, ?_⟩
  · intro T hT
    simp only [tiles, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;>
      exact ⟨distToInt_lt_quarter_of_nonneg (by norm_num) (by norm_num),
        distToInt_lt_quarter_of_nonneg (by norm_num) (by norm_num),
        distToInt_lt_quarter_of_nonneg (by norm_num) (by norm_num),
        distToInt_lt_quarter_of_nonneg (by norm_num) (by norm_num)⟩
  · intro T hT k
    simp only [tiles, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;>
      exact ne_natCast_of_pos_lt_one (by norm_num) (by norm_num [T₁, T₂, T₃, T₄]) k

/-- One-tile counterexample to the literal statement of `Corollary triangcorollary`
(`main.tex:1478-1488`) without boundary integrality: `T(0, 0, 1 / 8)` tiled by itself. -/
theorem errata_triangle_corollary_one_tile_counterexample :
    let T₀ : ObliqueTriangle := ⟨0, 0, 1 / 8, by norm_num⟩
    IsEquilateralTiling T₀.toSet {T₀} ∧
      (Real.distToInt T₀.x < 1 / 4 ∧ Real.distToInt (T₀.x + T₀.side) < 1 / 4 ∧
        Real.distToInt T₀.y < 1 / 4 ∧ Real.distToInt (T₀.y + T₀.side) < 1 / 4) ∧
      (∀ k : ℕ, |T₀.side| ≠ (k : ℝ)) := by
  dsimp only
  let T₀ : ObliqueTriangle := ⟨0, 0, 1 / 8, by norm_num⟩
  refine ⟨(isEquilateralTiling_def _ _).mpr ⟨by simp, by simp⟩,
    ⟨distToInt_lt_quarter_of_nonneg (by norm_num) (by norm_num),
      distToInt_lt_quarter_of_nonneg (by norm_num) (by norm_num),
      distToInt_lt_quarter_of_nonneg (by norm_num) (by norm_num),
      distToInt_lt_quarter_of_nonneg (by norm_num) (by norm_num)⟩,
    fun k ↦ ne_natCast_of_pos_lt_one (by norm_num) (by norm_num [T₀]) k⟩

/-- Literal negation of `Corollary triangcorollary` (`main.tex:1478-1488`) when the omitted
boundary-integrality hypothesis is not assumed, proved directly from
`errata_triangle_corollary_four_tile_counterexample`. -/
theorem errata_triangle_corollary_false_without_int_y :
    ¬ (∀ (T₀ : ObliqueTriangle) (tiles : Finset ObliqueTriangle),
      IsEquilateralTiling T₀.toSet tiles →
      (∀ T ∈ tiles,
        Real.distToInt T.x < 1 / 4 ∧ Real.distToInt (T.x + T.side) < 1 / 4 ∧
        Real.distToInt T.y < 1 / 4 ∧ Real.distToInt (T.y + T.side) < 1 / 4) →
      ∀ T ∈ tiles, ∃ k : ℕ, |T.side| = (k : ℝ)) := by
  intro hcor
  obtain ⟨tiles, htil, hcard, hdist, hnot⟩ := errata_triangle_corollary_four_tile_counterexample
  obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < tiles.card)
  obtain ⟨k, hk⟩ := hcor ⟨0, 0, 1 / 5, by norm_num⟩ tiles htil hdist T hT
  exact hnot T hT k hk

end

end Papers.arxiv_2201_11545

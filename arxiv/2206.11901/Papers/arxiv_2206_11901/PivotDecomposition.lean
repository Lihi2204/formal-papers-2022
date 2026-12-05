module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shoan, "Enumeration of Tableaux of
   Unusual Shapes", arXiv:2206.11901, https://arxiv.org/abs/2206.11901. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11901.Defs

/-!
# Pivot-Cell Decomposition for Rectangular Battery Shapes

Formalizes the unified pivot-cell decomposition of standard Young tableaux on rectangular battery
shapes `[(m^n), a, k]` (`k = p + 1`, `p < m`, `1 ≤ n`, `1 ≤ a`) used in Sections 4 and 5
(`k = 2, 3, 4, 5, 6`) of Amir Shoan, *Enumeration of Tableaux of Unusual Shapes*
(`arXiv:2206.11901`), under standard Lean axioms.

## Main declarations

- `IsBulletCols`, `bulletColsFinset`, `bulletDiagram`, `circleDiagram`, `card_bulletDiagram`,
  `card_circleDiagram`, `rowLen_transpose_bulletDiagram`, `rowLen_transpose_circleDiagram`,
  `rot_mem_circleDiagram_iff`.
- `batterySYTPivotEquiv`, `rectBatteryCount_eq_sum_subtype`, `rectBatteryCount_eq_sum_bulletCols`.

## Source correspondence

- `main.tex:1064-1190` (Section 4, `k = 2`), `main.tex:1942-2042` (Section 5, `k = 3`), and the
  general pivot/bullet/circle decomposition used for `k = 2, 3, 4, 5, 6`.
-/

public section

namespace Papers.arxiv_2206_11901

open Finset Nat
open YoungDiagram (rectangle mem_rectangle_iff card_rectangle)

/-! ### 1. Bullet and Circle Young Diagrams -/

section BulletCircle

/-- A weakly decreasing profile `c : Fin p → ℕ` bounded by `n` in the first `p` columns. -/
def IsBulletCols (n p : ℕ) (c : Fin p → ℕ) : Prop := Antitone c ∧ ∀ i : Fin p, c i ≤ n

/-- Definitional unfolding of `IsBulletCols`. -/
theorem isBulletCols_def (n p : ℕ) (c : Fin p → ℕ) :
    IsBulletCols n p c = (Antitone c ∧ ∀ i : Fin p, c i ≤ n) := by rfl

/-- Characterization of `IsBulletCols`. -/
@[simp, grind =]
theorem isBulletCols_iff (n p : ℕ) (c : Fin p → ℕ) :
    IsBulletCols n p c ↔ Antitone c ∧ ∀ i : Fin p, c i ≤ n := by rfl

/-- A bullet column-height profile is antitone (weakly decreasing). -/
theorem IsBulletCols.antitone {n p : ℕ} {c : Fin p → ℕ} (hc : IsBulletCols n p c) :
    Antitone c := hc.1

/-- Every column height in a bullet profile is bounded by `n`. -/
theorem IsBulletCols.le {n p : ℕ} {c : Fin p → ℕ} (hc : IsBulletCols n p c) (i : Fin p) :
    c i ≤ n := hc.2 i

/-- The total number of bullet cells in `c` is at most `p * n`. -/
theorem IsBulletCols.sum_le {n p : ℕ} {c : Fin p → ℕ} (hc : IsBulletCols n p c) :
    ∑ i : Fin p, c i ≤ p * n :=
  (Finset.sum_le_sum fun i _ ↦ hc.2 i).trans_eq (by simp)

/-- The finite set of all bullet column-height profiles `c : Fin p → ℕ` bounded by `n`. -/
def bulletColsFinset (n p : ℕ) : Finset (Fin p → ℕ) :=
  ((Finset.univ : Finset (Fin p → Fin (n + 1))).filter
    fun f ↦ ∀ a b : Fin p, a ≤ b → (f b : ℕ) ≤ (f a : ℕ)).map
    ⟨fun f i ↦ (f i : ℕ), fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)⟩

/-- Membership in `bulletColsFinset n p` is equivalent to `IsBulletCols n p`. -/
@[simp, grind =]
theorem mem_bulletColsFinset {n p : ℕ} {c : Fin p → ℕ} :
    c ∈ bulletColsFinset n p ↔ IsBulletCols n p c := by
  simp only [bulletColsFinset, mem_map, mem_filter, mem_univ, true_and, isBulletCols_iff]
  refine ⟨fun ⟨f, hf, h⟩ ↦ h ▸ ⟨fun a b hab ↦ hf a b hab, fun i ↦ Nat.le_of_lt_succ (f i).2⟩,
    fun ⟨ha, hl⟩ ↦ ⟨fun i ↦ ⟨c i, Nat.lt_succ_of_le (hl i)⟩, fun _ _ hab ↦ ha hab, rfl⟩⟩

/-- Bullet column-height profiles form a finite subtype. -/
instance instFintypeIsBulletCols (n p : ℕ) : Fintype {c : Fin p → ℕ // IsBulletCols n p c} :=
  Fintype.subtype (bulletColsFinset n p) fun _ ↦ mem_bulletColsFinset

/-- The **bullet Young diagram** associated to `c`, with cells `(i, j)` (`j < p`, `i < c j`). -/
def bulletDiagram {n p : ℕ} (c : Fin p → ℕ) (hc : IsBulletCols n p c) : YoungDiagram where
  cells := Finset.univ.biUnion fun j : Fin p ↦ Finset.range (c j) ×ˢ {j.1}
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem; obtain ⟨hi, hj⟩ := Prod.le_def.mp hle
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Finset.coe_product, Finset.coe_range, Finset.coe_singleton, Set.mem_iUnion, Set.mem_prod,
      Set.mem_Iio, Set.mem_singleton_iff] at hmem ⊢
    obtain ⟨k, hik, hjk⟩ := hmem
    exact ⟨⟨j₁, lt_of_le_of_lt hj (hjk ▸ k.2)⟩, lt_of_lt_of_le (lt_of_le_of_lt hi hik)
      (hc.1 (Fin.le_def.mpr (by simpa [hjk] using hj))), rfl⟩

/-- Membership characterization for `bulletDiagram`. -/
@[simp, grind =]
theorem mem_bulletDiagram_iff {n p : ℕ} {c : Fin p → ℕ} {hc : IsBulletCols n p c}
    {x : ℕ × ℕ} : x ∈ bulletDiagram c hc ↔ ∃ h : x.2 < p, x.1 < c ⟨x.2, h⟩ := by
  change x ∈ Finset.univ.biUnion (fun j : Fin p ↦ Finset.range (c j) ×ˢ {j.1}) ↔ _
  simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_range, mem_singleton]
  refine ⟨fun ⟨j, hi, hj⟩ ↦ ⟨hj ▸ j.2, ?_⟩, fun ⟨h, hi⟩ ↦ ⟨⟨x.2, h⟩, hi, rfl⟩⟩
  rw [(Fin.ext hj : (⟨x.2, hj ▸ j.2⟩ : Fin p) = j).symm] at hi; exact hi

/-- When `p ≤ m`, `bulletDiagram c hc` is contained in `YoungDiagram.rectangle n m`. -/
theorem bulletDiagram_le_rectangle {m n p : ℕ} {c : Fin p → ℕ} (hc : IsBulletCols n p c)
    (hp : p ≤ m) : bulletDiagram c hc ≤ rectangle n m := fun _ hx ↦
  let ⟨h, hi⟩ := mem_bulletDiagram_iff.mp hx
  mem_rectangle_iff.mpr ⟨lt_of_lt_of_le hi (hc.2 _), lt_of_lt_of_le h hp⟩

/-- The cardinality of `bulletDiagram c hc` equals `∑ j : Fin p, c j`. -/
@[simp, grind =]
theorem card_bulletDiagram {n p : ℕ} (c : Fin p → ℕ) (hc : IsBulletCols n p c) :
    (bulletDiagram c hc).card = ∑ j : Fin p, c j := by
  change (Finset.univ.biUnion fun j : Fin p ↦ Finset.range (c j) ×ˢ {j.1}).card = _
  rw [Finset.card_biUnion]; · simp
  intro _ _ _ _ hne; simp only [Function.onFun, Finset.disjoint_left, mem_product, mem_range,
    mem_singleton]; intro _ h₁ h₂; exact hne (Fin.ext (h₁.2.symm.trans h₂.2))

/-- Row `j` of `(bulletDiagram c hc).transpose` has length `c j` for `j < p` and `0` otherwise. -/
theorem rowLen_transpose_bulletDiagram {n p : ℕ} (c : Fin p → ℕ) (hc : IsBulletCols n p c)
    (j : ℕ) : (bulletDiagram c hc).transpose.rowLen j = if h : j < p then c ⟨j, h⟩ else 0 := by
  rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen, Nat.find_eq_iff]; split_ifs with hj
  · exact ⟨fun h ↦ lt_irrefl _ (mem_bulletDiagram_iff.mp ((YoungDiagram.mem_cells _).mp h)).2,
      fun _ hi ↦ not_not.mpr ((YoungDiagram.mem_cells _).mpr (mem_bulletDiagram_iff.mpr ⟨hj, hi⟩))⟩
  · exact ⟨fun h ↦ hj (mem_bulletDiagram_iff.mp ((YoungDiagram.mem_cells _).mp h)).1,
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- The transpose of `bulletDiagram c hc` has at most `p` rows. -/
theorem colLen_zero_transpose_bulletDiagram_le {n p : ℕ} (c : Fin p → ℕ)
    (hc : IsBulletCols n p c) : (bulletDiagram c hc).transpose.colLen 0 ≤ p := by
  rw [YoungDiagram.colLen_transpose]; by_contra hlt
  exact lt_irrefl p (mem_bulletDiagram_iff.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega) : (0, p) ∈ bulletDiagram c hc)).1

/-- The **circle Young diagram** associated to `c` inside `(m^n)`: the $180^\circ$ rotation of
`(rectangle n m) \ bulletDiagram c hc`. -/
def circleDiagram (m n : ℕ) {p : ℕ} (c : Fin p → ℕ) (hc : IsBulletCols n p c) : YoungDiagram where
  cells := (Finset.range n ×ˢ Finset.range m).filter
    fun x ↦ ∀ h : m - 1 - x.2 < p, c ⟨m - 1 - x.2, h⟩ ≤ n - 1 - x.1
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem; obtain ⟨hi, hj⟩ := Prod.le_def.mp hle
    simp only [Finset.mem_coe, mem_filter, mem_product, mem_range] at hmem ⊢
    exact ⟨⟨lt_of_le_of_lt hi hmem.1.1, lt_of_le_of_lt hj hmem.1.2⟩, fun h₁ ↦ le_trans
      (hc.1 (Fin.le_def.mpr (by dsimp; omega)))
      (le_trans (hmem.2 (lt_of_le_of_lt (by omega) h₁)) (by omega))⟩

/-- Membership characterization for `circleDiagram`. -/
@[simp, grind =]
theorem mem_circleDiagram_iff {m n p : ℕ} {c : Fin p → ℕ} {hc : IsBulletCols n p c}
    {x : ℕ × ℕ} : x ∈ circleDiagram m n c hc ↔
      x.1 < n ∧ x.2 < m ∧ ∀ h : m - 1 - x.2 < p, c ⟨m - 1 - x.2, h⟩ ≤ n - 1 - x.1 := by
  change x ∈ (Finset.range n ×ˢ Finset.range m).filter _ ↔ _
  simp only [mem_filter, mem_product, mem_range, and_assoc]

/-- `circleDiagram m n c hc` is contained in `YoungDiagram.rectangle n m`. -/
theorem circleDiagram_le_rectangle (m n : ℕ) {p : ℕ} (c : Fin p → ℕ) (hc : IsBulletCols n p c) :
    circleDiagram m n c hc ≤ rectangle n m := fun _ hx ↦
  let ⟨h1, h2, _⟩ := mem_circleDiagram_iff.mp hx; mem_rectangle_iff.mpr ⟨h1, h2⟩

/-- A rotated cell `(n - 1 - i, m - 1 - j)` lies in `circleDiagram m n c hc` iff `(i, j)` does
not lie in `bulletDiagram c hc` (for `i < n` and `j < m`). -/
theorem rot_mem_circleDiagram_iff {m n p : ℕ} {c : Fin p → ℕ} {hc : IsBulletCols n p c}
    {i j : ℕ} (hi : i < n) (hj : j < m) :
    (n - 1 - i, m - 1 - j) ∈ circleDiagram m n c hc ↔ (i, j) ∉ bulletDiagram c hc := by
  rw [mem_circleDiagram_iff, mem_bulletDiagram_iff]; dsimp only
  have hm : m - 1 - (m - 1 - j) = j := by omega
  rw [show n - 1 - (n - 1 - i) = i by omega]
  refine ⟨fun ⟨_, _, hcnd⟩ ⟨h, _⟩ ↦ ?_, fun hnot ↦ ⟨by omega, by omega, fun h ↦ ?_⟩⟩
  · have hle := hcnd (hm.symm ▸ h)
    rw [(Fin.ext hm : (⟨m - 1 - (m - 1 - j), hm.symm ▸ h⟩ : Fin p) = ⟨j, h⟩)] at hle; omega
  · rw [(Fin.ext hm : (⟨m - 1 - (m - 1 - j), h⟩ : Fin p) = ⟨j, hm ▸ h⟩)]
    by_contra; exact hnot ⟨hm ▸ h, by omega⟩

/-- When `p ≤ m`, the cardinality of `circleDiagram m n c hc` is `m * n - ∑ j : Fin p, c j`. -/
@[simp, grind =]
theorem card_circleDiagram (m n : ℕ) {p : ℕ} (hp : p ≤ m) (c : Fin p → ℕ)
    (hc : IsBulletCols n p c) : (circleDiagram m n c hc).card = m * n - ∑ j : Fin p, c j := by
  have hbij : (circleDiagram m n c hc).card =
      ((rectangle n m).cells \ (bulletDiagram c hc).cells).card :=
    Finset.card_bij (fun x _ ↦ (n - 1 - x.1, m - 1 - x.2))
      (fun ⟨i, j⟩ hx ↦ by
        rw [YoungDiagram.mem_cells, mem_circleDiagram_iff] at hx
        rw [mem_sdiff, YoungDiagram.mem_cells, mem_rectangle_iff,
          YoungDiagram.mem_cells, mem_bulletDiagram_iff]; dsimp only at hx ⊢
        exact ⟨⟨by omega, by omega⟩, fun ⟨h, _⟩ ↦ by have := hx.2.2 h; omega⟩)
      (fun ⟨_, _⟩ hx₁ ⟨_, _⟩ hx₂ heq ↦ by
        rw [YoungDiagram.mem_cells, mem_circleDiagram_iff] at hx₁ hx₂
        obtain ⟨_, _⟩ := Prod.mk.inj heq; exact Prod.ext (by omega) (by omega))
      (fun ⟨_, _⟩ hy ↦ by
        rw [mem_sdiff, YoungDiagram.mem_cells, mem_rectangle_iff, YoungDiagram.mem_cells] at hy
        exact ⟨_, (rot_mem_circleDiagram_iff hy.1.1 hy.1.2).mpr hy.2,
          Prod.ext (by omega) (by omega)⟩)
  rw [hbij, Finset.card_sdiff_of_subset
    (YoungDiagram.cells_subset_iff.mpr (bulletDiagram_le_rectangle hc hp))]
  change (rectangle n m).card - (bulletDiagram c hc).card = _
  rw [card_rectangle, card_bulletDiagram, mul_comm n m]

/-- Row `j` of `(circleDiagram m n c hc).transpose` has length `n - c ⟨m - 1 - j, h⟩` when
`j < m` and `m - 1 - j < p`, `n` when `j < m` and `p ≤ m - 1 - j`, and `0` when `m ≤ j`. -/
theorem rowLen_transpose_circleDiagram (m n : ℕ) {p : ℕ} (c : Fin p → ℕ)
    (hc : IsBulletCols n p c) (j : ℕ) :
    (circleDiagram m n c hc).transpose.rowLen j =
      if j < m then if h : m - 1 - j < p then n - c ⟨m - 1 - j, h⟩ else n else 0 := by
  rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen, Nat.find_eq_iff]; split_ifs with hjm hjp
  · have hle : c ⟨m - 1 - j, hjp⟩ ≤ n := hc.2 _
    refine ⟨fun h ↦ by
        have hm := mem_circleDiagram_iff.mp ((YoungDiagram.mem_cells _).mp h)
        dsimp only at hm; have := hm.2.2 hjp; omega,
      fun _ hi ↦ not_not.mpr ((YoungDiagram.mem_cells _).mpr (mem_circleDiagram_iff.mpr ⟨by omega,
        hjm, fun h' ↦ by rw [(rfl : (⟨m - 1 - j, h'⟩ : Fin p) = ⟨m - 1 - j, hjp⟩)]; omega⟩))⟩
  · exact ⟨fun h ↦ lt_irrefl n (mem_circleDiagram_iff.mp ((YoungDiagram.mem_cells _).mp h)).1,
      fun _ hi ↦ not_not.mpr ((YoungDiagram.mem_cells _).mpr
        (mem_circleDiagram_iff.mpr ⟨hi, hjm, fun h' ↦ absurd h' hjp⟩))⟩
  · exact ⟨fun h ↦ hjm (mem_circleDiagram_iff.mp ((YoungDiagram.mem_cells _).mp h)).2.1,
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- The transpose of `circleDiagram m n c hc` has at most `m` rows. -/
theorem colLen_zero_transpose_circleDiagram_le (m n : ℕ) {p : ℕ} (c : Fin p → ℕ)
    (hc : IsBulletCols n p c) : (circleDiagram m n c hc).transpose.colLen 0 ≤ m := by
  rw [YoungDiagram.colLen_transpose]; by_contra hlt
  exact lt_irrefl m (mem_circleDiagram_iff.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega) : (0, m) ∈ circleDiagram m n c hc)).2.1

end BulletCircle

/-! ### 2. Unified Pivot-Cell Decomposition Bijection -/

section PivotBijection

private abbrev BatCell (m n a p : ℕ) := ↥(batteryCells (rectangle n m) a (p + 1))

private lemma mem_battery_pivot {m n a p : ℕ} (ha : 1 ≤ a) :
    (a - 1, p) ∈ batteryCells (rectangle n m) a (p + 1) :=
  mem_batteryCells_iff.mpr (Or.inl ⟨by omega, by simp⟩)

private lemma mem_battery_stem {m n a p : ℕ} (i : Fin (a - 1)) :
    (i.1, p) ∈ batteryCells (rectangle n m) a (p + 1) :=
  mem_batteryCells_iff.mpr (Or.inl ⟨by omega, by simp⟩)

private lemma mem_battery_rect {m n a p r j : ℕ} (hr : r < n) (hj : j < m) :
    (r + a, j) ∈ batteryCells (rectangle n m) a (p + 1) :=
  mem_batteryCells_iff.mpr
    (Or.inr ⟨Nat.le_add_left a r, by rw [Nat.add_sub_cancel]; exact mem_rectangle_iff.mpr ⟨hr, hj⟩⟩)

private lemma battery_rect_bounds {m n a p : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ batteryCells (rectangle n m) a (p + 1)) (hxa : a ≤ x.1) : x.1 - a < n ∧ x.2 < m := by
  rcases mem_batteryCells_iff.mp hx with ⟨hlt, _⟩ | ⟨_, hr⟩
  · exact absurd hlt (not_lt_of_ge hxa)
  · exact mem_rectangle_iff.mp hr

private lemma battery_stem_col {m n a p : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ batteryCells (rectangle n m) a (p + 1)) (hxa : x.1 < a) : x.2 = p := by
  rcases mem_batteryCells_iff.mp hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma batterySYT_lt {m n a p : ℕ} (T : BatterySYT (rectangle n m) a (p + 1))
    (x : BatCell m n a p) : (T x).1 < n * m + a := by
  rw [← card_rectangle n m, ← card_batteryCells (rectangle n m) a (p + 1)]; exact (T x).2

private lemma sum_bullet_le {m n p : ℕ} (hp : p ≤ m) {c : Fin p → ℕ} (hc : IsBulletCols n p c) :
    ∑ j, c j ≤ n * m :=
  (hc.sum_le.trans (Nat.mul_le_mul_right n hp)).trans_eq (Nat.mul_comm m n)

private lemma card_filter_fin_lt {n k : ℕ} (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (·.1 < k)).card = k := by
  have himg : ((Finset.univ : Finset (Fin n)).filter (·.1 < k)).image Fin.val = range k := by
    ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨_, hr, he⟩ ↦ he ▸ hr, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hk⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma filter_fin_eq_Iio_card (n : ℕ) (P : Fin n → Prop) [DecidablePred P]
    (hdown : ∀ r₁ r₂ : Fin n, r₁ ≤ r₂ → P r₂ → P r₁) (r : Fin n) :
    P r ↔ r.1 < ((Finset.univ : Finset (Fin n)).filter P).card := by
  classical
  let S := (Finset.univ : Finset (Fin n)).filter P; change P r ↔ r.1 < S.card
  refine ⟨fun hr ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : (Finset.univ : Finset (Fin n)).filter (·.1 < r.1 + 1) ⊆ S := fun x hx ↦
      mem_filter.mpr ⟨mem_univ _, hdown x r (Fin.le_def.mpr (by
        have := (mem_filter.mp hx).2; omega)) hr⟩
    have hcard := Finset.card_le_card hsub; rw [card_filter_fin_lt r.2] at hcard; omega
  · by_contra hnr
    have himg : S.image Fin.val ⊆ Finset.range r.1 := fun k hk ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hk; rw [mem_range]; by_contra hge
      exact hnr (hdown r x (Fin.le_def.mpr (by omega)) (mem_filter.mp hx).2)
    have hcard := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hcard; omega

section PivotFwd

variable {m n a p : ℕ} (hp : p < m) (ha : 1 ≤ a) (T : BatterySYT (rectangle n m) a (p + 1))

private def pivotCols (j : Fin p) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun r ↦
    T ⟨(r.1 + a, j.1), mem_battery_rect r.2 (lt_trans j.2 hp)⟩ <
      T ⟨(a - 1, p), mem_battery_pivot ha⟩).card

private lemma pivotCols_spec (j : Fin p) (r : Fin n) :
    T ⟨(r.1 + a, j.1), mem_battery_rect r.2 (lt_trans j.2 hp)⟩ <
      T ⟨(a - 1, p), mem_battery_pivot ha⟩ ↔ r.1 < pivotCols hp ha T j := by
  refine filter_fin_eq_Iio_card n (fun r : Fin n ↦
    T ⟨(r.1 + a, j.1), mem_battery_rect r.2 (lt_trans j.2 hp)⟩ <
      T ⟨(a - 1, p), mem_battery_pivot ha⟩) (fun r₁ r₂ hr hlt ↦ ?_) r
  rcases eq_or_lt_of_le hr with rfl | _; · exact hlt
  exact lt_trans (T.col_strict (c₁ := ⟨(r₁.1 + a, j.1), mem_battery_rect r₁.2 (lt_trans j.2 hp)⟩)
    (c₂ := ⟨(r₂.1 + a, j.1), mem_battery_rect r₂.2 (lt_trans j.2 hp)⟩) rfl (by dsimp; omega)) hlt

private lemma isBulletCols_pivotCols : IsBulletCols n p (pivotCols hp ha T) := by
  refine ⟨fun j₁ j₂ hj ↦ ?_, fun _ ↦
    by simpa [pivotCols] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _⟩
  by_contra hlt; push Not at hlt
  have hle : pivotCols hp ha T j₂ ≤ n :=
    by simpa [pivotCols] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  let r : Fin n := ⟨pivotCols hp ha T j₁, by omega⟩
  have h12 : T ⟨(r.1 + a, j₁.1), mem_battery_rect r.2 (lt_trans j₁.2 hp)⟩ ≤
      T ⟨(r.1 + a, j₂.1), mem_battery_rect r.2 (lt_trans j₂.2 hp)⟩ := by
    rcases eq_or_lt_of_le (Fin.le_def.mp hj) with heq | hltj
    · simp [Fin.ext heq]
    · exact le_of_lt (T.row_strict rfl hltj)
  exact lt_irrefl r.1 ((pivotCols_spec hp ha T j₁ r).mp
    (lt_of_le_of_lt h12 ((pivotCols_spec hp ha T j₂ r).mpr hlt)))

private lemma nonbullet_gt_pivot {r j : ℕ} (hr : r < n) (hj : j < m)
    (hnb : (r, j) ∉ bulletDiagram (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T)) :
    T ⟨(a - 1, p), mem_battery_pivot ha⟩ < T ⟨(r + a, j), mem_battery_rect hr hj⟩ := by
  by_cases hjp : j < p
  · have hnot : ¬ T ⟨(r + a, j), mem_battery_rect hr hj⟩ <
        T ⟨(a - 1, p), mem_battery_pivot ha⟩ := fun hlt ↦
      hnb (mem_bulletDiagram_iff.mpr ⟨hjp, (pivotCols_spec hp ha T ⟨j, hjp⟩ ⟨r, hr⟩).mp hlt⟩)
    have hne : (⟨(r + a, j), mem_battery_rect hr hj⟩ : BatCell m n a p) ≠
        ⟨(a - 1, p), mem_battery_pivot ha⟩ := fun heq ↦ by
      have := (Prod.mk.inj (congrArg Subtype.val heq)).1; dsimp at this; omega
    exact lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ hne (T.bijective.1 heq.symm)
  · have hcol := T.col_strict (c₁ := ⟨(a - 1, p), mem_battery_pivot ha⟩)
      (c₂ := ⟨(r + a, p), mem_battery_rect hr hp⟩) rfl (by dsimp; omega)
    rcases eq_or_lt_of_le (show p ≤ j by omega) with rfl | hltj
    · exact hcol
    · exact lt_trans hcol (T.row_strict rfl hltj)

private lemma pivot_val_eq :
    (T ⟨(a - 1, p), mem_battery_pivot ha⟩).1 = a - 1 + ∑ j : Fin p, pivotCols hp ha T j := by
  let piv : BatCell m n a p := ⟨(a - 1, p), mem_battery_pivot ha⟩
  let c := pivotCols hp ha T; let hc := isBulletCols_pivotCols hp ha T
  have hge : ∀ {x : BatCell m n a p}, a - 1 ≤ x.1.1 → T x < T piv → a ≤ x.1.1 :=
    fun {x} h hlt ↦ by
      by_contra hlt_a; push Not at hlt_a
      have hx : x = piv :=
        Subtype.ext (Prod.ext (by dsimp only [piv]; omega) (battery_stem_col x.2 hlt_a))
      rw [hx] at hlt; exact lt_irrefl _ hlt
  have hcard1 : Fintype.card {x : BatCell m n a p // T x < T piv} = (T piv).1 := by
    let e : {y : Fin (batteryCells (rectangle n m) a (p + 1)).card // y < T piv} ≃ Fin (T piv).1 :=
      ⟨fun y ↦ ⟨y.1.1, y.2⟩, fun k ↦ ⟨⟨k.1, lt_trans k.2 (T piv).2⟩, k.2⟩,
        fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
    exact (Fintype.card_congr ((Equiv.subtypeEquiv T.labeling fun _ ↦ Iff.rfl).trans e)).trans
      (Fintype.card_fin _)
  have hcard3 : Fintype.card {x : BatCell m n a p // T x < T piv} =
      Fintype.card (Fin (a - 1) ⊕ ↥(bulletDiagram c hc).cells) :=
    Fintype.card_congr
      { toFun := fun x ↦ if hx : x.1.1.1 < a - 1 then Sum.inl ⟨x.1.1.1, hx⟩
          else Sum.inr ⟨(x.1.1.1 - a, x.1.1.2), by
            have hax := hge (by omega) x.2; have hr := battery_rect_bounds x.1.2 hax; by_contra hnb
            have hxeq : (⟨(x.1.1.1 - a + a, x.1.1.2), mem_battery_rect hr.1 hr.2⟩ :
                BatCell m n a p) = x.1 := Subtype.ext (Prod.ext (Nat.sub_add_cancel hax) rfl)
            exact lt_asymm x.2 (hxeq ▸ nonbullet_gt_pivot hp ha T hr.1 hr.2 hnb)⟩
        invFun := fun
          | Sum.inl i => ⟨⟨(i.1, p), mem_battery_stem i⟩, T.col_strict rfl i.2⟩
          | Sum.inr y => ⟨⟨(y.1.1 + a, y.1.2),
              have hy := mem_rectangle_iff.mp (bulletDiagram_le_rectangle hc hp.le y.2)
              mem_battery_rect hy.1 hy.2⟩,
              have hy := mem_bulletDiagram_iff.mp ((YoungDiagram.mem_cells _).mp y.2)
              (pivotCols_spec hp ha T ⟨y.1.2, hy.1⟩
                ⟨y.1.1, lt_of_lt_of_le hy.2 (hc.2 _)⟩).mpr hy.2⟩
        left_inv := fun ⟨x, hlt⟩ ↦ by
          dsimp only; split_ifs <;> dsimp only
          · exact Subtype.ext (Subtype.ext (Prod.ext rfl (battery_stem_col x.2 (by omega)).symm))
          · exact Subtype.ext (Subtype.ext (Prod.ext
              (Nat.sub_add_cancel (hge (by omega) hlt)) rfl))
        right_inv := fun
          | Sum.inl i => by simp [i.2]
          | Sum.inr y => by
              have hnot : ¬ y.1.1 + a < a - 1 := by omega
              simp [hnot] }
  rw [← hcard1, hcard3, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  change a - 1 + (bulletDiagram c hc).card = _; rw [card_bulletDiagram]

private noncomputable def pivotBCell
    (x : ↥(bulletDiagram (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T)).cells) :
    Fin (a - 1 + ∑ j, pivotCols hp ha T j) :=
  ⟨(T ⟨(x.1.1 + a, x.1.2), have hx := mem_rectangle_iff.mp (bulletDiagram_le_rectangle
      (isBulletCols_pivotCols hp ha T) hp.le x.2); mem_battery_rect hx.1 hx.2⟩).1, by
    have hx := mem_bulletDiagram_iff.mp ((YoungDiagram.mem_cells _).mp x.2)
    rw [← pivot_val_eq hp ha T]
    exact (pivotCols_spec hp ha T ⟨x.1.2, hx.1⟩
      ⟨x.1.1, lt_of_lt_of_le hx.2 ((isBulletCols_pivotCols hp ha T).2 _)⟩).mpr hx.2⟩

private lemma pivotBCell_apply
    (x : ↥(bulletDiagram (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T)).cells)
    (h1 : x.1.1 < n) (h2 : x.1.2 < m) :
    (pivotBCell hp ha T x).1 = (T ⟨(x.1.1 + a, x.1.2), mem_battery_rect h1 h2⟩).1 := rfl

private lemma pivotBCell_inj : Function.Injective (pivotBCell hp ha T) := fun _ _ h ↦ by
  have hval := congrArg Fin.val h; dsimp only [pivotBCell] at hval
  have heq := Prod.mk.inj (congrArg Subtype.val (T.bijective.1 (Fin.ext hval)))
  dsimp at heq; exact Subtype.ext (Prod.ext (by omega) heq.2)

private noncomputable def pivotS : Finset (Fin (a - 1 + ∑ j, pivotCols hp ha T j)) :=
  Finset.univ.image (pivotBCell hp ha T)

private lemma card_pivotS : (pivotS hp ha T).card = ∑ j, pivotCols hp ha T j := by
  rw [pivotS, Finset.card_image_of_injective _ (pivotBCell_inj hp ha T), Finset.card_univ,
    Fintype.card_coe]; exact card_bulletDiagram _ _

private lemma mem_pivotS (k : Fin (a - 1 + ∑ j, pivotCols hp ha T j)) :
    k ∈ pivotS hp ha T ↔ ∃ y, pivotBCell hp ha T y = k := by rw [pivotS, Finset.mem_image]; simp

private noncomputable def pivotTb :
    TauCeti.StandardYoungTableau
      (bulletDiagram (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T)) :=
  let eS := (pivotS hp ha T).orderIsoOfFin
    ((card_pivotS hp ha T).trans (card_bulletDiagram _ _).symm)
  let tbFun := fun x ↦ eS.symm ⟨pivotBCell hp ha T x, (mem_pivotS hp ha T _).mpr ⟨x, rfl⟩⟩
  { toTableau := Equiv.ofBijective tbFun ((Fintype.bijective_iff_injective_and_card tbFun).mpr
      ⟨fun _ _ h ↦ pivotBCell_inj hp ha T (congrArg Subtype.val (eS.symm.injective h)),
        by simp [Fintype.card_coe]⟩)
    row_strict' := fun {i j₁ j₂} hj _ ↦ by
      rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, ← eS.lt_iff_lt]
      dsimp only [tbFun]; rw [eS.apply_symm_apply, eS.apply_symm_apply]; exact T.row_strict rfl hj
    col_strict' := fun {i₁ i₂ j} _ _ ↦ by
      rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, ← eS.lt_iff_lt]
      dsimp only [tbFun]; rw [eS.apply_symm_apply, eS.apply_symm_apply]
      exact T.col_strict (c₁ := ⟨(i₁ + a, j), _⟩) (c₂ := ⟨(i₂ + a, j), _⟩) rfl (by dsimp; omega) }

private lemma pivotTb_apply
    (y : ↥(bulletDiagram (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T)).cells) :
    ((pivotS hp ha T).orderIsoOfFin ((card_pivotS hp ha T).trans (card_bulletDiagram _ _).symm)
      (pivotTb hp ha T y)).1.1 = (pivotBCell hp ha T y).1 := by
  rw [← TauCeti.StandardYoungTableau.coe_toTableau]; dsimp only [pivotTb]
  simp only [Equiv.ofBijective_apply, OrderIso.apply_symm_apply]

private abbrev rotBat {c : Fin p → ℕ} {hc : IsBulletCols n p c}
    (z : ↥(circleDiagram m n c hc).cells) : BatCell m n a p :=
  ⟨(n - 1 - z.1.1 + a, m - 1 - z.1.2), mem_battery_rect
    (by have := (mem_circleDiagram_iff.mp ((YoungDiagram.mem_cells _).mp z.2)).1; omega)
    (by have := (mem_circleDiagram_iff.mp ((YoungDiagram.mem_cells _).mp z.2)).2.1; omega)⟩

private noncomputable def pivotTc :
    TauCeti.StandardYoungTableau
      (circleDiagram m n (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T)) :=
  let c := pivotCols hp ha T; let hc := isBulletCols_pivotCols hp ha T
  let tcFun : ↥(circleDiagram m n c hc).cells → Fin (circleDiagram m n c hc).card := fun z ↦
    ⟨n * m + a - 1 - (T (rotBat z)).1, by
      have hz := mem_circleDiagram_iff.mp ((YoungDiagram.mem_cells _).mp z.2)
      have hz1 : z.1.1 < n := hz.1; have hz2 : z.1.2 < m := hz.2.1
      have hgt : a - 1 + ∑ j, c j < (T (rotBat z)).1 := by
        rw [← pivot_val_eq hp ha T]
        have hrot_mem : (n - 1 - (n - 1 - z.1.1), m - 1 - (m - 1 - z.1.2)) ∈
            circleDiagram m n c hc := by
          simp [show n - 1 - (n - 1 - z.1.1) = z.1.1 by omega,
            show m - 1 - (m - 1 - z.1.2) = z.1.2 by omega, (YoungDiagram.mem_cells _).mp z.2]
        exact nonbullet_gt_pivot hp ha T (by omega) (by omega)
          ((rot_mem_circleDiagram_iff (m := m) (n := n) (i := n - 1 - z.1.1)
            (j := m - 1 - z.1.2) (by omega) (by omega)).mp hrot_mem)
      have := batterySYT_lt T (rotBat z); rw [card_circleDiagram m n hp.le c hc, mul_comm m n]
      omega⟩
  { toTableau := Equiv.ofBijective tcFun ((Fintype.bijective_iff_injective_and_card tcFun).mpr
      ⟨fun ⟨⟨i₁, j₁⟩, hz₁⟩ ⟨⟨i₂, j₂⟩, hz₂⟩ h ↦ by
        obtain ⟨hi₁, hj₁, _⟩ := mem_circleDiagram_iff.mp ((YoungDiagram.mem_cells _).mp hz₁)
        obtain ⟨hi₂, hj₂, _⟩ := mem_circleDiagram_iff.mp ((YoungDiagram.mem_cells _).mp hz₂)
        have := batterySYT_lt T (rotBat ⟨(i₁, j₁), hz₁⟩)
        have := batterySYT_lt T (rotBat ⟨(i₂, j₂), hz₂⟩)
        have hval : (T (rotBat ⟨(i₁, j₁), hz₁⟩)).1 = (T (rotBat ⟨(i₂, j₂), hz₂⟩)).1 := by
          have h' := congrArg Fin.val h; dsimp [tcFun] at h'; omega
        have heq := Prod.mk.inj (congrArg Subtype.val (T.bijective.1 (Fin.ext hval)))
        dsimp only at heq
        exact Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)),
      by simp [Fintype.card_coe]⟩)
    row_strict' := fun {i j₁ j₂} hj hcell ↦ by
      have h1 := mem_circleDiagram_iff.mp (YoungDiagram.up_left_mem _ le_rfl hj.le hcell)
      have h2 := mem_circleDiagram_iff.mp hcell; dsimp only at h1 h2
      have hlt : (T (rotBat ⟨(i, j₂), hcell⟩)).1 <
          (T (rotBat ⟨(i, j₁), YoungDiagram.up_left_mem _ le_rfl hj.le hcell⟩)).1 :=
        T.row_strict rfl (by dsimp only; omega)
      have := batterySYT_lt T (rotBat ⟨(i, j₁), YoungDiagram.up_left_mem _ le_rfl hj.le hcell⟩)
      change n * m + a - 1 - _ < n * m + a - 1 - _; omega
    col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
      have h1 := mem_circleDiagram_iff.mp (YoungDiagram.up_left_mem _ hi.le le_rfl hcell)
      have h2 := mem_circleDiagram_iff.mp hcell; dsimp only at h1 h2
      have hlt : (T (rotBat ⟨(i₂, j), hcell⟩)).1 <
          (T (rotBat ⟨(i₁, j), YoungDiagram.up_left_mem _ hi.le le_rfl hcell⟩)).1 :=
        T.col_strict rfl (by dsimp only; omega)
      have := batterySYT_lt T (rotBat ⟨(i₁, j), YoungDiagram.up_left_mem _ hi.le le_rfl hcell⟩)
      change n * m + a - 1 - _ < n * m + a - 1 - _; omega }

private lemma pivotTc_apply
    (z : ↥(circleDiagram m n (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T)).cells)
    (h1 : n - 1 - z.1.1 < n) (h2 : m - 1 - z.1.2 < m) :
    (pivotTc hp ha T z).1 =
      n * m + a - 1 - (T ⟨(n - 1 - z.1.1 + a, m - 1 - z.1.2), mem_battery_rect h1 h2⟩).1 := by
  rw [← TauCeti.StandardYoungTableau.coe_toTableau]; rfl

end PivotFwd

private lemma card_sdiff_univ_eq {a t : ℕ} (ha : 1 ≤ a) (S : Finset (Fin (a - 1 + t)))
    (hS : S.card = t) : (Finset.univ \ S).card = a - 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
  omega

private lemma tc_lt {m n p : ℕ} (hp : p ≤ m) {c : Fin p → ℕ} (hc : IsBulletCols n p c)
    (T_c : TauCeti.StandardYoungTableau (circleDiagram m n c hc))
    (z : ↥(circleDiagram m n c hc).cells) : (T_c z).1 < n * m - ∑ j, c j := by
  rw [mul_comm, ← card_circleDiagram m n hp c hc]; exact (T_c z).2

private lemma pivotInvVal_gt_circle {m n a p : ℕ} (hp : p < m) (ha : 1 ≤ a) {c : Fin p → ℕ}
    (hc : IsBulletCols n p c) (T_c : TauCeti.StandardYoungTableau (circleDiagram m n c hc))
    (z : ↥(circleDiagram m n c hc).cells) : a - 1 + ∑ j, c j < n * m + a - 1 - (T_c z).1 := by
  have ht : ∑ j, c j ≤ n * m := sum_bullet_le hp.le hc
  have := tc_lt hp.le hc T_c z; omega

section PivotInv

variable {m n a p : ℕ} (ha : 1 ≤ a) {c : Fin p → ℕ} (hc : IsBulletCols n p c)
  (S : Finset (Fin (a - 1 + ∑ j, c j))) (hS : S.card = ∑ j, c j)
  (T_b : TauCeti.StandardYoungTableau (bulletDiagram c hc))
  (T_c : TauCeti.StandardYoungTableau (circleDiagram m n c hc))

private noncomputable def pivotInvVal (x : BatCell m n a p) : ℕ :=
  if hx1 : x.1.1 < a then
    if hx1' : x.1.1 = a - 1 then a - 1 + ∑ j, c j
    else ((Finset.univ \ S).orderIsoOfFin (card_sdiff_univ_eq ha S hS) ⟨x.1.1, by omega⟩).1.1
  else if hbul : (x.1.1 - a, x.1.2) ∈ bulletDiagram c hc then
    (S.orderIsoOfFin (hS.trans (card_bulletDiagram c hc).symm)
      (T_b ⟨(x.1.1 - a, x.1.2), hbul⟩)).1.1
  else
    n * m + a - 1 - (T_c ⟨(n - 1 - (x.1.1 - a), m - 1 - x.1.2),
      (rot_mem_circleDiagram_iff (battery_rect_bounds x.2 (by omega)).1
        (battery_rect_bounds x.2 (by omega)).2).mpr hbul⟩).1

private lemma pivotInvVal_pivot {x : BatCell m n a p} (hx : x.1.1 = a - 1) :
    pivotInvVal ha hc S hS T_b T_c x = a - 1 + ∑ j, c j := by
  simp [pivotInvVal, hx, show a - 1 < a by omega]

private lemma pivotInvVal_stem {x : BatCell m n a p} (hx : x.1.1 < a - 1) :
    pivotInvVal ha hc S hS T_b T_c x =
      ((Finset.univ \ S).orderIsoOfFin (card_sdiff_univ_eq ha S hS) ⟨x.1.1, hx⟩).1.1 := by
  simp [pivotInvVal, show x.1.1 < a by omega, show x.1.1 ≠ a - 1 by omega]

private lemma pivotInvVal_bullet {x : BatCell m n a p} (hxa : a ≤ x.1.1)
    (hb : (x.1.1 - a, x.1.2) ∈ bulletDiagram c hc) :
    pivotInvVal ha hc S hS T_b T_c x = (S.orderIsoOfFin
      (hS.trans (card_bulletDiagram c hc).symm) (T_b ⟨(x.1.1 - a, x.1.2), hb⟩)).1.1 := by
  simp [pivotInvVal, show ¬ x.1.1 < a by omega, hb]

private lemma pivotInvVal_nonbullet {x : BatCell m n a p} (hxa : a ≤ x.1.1)
    (hnb : (x.1.1 - a, x.1.2) ∉ bulletDiagram c hc) :
    pivotInvVal ha hc S hS T_b T_c x =
      n * m + a - 1 - (T_c ⟨(n - 1 - (x.1.1 - a), m - 1 - x.1.2),
        (rot_mem_circleDiagram_iff (battery_rect_bounds x.2 hxa).1
          (battery_rect_bounds x.2 hxa).2).mpr hnb⟩).1 := by
  simp [pivotInvVal, show ¬ x.1.1 < a by omega, hnb]

private lemma pivotInvVal_lt (hp : p < m) (x : BatCell m n a p) :
    pivotInvVal ha hc S hS T_b T_c x < (batteryCells (rectangle n m) a (p + 1)).card := by
  have ht : ∑ j, c j ≤ n * m := sum_bullet_le hp.le hc
  rw [card_batteryCells, card_rectangle, pivotInvVal]; split_ifs with hx1 hx1' hbul
  · omega
  · have := ((Finset.univ \ S).orderIsoOfFin (card_sdiff_univ_eq ha S hS) ⟨x.1.1, by omega⟩).1.2
    omega
  · have := (S.orderIsoOfFin (hS.trans (card_bulletDiagram c hc).symm)
      (T_b ⟨(x.1.1 - a, x.1.2), hbul⟩)).1.2; omega
  · have hr := battery_rect_bounds x.2 (by omega)
    have := tc_lt hp.le hc T_c ⟨_, (rot_mem_circleDiagram_iff hr.1 hr.2).mpr hbul⟩; omega

private lemma pivotInvVal_inj (hp : p < m) :
    Function.Injective (pivotInvVal ha hc S hS T_b T_c) := by
  intro x₁ x₂ heq
  let v := pivotInvVal ha hc S hS T_b T_c; let M := a - 1 + ∑ j, c j
  have heqv : v x₁ = v x₂ := heq
  have ht : ∑ j, c j ≤ n * m := sum_bullet_le hp.le hc
  have hstem : ∀ x, x.1.1 < a - 1 → ∃ h : v x < M, ⟨v x, h⟩ ∉ S := fun x hx ↦ by
    dsimp [v, M]; rw [pivotInvVal_stem ha hc S hS T_b T_c hx]
    exact ⟨((Finset.univ \ S).orderIsoOfFin _ _).1.2, (Finset.mem_sdiff.mp
      ((Finset.univ \ S).orderIsoOfFin (card_sdiff_univ_eq ha S hS) ⟨x.1.1, hx⟩).2).2⟩
  have hbul : ∀ x, a ≤ x.1.1 → (x.1.1 - a, x.1.2) ∈ bulletDiagram c hc →
      ∃ h : v x < M, ⟨v x, h⟩ ∈ S := fun x hxa hb ↦ by
    dsimp [v, M]; rw [pivotInvVal_bullet ha hc S hS T_b T_c hxa hb]
    exact ⟨(S.orderIsoOfFin _ _).1.2, (S.orderIsoOfFin (hS.trans (card_bulletDiagram c hc).symm)
      (T_b ⟨(x.1.1 - a, x.1.2), hb⟩)).2⟩
  have hnb : ∀ x, a ≤ x.1.1 → (x.1.1 - a, x.1.2) ∉ bulletDiagram c hc → M < v x :=
    fun x hxa hnb' ↦ by
      dsimp [v, M]; rw [pivotInvVal_nonbullet ha hc S hS T_b T_c hxa hnb']
      exact pivotInvVal_gt_circle hp ha hc T_c _
  have h_eqM : ∀ x, v x = M → x.1.1 = a - 1 := fun x h ↦ by
    by_cases hxa : x.1.1 < a
    · by_cases hxp : x.1.1 = a - 1
      · exact hxp
      · exact absurd h (Nat.ne_of_lt (hstem x (by omega)).1)
    · by_cases hb : (x.1.1 - a, x.1.2) ∈ bulletDiagram c hc
      · exact absurd h (Nat.ne_of_lt (hbul x (by omega) hb).1)
      · exact absurd h (Nat.ne_of_gt (hnb x (by omega) hb))
  have h_gtM : ∀ x, M < v x → a ≤ x.1.1 ∧ (x.1.1 - a, x.1.2) ∉ bulletDiagram c hc := fun x h ↦ by
    by_cases hxa : x.1.1 < a
    · by_cases hxp : x.1.1 = a - 1
      · simp [v, M, pivotInvVal_pivot ha hc S hS T_b T_c hxp] at h
      · have := (hstem x (by omega)).1; omega
    · refine ⟨by omega, fun hb ↦ ?_⟩; have := (hbul x (by omega) hb).1; omega
  have h_ltM : ∀ x (hx : v x < M), (x.1.1 < a - 1 ∧ ⟨v x, hx⟩ ∉ S) ∨
      (a ≤ x.1.1 ∧ (x.1.1 - a, x.1.2) ∈ bulletDiagram c hc ∧ ⟨v x, hx⟩ ∈ S) := fun x hx ↦ by
    by_cases hxa : x.1.1 < a
    · have hxs : x.1.1 < a - 1 := by
        by_contra h; have h' : v x = M := pivotInvVal_pivot ha hc S hS T_b T_c (by omega); omega
      exact Or.inl ⟨hxs, (hstem x hxs).2⟩
    · have hb : (x.1.1 - a, x.1.2) ∈ bulletDiagram c hc :=
        by_contra fun hnb' ↦ absurd (hnb x (by omega) hnb') (not_lt_of_ge hx.le)
      exact Or.inr ⟨by omega, hb, (hbul x (by omega) hb).2⟩
  rcases lt_trichotomy (v x₁) M with hlt | heqM | hgt
  · rcases h_ltM x₁ hlt with ⟨h1s, h1ns⟩ | ⟨h1a, h1b, h1s⟩ <;>
      rcases h_ltM x₂ (heqv ▸ hlt) with ⟨h2s, h2ns⟩ | ⟨h2a, h2b, h2s⟩
    · rw [pivotInvVal_stem ha hc S hS T_b T_c h1s,
        pivotInvVal_stem ha hc S hS T_b T_c h2s] at heq
      have h1 := congrArg Fin.val
        (((Finset.univ \ S).orderIsoOfFin _).injective (Subtype.ext (Fin.ext heq)))
      dsimp at h1; exact Subtype.ext (Prod.ext h1
        ((battery_stem_col x₁.2 (by omega)).trans (battery_stem_col x₂.2 (by omega)).symm))
    · exact absurd ((Fin.ext heqv : (⟨v x₁, hlt⟩ : Fin _) = ⟨v x₂, heqv ▸ hlt⟩) ▸ h2s) h1ns
    · exact absurd ((Fin.ext heqv.symm : (⟨v x₂, heqv ▸ hlt⟩ : Fin _) = ⟨v x₁, hlt⟩) ▸ h1s) h2ns
    · rw [pivotInvVal_bullet ha hc S hS T_b T_c h1a h1b,
        pivotInvVal_bullet ha hc S hS T_b T_c h2a h2b] at heq
      have hy := Prod.mk.inj (congrArg Subtype.val
        (T_b.injective ((S.orderIsoOfFin _).injective (Subtype.ext (Fin.ext heq)))))
      dsimp at hy; exact Subtype.ext (Prod.ext (by omega) hy.2)
  · have h1p := h_eqM x₁ heqM; have h2p := h_eqM x₂ (heqv.symm.trans heqM)
    exact Subtype.ext (Prod.ext (h1p.trans h2p.symm)
      ((battery_stem_col x₁.2 (by omega)).trans (battery_stem_col x₂.2 (by omega)).symm))
  · obtain ⟨h1a, h1b⟩ := h_gtM x₁ hgt; obtain ⟨h2a, h2b⟩ := h_gtM x₂ (heqv ▸ hgt)
    rw [pivotInvVal_nonbullet ha hc S hS T_b T_c h1a h1b,
      pivotInvVal_nonbullet ha hc S hS T_b T_c h2a h2b] at heq
    have hr₁ := battery_rect_bounds x₁.2 h1a; have hr₂ := battery_rect_bounds x₂.2 h2a
    let z₁ : ↥(circleDiagram m n c hc).cells := ⟨_, (rot_mem_circleDiagram_iff hr₁.1 hr₁.2).mpr h1b⟩
    let z₂ : ↥(circleDiagram m n c hc).cells := ⟨_, (rot_mem_circleDiagram_iff hr₂.1 hr₂.2).mpr h2b⟩
    have htc1 := tc_lt hp.le hc T_c z₁; have htc2 := tc_lt hp.le hc T_c z₂
    have hTc_eq : (T_c z₁).1 = (T_c z₂).1 := by
      dsimp only [z₁, z₂] at htc1 htc2 ⊢; omega
    have hz := Prod.mk.inj (congrArg Subtype.val (T_c.injective (Fin.ext hTc_eq)))
    dsimp only [z₁, z₂] at hz; exact Subtype.ext (Prod.ext (by omega) (by omega))

private lemma pivotInvFun_row_strict (hp : p < m) {x₁ x₂ : BatCell m n a p}
    (hr : x₁.1.1 = x₂.1.1) (hc_lt : x₁.1.2 < x₂.1.2) :
    pivotInvVal ha hc S hS T_b T_c x₁ < pivotInvVal ha hc S hS T_b T_c x₂ := by
  rcases x₁ with ⟨⟨i₁, j₁⟩, hx₁⟩; rcases x₂ with ⟨⟨i₂, j₂⟩, hx₂⟩
  dsimp only at hr hc_lt; subst hr
  have ha₁ : a ≤ i₁ := by
    rcases mem_batteryCells_iff.mp hx₁ with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases mem_batteryCells_iff.mp hx₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hr₁ := battery_rect_bounds hx₁ ha₁; have hr₂ := battery_rect_bounds hx₂ ha₁
  have ht : ∑ j, c j ≤ n * m := sum_bullet_le hp.le hc
  by_cases h1b : (i₁ - a, j₁) ∈ bulletDiagram c hc
  · rw [pivotInvVal_bullet ha hc S hS T_b T_c (x := ⟨(i₁, j₁), hx₁⟩) ha₁ h1b]
    by_cases h2b : (i₁ - a, j₂) ∈ bulletDiagram c hc
    · rw [pivotInvVal_bullet ha hc S hS T_b T_c (x := ⟨(i₁, j₂), hx₂⟩) ha₁ h2b]
      exact (S.orderIsoOfFin _).lt_iff_lt.mpr (T_b.row_strict hc_lt h2b)
    · rw [pivotInvVal_nonbullet ha hc S hS T_b T_c (x := ⟨(i₁, j₂), hx₂⟩) ha₁ h2b]
      exact lt_trans (S.orderIsoOfFin _ _).1.2 (pivotInvVal_gt_circle hp ha hc T_c _)
  · have h2b : (i₁ - a, j₂) ∉ bulletDiagram c hc := fun hm ↦
      h1b ((bulletDiagram c hc).up_left_mem le_rfl hc_lt.le hm)
    rw [pivotInvVal_nonbullet ha hc S hS T_b T_c (x := ⟨(i₁, j₁), hx₁⟩) ha₁ h1b,
      pivotInvVal_nonbullet ha hc S hS T_b T_c (x := ⟨(i₁, j₂), hx₂⟩) ha₁ h2b]
    have hTc := Fin.lt_def.mp (T_c.row_strict (i := n - 1 - (i₁ - a)) (j₁ := m - 1 - j₂)
      (j₂ := m - 1 - j₁) (by omega) ((rot_mem_circleDiagram_iff hr₁.1 hr₁.2).mpr h1b))
    have htc1 := tc_lt hp.le hc T_c ⟨_, (rot_mem_circleDiagram_iff hr₁.1 hr₁.2).mpr h1b⟩
    dsimp only at hTc htc1 ⊢; omega

private lemma pivotInvFun_col_strict (hp : p < m) {x₁ x₂ : BatCell m n a p}
    (hc_eq : x₁.1.2 = x₂.1.2) (hr_lt : x₁.1.1 < x₂.1.1) :
    pivotInvVal ha hc S hS T_b T_c x₁ < pivotInvVal ha hc S hS T_b T_c x₂ := by
  rcases x₁ with ⟨⟨i₁, j₁⟩, hx₁⟩; rcases x₂ with ⟨⟨i₂, j₂⟩, hx₂⟩
  dsimp only at hc_eq hr_lt; subst hc_eq
  have ht : ∑ j, c j ≤ n * m := sum_bullet_le hp.le hc
  by_cases h2a : i₂ < a
  · rw [pivotInvVal_stem ha hc S hS T_b T_c (x := ⟨(i₁, j₁), hx₁⟩) (by dsimp; omega)]
    by_cases h2p : i₂ = a - 1
    · rw [pivotInvVal_pivot ha hc S hS T_b T_c (x := ⟨(i₂, j₁), hx₂⟩) h2p]
      exact ((Finset.univ \ S).orderIsoOfFin _ _).1.2
    · rw [pivotInvVal_stem ha hc S hS T_b T_c (x := ⟨(i₂, j₁), hx₂⟩) (by dsimp; omega)]
      exact ((Finset.univ \ S).orderIsoOfFin _).lt_iff_lt.mpr (Fin.lt_def.mpr hr_lt)
  · have ha₂ : a ≤ i₂ := by omega
    by_cases h1a : i₁ < a
    · have hxp := battery_stem_col hx₁ h1a
      have h2b : (i₂ - a, j₁) ∉ bulletDiagram c hc := by
        rw [mem_bulletDiagram_iff]; rintro ⟨h, _⟩; exact absurd (hxp ▸ h) (lt_irrefl p)
      rw [pivotInvVal_nonbullet ha hc S hS T_b T_c (x := ⟨(i₂, j₁), hx₂⟩) ha₂ h2b]
      by_cases h1p : i₁ = a - 1
      · rw [pivotInvVal_pivot ha hc S hS T_b T_c (x := ⟨(i₁, j₁), hx₁⟩) h1p]
        exact pivotInvVal_gt_circle hp ha hc T_c _
      · rw [pivotInvVal_stem ha hc S hS T_b T_c (x := ⟨(i₁, j₁), hx₁⟩) (by dsimp; omega)]
        exact lt_trans ((Finset.univ \ S).orderIsoOfFin _ _).1.2
          (pivotInvVal_gt_circle hp ha hc T_c _)
    · have ha₁ : a ≤ i₁ := by omega
      by_cases h1b : (i₁ - a, j₁) ∈ bulletDiagram c hc
      · rw [pivotInvVal_bullet ha hc S hS T_b T_c (x := ⟨(i₁, j₁), hx₁⟩) ha₁ h1b]
        by_cases h2b : (i₂ - a, j₁) ∈ bulletDiagram c hc
        · rw [pivotInvVal_bullet ha hc S hS T_b T_c (x := ⟨(i₂, j₁), hx₂⟩) ha₂ h2b]
          dsimp only; exact (S.orderIsoOfFin _).lt_iff_lt.mpr (T_b.col_strict (by omega) h2b)
        · rw [pivotInvVal_nonbullet ha hc S hS T_b T_c (x := ⟨(i₂, j₁), hx₂⟩) ha₂ h2b]
          exact lt_trans (S.orderIsoOfFin _ _).1.2 (pivotInvVal_gt_circle hp ha hc T_c _)
      · have h2b : (i₂ - a, j₁) ∉ bulletDiagram c hc := fun hm ↦
          h1b ((bulletDiagram c hc).up_left_mem (by omega) le_rfl hm)
        rw [pivotInvVal_nonbullet ha hc S hS T_b T_c (x := ⟨(i₁, j₁), hx₁⟩) ha₁ h1b,
          pivotInvVal_nonbullet ha hc S hS T_b T_c (x := ⟨(i₂, j₁), hx₂⟩) ha₂ h2b]
        have hr₁ := battery_rect_bounds hx₁ ha₁; have hr₂ := battery_rect_bounds hx₂ ha₂
        have hTc := Fin.lt_def.mp (T_c.col_strict (j := m - 1 - j₁) (i₁ := n - 1 - (i₂ - a))
          (i₂ := n - 1 - (i₁ - a)) (by omega) ((rot_mem_circleDiagram_iff hr₁.1 hr₁.2).mpr h1b))
        have htc1 := tc_lt hp.le hc T_c ⟨_, (rot_mem_circleDiagram_iff hr₁.1 hr₁.2).mpr h1b⟩
        dsimp only at hTc htc1 ⊢; omega

end PivotInv

private abbrev PivotState (m n a p : ℕ) :=
  Σ c : {c : Fin p → ℕ // IsBulletCols n p c},
    {S : Finset (Fin (a - 1 + ∑ j, c.1 j)) // S.card = ∑ j, c.1 j} ×
      TauCeti.StandardYoungTableau (bulletDiagram c.1 c.2) ×
      TauCeti.StandardYoungTableau (circleDiagram m n c.1 c.2)

private noncomputable def pivotInvFun {m n a p : ℕ} (hp : p < m) (ha : 1 ≤ a)
    (q : PivotState m n a p) : BatterySYT (rectangle n m) a (p + 1) :=
  let f : BatCell m n a p → Fin (batteryCells (rectangle n m) a (p + 1)).card :=
    fun x ↦ ⟨pivotInvVal ha q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 x,
      pivotInvVal_lt ha q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 hp x⟩
  { labeling := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ h ↦ pivotInvVal_inj ha q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 hp
        (congrArg Fin.val h), by simp [Fintype.card_coe]⟩)
    row_strict' := fun {x₁ x₂} hr hc_lt ↦
      pivotInvFun_row_strict ha q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 hp hr hc_lt
    col_strict' := fun {x₁ x₂} hc_eq hr_lt ↦
      pivotInvFun_col_strict ha q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 hp hc_eq hr_lt }

private lemma pivotInvFun_apply {m n a p : ℕ} (hp : p < m) (ha : 1 ≤ a) (q : PivotState m n a p)
    (x : BatCell m n a p) :
    (pivotInvFun hp ha q x).val = pivotInvVal ha q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 x := rfl

private lemma sigma_prod_eq_of_fst {α : Type*} {F : α → Type*} {c₁ c₂ : α} (h : c₁ = c₂)
    {x : F c₁} {y : F c₂} (hxy : h ▸ x = y) : (⟨c₁, x⟩ : Σ c, F c) = ⟨c₂, y⟩ := by
  subst h hxy; rfl

private lemma subst_s_eq_apply {n₁ n₂ k₁ k₂ : ℕ} (hn : n₁ = n₂) (hk : k₁ = k₂)
    {S₁ : Finset (Fin n₁)} {S₂ : Finset (Fin n₂)}
    (hS : ∀ (x : ℕ) (hx₁ : x < n₁) (hx₂ : x < n₂), ⟨x, hx₁⟩ ∈ S₁ ↔ ⟨x, hx₂⟩ ∈ S₂)
    (h₁ : S₁.card = k₁) (h₂ : S₂.card = k₂) {i₁ : Fin k₁} {i₂ : Fin k₂}
    (heq : (S₁.orderIsoOfFin h₁ i₁).1.1 = (S₂.orderIsoOfFin h₂ i₂).1.1) : i₁.1 = i₂.1 := by
  subst hn hk; have hS' : S₁ = S₂ := Finset.ext fun ⟨x, hx⟩ ↦ hS x hx hx
  subst hS'; exact congrArg Fin.val ((S₁.orderIsoOfFin h₁).injective (Subtype.ext (Fin.ext heq)))

private lemma sigma_triple_transport {m n a p : ℕ}
    {c₁ c₂ : {c : Fin p → ℕ // IsBulletCols n p c}} (hc_eq : c₁ = c₂)
    {S₁ : Finset (Fin (a - 1 + ∑ j, c₁.1 j))} {hS₁ : S₁.card = ∑ j, c₁.1 j}
    {Tb₁ : TauCeti.StandardYoungTableau (bulletDiagram c₁.1 c₁.2)}
    {Tc₁ : TauCeti.StandardYoungTableau (circleDiagram m n c₁.1 c₁.2)}
    {S₂ : Finset (Fin (a - 1 + ∑ j, c₂.1 j))} {hS₂ : S₂.card = ∑ j, c₂.1 j}
    {Tb₂ : TauCeti.StandardYoungTableau (bulletDiagram c₂.1 c₂.2)}
    {Tc₂ : TauCeti.StandardYoungTableau (circleDiagram m n c₂.1 c₂.2)}
    (hS : ∀ k (hk₁ : k < a - 1 + ∑ j, c₁.1 j) (hk₂ : k < a - 1 + ∑ j, c₂.1 j),
      ⟨k, hk₁⟩ ∈ S₁ ↔ ⟨k, hk₂⟩ ∈ S₂)
    (hTb : ∀ i j (h₁ : (i, j) ∈ bulletDiagram c₁.1 c₁.2)
      (h₂ : (i, j) ∈ bulletDiagram c₂.1 c₂.2), (Tb₁ ⟨(i, j), h₁⟩).1 = (Tb₂ ⟨(i, j), h₂⟩).1)
    (hTc : ∀ i j (h₁ : (i, j) ∈ circleDiagram m n c₁.1 c₁.2)
      (h₂ : (i, j) ∈ circleDiagram m n c₂.1 c₂.2), (Tc₁ ⟨(i, j), h₁⟩).1 = (Tc₂ ⟨(i, j), h₂⟩).1) :
    (hc_eq ▸ (⟨S₁, hS₁⟩, Tb₁, Tc₁) :
      {S : Finset (Fin (a - 1 + ∑ j, c₂.1 j)) // S.card = ∑ j, c₂.1 j} ×
        TauCeti.StandardYoungTableau (bulletDiagram c₂.1 c₂.2) ×
        TauCeti.StandardYoungTableau (circleDiagram m n c₂.1 c₂.2)) = (⟨S₂, hS₂⟩, Tb₂, Tc₂) := by
  subst hc_eq; exact Prod.ext (Subtype.ext (Finset.ext fun ⟨k, hk⟩ ↦ hS k hk hk)) (Prod.ext
    (TauCeti.StandardYoungTableau.ext fun ⟨⟨i, j⟩, hij⟩ ↦ Fin.ext (hTb i j hij hij))
    (TauCeti.StandardYoungTableau.ext fun ⟨⟨i, j⟩, hij⟩ ↦ Fin.ext (hTc i j hij hij)))

private lemma batterySYTPivotEquiv_left_inv {m n a p : ℕ} (hp : p < m) (ha : 1 ≤ a)
    (T : BatterySYT (rectangle n m) a (p + 1)) :
    pivotInvFun hp ha ⟨⟨pivotCols hp ha T, isBulletCols_pivotCols hp ha T⟩,
      ⟨pivotS hp ha T, card_pivotS hp ha T⟩, pivotTb hp ha T, pivotTc hp ha T⟩ = T := by
  ext x; rw [pivotInvFun_apply]; have hpiv := pivot_val_eq hp ha T
  by_cases hxa : x.1.1 < a
  · by_cases hxp : x.1.1 = a - 1
    · rw [pivotInvVal_pivot ha _ _ _ _ _ hxp]
      exact ((congrArg (fun y ↦ (T y).1)
        (Subtype.ext (Prod.ext hxp (battery_stem_col x.2 hxa)))).trans hpiv).symm
    · rw [pivotInvVal_stem ha _ _ _ _ _ (by omega)]
      let Sc := Finset.univ \ pivotS hp ha T
      have hSc : Sc.card = a - 1 := card_sdiff_univ_eq ha _ (card_pivotS hp ha T)
      let f : Fin (a - 1) → Fin (a - 1 + ∑ j, pivotCols hp ha T j) := fun k ↦
        ⟨(T ⟨(k.1, p), mem_battery_stem k⟩).1, by rw [← hpiv]; exact T.col_strict rfl k.2⟩
      have hf_mem : ∀ k, f k ∈ Sc := fun k ↦ by
        simp only [Sc, Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hmem; obtain ⟨y, hy⟩ := (mem_pivotS hp ha T (f k)).mp hmem
        have hval : (pivotBCell hp ha T y).1 = (f k).1 := congrArg Fin.val hy
        dsimp only [pivotBCell, f] at hval
        have h1 := (Prod.mk.inj (congrArg Subtype.val (T.bijective.1 (Fin.ext hval)))).1
        dsimp at h1; omega
      have hval := congrArg Fin.val (congrFun (Finset.orderEmbOfFin_unique hSc hf_mem
        (fun _ _ hk ↦ T.col_strict rfl hk)) ⟨x.1.1, by omega⟩)
      have hx_eq : x = ⟨(x.1.1, p), mem_battery_stem ⟨x.1.1, by omega⟩⟩ :=
        Subtype.ext (Prod.ext rfl (battery_stem_col x.2 hxa))
      rw [Finset.coe_orderIsoOfFin_apply, ← hval]; conv_rhs => rw [hx_eq]
  · have ha_x : a ≤ x.1.1 := by omega
    by_cases hbul : (x.1.1 - a, x.1.2) ∈ bulletDiagram (pivotCols hp ha T)
        (isBulletCols_pivotCols hp ha T)
    · rw [pivotInvVal_bullet ha _ _ _ _ _ ha_x hbul,
        pivotTb_apply hp ha T ⟨(x.1.1 - a, x.1.2), hbul⟩]
      have hr := mem_rectangle_iff.mp
        (bulletDiagram_le_rectangle (isBulletCols_pivotCols hp ha T) hp.le hbul)
      rw [pivotBCell_apply hp ha T ⟨(x.1.1 - a, x.1.2), hbul⟩ hr.1 hr.2]
      exact congrArg (fun y ↦ (T y).1) (Subtype.ext (Prod.ext (Nat.sub_add_cancel ha_x) rfl))
    · obtain ⟨hx_n, hx_m⟩ := battery_rect_bounds x.2 ha_x
      rw [pivotInvVal_nonbullet ha _ _ _ _ _ ha_x hbul,
        pivotTc_apply hp ha T (z := ⟨_, (rot_mem_circleDiagram_iff hx_n hx_m).mpr hbul⟩)
          (by dsimp; omega) (by dsimp; omega)]
      have hx_eq : (⟨(n - 1 - (n - 1 - (x.1.1 - a)) + a, m - 1 - (m - 1 - x.1.2)),
          mem_battery_rect (by omega) (by omega)⟩ : BatCell m n a p) = x :=
        Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      have hlt := batterySYT_lt T x
      have hgt : a - 1 + ∑ j, pivotCols hp ha T j < (T x).1 := by
        rw [← hpiv, ← show (⟨(x.1.1 - a + a, x.1.2), mem_battery_rect hx_n hx_m⟩ :
            BatCell m n a p) = x from Subtype.ext (Prod.ext (Nat.sub_add_cancel ha_x) rfl)]
        exact nonbullet_gt_pivot hp ha T hx_n hx_m hbul
      rw [hx_eq]; omega

private lemma pivotCols_pivotInvFun {m n a p : ℕ} (hp : p < m) (ha : 1 ≤ a)
    {c : Fin p → ℕ} (hc : IsBulletCols n p c) (S : Finset (Fin (a - 1 + ∑ j, c j)))
    (hS : S.card = ∑ j, c j) (T_b : TauCeti.StandardYoungTableau (bulletDiagram c hc))
    (T_c : TauCeti.StandardYoungTableau (circleDiagram m n c hc)) :
    pivotCols hp ha (pivotInvFun hp ha ⟨⟨c, hc⟩, ⟨S, hS⟩, T_b, T_c⟩) = c := by
  ext j; let T := pivotInvFun hp ha ⟨⟨c, hc⟩, ⟨S, hS⟩, T_b, T_c⟩
  have hfilt : ((Finset.univ : Finset (Fin n)).filter fun r ↦
      T ⟨(r.1 + a, j.1), mem_battery_rect r.2 (lt_trans j.2 hp)⟩ <
      T ⟨(a - 1, p), mem_battery_pivot ha⟩) =
      (Finset.univ : Finset (Fin n)).filter fun r ↦ r.1 < c j := by
    ext r; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, T, pivotInvFun_apply]
    rw [pivotInvVal_pivot ha hc S hS T_b T_c (x := ⟨(a - 1, p), mem_battery_pivot ha⟩) rfl]
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hnb
      have hnb' : ((r.1 + a) - a, j.1) ∉ bulletDiagram c hc := by
        rw [Nat.add_sub_cancel, mem_bulletDiagram_iff]; rintro ⟨_, hlt'⟩; exact hnb hlt'
      rw [pivotInvVal_nonbullet ha hc S hS T_b T_c
        (x := ⟨(r.1 + a, j.1), mem_battery_rect r.2 (lt_trans j.2 hp)⟩)
        (Nat.le_add_left a r.1) hnb'] at hlt
      have hgt := pivotInvVal_gt_circle hp ha hc T_c ⟨(n - 1 - (r.1 + a - a), m - 1 - j.1),
        (rot_mem_circleDiagram_iff (by omega) (lt_trans j.2 hp)).mpr hnb'⟩
      dsimp only at hlt hgt; omega
    · have hy : ((r.1 + a) - a, j.1) ∈ bulletDiagram c hc := by
        rw [Nat.add_sub_cancel]; exact mem_bulletDiagram_iff.mpr ⟨j.2, hlt⟩
      rw [pivotInvVal_bullet ha hc S hS T_b T_c
        (x := ⟨(r.1 + a, j.1), mem_battery_rect r.2 (lt_trans j.2 hp)⟩)
        (Nat.le_add_left a r.1) hy]
      exact (S.orderIsoOfFin _ _).1.2
  change ((Finset.univ : Finset (Fin n)).filter _).card = c j
  rw [hfilt, card_filter_fin_lt (hc.2 j)]

private lemma pivotS_pivotInvFun_iff {m n a p : ℕ} (hp : p < m) (ha : 1 ≤ a)
    {c : Fin p → ℕ} (hc : IsBulletCols n p c) (S : Finset (Fin (a - 1 + ∑ j, c j)))
    (hS : S.card = ∑ j, c j) (T_b : TauCeti.StandardYoungTableau (bulletDiagram c hc))
    (T_c : TauCeti.StandardYoungTableau (circleDiagram m n c hc))
    {T : BatterySYT (rectangle n m) a (p + 1)}
    (hT : T = pivotInvFun hp ha ⟨⟨c, hc⟩, ⟨S, hS⟩, T_b, T_c⟩)
    (hc_fun : pivotCols hp ha T = c) (k : ℕ) (hk₁ : k < a - 1 + ∑ j, pivotCols hp ha T j)
    (hk₂ : k < a - 1 + ∑ j, c j) : ⟨k, hk₁⟩ ∈ pivotS hp ha T ↔ ⟨k, hk₂⟩ ∈ S := by
  have hcell : ∀ i j hy hy', (pivotBCell hp ha T ⟨(i, j), hy⟩).1 =
      (S.orderIsoOfFin (hS.trans (card_bulletDiagram c hc).symm) (T_b ⟨(i, j), hy'⟩)).1.1 := by
    intro i j hy hy'; have hr := mem_rectangle_iff.mp (bulletDiagram_le_rectangle hc hp.le hy')
    rw [pivotBCell_apply hp ha T ⟨(i, j), hy⟩ hr.1 hr.2]
    have hv := congrArg (fun f : BatterySYT (rectangle n m) a (p + 1) ↦
      (f ⟨(i + a, j), mem_battery_rect hr.1 hr.2⟩).val) hT
    rw [pivotInvFun_apply] at hv; dsimp only at hv
    have hy'' : ((i + a) - a, j) ∈ bulletDiagram c hc := by rwa [Nat.add_sub_cancel]
    rw [pivotInvVal_bullet ha hc S hS T_b T_c (Nat.le_add_left a i) hy''] at hv
    exact hv.trans (congrArg (fun z ↦ (S.orderIsoOfFin _ (T_b z)).1.1)
      (Subtype.ext (Prod.ext (Nat.add_sub_cancel i a) rfl)))
  rw [mem_pivotS]; constructor
  · rintro ⟨⟨⟨i, j⟩, hy⟩, hyeq⟩
    have hy' : (i, j) ∈ bulletDiagram c hc := by simpa [mem_bulletDiagram_iff, hc_fun] using hy
    have hk_eq : k = (S.orderIsoOfFin (hS.trans (card_bulletDiagram c hc).symm)
        (T_b ⟨(i, j), hy'⟩)).1.1 := (congrArg Fin.val hyeq).symm.trans (hcell i j hy hy')
    rw [(Fin.ext hk_eq : (⟨k, hk₂⟩ : Fin (a - 1 + ∑ j, c j)) = _)]; exact (S.orderIsoOfFin _ _).2
  · intro hmem
    let y := T_b.toTableau.symm
      ((S.orderIsoOfFin (hS.trans (card_bulletDiagram c hc).symm)).symm ⟨⟨k, hk₂⟩, hmem⟩)
    have hy : y.1 ∈ bulletDiagram (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T) := by
      have hy0 := (YoungDiagram.mem_cells _).mp y.2
      rw [mem_bulletDiagram_iff] at hy0 ⊢; exact ⟨hy0.1, by rw [hc_fun]; exact hy0.2⟩
    refine ⟨⟨y.1, hy⟩, Fin.ext ?_⟩
    rw [hcell y.1.1 y.1.2 hy y.2]; dsimp only [y]
    rw [← TauCeti.StandardYoungTableau.coe_toTableau T_b, Equiv.apply_symm_apply,
      OrderIso.apply_symm_apply]

private lemma pivotTb_pivotInvFun {m n a p : ℕ} (hp : p < m) (ha : 1 ≤ a)
    {c : Fin p → ℕ} (hc : IsBulletCols n p c) (S : Finset (Fin (a - 1 + ∑ j, c j)))
    (hS : S.card = ∑ j, c j) (T_b : TauCeti.StandardYoungTableau (bulletDiagram c hc))
    (T : BatterySYT (rectangle n m) a (p + 1)) (hsum : ∑ j, pivotCols hp ha T j = ∑ j, c j)
    (hS_iff : ∀ k (hk₁ : k < a - 1 + ∑ j, pivotCols hp ha T j) (hk₂ : k < a - 1 + ∑ j, c j),
      ⟨k, hk₁⟩ ∈ pivotS hp ha T ↔ ⟨k, hk₂⟩ ∈ S)
    (hT : ∀ i j (h₂ : (i, j) ∈ bulletDiagram c hc) (hi : i < n) (hj : j < m),
      (T ⟨(i + a, j), mem_battery_rect hi hj⟩).1 =
        (S.orderIsoOfFin (hS.trans (card_bulletDiagram c hc).symm) (T_b ⟨(i, j), h₂⟩)).1.1) :
    ∀ i j (h₁ : (i, j) ∈ bulletDiagram (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T))
      (h₂ : (i, j) ∈ bulletDiagram c hc), (pivotTb hp ha T ⟨(i, j), h₁⟩).1 = (T_b ⟨(i, j), h₂⟩).1 :=
  fun i j h₁ h₂ ↦ by
    have heq := pivotTb_apply hp ha T ⟨(i, j), h₁⟩
    have hr := mem_rectangle_iff.mp (bulletDiagram_le_rectangle hc hp.le h₂)
    rw [pivotBCell_apply hp ha T ⟨(i, j), h₁⟩ hr.1 hr.2, hT i j h₂ hr.1 hr.2] at heq
    have hk : (bulletDiagram (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T)).card =
        (bulletDiagram c hc).card := by rw [card_bulletDiagram, card_bulletDiagram, hsum]
    exact subst_s_eq_apply (congrArg (a - 1 + ·) hsum) hk hS_iff _ _ heq

private lemma pivotTc_pivotInvFun {m n a p : ℕ} (hp : p < m) (ha : 1 ≤ a)
    {c : Fin p → ℕ} (hc : IsBulletCols n p c)
    (T_c : TauCeti.StandardYoungTableau (circleDiagram m n c hc))
    (T : BatterySYT (rectangle n m) a (p + 1))
    (hT : ∀ i j (h₂ : (i, j) ∈ circleDiagram m n c hc) (hi : n - 1 - i < n) (hj : m - 1 - j < m),
      (T ⟨(n - 1 - i + a, m - 1 - j), mem_battery_rect hi hj⟩).1 =
        n * m + a - 1 - (T_c ⟨(i, j), h₂⟩).1) :
    ∀ i j (h₁ : (i, j) ∈ circleDiagram m n (pivotCols hp ha T) (isBulletCols_pivotCols hp ha T))
      (h₂ : (i, j) ∈ circleDiagram m n c hc),
      (pivotTc hp ha T ⟨(i, j), h₁⟩).1 = (T_c ⟨(i, j), h₂⟩).1 := fun i j h₁ h₂ ↦ by
  obtain ⟨h2i, h2j, _⟩ := mem_circleDiagram_iff.mp h₂
  rw [pivotTc_apply hp ha T ⟨(i, j), h₁⟩ (by dsimp; omega) (by dsimp; omega),
    hT i j h₂ (by omega) (by omega)]
  have := tc_lt hp.le hc T_c ⟨(i, j), h₂⟩; omega

private lemma batterySYTPivotEquiv_right_inv {m n a p : ℕ} (hp : p < m) (ha : 1 ≤ a)
    (q : PivotState m n a p) :
    ⟨⟨pivotCols hp ha (pivotInvFun hp ha q), isBulletCols_pivotCols hp ha (pivotInvFun hp ha q)⟩,
      ⟨pivotS hp ha (pivotInvFun hp ha q), card_pivotS hp ha (pivotInvFun hp ha q)⟩,
      pivotTb hp ha (pivotInvFun hp ha q), pivotTc hp ha (pivotInvFun hp ha q)⟩ = q := by
  rcases q with ⟨⟨c, hc⟩, ⟨S, hS⟩, T_b, T_c⟩
  have hc_fun := pivotCols_pivotInvFun hp ha hc S hS T_b T_c
  have hc_eq : (⟨pivotCols hp ha (pivotInvFun hp ha ⟨⟨c, hc⟩, ⟨S, hS⟩, T_b, T_c⟩),
      isBulletCols_pivotCols hp ha _⟩ : {c : Fin p → ℕ // IsBulletCols n p c}) = ⟨c, hc⟩ :=
    Subtype.ext hc_fun
  have hsum : ∑ j, pivotCols hp ha (pivotInvFun hp ha ⟨⟨c, hc⟩, ⟨S, hS⟩, T_b, T_c⟩) j =
      ∑ j, c j := congrArg (∑ j, · j) hc_fun
  have hS_iff := pivotS_pivotInvFun_iff hp ha hc S hS T_b T_c rfl hc_fun
  refine sigma_prod_eq_of_fst hc_eq (sigma_triple_transport hc_eq hS_iff
    (pivotTb_pivotInvFun hp ha hc S hS T_b _ hsum hS_iff fun i j h₂ hi hj ↦ ?_)
    (pivotTc_pivotInvFun hp ha hc T_c _ fun i j h₂ hi hj ↦ ?_))
  · have h₂' : ((i + a) - a, j) ∈ bulletDiagram c hc := by rwa [Nat.add_sub_cancel]
    have hval := pivotInvFun_apply hp ha ⟨⟨c, hc⟩, ⟨S, hS⟩, T_b, T_c⟩
      ⟨(i + a, j), mem_battery_rect hi hj⟩
    dsimp only at hval; rw [pivotInvVal_bullet ha hc S hS T_b T_c (Nat.le_add_left a i) h₂'] at hval
    have hsub : ∀ h', (⟨((i + a) - a, j), h'⟩ : ↥(bulletDiagram c hc).cells) = ⟨(i, j), h₂⟩ :=
      fun _ ↦ Subtype.ext (Prod.ext (Nat.add_sub_cancel i a) rfl)
    exact hval.trans (by rw [hsub _])
  · obtain ⟨h2i, h2j, _⟩ := mem_circleDiagram_iff.mp h₂
    have hnb : ((n - 1 - i + a) - a, m - 1 - j) ∉ bulletDiagram c hc := by
      rw [Nat.add_sub_cancel]
      exact (rot_mem_circleDiagram_iff (i := n - 1 - i) (j := m - 1 - j)
        (by omega) (by omega)).mp (by simpa [show n - 1 - (n - 1 - i) = i by omega,
          show m - 1 - (m - 1 - j) = j by omega] using h₂)
    have hval := pivotInvFun_apply hp ha ⟨⟨c, hc⟩, ⟨S, hS⟩, T_b, T_c⟩
      ⟨(n - 1 - i + a, m - 1 - j), mem_battery_rect hi hj⟩
    dsimp only at hval
    rw [pivotInvVal_nonbullet ha hc S hS T_b T_c (Nat.le_add_left a _) hnb] at hval
    have hsub : ∀ h', (⟨(n - 1 - ((n - 1 - i + a) - a), m - 1 - (m - 1 - j)), h'⟩ :
        ↥(circleDiagram m n c hc).cells) = ⟨(i, j), h₂⟩ :=
      fun _ ↦ Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact hval.trans (by rw [hsub _])

/-- **Unified pivot-cell decomposition bijection** for standard Young tableaux of rectangular
battery shape `[(m^n), a, p + 1]` (`p < m`, `1 ≤ n`, `1 ≤ a`). -/
noncomputable def batterySYTPivotEquiv (m n a p : ℕ) (hp : p < m) (_hn : 1 ≤ n) (ha : 1 ≤ a) :
    BatterySYT (rectangle n m) a (p + 1) ≃
      Σ c : {c : Fin p → ℕ // IsBulletCols n p c},
        {S : Finset (Fin (a - 1 + ∑ j, c.1 j)) // S.card = ∑ j, c.1 j} ×
          TauCeti.StandardYoungTableau (bulletDiagram c.1 c.2) ×
          TauCeti.StandardYoungTableau (circleDiagram m n c.1 c.2) where
  toFun T := ⟨⟨pivotCols hp ha T, isBulletCols_pivotCols hp ha T⟩,
    ⟨pivotS hp ha T, card_pivotS hp ha T⟩, pivotTb hp ha T, pivotTc hp ha T⟩
  invFun := pivotInvFun hp ha
  left_inv := batterySYTPivotEquiv_left_inv hp ha
  right_inv := batterySYTPivotEquiv_right_inv hp ha

private lemma card_subtype_finset_card {n k : ℕ} :
    Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
  have e : {S : Finset (Fin n) // S.card = k} ≃
      ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n))) :=
    ⟨fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩,
      fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Pivot-cell summation over the subtype `{c : Fin p → ℕ // IsBulletCols n p c}`. -/
theorem rectBatteryCount_eq_sum_subtype (m n a p : ℕ) (hp : p < m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    rectBatteryCount m n a (p + 1) =
      ∑ c : {c : Fin p → ℕ // IsBulletCols n p c},
        (a + (∑ j, c.1 j) - 1).choose (∑ j, c.1 j) *
          TauCeti.standardCount (bulletDiagram c.1 c.2) *
          TauCeti.standardCount (circleDiagram m n c.1 c.2) := by
  rw [rectBatteryCount_def, batteryCount_def, cellSYTCount_def,
    Fintype.card_congr (batterySYTPivotEquiv m n a p hp hn ha), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_prod, card_subtype_finset_card,
    ← TauCeti.standardCount_def, ← TauCeti.standardCount_def,
    show a - 1 + ∑ j, c.1 j = a + (∑ j, c.1 j) - 1 by omega, mul_assoc]

/-- **Unified pivot-cell decomposition sum** over `bulletColsFinset n p` for
`[(m^n), a, p + 1]`. -/
theorem rectBatteryCount_eq_sum_bulletCols (m n a p : ℕ) (hp : p < m) (hn : 1 ≤ n)
    (ha : 1 ≤ a) :
    rectBatteryCount m n a (p + 1) =
      ∑ c ∈ (bulletColsFinset n p).attach,
        (a + (∑ j, c.1 j) - 1).choose (∑ j, c.1 j) *
          TauCeti.standardCount (bulletDiagram c.1 (mem_bulletColsFinset.mp c.2)) *
          TauCeti.standardCount (circleDiagram m n c.1 (mem_bulletColsFinset.mp c.2)) := by
  rw [rectBatteryCount_eq_sum_subtype m n a p hp hn ha]
  refine Finset.sum_bij (fun c _ ↦ ⟨c.1, mem_bulletColsFinset.mpr c.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x // x ∈ bulletColsFinset n p} → _) h))
    (fun c _ ↦ ⟨⟨c.1, mem_bulletColsFinset.mp c.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

end PivotBijection

end Papers.arxiv_2206_11901

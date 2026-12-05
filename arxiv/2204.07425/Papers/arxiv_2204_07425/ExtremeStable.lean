module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07425.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
import PaperLib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extreme Support-Stable Sets, Critical Parameters, and DM Decomposition

Formalizes the convex polygon `convSupportStable A r c`, its extreme-point chain
`Lemma 3.1`, critical parameters, and the Dulmage–Mendelsohn decomposition `Lemma 3.2` from
Section 3 of Hayashi–Hirai–Sakabe, *"Finding Hall Blockers by Matrix Scaling"*
(`matrixscaling_rev.tex`, `arXiv:2204.07425v2`, lines 868–974;
illustrated in `diagram1.pdf`), under standard Lean axioms.

## Main declarations & source correspondence

- `stablePoint`, `stablePointSet`, `convSupportStable`: image of support-stable pairs and its
  convex hull `Conv S` (, `matrixscaling_rev.tex:871-876`).
- `IsExtremeStable`, `extremePointSeq`, `extremeRowSet`, `extremeColSet`, `extreme_stable_order`:
  `Lemma 3.1` (, `matrixscaling_rev.tex:892-898`).
- `extremeRowBlock`, `extremeColBlock`, `dm_block_approxScalable`, `dm_slope_strictMono`:
  Dulmage–Mendelsohn block partition and `Lemma 3.2` (,
  `matrixscaling_rev.tex:932-954`). -/

public section
namespace Papers.arxiv_2204_07425
open Matrix

section ConvexPolygon
variable {ι κ : Type*}
/-- Image `(∑ i ∈ X, r i, ∑ j ∈ Y, c j)` of a pair `(X, Y)` in `ℝ × ℝ`. -/
def stablePoint (r : ι → ℝ) (c : κ → ℝ) (X : Finset ι) (Y : Finset κ) : ℝ × ℝ :=
  (∑ i ∈ X, r i, ∑ j ∈ Y, c j)
/-- Definitional equality for `stablePoint`. -/
theorem stablePoint_def (r : ι → ℝ) (c : κ → ℝ) :
    stablePoint r c = fun X Y ↦ (∑ i ∈ X, r i, ∑ j ∈ Y, c j) := by rfl
@[simp, grind =] theorem stablePoint_apply (r : ι → ℝ) (c : κ → ℝ) (X : Finset ι) (Y : Finset κ) :
    stablePoint r c X Y = (∑ i ∈ X, r i, ∑ j ∈ Y, c j) := by rfl
/-- Additivity of `stablePoint` under uncrossing `(X ∩ X', Y ∪ Y')` and `(X ∪ X', Y ∩ Y')`. -/
theorem stablePoint_add_inter_union [DecidableEq ι] [DecidableEq κ] (r : ι → ℝ) (c : κ → ℝ)
    (X X' : Finset ι) (Y Y' : Finset κ) : stablePoint r c X Y + stablePoint r c X' Y' =
      stablePoint r c (X ∩ X') (Y ∪ Y') + stablePoint r c (X ∪ X') (Y ∩ Y') := by
  ext <;> simp <;> linarith [Finset.sum_union_inter (s₁ := X) (s₂ := X') (f := r),
    Finset.sum_union_inter (s₁ := Y) (s₂ := Y') (f := c)]
/-- Image in `ℝ × ℝ` of all support-stable pairs `(X, Y)` of `A`. -/
def stablePointSet (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ (X : Finset ι) (Y : Finset κ), IsSupportStable A X Y ∧ z = stablePoint r c X Y}
/-- Definitional equality for `stablePointSet`. -/
theorem stablePointSet_def (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) : stablePointSet A r c =
    {z | ∃ (X : Finset ι) (Y : Finset κ), IsSupportStable A X Y ∧ z = stablePoint r c X Y} := by
  rfl
@[simp, grind =] theorem mem_stablePointSet_iff {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {z : ℝ × ℝ} : z ∈ stablePointSet A r c ↔ ∃ (X : Finset ι) (Y : Finset κ),
      IsSupportStable A X Y ∧ z = stablePoint r c X Y := by rw [stablePointSet_def]; rfl
/-- `stablePointSet A r c` is finite when row and column index types are finite. -/
theorem stablePointSet_finite [Finite ι] [Finite κ] (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    (stablePointSet A r c).Finite :=
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  (Set.finite_range fun p : Finset ι × Finset κ ↦ stablePoint r c p.1 p.2).subset
    fun _ ⟨X, Y, _, h⟩ ↦ ⟨(X, Y), h.symm⟩
/-- Convex hull of the images of support-stable pairs of `A`. -/
def convSupportStable (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (stablePointSet A r c)
/-- Definitional equality for `convSupportStable`. -/
theorem convSupportStable_def (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    convSupportStable A r c = convexHull ℝ (stablePointSet A r c) := by rfl
/-- `convSupportStable A r c` is compact when `ι` and `κ` are finite. -/
theorem isCompact_convSupportStable [Finite ι] [Finite κ] (A : Matrix ι κ ℝ) (r : ι → ℝ)
    (c : κ → ℝ) : IsCompact (convSupportStable A r c) :=
  (stablePointSet_finite A r c).isCompact_convexHull ℝ
/-- `convSupportStable A r c` is convex. -/
theorem convex_convSupportStable (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    Convex ℝ (convSupportStable A r c) := convex_convexHull ℝ (stablePointSet A r c)
/-- `convSupportStable A r c` lies inside the box `[0, ∑ i, r i] × [0, ∑ j, c j]`. -/
theorem convSupportStable_subset_box [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {r : ι → ℝ}
    {c : κ → ℝ} (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) :
    convSupportStable A r c ⊆ Set.Icc 0 (∑ i, r i) ×ˢ Set.Icc 0 (∑ j, c j) := convexHull_min
  (fun _ ⟨_, _, _, h⟩ ↦ h ▸ ⟨⟨Finset.sum_nonneg fun i _ ↦ hr i, Finset.sum_le_univ_sum_of_nonneg
    hr⟩, ⟨Finset.sum_nonneg fun j _ ↦ hc j, Finset.sum_le_univ_sum_of_nonneg hc⟩⟩)
  ((convex_Icc _ _).prod (convex_Icc _ _))
/-- `convSupportStable A r c` is downward-closed in `[0, ∞)²`. -/
theorem rect_subset_convSupportStable {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {z : ℝ × ℝ}
    (hz : z ∈ convSupportStable A r c) :
    Set.Icc 0 z.1 ×ˢ Set.Icc 0 z.2 ⊆ convSupportStable A r c := by
  have hcd {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ∃ s ∈ Set.Icc (0 : ℝ) 1, s * b = a :=
    (ha.trans hab).eq_or_lt.elim (fun _ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩) fun hb ↦
      ⟨a / b, ⟨div_nonneg ha hb.le, (div_le_one hb).mpr hab⟩, div_mul_cancel₀ _ hb.ne'⟩
  rintro ⟨u, v⟩ ⟨⟨hu0, huz⟩, ⟨hv0, hvz⟩⟩; obtain ⟨s, hs, rfl⟩ := hcd hu0 huz
  obtain ⟨t, ht, rfl⟩ := hcd hv0 hvz
  let L := (s • LinearMap.fst ℝ ℝ ℝ).prod (t • LinearMap.snd ℝ ℝ ℝ)
  refine convexHull_min ?_ ((convex_convSupportStable A r c).linear_preimage L) hz
  rintro _ ⟨X, Y, hXY, rfl⟩; let cc := convex_convSupportStable A r c
  let cs {U V} (h : IsSupportStable A U V) :=
    subset_convexHull ℝ (stablePointSet A r c) ⟨U, V, h, rfl⟩
  have hL (p : ℝ × ℝ) : L p = (s * p.1, t * p.2) := rfl
  rw [Set.mem_preimage]; convert cc (cc (cs (isSupportStable_empty_left A ∅))
      (cs (isSupportStable_empty_right A X)) (sub_nonneg.mpr hs.2) hs.1 (by ring))
    (cc (cs (isSupportStable_empty_left A Y)) (cs hXY) (sub_nonneg.mpr hs.2) hs.1 (by ring))
    (sub_nonneg.mpr ht.2) ht.1 (by ring) using 1
  ext <;> rw [hL] <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, stablePoint_apply, Finset.sum_empty] <;> ring
/-- `(X, Y)` is extreme if `(r(X), c(Y))` is a nonzero extreme point of `convSupportStable`. -/
def IsExtremeStable (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (X : Finset ι) (Y : Finset κ) :
    Prop := IsSupportStable A X Y ∧ stablePoint r c X Y ≠ (0, 0) ∧
      stablePoint r c X Y ∈ (convSupportStable A r c).extremePoints ℝ
/-- Definitional equality for `IsExtremeStable`. -/
theorem isExtremeStable_def (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (X : Finset ι)
    (Y : Finset κ) : IsExtremeStable A r c X Y = (IsSupportStable A X Y ∧
      stablePoint r c X Y ≠ (0, 0) ∧
      stablePoint r c X Y ∈ (convSupportStable A r c).extremePoints ℝ) := by rfl
@[simp, grind =] theorem isExtremeStable_iff {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {X : Finset ι} {Y : Finset κ} : IsExtremeStable A r c X Y ↔ IsSupportStable A X Y ∧
      stablePoint r c X Y ≠ (0, 0) ∧
      stablePoint r c X Y ∈ (convSupportStable A r c).extremePoints ℝ := by
  rw [isExtremeStable_def]
/-- Parametric objective `(1 - λ) r(X) + λ c(Y)` on pairs `(X, Y)`. -/
def parametricObj (r : ι → ℝ) (c : κ → ℝ) (lam : ℝ) (X : Finset ι) (Y : Finset κ) : ℝ :=
  (1 - lam) * ∑ i ∈ X, r i + lam * ∑ j ∈ Y, c j
/-- Definitional equality for `parametricObj`. -/
theorem parametricObj_def (r : ι → ℝ) (c : κ → ℝ) (lam : ℝ) :
    parametricObj r c lam = fun X Y ↦ (1 - lam) * ∑ i ∈ X, r i + lam * ∑ j ∈ Y, c j := by rfl
@[simp, grind =] theorem parametricObj_apply (r : ι → ℝ) (c : κ → ℝ) (lam : ℝ) (X : Finset ι)
    (Y : Finset κ) : parametricObj r c lam X Y = (1 - lam) * ∑ i ∈ X, r i + lam * ∑ j ∈ Y, c j :=
  by rfl
private def linObj (lam : ℝ) (z : ℝ × ℝ) : ℝ := (1 - lam) * z.1 + lam * z.2
private lemma convexHull_face_comb {S T : Finset (ℝ × ℝ)} {z : ℝ × ℝ}
    (hz : z ∈ convexHull ℝ (S : Set (ℝ × ℝ))) {lam M : ℝ} (hle : ∀ y ∈ S, linObj lam y ≤ M)
    (hlt : ∀ y ∈ S, y ∉ T → linObj lam y < M) (hTS : T ⊆ S) : linObj lam z ≤ M ∧
      (linObj lam z = M → ∃ w : ℝ × ℝ → ℝ,
        (∀ y ∈ T, 0 ≤ w y) ∧ ∑ y ∈ T, w y = 1 ∧ ∑ y ∈ T, w y • y = z) := by
  classical obtain ⟨w, hw0, hw1, hwz⟩ := Finset.mem_convexHull'.mp hz
  have hlin : linObj lam z = ∑ y ∈ S, w y * linObj lam y := by
    rw [← hwz]; simp only [linObj, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hlin.trans_le ((Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hle y hy)
    (hw0 y hy)).trans_eq (by rw [← Finset.sum_mul, hw1, one_mul])), fun heq ↦ ?_⟩
  have h0 y (hy : y ∈ S) (hyT : y ∉ T) : w y = 0 := by_contra fun h ↦ (hlt y hy hyT).ne
    (sub_eq_zero.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦ mul_nonneg
      (hw0 y hy) (sub_nonneg.mpr (hle y hy))).mp (by simp_rw [mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hw1, one_mul, ← hlin, heq, sub_self]) y hy)).resolve_left h)).symm
  exact ⟨w, fun y hy ↦ hw0 y (hTS hy), by rw [← hw1, ← Finset.sum_subset hTS h0],
    by rw [← hwz, ← Finset.sum_subset hTS fun y hy hyT ↦ by simp [h0 y hy hyT]]⟩
private lemma eq_of_subset_of_sum_ge {α : Type*} {S T : Finset α} {f : α → ℝ} (hf : ∀ x, 0 < f x)
    (hST : S ⊆ T) (hge : ∑ x ∈ T, f x ≤ ∑ x ∈ S, f x) : S = T :=
  Finset.Subset.antisymm hST fun x hx ↦ by_contra fun hxS ↦
    (Finset.sum_lt_sum_of_subset hST hx hxS (hf x) fun _ _ _ ↦ (hf _).le).not_ge hge
private lemma extremePoints_of_bounds {S : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hz : z ∈ S) (s₁ s₂ : ℝ)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (h1 : ∀ w ∈ S, s₁ * w.1 ≤ s₁ * z.1)
    (h2 : ∀ w ∈ S, s₂ * w.2 ≤ s₂ * z.2) : z ∈ S.extremePoints ℝ :=
  mem_extremePoints_iff_left.mpr ⟨hz, fun z₁ hz₁ z₂ hz₂ ⟨a, b, ha, hb, hab, hs⟩ ↦
    let f {x₁ x₂ x s : ℝ} (h : a * x₁ + b * x₂ = x) (l₁ : s * x₁ ≤ s * x) (l₂ : s * x₂ ≤ s * x)
        (hs₀ : s ≠ 0) : x₁ = x := mul_left_cancel₀ hs₀ <| by
      nlinarith [mul_le_mul_of_nonneg_left l₁ ha.le, mul_le_mul_of_nonneg_left l₂ hb.le,
        show a * (s * x₁) + b * (s * x₂) = (a + b) * (s * x) by rw [hab, one_mul, ← h]; ring]
    Prod.ext (f (congrArg Prod.fst hs) (h1 z₁ hz₁) (h1 z₂ hz₂) hs₁)
      (f (congrArg Prod.snd hs) (h2 z₁ hz₁) (h2 z₂ hz₂) hs₂)⟩
/-- The origin `(0, 0)` is an extreme point of `convSupportStable A r c`. -/
theorem zero_mem_extremePoints_convSupportStable [Finite ι] [Finite κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) :
    (0 : ℝ × ℝ) ∈ (convSupportStable A r c).extremePoints ℝ :=
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  let bx := convSupportStable_subset_box (A := A) hr hc
  extremePoints_of_bounds (subset_convexHull ℝ _ ⟨∅, ∅, isSupportStable_empty_left A ∅, by ext <;>
    simp⟩) (-1) (-1) (by norm_num) (by norm_num) (fun _ w ↦ by simpa using neg_le_neg (bx w).1.1)
    (fun _ w ↦ by simpa using neg_le_neg (bx w).2.1)
/-- `(Finset.univ, ∅)` is an extreme support-stable pair. -/
theorem isExtremeStable_univ_empty [Fintype ι] [Finite κ] [Nonempty ι] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 ≤ c j) :
    IsExtremeStable A r c Finset.univ ∅ := let _ := Fintype.ofFinite κ
  let bx := convSupportStable_subset_box (A := A) (fun i ↦ (hr i).le) hc
  ⟨isSupportStable_empty_right A _, by simp [(Finset.sum_pos (fun i _ ↦ hr i)
    Finset.univ_nonempty).ne'], extremePoints_of_bounds (subset_convexHull ℝ _ ⟨_, _,
    isSupportStable_empty_right A _, rfl⟩) 1 (-1) one_ne_zero (by norm_num)
    (fun _ w ↦ by simpa using (bx w).1.2) (fun _ w ↦ by simpa using neg_le_neg (bx w).2.1)⟩
/-- `(∅, Finset.univ)` is an extreme support-stable pair. -/
theorem isExtremeStable_empty_univ [Finite ι] [Fintype κ] [Nonempty κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 < c j) :
    IsExtremeStable A r c ∅ Finset.univ := let _ := Fintype.ofFinite ι
  let bx := convSupportStable_subset_box (A := A) hr fun j ↦ (hc j).le
  ⟨isSupportStable_empty_left A _, by simp [(Finset.sum_pos (fun j _ ↦ hc j)
    Finset.univ_nonempty).ne'], extremePoints_of_bounds (subset_convexHull ℝ _ ⟨_, _,
    isSupportStable_empty_left A _, rfl⟩) (-1) 1 (by norm_num) one_ne_zero
    (fun _ w ↦ by simpa using neg_le_neg (bx w).1.1) (fun _ w ↦ by simpa using (bx w).2.2)⟩
private lemma extreme_fst_not_lt {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {z w : ℝ × ℝ}
    (hze : z ∈ (convSupportStable A r c).extremePoints ℝ) (hw : w ∈ convSupportStable A r c)
    (hz1 : 0 < z.1) (hz2 : 0 ≤ z.2) (hzw2 : z.2 ≤ w.2) : w.1 ≤ z.1 :=
  le_of_not_gt fun h ↦ let u := hz1.trans h; let rc := rect_subset_convSupportStable hw
  hz1.ne' (congrArg Prod.fst ((mem_extremePoints.mp hze).2 (0, z.2) (rc ⟨⟨le_rfl, u.le⟩, ⟨hz2,
    hzw2⟩⟩) (w.1, z.2) (rc ⟨⟨u.le, le_rfl⟩, ⟨hz2, hzw2⟩⟩) ⟨1 - z.1 / w.1, z.1 / w.1, sub_pos.mpr
    ((div_lt_one u).mpr h), div_pos hz1 u, by ring,
    by ext <;> dsimp <;> field_simp [u.ne'] <;> ring⟩).1).symm
private lemma extreme_snd_not_lt {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {z w : ℝ × ℝ}
    (hze : z ∈ (convSupportStable A r c).extremePoints ℝ) (hw : w ∈ convSupportStable A r c)
    (hz2 : 0 < z.2) (hz1 : 0 ≤ z.1) (hzw1 : z.1 ≤ w.1) : w.2 ≤ z.2 :=
  le_of_not_gt fun h ↦ let u := hz2.trans h; let rc := rect_subset_convSupportStable hw
  hz2.ne' (congrArg Prod.snd ((mem_extremePoints.mp hze).2 (z.1, 0) (rc ⟨⟨hz1, hzw1⟩, ⟨le_rfl,
    u.le⟩⟩) (z.1, w.2) (rc ⟨⟨hz1, hzw1⟩, ⟨u.le, le_rfl⟩⟩) ⟨1 - z.2 / w.2, z.2 / w.2, sub_pos.mpr
    ((div_lt_one u).mpr h), div_pos hz2 u, by ring,
    by ext <;> dsimp <;> field_simp [u.ne'] <;> ring⟩).1).symm
/-- Every extreme support-stable pair `(X, Y)` satisfies `Y = nonadjColFinset A X`. -/
theorem IsExtremeStable.eq_nonadjColFinset [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) {X : Finset ι} {Y : Finset κ} (h : IsExtremeStable A r c X Y) :
    Y = nonadjColFinset A X := (eq_or_ne Y ∅).elim (fun hY ↦ by
  subst hY; have hX := eq_of_subset_of_sum_ge hr (Finset.subset_univ X) (extreme_fst_not_lt h.2.2
    (subset_convexHull ℝ _ ⟨_, ∅, isSupportStable_empty_right A _, rfl⟩) (Finset.sum_pos
    (fun i _ ↦ hr i) (Finset.nonempty_iff_ne_empty.mpr fun e ↦ h.2.1 (by subst e; simp))) le_rfl
    le_rfl)
  exact (Finset.eq_empty_iff_forall_notMem.mpr fun j₀ hj₀ ↦ (hA_col j₀).ne'
    (Finset.sum_eq_zero fun i _ ↦
      (mem_nonadjColFinset_iff.mp hj₀) i (hX ▸ Finset.mem_univ i))).symm)
  fun hYe ↦ eq_of_subset_of_sum_ge hc (isSupportStable_iff_subset_nonadjColFinset.mp h.1)
    (extreme_snd_not_lt h.2.2 (subset_convexHull ℝ _ ⟨X, _, isSupportStable_nonadjColFinset A X,
      rfl⟩) (Finset.sum_pos (fun j _ ↦ hc j) (Finset.nonempty_iff_ne_empty.mpr hYe))
      (Finset.sum_nonneg fun i _ ↦ (hr i).le) le_rfl)
end ConvexPolygon

section OrderedExtremePoints
private lemma nonempty_of_row_pos {ι κ : Type*} [Fintype κ] [Nonempty ι] {A : Matrix ι κ ℝ}
    (h : ∀ i, 0 < ∑ j, A i j) : Nonempty κ :=
  not_isEmpty_iff.mp fun _ ↦ let ⟨i⟩ := ‹Nonempty ι›; (h i).ne' (by simp)
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
section OrderedExplicit
variable (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
/-- Finite set of all nonzero extreme points of `convSupportStable A r c`. -/
noncomputable def extremePointFinset : Finset (ℝ × ℝ) := by
  classical exact ((Finset.univ : Finset (Finset ι × Finset κ)).image fun p ↦
    stablePoint r c p.1 p.2).filter fun z ↦
      z ≠ (0, 0) ∧ z ∈ (convSupportStable A r c).extremePoints ℝ
/-- Definitional equality for `extremePointFinset`. -/
theorem extremePointFinset_def : extremePointFinset A r c = (by
    classical exact ((Finset.univ : Finset (Finset ι × Finset κ)).image fun p ↦
      stablePoint r c p.1 p.2).filter fun z ↦
        z ≠ (0, 0) ∧ z ∈ (convSupportStable A r c).extremePoints ℝ) := by rfl
/-- Number of segments of `convSupportStable A r c` (one less than nonzero extreme points). -/
noncomputable def extremeCount : ℕ := (extremePointFinset A r c).card - 1
/-- Definitional equality for `extremeCount`. -/
theorem extremeCount_def : extremeCount A r c = (extremePointFinset A r c).card - 1 := by rfl
private noncomputable def extremeSndFinset (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    Finset ℝ := by classical exact (extremePointFinset A r c).image Prod.snd
/-- Sorted sequence of nonzero extreme points of `convSupportStable A r c`. -/
noncomputable def extremePointSeq (k : Fin (extremeCount A r c + 1)) : ℝ × ℝ := by
  classical exact if h : (extremeSndFinset A r c).card = extremeCount A r c + 1 then
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (extremeSndFinset A r c) h k)).choose else (0, 0)
/-- Critical parameter `λ_k = s_k / (1 + s_k)` for the `k`-th slope segment of `Conv S`. -/
noncomputable def extremeCritParam (k : Fin (extremeCount A r c)) : ℝ :=
  let z₀ := extremePointSeq A r c k.castSucc; let z₁ := extremePointSeq A r c k.succ
  let s := (z₀.1 - z₁.1) / (z₁.2 - z₀.2); s / (1 + s)
/-- Definitional equality for `extremeCritParam`. -/
theorem extremeCritParam_def (k : Fin (extremeCount A r c)) : extremeCritParam A r c k =
    let z₀ := extremePointSeq A r c k.castSucc; let z₁ := extremePointSeq A r c k.succ
    let s := (z₀.1 - z₁.1) / (z₁.2 - z₀.2); s / (1 + s) := by rfl
end OrderedExplicit
@[simp, grind =] theorem mem_extremePointFinset_iff {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {z : ℝ × ℝ} : z ∈ extremePointFinset A r c ↔
      z ≠ (0, 0) ∧ z ∈ (convSupportStable A r c).extremePoints ℝ := by
  classical rw [extremePointFinset_def, Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
  rintro ⟨_, hz⟩; obtain ⟨X, Y, _, rfl⟩ := extremePoints_convexHull_subset hz
  exact ⟨(X, Y), Finset.mem_univ _, rfl⟩
private lemma extremePointFinset_eq_of_le {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) {z z' : ℝ × ℝ} (hz : z ∈ extremePointFinset A r c)
    (hz' : z' ∈ extremePointFinset A r c) (h1 : z.1 ≤ z'.1) (h2 : z.2 ≤ z'.2) : z = z' := by
  classical obtain ⟨hz0, hze⟩ := mem_extremePointFinset_iff.mp hz
  have hz'e := (mem_extremePointFinset_iff.mp hz').2
  obtain ⟨X', Y', hX'Y', hz'eq⟩ := extremePoints_convexHull_subset hz'e
  have bx := convSupportStable_subset_box (A := A) (fun i ↦ (hr i).le) (fun j ↦ (hc j).le)
    (extremePoints_subset hze)
  refine Prod.ext (bx.1.1.lt_or_eq.elim (fun p ↦ le_antisymm h1 (extreme_fst_not_lt hze
    (extremePoints_subset hz'e) p bx.2.1 h2)) fun hz1 ↦ ?_) (bx.2.1.lt_or_eq.elim (fun p ↦
    le_antisymm h2 (extreme_snd_not_lt hze (extremePoints_subset hz'e) p bx.1.1 h1)) fun hz2 ↦ ?_)
  · have hYu := eq_of_subset_of_sum_ge hc (Finset.subset_univ Y') <| by
      simpa [hz'eq] using (extreme_snd_not_lt hze (subset_convexHull ℝ _ ⟨∅, Finset.univ,
        isSupportStable_empty_left A _, rfl⟩) (bx.2.1.lt_of_ne' fun h0 ↦ hz0
        (Prod.ext hz1.symm h0)) bx.1.1 hz1.ge).trans h2
    simp [← hz1, hz'eq, Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ (hA_row i).ne'
      (Finset.sum_eq_zero fun j _ ↦ (isSupportStable_iff.mp hX'Y') i hi j (hYu ▸ by simp))]
  · have hXu := eq_of_subset_of_sum_ge hr (Finset.subset_univ X') <| by
      simpa [hz'eq] using (extreme_fst_not_lt hze (subset_convexHull ℝ _ ⟨Finset.univ, ∅,
        isSupportStable_empty_right A _, rfl⟩) (bx.1.1.lt_of_ne' fun h0 ↦ hz0
        (Prod.ext h0 hz2.symm)) bx.2.1 hz2.ge).trans h1
    simp [← hz2, hz'eq, Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ (hA_col j).ne'
      (Finset.sum_eq_zero fun i _ ↦ (isSupportStable_iff.mp hX'Y') i (hXu ▸ by simp) j hj)]
private lemma extremePointFinset_snd_inj {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) {z z' : ℝ × ℝ} (hz : z ∈ extremePointFinset A r c)
    (hz' : z' ∈ extremePointFinset A r c) (h2 : z.2 = z'.2) : z = z' := (le_total z.1 z'.1).elim
  (extremePointFinset_eq_of_le hA_row hA_col hr hc hz hz' · h2.le)
  fun h1 ↦ (extremePointFinset_eq_of_le hA_row hA_col hr hc hz' hz h1 h2.ge).symm
private lemma fin_chain_lt {N : ℕ} {f : Fin N → ℝ} {i j : Fin N} (hij : i < j)
    (hs : ∀ l (hl : l + 1 < N), i.1 ≤ l → l + 1 ≤ j.1 → f ⟨l, by omega⟩ < f ⟨l + 1, hl⟩) :
    f i < f j := by
  suffices ∀ k (hk : k < N), i.1 < k → k ≤ j.1 → f i < f ⟨k, hk⟩ from this j.1 j.2 hij le_rfl
  intro k hk hik hkj; induction k, hik using Nat.le_induction with
  | base => exact hs i.1 hk le_rfl hkj
  | succ m _ ih => exact (ih (by omega) (by omega)).trans (hs m hk (by omega) hkj)
section OrderedStanding
variable [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
  (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
  (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
include hA_row hr hc
/-- `1 ≤ extremeCount A r c` from the endpoints `(∑ i, r i, 0)` and `(0, ∑ j, c j)`. -/
theorem one_le_extremeCount : 1 ≤ extremeCount A r c := by
  classical have := nonempty_of_row_pos hA_row; rw [extremeCount_def]
  exact Nat.le_sub_of_add_le <| Finset.one_lt_card.mpr ⟨(∑ i, r i, (0 : ℝ)),
    mem_extremePointFinset_iff.mpr (by simpa using (isExtremeStable_univ_empty (A := A) hr fun j ↦
      (hc j).le).2), ((0 : ℝ), ∑ j, c j), mem_extremePointFinset_iff.mpr (by simpa using
      (isExtremeStable_empty_univ (A := A) (fun i ↦ (hr i).le) hc).2), fun e ↦
    (Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty).ne' (congrArg Prod.fst e)⟩
/-- `(extremePointFinset A r c).card = extremeCount A r c + 1`. -/
theorem card_extremePointFinset_eq : (extremePointFinset A r c).card = extremeCount A r c + 1 :=
  have h1 := one_le_extremeCount hA_row hr hc; by rw [extremeCount_def] at h1 ⊢; omega
include hA_col
private lemma card_snd_extremePointFinset_eq :
    (extremeSndFinset A r c).card = extremeCount A r c + 1 := by
  classical rw [extremeSndFinset, Finset.card_image_of_injOn fun _ hz₁ _ hz₂ ↦
    extremePointFinset_snd_inj hA_row hA_col hr hc hz₁ hz₂, card_extremePointFinset_eq hA_row hr hc]
private lemma extremePointSeq_spec (k : Fin (extremeCount A r c + 1)) :
    extremePointSeq A r c k ∈ extremePointFinset A r c ∧ (extremePointSeq A r c k).2 =
      (extremeSndFinset A r c).orderEmbOfFin (card_snd_extremePointFinset_eq hA_row hA_col hr hc)
        k := by
  classical have hc' := card_snd_extremePointFinset_eq hA_row hA_col hr hc
  rw [extremePointSeq, dite_eq_left hc']; simpa [extremeSndFinset] using
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (extremeSndFinset A r c) hc' k)).choose_spec
/-- Every point `extremePointSeq A r c k` belongs to `extremePointFinset A r c`. -/
theorem extremePointSeq_mem (k : Fin (extremeCount A r c + 1)) :
    extremePointSeq A r c k ∈ extremePointFinset A r c :=
  (extremePointSeq_spec hA_row hA_col hr hc k).1
/-- Second coordinates of `extremePointSeq A r c` are strictly increasing. -/
theorem strictMono_snd_extremePointSeq : StrictMono fun k ↦ (extremePointSeq A r c k).2 :=
  fun k₁ k₂ hk ↦ by
    dsimp only; rw [(extremePointSeq_spec hA_row hA_col hr hc k₁).2,
      (extremePointSeq_spec hA_row hA_col hr hc k₂).2]
    exact ((extremeSndFinset A r c).orderEmbOfFin _).strictMono hk
/-- First coordinates of `extremePointSeq A r c` are strictly decreasing. -/
theorem strictAnti_fst_extremePointSeq : StrictAnti fun k ↦ (extremePointSeq A r c k).1 :=
  fun _ _ hk ↦ have hsm := strictMono_snd_extremePointSeq hA_row hA_col hr hc
  lt_of_not_ge fun hle ↦ (hsm hk).ne (congrArg Prod.snd (extremePointFinset_eq_of_le hA_row hA_col
    hr hc (extremePointSeq_mem hA_row hA_col hr hc _) (extremePointSeq_mem hA_row hA_col hr hc _)
    hle (hsm hk).le))
/-- The image of `extremePointSeq A r c` equals `extremePointFinset A r c`. -/
theorem range_extremePointSeq :
    Set.range (extremePointSeq A r c) = (extremePointFinset A r c : Set (ℝ × ℝ)) := by
  ext z; refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ extremePointSeq_mem hA_row hA_col hr hc k, fun hz ↦ ?_⟩
  classical
  have hz' : z.2 ∈ (extremeSndFinset A r c : Set ℝ) := by
    rw [extremeSndFinset, Finset.coe_image]; exact Set.mem_image_of_mem _ (Finset.mem_coe.mp hz)
  obtain ⟨k, hk⟩ := (Finset.range_orderEmbOfFin _
    (card_snd_extremePointFinset_eq hA_row hA_col hr hc)).symm ▸ hz'
  exact ⟨k, extremePointFinset_snd_inj hA_row hA_col hr hc (extremePointSeq_mem hA_row hA_col hr
    hc k) hz ((extremePointSeq_spec hA_row hA_col hr hc k).2.trans hk)⟩
/-- The initial extreme point `extremePointSeq A r c 0` is `(∑ i, r i, 0)`. -/
theorem extremePointSeq_zero : extremePointSeq A r c 0 = (∑ i, r i, 0) := by
  have h0 : (∑ i, r i, (0 : ℝ)) ∈ extremePointFinset A r c := mem_extremePointFinset_iff.mpr
    (by simpa using (isExtremeStable_univ_empty (A := A) hr fun j ↦ (hc j).le).2)
  obtain ⟨k, hk⟩ := (range_extremePointSeq hA_row hA_col hr hc).symm ▸ Finset.mem_coe.mpr h0
  have hm := extremePointSeq_mem hA_row hA_col hr hc 0
  exact extremePointFinset_snd_inj hA_row hA_col hr hc hm h0 (le_antisymm
    (((strictMono_snd_extremePointSeq hA_row hA_col hr hc).monotone (Fin.zero_le k)).trans_eq
      (congrArg Prod.snd hk)) (convSupportStable_subset_box (fun i ↦ (hr i).le)
      (fun j ↦ (hc j).le) (extremePoints_subset (mem_extremePointFinset_iff.mp hm).2)).2.1)
/-- The final extreme point `extremePointSeq A r c (Fin.last _)` is `(0, ∑ j, c j)`. -/
theorem extremePointSeq_last :
    extremePointSeq A r c (Fin.last (extremeCount A r c)) = (0, ∑ j, c j) := by
  have := nonempty_of_row_pos hA_row
  have hC : ((0 : ℝ), ∑ j, c j) ∈ extremePointFinset A r c := mem_extremePointFinset_iff.mpr
    (by simpa using (isExtremeStable_empty_univ (A := A) (fun i ↦ (hr i).le) hc).2)
  obtain ⟨k, hk⟩ := (range_extremePointSeq hA_row hA_col hr hc).symm ▸ Finset.mem_coe.mpr hC
  have hm := extremePointSeq_mem hA_row hA_col hr hc (Fin.last _)
  exact extremePointFinset_snd_inj hA_row hA_col hr hc hm hC (le_antisymm
    (convSupportStable_subset_box (fun i ↦ (hr i).le) (fun j ↦ (hc j).le)
      (extremePoints_subset (mem_extremePointFinset_iff.mp hm).2)).2.2
    ((congrArg Prod.snd hk).symm.trans_le
      ((strictMono_snd_extremePointSeq hA_row hA_col hr hc).monotone (Fin.le_last k))))
private noncomputable def extremeSlope (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (k : Fin (extremeCount A r c)) : ℝ :=
  ((extremePointSeq A r c k.castSucc).1 - (extremePointSeq A r c k.succ).1) /
    ((extremePointSeq A r c k.succ).2 - (extremePointSeq A r c k.castSucc).2)
private lemma extremeSlope_pos (k : Fin (extremeCount A r c)) : 0 < extremeSlope A r c k :=
  div_pos (sub_pos.mpr (strictAnti_fst_extremePointSeq hA_row hA_col hr hc
    (@Fin.castSucc_lt_succ _ k))) (sub_pos.mpr (strictMono_snd_extremePointSeq hA_row hA_col hr hc
    (@Fin.castSucc_lt_succ _ k)))
private lemma extremeSlope_strictMono : StrictMono (extremeSlope A r c) := fun _ _ hab ↦
  fin_chain_lt hab fun l hl _ _ ↦ lt_of_not_ge fun hle ↦ by
    let a : Fin (extremeCount A r c) := ⟨l, by omega⟩
    let b : Fin (extremeCount A r c) := ⟨l + 1, hl⟩
    let p₀ := extremePointSeq A r c a.castSucc; let p₁ := extremePointSeq A r c a.succ
    let p₂ := extremePointSeq A r c b.succ
    have hm m := (mem_extremePointFinset_iff.mp (extremePointSeq_mem hA_row hA_col hr hc m)).2
    have hsm := strictMono_snd_extremePointSeq hA_row hA_col hr hc
    have hanti := strictAnti_fst_extremePointSeq hA_row hA_col hr hc
    have hy01 : p₀.2 < p₁.2 := hsm (@Fin.castSucc_lt_succ _ a)
    have hy12 : p₁.2 < p₂.2 := hsm (@Fin.castSucc_lt_succ _ b)
    have hy02 : p₂.2 - p₀.2 ≠ 0 := by linarith
    change (p₁.1 - p₂.1) / (p₂.2 - p₁.2) ≤ (p₀.1 - p₁.1) / (p₁.2 - p₀.2) at hle
    rw [div_le_div_iff₀ (sub_pos.mpr hy12) (sub_pos.mpr hy01)] at hle
    let t := (p₁.2 - p₀.2) / (p₂.2 - p₀.2); let w : ℝ × ℝ := (1 - t) • p₀ + t • p₂
    have hs : w ∈ openSegment ℝ p₀ p₂ := ⟨1 - t, t, sub_pos.mpr ((div_lt_one (by linarith)).mpr
      (by linarith)), div_pos (by linarith) (by linarith), by ring, rfl⟩
    have hw2 : w.2 = p₁.2 := by dsimp [w, t]; field_simp [hy02]; ring
    have bx := convSupportStable_subset_box (A := A) (fun i ↦ (hr i).le) fun j ↦ (hc j).le
    have hw1' := extreme_fst_not_lt (hm a.succ) ((convex_convSupportStable A r c).openSegment_subset
      (extremePoints_subset (hm a.castSucc)) (extremePoints_subset (hm b.succ)) hs)
      ((bx (extremePoints_subset (hm b.succ))).1.1.trans_lt (hanti (@Fin.castSucc_lt_succ _ b)))
      (bx (extremePoints_subset (hm a.succ))).2.1 hw2.ge
    have hw1 : p₁.1 ≤ w.1 := sub_nonneg.mp <| by
      rw [show w.1 - p₁.1 = ((p₀.1 - p₁.1) * (p₂.2 - p₁.2) - (p₁.1 - p₂.1) * (p₁.2 - p₀.2)) /
        (p₂.2 - p₀.2) by dsimp [w, t]; field_simp [hy02]; ring]
      exact div_nonneg (sub_nonneg.mpr hle) (by linarith)
    rw [show w = p₁ from Prod.ext (le_antisymm hw1' hw1) hw2] at hs
    exact (hanti (@Fin.castSucc_lt_succ _ a)).ne' (congrArg Prod.fst ((mem_extremePoints.mp
      (hm a.succ)).2 p₀ (extremePoints_subset (hm a.castSucc)) p₂
      (extremePoints_subset (hm b.succ)) hs).1)
/-- Every critical parameter `extremeCritParam A r c k` is strictly positive. -/
theorem extremeCritParam_pos (k : Fin (extremeCount A r c)) : 0 < extremeCritParam A r c k :=
  let s := extremeSlope_pos hA_row hA_col hr hc k; div_pos s (add_pos zero_lt_one s)
/-- Every critical parameter `extremeCritParam A r c k` is strictly less than `1`. -/
theorem extremeCritParam_lt_one (k : Fin (extremeCount A r c)) : extremeCritParam A r c k < 1 :=
  (div_lt_one (add_pos zero_lt_one (extremeSlope_pos hA_row hA_col hr hc k))).mpr
    (lt_one_add (extremeSlope A r c k))
/-- Every critical parameter `extremeCritParam A r c k` lies in `Set.Ioo 0 1`. -/
theorem extremeCritParam_mem_Ioo (k : Fin (extremeCount A r c)) :
    extremeCritParam A r c k ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨extremeCritParam_pos hA_row hA_col hr hc k, extremeCritParam_lt_one hA_row hA_col hr hc k⟩
/-- The critical parameters `extremeCritParam A r c` are strictly increasing. -/
theorem strictMono_extremeCritParam : StrictMono (extremeCritParam A r c) := fun k₁ k₂ hk ↦ by
  have hs₁ := extremeSlope_pos hA_row hA_col hr hc k₁
  have hslt := extremeSlope_strictMono hA_row hA_col hr hc hk
  change extremeSlope A r c k₁ / (1 + extremeSlope A r c k₁) <
    extremeSlope A r c k₂ / (1 + extremeSlope A r c k₂)
  rw [div_lt_div_iff₀ (by linarith only [hs₁])
    (by linarith only [extremeSlope_pos hA_row hA_col hr hc k₂])]
  linarith only [hslt]
private lemma linObj_succ_sub (lam : ℝ) (j : Fin (extremeCount A r c)) :
    linObj lam (extremePointSeq A r c j.succ) - linObj lam (extremePointSeq A r c j.castSucc) =
      ((extremePointSeq A r c j.succ).2 - (extremePointSeq A r c j.castSucc).2) *
        (1 + extremeSlope A r c j) * (lam - extremeCritParam A r c j) := by
  set z₀ := extremePointSeq A r c j.castSucc; set z₁ := extremePointSeq A r c j.succ
  have h := div_mul_cancel₀ (z₀.1 - z₁.1) (sub_pos.mpr
    (strictMono_snd_extremePointSeq hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ j))).ne'
  change extremeSlope A r c j * (z₁.2 - z₀.2) = z₀.1 - z₁.1 at h; dsimp only [linObj]
  rw [show z₁.1 = z₀.1 - extremeSlope A r c j * (z₁.2 - z₀.2) by linarith,
    show extremeCritParam A r c j = extremeSlope A r c j / (1 + extremeSlope A r c j) from rfl]
  field_simp [(add_pos zero_lt_one (extremeSlope_pos hA_row hA_col hr hc j)).ne']; ring
private lemma linObj_chain {s lam : ℝ} {i j : Fin (extremeCount A r c + 1)} (hij : i < j)
    (hs : ∀ l : Fin (extremeCount A r c), i.1 ≤ l.1 → l.1 + 1 ≤ j.1 →
      0 < s * (lam - extremeCritParam A r c l)) :
    s * linObj lam (extremePointSeq A r c i) < s * linObj lam (extremePointSeq A r c j) :=
  fin_chain_lt (f := fun m ↦ s * linObj lam (extremePointSeq A r c m)) hij fun l hl h1 h2 ↦ by
    let l' : Fin (extremeCount A r c) := ⟨l, by omega⟩
    have hsub := congrArg (s * ·) (linObj_succ_sub hA_row hA_col hr hc lam l')
    have hp := mul_pos (mul_pos (sub_pos.mpr (strictMono_snd_extremePointSeq hA_row hA_col hr hc
      (@Fin.castSucc_lt_succ _ l'))) (add_pos zero_lt_one (extremeSlope_pos hA_row hA_col hr hc
      l'))) (hs l' h1 h2)
    have h0 : l'.castSucc = ⟨l, by omega⟩ := rfl; have h1' : l'.succ = ⟨l + 1, hl⟩ := rfl
    rw [h0, h1'] at hsub hp; dsimp only at *; linarith
private lemma linObj_lt_of_crit_lt {lam : ℝ} {m i : Fin (extremeCount A r c + 1)} (hmi : m < i)
    (h : ∀ h0 : 0 < i.1, extremeCritParam A r c ⟨i.1 - 1, by omega⟩ < lam) :
    linObj lam (extremePointSeq A r c m) < linObj lam (extremePointSeq A r c i) := by
  simpa using linObj_chain hA_row hA_col hr hc (s := 1) (lam := lam) hmi fun l _ hl2 ↦
    by linarith [((strictMono_extremeCritParam hA_row hA_col hr hc).monotone
      (Fin.mk_le_mk.mpr (by omega) : l ≤ ⟨i.1 - 1, by omega⟩)).trans_lt (h (by omega))]
private lemma linObj_lt_of_lt_crit {lam : ℝ} {i m : Fin (extremeCount A r c + 1)} (him : i < m)
    (h : ∀ h1 : i.1 < extremeCount A r c, lam < extremeCritParam A r c ⟨i.1, h1⟩) :
    linObj lam (extremePointSeq A r c m) < linObj lam (extremePointSeq A r c i) :=
  neg_lt_neg_iff.mp <| by
    simpa using linObj_chain hA_row hA_col hr hc (s := -1) (lam := lam) him fun l hl1 _ ↦
      by linarith [(h (by omega)).trans_le ((strictMono_extremeCritParam hA_row hA_col hr hc
        ).monotone (Fin.mk_le_mk.mpr hl1 : ⟨i.1, by omega⟩ ≤ l))]
private lemma extreme_hull_face {T : Finset (ℝ × ℝ)} {lam M : ℝ} (hlam1 : lam ≤ 1)
    (hle : ∀ m, linObj lam (extremePointSeq A r c m) ≤ M)
    (hlt : ∀ m, extremePointSeq A r c m ∉ T → linObj lam (extremePointSeq A r c m) < M)
    (hT : T ⊆ extremePointFinset A r c) {z : ℝ × ℝ} (hz : z ∈ convSupportStable A r c) :
    linObj lam z ≤ M ∧ (linObj lam z = M → ∃ w : ℝ × ℝ → ℝ,
      (∀ y ∈ T, 0 ≤ w y) ∧ ∑ y ∈ T, w y = 1 ∧ ∑ y ∈ T, w y • y = z) := by
  have hM : 0 < M := hlam1.eq_or_lt.elim (fun e ↦ by
    have := nonempty_of_row_pos hA_row; have hL := hle (Fin.last _)
    rw [extremePointSeq_last hA_row hA_col hr hc, e] at hL
    simp only [linObj, sub_self, zero_mul, one_mul, zero_add] at hL
    exact (Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty).trans_le hL) fun h1 ↦ by
      have h0 := hle 0; rw [extremePointSeq_zero hA_row hA_col hr hc] at h0; dsimp [linObj] at h0
      nlinarith [mul_pos (sub_pos.mpr h1) (Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty)]
  classical
  have hz' : z ∈ convexHull ℝ ((insert (0 : ℝ × ℝ) (extremePointFinset A r c) : Finset _) :
      Set _) := convexHull_mono (fun p hp ↦ Finset.mem_coe.mpr <| Finset.mem_insert.mpr <|
    (eq_or_ne p 0).imp_right fun hne ↦ mem_extremePointFinset_iff.mpr ⟨hne, hp⟩)
    ((Convex.convexHull_extremePoints (isCompact_convSupportStable A r c)
      (convex_convSupportStable A r c)).symm ▸ hz)
  have pt_m {y} (hy : y ∈ extremePointFinset A r c) : ∃ m, extremePointSeq A r c m = y :=
    Set.mem_range.mp ((range_extremePointSeq hA_row hA_col hr hc).symm ▸ Finset.mem_coe.mpr hy)
  exact convexHull_face_comb hz' (fun y hy ↦ (Finset.mem_insert.mp hy).elim
      (fun h ↦ by simpa [h, linObj] using hM.le) fun hyE ↦ let ⟨m, hm⟩ := pt_m hyE; hm ▸ hle m)
    (fun y hy hyT ↦ (Finset.mem_insert.mp hy).elim (fun h ↦ by simpa [h, linObj] using hM)
      fun hyE ↦ let ⟨m, hm⟩ := pt_m hyE; hm ▸ hlt m (hm.symm ▸ hyT))
    (hT.trans (Finset.subset_insert _ _))
/-- At `extremeCritParam A r c k`, maximizers on `Conv S` are the segment `[z_k, z_{k+1}]`. -/
theorem mem_segment_iff_eq_max_at_extremeCritParam (k : Fin (extremeCount A r c)) {z : ℝ × ℝ}
    (hz : z ∈ convSupportStable A r c) :
    (1 - extremeCritParam A r c k) * z.1 + extremeCritParam A r c k * z.2 ≤
      (1 - extremeCritParam A r c k) * (extremePointSeq A r c k.castSucc).1 +
        extremeCritParam A r c k * (extremePointSeq A r c k.castSucc).2 ∧
    ((1 - extremeCritParam A r c k) * z.1 + extremeCritParam A r c k * z.2 =
        (1 - extremeCritParam A r c k) * (extremePointSeq A r c k.castSucc).1 +
          extremeCritParam A r c k * (extremePointSeq A r c k.castSucc).2 ↔
      z ∈ segment ℝ (extremePointSeq A r c k.castSucc) (extremePointSeq A r c k.succ)) := by
  let ep := extremePointSeq A r c; let lam := extremeCritParam A r c k
  let z₀ := ep k.castSucc; let z₁ := ep k.succ; let M := linObj lam z₀
  have hcrit := strictMono_extremeCritParam hA_row hA_col hr hc
  have hmem := extremePointSeq_mem hA_row hA_col hr hc
  have hz₀₁ : linObj lam z₁ = M := by
    have := linObj_succ_sub hA_row hA_col hr hc lam k
    simp [lam, z₀, z₁, M, ep] at this ⊢; linarith
  have hpt m (h0 : m ≠ k.castSucc) (h1 : m ≠ k.succ) : linObj lam (ep m) < M :=
    (lt_or_gt_of_ne h0).elim (fun hm ↦ linObj_lt_of_crit_lt hA_row hA_col hr hc hm fun _ ↦
      have := Fin.val_castSucc k
      hcrit (Fin.mk_lt_mk.mpr (by omega) : (⟨k.castSucc.1 - 1, by omega⟩ : Fin _) < k)) fun hm ↦
      have hlt : k.succ < m := Fin.lt_def.mpr (by
        have := Fin.lt_def.mp hm; have := Fin.val_ne_of_ne h1
        simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
      (linObj_lt_of_lt_crit hA_row hA_col hr hc hlt fun _ ↦
        have := Fin.val_succ k; hcrit (Fin.mk_lt_mk.mpr (by omega) : k < ⟨k.succ.1, by omega⟩)
        ).trans_eq hz₀₁
  classical
  have hne := (strictMono_snd_extremePointSeq hA_row hA_col hr hc
    (@Fin.castSucc_lt_succ _ k)).ne ∘ congrArg Prod.snd
  have hf := extreme_hull_face hA_row hA_col hr hc (T := {z₀, z₁})
    (extremeCritParam_lt_one hA_row hA_col hr hc k).le (fun m ↦ if h0 : m = k.castSucc then
      h0 ▸ le_rfl else if h1 : m = k.succ then h1 ▸ hz₀₁.le else (hpt m h0 h1).le)
    (fun m hmT ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmT
      exact hpt m (fun h ↦ hmT.1 (h ▸ rfl)) (fun h ↦ hmT.2 (h ▸ rfl)))
    (Finset.insert_subset_iff.mpr ⟨hmem _, Finset.singleton_subset_iff.mpr (hmem _)⟩) hz
  refine ⟨hf.1, ⟨fun heq ↦ ?_, fun ⟨a, b, _, _, hab, hs⟩ ↦ ?_⟩⟩
  · obtain ⟨w, hw0, hw1, hwz⟩ := hf.2 heq; rw [Finset.sum_pair hne] at hw1 hwz
    exact ⟨w z₀, w z₁, hw0 _ (by simp), hw0 _ (by simp), hw1, hwz⟩
  · rw [← hs]; change linObj lam (a • z₀ + b • z₁) = M
    rw [show linObj lam (a • z₀ + b • z₁) = a * M + b * linObj lam z₁ by dsimp [linObj, M]; ring,
      hz₀₁, ← add_mul, hab, one_mul]
/-- Unique maximizer on `convSupportStable A r c` between adjacent critical parameters. -/
theorem unique_max_between_extremeCritParam {i : Fin (extremeCount A r c + 1)} {lam : ℝ}
    (hlam1 : lam ≤ 1) (hprev : ∀ h : 0 < i.1, extremeCritParam A r c ⟨i.1 - 1, by omega⟩ < lam)
    (hnext : ∀ h : i.1 < extremeCount A r c, lam < extremeCritParam A r c ⟨i.1, h⟩)
    {z : ℝ × ℝ} (hz : z ∈ convSupportStable A r c) (hne : z ≠ extremePointSeq A r c i) :
    (1 - lam) * z.1 + lam * z.2 <
      (1 - lam) * (extremePointSeq A r c i).1 + lam * (extremePointSeq A r c i).2 := by
  let zi := extremePointSeq A r c i
  have hpt m (hm : m ≠ i) : linObj lam (extremePointSeq A r c m) < linObj lam zi :=
    (lt_trichotomy m i).elim (fun h ↦ linObj_lt_of_crit_lt hA_row hA_col hr hc h hprev)
      (·.elim (absurd · hm) fun h ↦ linObj_lt_of_lt_crit hA_row hA_col hr hc h hnext)
  have hf := extreme_hull_face hA_row hA_col hr hc (T := {zi}) hlam1
    (fun m ↦ if hm : m = i then hm ▸ le_rfl else (hpt m hm).le)
    (fun m hmT ↦ hpt m fun hm ↦ hmT (by rw [hm, Finset.mem_singleton]))
    (Finset.singleton_subset_iff.mpr (extremePointSeq_mem hA_row hA_col hr hc i)) hz
  refine hf.1.lt_of_ne fun heq ↦ hne ?_; obtain ⟨w, _, hw1, hwz⟩ := hf.2 heq
  simp only [Finset.sum_singleton] at hw1 hwz; rw [hw1, one_smul] at hwz; exact hwz.symm
end OrderedStanding
end OrderedExtremePoints

/-- Injectivity of `stablePoint r c` on extreme support-stable pairs. -/
theorem extreme_stable_injective {ι κ : Type*} {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) {X X' : Finset ι} {Y Y' : Finset κ}
    (h : IsExtremeStable A r c X Y) (h' : IsExtremeStable A r c X' Y')
    (heq : stablePoint r c X Y = stablePoint r c X' Y') : X = X' ∧ Y = Y' := by
  classical
  have ⟨h1, h2⟩ := Prod.ext_iff.mp (heq.symm ▸ stablePoint_add_inter_union r c X X' Y Y')
  simp only [Prod.fst_add, Prod.snd_add, stablePoint_apply] at h1 h2
  have hpq := (mem_extremePoints.mp h.2.2).2 _ (subset_convexHull ℝ _ ⟨_, _, h.1.inter_union h'.1,
    rfl⟩) _ (subset_convexHull ℝ _ ⟨_, _, h.1.union_inter h'.1, rfl⟩)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> simp <;> linarith⟩
  have ⟨a1, a3⟩ := Prod.ext_iff.mp hpq.1; have ⟨a2, a4⟩ := Prod.ext_iff.mp hpq.2
  simp only [stablePoint_apply] at a1 a2 a3 a4
  exact ⟨Finset.Subset.antisymm (Finset.inter_eq_left.mp (eq_of_subset_of_sum_ge hr
      Finset.inter_subset_left a1.ge)) (Finset.subset_union_right.trans
      (eq_of_subset_of_sum_ge hr Finset.subset_union_left a2.le).symm.subset),
    Finset.Subset.antisymm (Finset.inter_eq_left.mp (eq_of_subset_of_sum_ge hc
      Finset.inter_subset_left a4.ge)) (Finset.subset_union_right.trans
      (eq_of_subset_of_sum_ge hc Finset.subset_union_left a3.le).symm.subset)⟩
section ChainAndLemma32
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
section ChainExplicit
variable (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
private noncomputable def extremeStablePair (k : Fin (extremeCount A r c + 1)) :
    Finset ι × Finset κ := by
  classical exact if h : ∃ p : Finset ι × Finset κ, IsSupportStable A p.1 p.2 ∧
    stablePoint r c p.1 p.2 = extremePointSeq A r c k then h.choose else (∅, ∅)
/-- Ordered row set `X_k` corresponding to `extremePointSeq A r c k`. -/
noncomputable def extremeRowSet (k : Fin (extremeCount A r c + 1)) : Finset ι :=
  (extremeStablePair A r c k).1
/-- Ordered column set `Y_k` corresponding to `extremePointSeq A r c k`. -/
noncomputable def extremeColSet (k : Fin (extremeCount A r c + 1)) : Finset κ :=
  (extremeStablePair A r c k).2
end ChainExplicit
variable [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
  (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
  (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
include hA_row hA_col hr hc
private lemma extremeStablePair_spec (k : Fin (extremeCount A r c + 1)) :
    IsSupportStable A (extremeStablePair A r c k).1 (extremeStablePair A r c k).2 ∧
      stablePoint r c (extremeStablePair A r c k).1 (extremeStablePair A r c k).2 =
        extremePointSeq A r c k := by
  classical
  have hex : ∃ p : Finset ι × Finset κ, IsSupportStable A p.1 p.2 ∧
      stablePoint r c p.1 p.2 = extremePointSeq A r c k :=
    let ⟨X, Y, hXY, heq⟩ := extremePoints_convexHull_subset
      (mem_extremePointFinset_iff.mp (extremePointSeq_mem hA_row hA_col hr hc k)).2
    ⟨(X, Y), hXY, heq.symm⟩
  dsimp only [extremeStablePair]; rw [dite_eq_left hex]; exact hex.choose_spec
/-- `(extremeRowSet A r c k, extremeColSet A r c k)` maps to `extremePointSeq A r c k`. -/
theorem stablePoint_extremeRowSet_extremeColSet (k : Fin (extremeCount A r c + 1)) :
    stablePoint r c (extremeRowSet A r c k) (extremeColSet A r c k) = extremePointSeq A r c k :=
  (extremeStablePair_spec hA_row hA_col hr hc k).2
/-- Each `(extremeRowSet A r c k, extremeColSet A r c k)` is an extreme support-stable pair. -/
theorem isExtremeStable_extremeRowSet_extremeColSet (k : Fin (extremeCount A r c + 1)) :
    IsExtremeStable A r c (extremeRowSet A r c k) (extremeColSet A r c k) := by
  have hmem := mem_extremePointFinset_iff.mp (extremePointSeq_mem hA_row hA_col hr hc k)
  rw [← stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc k] at hmem
  exact ⟨(extremeStablePair_spec hA_row hA_col hr hc k).1, hmem⟩
private lemma extremeSet_adj_subset (k : Fin (extremeCount A r c)) :
    extremeRowSet A r c k.succ ⊆ extremeRowSet A r c k.castSucc ∧
      extremeColSet A r c k.castSucc ⊆ extremeColSet A r c k.succ := by
  classical
  let X₀ := extremeRowSet A r c k.castSucc; let Y₀ := extremeColSet A r c k.castSucc
  let X₁ := extremeRowSet A r c k.succ; let Y₁ := extremeColSet A r c k.succ
  have hst m := (isExtremeStable_extremeRowSet_extremeColSet hA_row hA_col hr hc m).1
  have hsp m := stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc m
  let hseg {z} (hz : z ∈ convSupportStable A r c) :=
    mem_segment_iff_eq_max_at_extremeCritParam hA_row hA_col hr hc k hz
  have hz1 := (hseg (extremePoints_subset (isExtremeStable_extremeRowSet_extremeColSet
    hA_row hA_col hr hc k.succ).2.2)).2.mpr (hsp k.succ ▸ right_mem_segment ℝ _ _)
  have hqm : stablePoint r c (X₀ ∪ X₁) (Y₀ ∩ Y₁) ∈ convSupportStable A r c :=
    subset_convexHull ℝ _ ⟨_, _, (hst k.castSucc).union_inter (hst k.succ), rfl⟩
  have hp := (hseg (subset_convexHull ℝ _ ⟨_, _, (hst k.castSucc).inter_union (hst k.succ),
    rfl⟩)).1
  have hadd := congrArg (linObj (extremeCritParam A r c k))
    (stablePoint_add_inter_union r c X₀ X₁ Y₀ Y₁)
  simp only [linObj, Prod.fst_add, Prod.snd_add] at hadd; rw [hsp k.castSucc, hsp k.succ] at *
  obtain ⟨a, b, _, hb, hab, hqab⟩ := (hseg hqm).2.mp (by linarith [(hseg hqm).1])
  have hle1 := (strictAnti_fst_extremePointSeq hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ k)).le
  have hle2 := (strictMono_snd_extremePointSeq hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ k)).le
  have ⟨hq1, hq2⟩ := Prod.ext_iff.mp hqab; dsimp only at hle1 hle2
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    ← hsp k.castSucc, ← hsp k.succ, stablePoint_apply] at hq1 hq2 hle1 hle2
  dsimp only [X₀, X₁, Y₀, Y₁] at hq1 hq2; rw [show a = 1 - b by linarith] at hq1 hq2
  exact ⟨Finset.union_eq_left.mp (eq_of_subset_of_sum_ge hr Finset.subset_union_left <| by
      nlinarith).symm, (eq_of_subset_of_sum_ge hc Finset.inter_subset_left <| by
      nlinarith).symm.subset.trans Finset.inter_subset_right⟩
/-- `extremeRowSet A r c` is strictly antitone (`X_0 ⊃ X_1 ⊃ ⋯ ⊃ X_θ`). -/
theorem strictAnti_extremeRowSet : StrictAnti (extremeRowSet A r c) :=
  Fin.strictAnti_iff_succ_lt.mpr fun k ↦ Finset.ssubset_iff_subset_ne.mpr
    ⟨(extremeSet_adj_subset hA_row hA_col hr hc k).1, fun heq ↦
      (strictAnti_fst_extremePointSeq hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ k)).ne <| by
        have hsp m := stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc m
        change (extremePointSeq A r c k.succ).1 = (extremePointSeq A r c k.castSucc).1
        rw [← hsp k.succ, ← hsp k.castSucc]; simp [heq]⟩
/-- `extremeColSet A r c` is strictly monotone (`Y_0 ⊂ Y_1 ⊂ ⋯ ⊂ Y_θ`). -/
theorem strictMono_extremeColSet : StrictMono (extremeColSet A r c) :=
  Fin.strictMono_iff_lt_succ.mpr fun k ↦ Finset.ssubset_iff_subset_ne.mpr
    ⟨(extremeSet_adj_subset hA_row hA_col hr hc k).2, fun heq ↦
      (strictMono_snd_extremePointSeq hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ k)).ne <| by
        have hsp m := stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc m
        change (extremePointSeq A r c k.castSucc).2 = (extremePointSeq A r c k.succ).2
        rw [← hsp k.castSucc, ← hsp k.succ]; simp [heq]⟩
/-- Extreme support-stable pairs are nested in accordance with their row and column weights. -/
theorem extreme_stable_order {X X' : Finset ι} {Y Y' : Finset κ}
    (h : IsExtremeStable A r c X Y) (h' : IsExtremeStable A r c X' Y')
    (hX : ∑ i ∈ X', r i ≤ ∑ i ∈ X, r i) (hY : ∑ j ∈ Y, c j ≤ ∑ j ∈ Y', c j) :
    X' ⊆ X ∧ Y ⊆ Y' := by
  have find_k {U V} (hU : IsExtremeStable A r c U V) : ∃ k, extremeRowSet A r c k = U ∧
      extremeColSet A r c k = V ∧ extremePointSeq A r c k = stablePoint r c U V := by
    obtain ⟨k, hk⟩ := (range_extremePointSeq hA_row hA_col hr hc).symm ▸
      Finset.mem_coe.mpr (mem_extremePointFinset_iff.mpr ⟨hU.2.1, hU.2.2⟩)
    have heq := extreme_stable_injective hr hc (isExtremeStable_extremeRowSet_extremeColSet
      hA_row hA_col hr hc k) hU ((stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc
      k).trans hk)
    exact ⟨k, heq.1, heq.2, hk⟩
  obtain ⟨k, rfl, rfl, hk⟩ := find_k h; obtain ⟨k', rfl, rfl, hk'⟩ := find_k h'
  have hleX : k ≤ k' := le_of_not_gt fun hgt ↦
    (strictAnti_fst_extremePointSeq hA_row hA_col hr hc hgt).not_ge (by simpa [hk, hk'] using hX)
  have hleY : k ≤ k' := le_of_not_gt fun hgt ↦
    (strictMono_snd_extremePointSeq hA_row hA_col hr hc hgt).not_ge (by simpa [hk, hk'] using hY)
  exact ⟨(strictAnti_extremeRowSet hA_row hA_col hr hc).antitone hleX,
    (strictMono_extremeColSet hA_row hA_col hr hc).monotone hleY⟩
/-- Parametric unique-maximizer characterization of extreme support-stable pairs. -/
theorem isExtremeStable_iff_exists_unique_max_parametricObj {X : Finset ι} {Y : Finset κ} :
    IsExtremeStable A r c X Y ↔ IsSupportStable A X Y ∧ ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ X' Y', IsSupportStable A X' Y' → (X' ≠ X ∨ Y' ≠ Y) →
        parametricObj r c lam X' Y' < parametricObj r c lam X Y := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hXY, lam, hlam, hmax⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := (range_extremePointSeq hA_row hA_col hr hc).symm ▸
      Finset.mem_coe.mpr (mem_extremePointFinset_iff.mpr ⟨h.2.1, h.2.2⟩)
    let lo := if h0 : 0 < i.1 then extremeCritParam A r c ⟨i.1 - 1, by omega⟩ else 0
    let hi' := if h1 : i.1 < extremeCount A r c then extremeCritParam A r c ⟨i.1, h1⟩ else 1
    have hm := extremeCritParam_mem_Ioo hA_row hA_col hr hc
    have hb : 0 ≤ lo ∧ hi' ≤ 1 ∧ lo < hi' := by
      dsimp [lo, hi']; split_ifs with h0 h1
      exacts [⟨(hm _).1.le, (hm _).2.le, strictMono_extremeCritParam hA_row hA_col hr hc
        (Fin.mk_lt_mk.mpr (by omega))⟩, ⟨(hm _).1.le, le_rfl, (hm _).2⟩,
        ⟨le_rfl, (hm _).2.le, (hm _).1⟩, ⟨le_rfl, le_rfl, zero_lt_one⟩]
    refine ⟨(lo + hi') / 2, ⟨by linarith, by linarith⟩, fun X' Y' h' hne ↦ ?_⟩
    have hnep : stablePoint r c X' Y' ≠ extremePointSeq A r c i := fun e ↦
      have p := extreme_stable_injective hr hc ⟨h', e.symm ▸ mem_extremePointFinset_iff.mp
        (extremePointSeq_mem hA_row hA_col hr hc i)⟩ h (e.trans hi)
      hne.elim (· p.1) (· p.2)
    simpa [parametricObj, stablePoint, hi] using unique_max_between_extremeCritParam hA_row
      hA_col hr hc (lam := (lo + hi') / 2) (by linarith)
      (fun h0 ↦ by have : lo = _ := dite_eq_left h0; linarith)
      (fun h1 ↦ by have : hi' = _ := dite_eq_left h1; linarith)
      (subset_convexHull ℝ _ ⟨X', Y', h', rfl⟩) hnep
  · have hne0 : stablePoint r c X Y ≠ (0, 0) := fun e ↦ by
      have hp := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
      have := hmax Finset.univ ∅ (isSupportStable_empty_right A _) (Or.inl fun h ↦ hp.ne'
        (by simpa [h] using (Prod.ext_iff.mp e).1))
      simp_all [parametricObj]; linarith [mul_nonneg (sub_nonneg.mpr hlam.2) hp.le]
    classical
    let S := (stablePointSet_finite A r c).toFinset
    have hS : (S : Set (ℝ × ℝ)) = stablePointSet A r c := Set.Finite.coe_toFinset _
    have hlt y (hy : y ∈ S) (hn : y ≠ stablePoint r c X Y) :
        linObj lam y < linObj lam (stablePoint r c X Y) := by
      rcases hS ▸ Finset.mem_coe.mpr hy with ⟨X', Y', h', rfl⟩
      simpa [linObj] using hmax X' Y' h' (not_and_or.mp fun ⟨hx, hy⟩ ↦ hn (by rw [hx, hy]))
    have hfc {z} (hz : z ∈ convSupportStable A r c) := convexHull_face_comb
      (by rwa [hS, ← convSupportStable_def]) (T := {stablePoint r c X Y}) (lam := lam)
      (M := linObj lam (stablePoint r c X Y)) (fun y hy ↦ (eq_or_ne y _).elim (· ▸ le_rfl)
        fun h ↦ (hlt y hy h).le) (fun y hy hT ↦ hlt y hy (Finset.mem_singleton.not.mp hT))
      (Finset.singleton_subset_iff.mpr (by rw [← Finset.mem_coe, hS]; exact ⟨X, Y, hXY, rfl⟩))
    refine ⟨hXY, hne0, mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ ⟨X, Y, hXY, rfl⟩,
      fun z₁ hz₁ z₂ hz₂ ⟨a, b, ha, hb, hab, hs⟩ ↦ by_contra fun hne ↦ ?_⟩⟩
    have hm : a * linObj lam z₁ + b * linObj lam z₂ =
        (a + b) * linObj lam (stablePoint r c X Y) := by
      rw [← congrArg (linObj lam) hs, hab, one_mul]; dsimp [linObj]; ring
    obtain ⟨w, _, hw1, hwz⟩ := (hfc hz₁).2 (by nlinarith [(hfc hz₁).1, (hfc hz₂).1])
    simp only [Finset.sum_singleton] at hw1 hwz; rw [hw1, one_smul] at hwz; exact hne hwz.symm
end ChainAndLemma32

section DMDecomposition
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
section DMExplicit
variable (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
/-- Row block `I_k = X_{k.castSucc} \ X_{k.succ}` for `k : Fin (extremeCount A r c)`. -/
noncomputable def extremeRowBlock (k : Fin (extremeCount A r c)) : Finset ι :=
  by classical exact extremeRowSet A r c k.castSucc \ extremeRowSet A r c k.succ
/-- Definitional equality for `extremeRowBlock`. -/
theorem extremeRowBlock_def (k : Fin (extremeCount A r c)) : extremeRowBlock A r c k =
    (by classical exact extremeRowSet A r c k.castSucc \ extremeRowSet A r c k.succ) := by rfl
/-- Column block `J_k = Y_{k.succ} \ Y_{k.castSucc}` for `k : Fin (extremeCount A r c)`. -/
noncomputable def extremeColBlock (k : Fin (extremeCount A r c)) : Finset κ :=
  by classical exact extremeColSet A r c k.succ \ extremeColSet A r c k.castSucc
/-- Definitional equality for `extremeColBlock`. -/
theorem extremeColBlock_def (k : Fin (extremeCount A r c)) : extremeColBlock A r c k =
    (by classical exact extremeColSet A r c k.succ \ extremeColSet A r c k.castSucc) := by rfl
/-- Total `r`-weight `R_k = r(I_k)` of row block `I_k`. -/
noncomputable def extremeRowWeight (k : Fin (extremeCount A r c)) : ℝ :=
  ∑ i ∈ extremeRowBlock A r c k, r i
/-- Definitional equality for `extremeRowWeight`. -/
theorem extremeRowWeight_def :
    extremeRowWeight A r c = fun k ↦ ∑ i ∈ extremeRowBlock A r c k, r i := by rfl
@[simp, grind =] theorem extremeRowWeight_apply (k : Fin (extremeCount A r c)) :
    extremeRowWeight A r c k = ∑ i ∈ extremeRowBlock A r c k, r i := by rfl
/-- Total `c`-weight `C_k = c(J_k)` of column block `J_k`. -/
noncomputable def extremeColWeight (k : Fin (extremeCount A r c)) : ℝ :=
  ∑ j ∈ extremeColBlock A r c k, c j
/-- Definitional equality for `extremeColWeight`. -/
theorem extremeColWeight_def :
    extremeColWeight A r c = fun k ↦ ∑ j ∈ extremeColBlock A r c k, c j := by rfl
@[simp, grind =] theorem extremeColWeight_apply (k : Fin (extremeCount A r c)) :
    extremeColWeight A r c k = ∑ j ∈ extremeColBlock A r c k, c j := by rfl
end DMExplicit
@[simp, grind =] theorem mem_extremeRowBlock_iff {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} {i : ι} : i ∈ extremeRowBlock A r c k ↔
      i ∈ extremeRowSet A r c k.castSucc ∧ i ∉ extremeRowSet A r c k.succ :=
  by classical rw [extremeRowBlock_def, Finset.mem_sdiff]
@[simp, grind =] theorem mem_extremeColBlock_iff {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {k : Fin (extremeCount A r c)} {j : κ} : j ∈ extremeColBlock A r c k ↔
      j ∈ extremeColSet A r c k.succ ∧ j ∉ extremeColSet A r c k.castSucc :=
  by classical rw [extremeColBlock_def, Finset.mem_sdiff]
private lemma antiChain_block_pairwise {α : Type*} [DecidableEq α] {N : ℕ}
    {S : Fin (N + 1) → Finset α} {B : Fin N → Finset α} (hanti : Antitone S)
    (hB : ∀ k, B k = S k.castSucc \ S k.succ) : Pairwise (Function.onFun Disjoint B) :=
  fun _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rw [hB] at h₁ h₂; exact hne.lt_or_gt.elim
      (fun h ↦ (Finset.mem_sdiff.mp h₁).2 <| hanti (Nat.succ_le_of_lt h) (Finset.mem_sdiff.mp h₂).1)
      fun h ↦ (Finset.mem_sdiff.mp h₂).2 <| hanti (Nat.succ_le_of_lt h) (Finset.mem_sdiff.mp h₁).1
private lemma antiChain_block_mem {α : Type*} [DecidableEq α] {N : ℕ}
    {S : Fin (N + 1) → Finset α} (hanti : Antitone S) (hlast : S (Fin.last N) = ∅)
    (m : Fin (N + 1)) (x : α) :
    x ∈ S m ↔ ∃ k : Fin N, m ≤ k.castSucc ∧ x ∈ S k.castSucc \ S k.succ := by
  refine ⟨fun hm ↦ ?_, fun ⟨_, hmk, hk⟩ ↦ hanti hmk (Finset.mem_sdiff.mp hk).1⟩
  let T := Finset.univ.filter fun p : Fin (N + 1) ↦ x ∈ S p
  have hmT : m ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
  let p := T.max' ⟨m, hmT⟩; have hp : x ∈ S p := (Finset.mem_filter.mp (T.max'_mem _)).2
  have hlt : p < Fin.last N := (Fin.le_last p).lt_of_ne fun e ↦
    Finset.notMem_empty x (hlast ▸ e ▸ hp)
  exact ⟨⟨p.1, hlt⟩, Finset.le_max' T m hmT, Finset.mem_sdiff.mpr ⟨hp, fun hs ↦
    (@Fin.castSucc_lt_succ _ (⟨p.1, hlt⟩ : Fin N)).not_ge
      (Finset.le_max' T _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))⟩⟩
private lemma antiChain_block_exists_unique {α : Type*} [DecidableEq α] {N : ℕ}
    {S : Fin (N + 1) → Finset α} {B : Fin N → Finset α} (hanti : Antitone S)
    (hlast : S (Fin.last N) = ∅) (hB : ∀ k, B k = S k.castSucc \ S k.succ) {x : α}
    (hx0 : x ∈ S 0) : ∃! k : Fin N, x ∈ B k :=
  let ⟨k, _, hk⟩ := (antiChain_block_mem hanti hlast 0 x).mp hx0
  ⟨k, show x ∈ B k from by rw [hB]; exact hk, fun _ h' ↦ by_contra fun h ↦ Finset.disjoint_left.mp
    (antiChain_block_pairwise hanti hB h) h' (show x ∈ B k from by rw [hB]; exact hk)⟩
private lemma antiChain_block_sum {α : Type*} [DecidableEq α] {N : ℕ}
    {S : Fin (N + 1) → Finset α} {B : Fin N → Finset α} (hanti : Antitone S)
    (hlast : S (Fin.last N) = ∅) (hB : ∀ k, B k = S k.castSucc \ S k.succ) (f : α → ℝ)
    (m : Fin (N + 1)) : (∑ l ∈ Finset.univ.filter fun l : Fin N ↦ m ≤ l.castSucc,
      ∑ x ∈ B l, f x) = ∑ x ∈ S m, f x := by
  rw [← Finset.sum_biUnion fun _ _ _ _ h ↦ antiChain_block_pairwise hanti hB h]
  congr 1; ext x; simp [hB, antiChain_block_mem hanti hlast m x]
private noncomputable def extremeColComp (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (k : Fin (extremeCount A r c + 1)) : Finset κ :=
  by classical exact Finset.univ \ extremeColSet A r c k
private lemma extremeColComp_diff [DecidableEq κ] (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (k : Fin (extremeCount A r c)) :
    extremeColComp A r c k.castSucc \ extremeColComp A r c k.succ = extremeColBlock A r c k := by
  ext j; simp [extremeColComp, mem_extremeColBlock_iff, and_comm]
section DMStanding
variable [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
  (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
  (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
include hA_row hA_col hr hc
private lemma extremeSet_zero_eq :
    extremeRowSet A r c 0 = Finset.univ ∧ extremeColSet A r c 0 = ∅ :=
  extreme_stable_injective hr hc (isExtremeStable_extremeRowSet_extremeColSet hA_row hA_col hr hc 0)
    (isExtremeStable_univ_empty hr fun j ↦ (hc j).le) ((stablePoint_extremeRowSet_extremeColSet
    hA_row hA_col hr hc 0).trans (extremePointSeq_zero hA_row hA_col hr hc))
private lemma extremeSet_last_eq :
    extremeRowSet A r c (Fin.last (extremeCount A r c)) = ∅ ∧
      extremeColSet A r c (Fin.last (extremeCount A r c)) = Finset.univ :=
  have := nonempty_of_row_pos hA_row
  extreme_stable_injective hr hc (isExtremeStable_extremeRowSet_extremeColSet hA_row hA_col hr hc
    (Fin.last _)) (isExtremeStable_empty_univ (fun i ↦ (hr i).le) hc)
    ((stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc (Fin.last _)).trans
      (extremePointSeq_last hA_row hA_col hr hc))
/-- `extremeRowSet A r c 0 = Finset.univ`. -/
theorem extremeRowSet_zero : extremeRowSet A r c 0 = Finset.univ :=
  (extremeSet_zero_eq hA_row hA_col hr hc).1
/-- `extremeColSet A r c 0 = ∅`. -/
theorem extremeColSet_zero : extremeColSet A r c 0 = ∅ :=
  (extremeSet_zero_eq hA_row hA_col hr hc).2
/-- `extremeRowSet A r c (Fin.last _) = ∅`. -/
theorem extremeRowSet_last : extremeRowSet A r c (Fin.last (extremeCount A r c)) = ∅ :=
  (extremeSet_last_eq hA_row hA_col hr hc).1
/-- `extremeColSet A r c (Fin.last _) = Finset.univ`. -/
theorem extremeColSet_last : extremeColSet A r c (Fin.last (extremeCount A r c)) = Finset.univ :=
  (extremeSet_last_eq hA_row hA_col hr hc).2
/-- Each `Y_k` equals `nonadjColFinset A (X_k)`. -/
theorem extremeColSet_eq_nonadjColFinset (k : Fin (extremeCount A r c + 1)) :
    extremeColSet A r c k = nonadjColFinset A (extremeRowSet A r c k) :=
  (isExtremeStable_extremeRowSet_extremeColSet hA_row hA_col hr hc k).eq_nonadjColFinset hA_col hr
    hc
/-- Every row block `I_k` is nonempty. -/
theorem extremeRowBlock_nonempty (k : Fin (extremeCount A r c)) :
    (extremeRowBlock A r c k).Nonempty := by
  classical rw [extremeRowBlock_def]; exact Finset.sdiff_nonempty.mpr fun h ↦
    (strictAnti_extremeRowSet hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ k)).not_subset h
/-- Every column block `J_k` is nonempty. -/
theorem extremeColBlock_nonempty (k : Fin (extremeCount A r c)) :
    (extremeColBlock A r c k).Nonempty := by
  classical rw [extremeColBlock_def]; exact Finset.sdiff_nonempty.mpr fun h ↦
    (strictMono_extremeColSet hA_row hA_col hr hc (@Fin.castSucc_lt_succ _ k)).not_subset h
/-- Distinct row blocks `I_{k₁}` and `I_{k₂}` are disjoint. -/
theorem pairwise_disjoint_extremeRowBlock :
    Pairwise (Function.onFun Disjoint (extremeRowBlock A r c)) := by
  classical
  exact antiChain_block_pairwise (strictAnti_extremeRowSet hA_row hA_col hr hc).antitone
    (extremeRowBlock_def A r c)
private lemma extremeColComp_anti : Antitone (extremeColComp A r c) := fun _ _ hk _ hj ↦ by
  classical
  simp only [extremeColComp, Finset.mem_sdiff, Finset.mem_univ, true_and] at hj ⊢
  exact fun h ↦ hj ((strictMono_extremeColSet hA_row hA_col hr hc).monotone hk h)
/-- Distinct column blocks `J_{k₁}` and `J_{k₂}` are disjoint. -/
theorem pairwise_disjoint_extremeColBlock :
    Pairwise (Function.onFun Disjoint (extremeColBlock A r c)) := by
  classical
  exact antiChain_block_pairwise (extremeColComp_anti hA_row hA_col hr hc)
    fun k ↦ (extremeColComp_diff A r c k).symm
/-- Every row index belongs to a unique `extremeRowBlock A r c k`. -/
theorem exists_unique_mem_extremeRowBlock (i : ι) :
    ∃! k : Fin (extremeCount A r c), i ∈ extremeRowBlock A r c k := by
  classical
  exact antiChain_block_exists_unique
    (strictAnti_extremeRowSet hA_row hA_col hr hc).antitone
    (extremeRowSet_last hA_row hA_col hr hc) (extremeRowBlock_def A r c)
    (by rw [extremeRowSet_zero hA_row hA_col hr hc]; exact Finset.mem_univ i)
/-- Every column index belongs to a unique `extremeColBlock A r c k`. -/
theorem exists_unique_mem_extremeColBlock (j : κ) :
    ∃! k : Fin (extremeCount A r c), j ∈ extremeColBlock A r c k := by
  classical
  exact antiChain_block_exists_unique (extremeColComp_anti hA_row hA_col hr hc)
    (by simp [extremeColComp, extremeColSet_last hA_row hA_col hr hc])
    (fun k ↦ (extremeColComp_diff A r c k).symm)
    (show j ∈ extremeColComp A r c 0 by
      simp [extremeColComp, extremeColSet_zero hA_row hA_col hr hc])
/-- The row blocks `I_k` partition `Finset.univ`. -/
theorem biUnion_extremeRowBlock_eq_univ [DecidableEq ι] :
    Finset.univ.biUnion (extremeRowBlock A r c) = Finset.univ := by
  ext i; simpa using (exists_unique_mem_extremeRowBlock hA_row hA_col hr hc i).exists
/-- The column blocks `J_k` partition `Finset.univ`. -/
theorem biUnion_extremeColBlock_eq_univ [DecidableEq κ] :
    Finset.univ.biUnion (extremeColBlock A r c) = Finset.univ := by
  ext j; simpa using (exists_unique_mem_extremeColBlock hA_row hA_col hr hc j).exists
/-- Lower-left zero blocks: `A i j = 0` for `i ∈ I_{k₁}`, `j ∈ J_{k₂}` with `k₂ < k₁`. -/
theorem extremeBlock_lowerLeft_zero {k₁ k₂ : Fin (extremeCount A r c)} (hlt : k₂ < k₁)
    {i : ι} (hi : i ∈ extremeRowBlock A r c k₁) {j : κ} (hj : j ∈ extremeColBlock A r c k₂) :
    A i j = 0 :=
  (isSupportStable_iff.mp (isExtremeStable_extremeRowSet_extremeColSet
    hA_row hA_col hr hc k₂.succ).1) i ((strictAnti_extremeRowSet hA_row hA_col hr hc).antitone
    (Nat.succ_le_of_lt hlt) (mem_extremeRowBlock_iff.mp hi).1) j (mem_extremeColBlock_iff.mp hj).1
/-- Every row block weight `R_k = r(I_k)` is strictly positive. -/
theorem extremeRowWeight_pos (k : Fin (extremeCount A r c)) : 0 < extremeRowWeight A r c k :=
  Finset.sum_pos (fun i _ ↦ hr i) (extremeRowBlock_nonempty hA_row hA_col hr hc k)
/-- Every column block weight `C_k = c(J_k)` is strictly positive. -/
theorem extremeColWeight_pos (k : Fin (extremeCount A r c)) : 0 < extremeColWeight A r c k :=
  Finset.sum_pos (fun j _ ↦ hc j) (extremeColBlock_nonempty hA_row hA_col hr hc k)
/-- Partial tail sum of row block weights equals `r(X_k)`. -/
theorem sum_extremeRowBlock_eq_sum_from (k : Fin (extremeCount A r c + 1)) :
    (∑ l ∈ Finset.univ.filter fun l : Fin (extremeCount A r c) ↦ k ≤ l.castSucc,
      extremeRowWeight A r c l) = ∑ i ∈ extremeRowSet A r c k, r i := by
  classical
  simp_rw [extremeRowWeight_apply]
  exact antiChain_block_sum (strictAnti_extremeRowSet hA_row hA_col hr hc).antitone
    (extremeRowSet_last hA_row hA_col hr hc) (extremeRowBlock_def A r c) r k
/-- Partial tail sum of column block weights equals `c(Γ(X_k))`. -/
theorem sum_extremeColBlock_eq_sum_from (k : Fin (extremeCount A r c + 1)) :
    (∑ l ∈ Finset.univ.filter fun l : Fin (extremeCount A r c) ↦ k ≤ l.castSucc,
      extremeColWeight A r c l) = neighborColWeight A c (extremeRowSet A r c k) := by
  classical
  simp_rw [extremeColWeight_apply]
  rw [antiChain_block_sum (extremeColComp_anti hA_row hA_col hr hc)
    (by simp [extremeColComp, extremeColSet_last hA_row hA_col hr hc])
    (fun k ↦ (extremeColComp_diff A r c k).symm) c k, neighborColWeight_apply]
  refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
  simp [extremeColComp, extremeColSet_eq_nonadjColFinset hA_row hA_col hr hc k]
private lemma extremeRowWeight_eq_fst_sub (k : Fin (extremeCount A r c)) :
    extremeRowWeight A r c k =
      (extremePointSeq A r c k.castSucc).1 - (extremePointSeq A r c k.succ).1 := by
  classical have hs := Finset.sum_sdiff (strictAnti_extremeRowSet hA_row hA_col hr hc
    (@Fin.castSucc_lt_succ _ k)).subset (f := r)
  rw [← extremeRowBlock_def] at hs
  simp [← stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc]; linarith
private lemma extremeColWeight_eq_snd_sub (k : Fin (extremeCount A r c)) :
    extremeColWeight A r c k =
      (extremePointSeq A r c k.succ).2 - (extremePointSeq A r c k.castSucc).2 := by
  classical have hs := Finset.sum_sdiff (strictMono_extremeColSet hA_row hA_col hr hc
    (@Fin.castSucc_lt_succ _ k)).subset (f := c)
  rw [← extremeColBlock_def] at hs
  simp [← stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc]; linarith
/-- Explicit block-weight formula `extremeCritParam A r c k = R_k / (R_k + C_k)`. -/
theorem extremeCritParam_eq (k : Fin (extremeCount A r c)) :
    extremeCritParam A r c k =
      extremeRowWeight A r c k / (extremeRowWeight A r c k + extremeColWeight A r c k) := by
  have hC := (extremeColWeight_pos hA_row hA_col hr hc k).ne'
  rw [extremeCritParam_def]; dsimp only
  rw [← extremeRowWeight_eq_fst_sub hA_row hA_col hr hc k,
    ← extremeColWeight_eq_snd_sub hA_row hA_col hr hc k, one_add_div hC,
    div_div_div_cancel_right₀ hC, add_comm]
/-- The block weight ratios `R_k / C_k` are strictly increasing in `k`. -/
theorem dm_slope_strictMono : StrictMono fun k : Fin (extremeCount A r c) ↦
    extremeRowWeight A r c k / extremeColWeight A r c k := by
  rw [show (fun k ↦ extremeRowWeight A r c k / extremeColWeight A r c k) = extremeSlope A r c from
    funext fun k ↦ by rw [extremeRowWeight_eq_fst_sub hA_row hA_col hr hc k,
      extremeColWeight_eq_snd_sub hA_row hA_col hr hc k, extremeSlope]]
  exact extremeSlope_strictMono hA_row hA_col hr hc
/-- Each diagonal block `A[I_k, J_k]` is approximately `(r^k / R_k, c^k / C_k)`-scalable. -/
theorem dm_block_approxScalable (hA : ∀ i j, 0 ≤ A i j) (k : Fin (extremeCount A r c)) :
    ApproxScalable (A.submatrix (Subtype.val : extremeRowBlock A r c k → ι)
      (Subtype.val : extremeColBlock A r c k → κ))
      (fun i ↦ r i.1 / extremeRowWeight A r c k) (fun j ↦ c j.1 / extremeColWeight A r c k) := by
  classical
  let Rk := extremeRowWeight A r c k; let Ck := extremeColWeight A r c k
  have hRk := extremeRowWeight_pos hA_row hA_col hr hc k
  have hCk := extremeColWeight_pos hA_row hA_col hr hc k
  rw [rothblum_schneider_approx (A := A.submatrix Subtype.val Subtype.val)
    (fun i j ↦ hA i.1 j.1) (fun i ↦ div_pos (hr i.1) hRk) (fun j ↦ div_pos (hc j.1) hCk)]
  have hsr : (∑ i : extremeRowBlock A r c k, r i.1 / Rk) = 1 := by
    rw [← Finset.sum_div, Finset.sum_coe_sort, ← extremeRowWeight_apply, div_self hRk.ne']
  have hsc : (∑ j : extremeColBlock A r c k, c j.1 / Ck) = 1 := by
    rw [← Finset.sum_div, Finset.sum_coe_sort, ← extremeColWeight_apply, div_self hCk.ne']
  refine ⟨hsr.trans hsc.symm, fun X₀ Y₀ hXY₀ ↦ ?_⟩; rw [hsc]
  let X := X₀.map ⟨Subtype.val, Subtype.coe_injective⟩
  let Y := Y₀.map ⟨Subtype.val, Subtype.coe_injective⟩
  have hst m := isSupportStable_iff.mp (isExtremeStable_extremeRowSet_extremeColSet
    hA_row hA_col hr hc m).1
  have hsp : IsSupportStable A (X ∪ extremeRowSet A r c k.succ)
      (Y ∪ extremeColSet A r c k.castSucc) := isSupportStable_iff.mpr fun i hi j hj ↦ by
    rcases Finset.mem_union.mp hi with hiX | hiS <;> rcases Finset.mem_union.mp hj with hjY | hjC
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hiX; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hjY
      exact isSupportStable_iff.mp hXY₀ a ha b hb
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hiX
      exact hst k.castSucc a (mem_extremeRowBlock_iff.mp a.2).1 j hjC
    · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hjY
      exact hst k.succ i hiS b (mem_extremeColBlock_iff.mp b.2).1
    · exact hst k.succ i hiS j ((strictMono_extremeColSet hA_row hA_col hr hc
        (@Fin.castSucc_lt_succ _ k)).subset hjC)
  have hle := (mem_segment_iff_eq_max_at_extremeCritParam hA_row hA_col hr hc k
    (subset_convexHull ℝ _ ⟨_, _, hsp, rfl⟩)).1
  rw [extremeCritParam_eq hA_row hA_col hr hc k,
    ← stablePoint_extremeRowSet_extremeColSet hA_row hA_col hr hc k.castSucc] at hle
  have hXe := (Finset.sum_sdiff (strictAnti_extremeRowSet hA_row hA_col hr hc
    (@Fin.castSucc_lt_succ _ k)).subset (f := r)).symm
  rw [← extremeRowBlock_def, ← extremeRowWeight_apply] at hXe
  have hpos : Rk + Ck ≠ 0 := (add_pos hRk hCk).ne'
  have halg (u v : ℝ) : (1 - Rk / (Rk + Ck)) * u + (Rk / (Rk + Ck)) * v =
      (Ck * u + Rk * v) / (Rk + Ck) := by field_simp [hpos]; ring
  dsimp [stablePoint] at hle
  rw [Finset.sum_union (Finset.disjoint_left.mpr fun _ h ↦ let ⟨a, _, e⟩ := Finset.mem_map.mp h;
      (mem_extremeRowBlock_iff.mp (e ▸ a.2)).2), Finset.sum_union (Finset.disjoint_left.mpr
      fun _ h ↦ let ⟨b, _, e⟩ := Finset.mem_map.mp h; (mem_extremeColBlock_iff.mp (e ▸ b.2)).2),
    hXe, halg, halg, div_le_div_iff_of_pos_right (add_pos hRk hCk)] at hle
  rw [show (∑ i ∈ X₀, r i.1 / Rk) = (∑ i ∈ X, r i) / Rk by simp [X, Finset.sum_div],
    show (∑ j ∈ Y₀, c j.1 / Ck) = (∑ j ∈ Y, c j) / Ck by simp [Y, Finset.sum_div],
    div_add_div _ _ hRk.ne' hCk.ne', div_le_one (mul_pos hRk hCk)]
  linarith
end DMStanding
end DMDecomposition
end Papers.arxiv_2204_07425

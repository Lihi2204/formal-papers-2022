module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić, Luka Podrug, "Tilings of a Honeycomb Strip and Higher Order Fibonacci Numbers",
arXiv:2203.11761 (v1), https://arxiv.org/abs/2203.11761. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_11761.HoneycombStrip
public import Papers.arxiv_2203_11761.Sequences
public import Papers.arxiv_2203_11761.Breakability

/-!
# Honeycomb Strip Tribonacci Tilings and Theorem 8

Formalization of the first part of Section 5 of Došlić and Podrug (`arXiv:2203.11761v1`),
defining tribonacci tilings of the honeycomb strip $H_n$ by monomers `{i}`, slanted dimers
`{i, i + 1}`, and trimers `{i, i + 1, i + 2}` (prohibiting horizontal dimers `{i, i + 2}`),
establishing the canonical word bijection over `{M, D, T}`, and proving Theorem 8 ($g_n = T_{n+2}$).
Refined recurrences, convolutions, and binomial formulas appear in `TribonacciEnumeration`.

## Main declarations

* `IsTrimer`, `IsTriTile`, `IsTriTiling`, `trimerCount`, `slantedDimerCount`, `triMonomerCount`,
  `triMonomerCount_add_two_mul_add_three_mul`: tiles, tilings, and tile counters.
* `triTilings`, `totalTriTilingCount`, `triTilingTrimerCount`, `triTilingDimerCount`,
  `triTilingMonomerCount`, `triTilingExactCount`: enumerating sets and arrays $g_n$, $t_{n,k}$,
  $u_{n,k}$, $v_{n,k}$, $g_n^{k,l}$.
* `TriBlock`, `tilingOfTriBlocks`, `triTilingsEquivWord`, `triTilingsEquivWord_append`,
  `triTilingsEquivWord_cons`: canonical word bijection over `{M, D, T}`.
* `totalTriTilingCount_add_three`, `totalTriTilingCount_eq_tribonacci`: Theorem 8 ($g_n = T_{n+2}$).

## Source correspondence

Source: Tomislav Došlić, Luka Podrug, *Tilings of a Honeycomb Strip and Higher Order Fibonacci
Numbers*, arXiv:2203.11761v1, Section 5 (lines 1293–1378):
* Lines 1313–1366 (Theorem 8): `IsTrimer`, `IsTriTile`, `IsTriTiling`, tile counters,
  `triTilingsEquivWord`, `totalTriTilingCount_add_three`, `totalTriTilingCount_eq_tribonacci`.
* Lines 1368–1378: `triTilingTrimerCount`, `triTilingDimerCount`, `triTilingMonomerCount`,
  `triTilingExactCount`.

## Formalization Notes

None in this module (see `TribonacciEnumeration` for the prose erratum in Theorem 12, line 1538).
-/

@[expose] public section

namespace Papers.arxiv_2203_11761

open Finset

private lemma eq_of_parts_subset {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (hPQ : P.parts ⊆ Q.parts) : P = Q := by
  ext I; refine ⟨fun hI ↦ hPQ hI, fun hI ↦ ?_⟩
  rcases Q.nonempty_of_mem_parts hI with ⟨x, hx⟩
  rcases P.exists_mem (Q.subset hI hx) with ⟨J, hJ, hxJ⟩
  exact Q.eq_of_mem_parts (hPQ hJ) hI hxJ hx ▸ hJ

private lemma parts_cast {m n : ℕ} (h : m = n) (T : Finpartition (Finset.Icc 1 m)) :
    (h ▸ T : Finpartition (Finset.Icc 1 n)).parts = T.parts := by subst h; rfl

/-! ### 1. Tribonacci Tiles, Tilings, and Tile Counters -/

section TriTiles

/-- A three-hexagon trimer tile `{i, i + 1, i + 2}` with `1 ≤ i`. -/
def IsTrimer (I : Finset ℕ) : Prop := ∃ i, 1 ≤ i ∧ I = {i, i + 1, i + 2}
theorem isTrimer_def (I : Finset ℕ) : IsTrimer I = ∃ i, 1 ≤ i ∧ I = {i, i + 1, i + 2} := rfl
@[simp, grind =] theorem isTrimer_iff {I : Finset ℕ} :
    IsTrimer I ↔ ∃ i, 1 ≤ i ∧ I = {i, i + 1, i + 2} := Iff.rfl
instance instDecidablePredIsTrimer : DecidablePred IsTrimer := fun I ↦
  decidable_of_iff (∃ i ∈ I, 1 ≤ i ∧ I = {i, i + 1, i + 2})
    ⟨fun ⟨i, _, hi, heq⟩ ↦ ⟨i, hi, heq⟩, fun ⟨i, hi, heq⟩ ↦ ⟨i, by simp [heq], hi, heq⟩⟩
theorem IsTrimer.card_eq_three {I : Finset ℕ} (h : IsTrimer I) : #I = 3 := by
  rcases h with ⟨i, _, rfl⟩
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by omega)]
/-- An allowed tribonacci tile: monomer, slanted dimer, or trimer (no horizontal dimers). -/
def IsTriTile (I : Finset ℕ) : Prop := IsMonomer I ∨ IsSlantedDimer I ∨ IsTrimer I
theorem isTriTile_def (I : Finset ℕ) :
    IsTriTile I = (IsMonomer I ∨ IsSlantedDimer I ∨ IsTrimer I) := rfl
@[simp, grind =] theorem isTriTile_iff {I : Finset ℕ} :
    IsTriTile I ↔ IsMonomer I ∨ IsSlantedDimer I ∨ IsTrimer I := Iff.rfl

instance instDecidablePredIsTriTile : DecidablePred IsTriTile := fun I ↦
  decidable_of_iff (IsMonomer I ∨ IsSlantedDimer I ∨ IsTrimer I) isTriTile_iff.symm

private theorem IsSlantedDimer.card_eq_two {I : Finset ℕ} (h : IsSlantedDimer I) : #I = 2 :=
  (isDimer_iff.mpr (Or.inl h)).card_eq_two

theorem IsTriTile.card_eq_one_or_two_or_three {I : Finset ℕ} (h : IsTriTile I) :
    #I = 1 ∨ #I = 2 ∨ #I = 3 :=
  h.elim (fun hm ↦ Or.inl hm.card_eq_one) fun hdt ↦
    hdt.elim (fun hd ↦ Or.inr (Or.inl hd.card_eq_two)) (fun ht ↦ Or.inr (Or.inr ht.card_eq_three))

theorem IsTriTile.card_eq_one_iff {I : Finset ℕ} (h : IsTriTile I) : #I = 1 ↔ IsMonomer I :=
  ⟨fun hc ↦ h.elim id fun hdt ↦ hdt.elim
    (fun hd ↦ by have := hd.card_eq_two; omega)
    (fun ht ↦ by have := ht.card_eq_three; omega), IsMonomer.card_eq_one⟩

theorem IsTriTile.card_eq_two_iff {I : Finset ℕ} (h : IsTriTile I) : #I = 2 ↔ IsSlantedDimer I :=
  ⟨fun hc ↦ h.elim (fun hm ↦ by have := hm.card_eq_one; omega) fun hdt ↦ hdt.elim id
    (fun ht ↦ by have := ht.card_eq_three; omega), IsSlantedDimer.card_eq_two⟩

theorem IsTriTile.card_eq_three_iff {I : Finset ℕ} (h : IsTriTile I) : #I = 3 ↔ IsTrimer I :=
  ⟨fun hc ↦ h.elim (fun hm ↦ by have := hm.card_eq_one; omega) fun hdt ↦ hdt.elim
    (fun hd ↦ by have := hd.card_eq_two; omega) id, IsTrimer.card_eq_three⟩

/-- A partition `T` of `Finset.Icc 1 n` is a tribonacci tiling of $H_n$ if every block is an
allowed tribonacci tile. -/
def IsTriTiling {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : Prop := ∀ I ∈ T.parts, IsTriTile I
theorem isTriTiling_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    IsTriTiling T = ∀ I ∈ T.parts, IsTriTile I := rfl
@[simp, grind =] theorem isTriTiling_iff {n : ℕ} {T : Finpartition (Finset.Icc 1 n)} :
    IsTriTiling T ↔ ∀ I ∈ T.parts, IsTriTile I := Iff.rfl

instance instDecidableIsTriTiling {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    Decidable (IsTriTiling T) :=
  decidable_of_iff (∀ I ∈ T.parts, IsTriTile I) isTriTiling_iff.symm

/-- Number of three-hexagon trimer tiles in a partition `T`. -/
def trimerCount {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : ℕ := #(T.parts.filter (#· = 3))
theorem trimerCount_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    trimerCount T = #(T.parts.filter (#· = 3)) := rfl

/-- Number of two-hexagon slanted dimer tiles in a partition `T`. -/
def slantedDimerCount {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : ℕ := #(T.parts.filter (#· = 2))
theorem slantedDimerCount_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    slantedDimerCount T = #(T.parts.filter (#· = 2)) := rfl

/-- Number of single-hexagon monomer tiles in a partition `T`. -/
def triMonomerCount {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : ℕ := #(T.parts.filter (#· = 1))
theorem triMonomerCount_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    triMonomerCount T = #(T.parts.filter (#· = 1)) := rfl

theorem triMonomerCount_add_two_mul_add_three_mul {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsTriTiling T) :
    triMonomerCount T + 2 * slantedDimerCount T + 3 * trimerCount T = n := by
  have hsum := T.sum_card_parts; rw [Nat.card_Icc] at hsum
  have hsplit : T.parts =
      ((T.parts.filter fun I ↦ #I = 1) ∪ (T.parts.filter fun I ↦ #I = 2)) ∪
        (T.parts.filter fun I ↦ #I = 3) := by
    ext I; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hI ↦ ?_, fun h ↦ ?_⟩
    · rcases (hT I hI).card_eq_one_or_two_or_three with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hI, h1⟩)
      · exact Or.inl (Or.inr ⟨hI, h2⟩)
      · exact Or.inr ⟨hI, h3⟩
    · rcases h with (⟨hI, _⟩ | ⟨hI, _⟩) | ⟨hI, _⟩ <;> exact hI
  have hd12 : Disjoint (T.parts.filter fun I ↦ #I = 1) (T.parts.filter fun I ↦ #I = 2) := by
    rw [Finset.disjoint_left]; intro I h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint ((T.parts.filter fun I ↦ #I = 1) ∪ (T.parts.filter fun I ↦ #I = 2))
      (T.parts.filter fun I ↦ #I = 3) := by
    rw [Finset.disjoint_left]; intro I h12 h3
    simp only [Finset.mem_union, Finset.mem_filter] at h12 h3; omega
  rw [hsplit, Finset.sum_union hd123, Finset.sum_union hd12] at hsum
  have h1 : ∑ I ∈ T.parts.filter (fun I ↦ #I = 1), #I = triMonomerCount T := by
    rw [triMonomerCount, Finset.sum_congr rfl fun I hI ↦ (Finset.mem_filter.mp hI).2]; simp
  have h2 : ∑ I ∈ T.parts.filter (fun I ↦ #I = 2), #I = 2 * slantedDimerCount T := by
    rw [slantedDimerCount, Finset.sum_congr rfl fun I hI ↦ (Finset.mem_filter.mp hI).2]
    simp [mul_comm]
  have h3 : ∑ I ∈ T.parts.filter (fun I ↦ #I = 3), #I = 3 * trimerCount T := by
    rw [trimerCount, Finset.sum_congr rfl fun I hI ↦ (Finset.mem_filter.mp hI).2]; simp [mul_comm]
  omega

/-- The finite set $\mathcal{G}_n$ of all tribonacci tilings of $H_n$. -/
def triTilings (n : ℕ) : Finset (Finpartition (Finset.Icc 1 n)) := Finset.univ.filter IsTriTiling
theorem triTilings_def (n : ℕ) : triTilings n = Finset.univ.filter IsTriTiling := rfl
@[simp, grind =] theorem mem_triTilings_iff {n : ℕ} {T : Finpartition (Finset.Icc 1 n)} :
    T ∈ triTilings n ↔ IsTriTiling T := by simp [triTilings]

/-- Total number $g_n = |\mathcal{G}_n|$ of tribonacci tilings of $H_n$. -/
def totalTriTilingCount (n : ℕ) : ℕ := #(triTilings n)
theorem totalTriTilingCount_def (n : ℕ) : totalTriTilingCount n = #(triTilings n) := rfl

/-- Number $t_{n,k}$ of tribonacci tilings of $H_n$ containing exactly `k` trimers. -/
def triTilingTrimerCount (n k : ℕ) : ℕ := #((triTilings n).filter fun T ↦ trimerCount T = k)
theorem triTilingTrimerCount_def (n k : ℕ) :
    triTilingTrimerCount n k = #((triTilings n).filter fun T ↦ trimerCount T = k) := rfl

/-- Number $u_{n,k}$ of tribonacci tilings of $H_n$ containing exactly `k` slanted dimers. -/
def triTilingDimerCount (n k : ℕ) : ℕ := #((triTilings n).filter fun T ↦ slantedDimerCount T = k)
theorem triTilingDimerCount_def (n k : ℕ) :
    triTilingDimerCount n k = #((triTilings n).filter fun T ↦ slantedDimerCount T = k) := rfl

/-- Number $v_{n,k}$ of tribonacci tilings of $H_n$ containing exactly `k` monomers. -/
def triTilingMonomerCount (n k : ℕ) : ℕ := #((triTilings n).filter fun T ↦ triMonomerCount T = k)
theorem triTilingMonomerCount_def (n k : ℕ) :
    triTilingMonomerCount n k = #((triTilings n).filter fun T ↦ triMonomerCount T = k) := rfl

/-- Number $g_n^{k,l}$ of tribonacci tilings of $H_n$ with `k` trimers and `l` slanted dimers. -/
def triTilingExactCount (n k l : ℕ) : ℕ :=
  #((triTilings n).filter fun T ↦ trimerCount T = k ∧ slantedDimerCount T = l)
theorem triTilingExactCount_def (n k l : ℕ) :
    triTilingExactCount n k l =
      #((triTilings n).filter fun T ↦ trimerCount T = k ∧ slantedDimerCount T = l) := rfl

end TriTiles

/-! ### 2. Canonical Word Bijection over `{M, D, T}` -/

section WordBijection

/-- The three elementary tile symbols `{M, D, T}` for tribonacci tilings: monomer `M` (length 1),
slanted dimer `D` (length 2), and trimer `T` (length 3). -/
inductive TriBlock : Type | M | D | T deriving DecidableEq, Repr

namespace TriBlock

/-- Strip length covered by an elementary tribonacci tile symbol. -/
def length : TriBlock → ℕ | M => 1 | D => 2 | T => 3
@[simp] theorem length_M : M.length = 1 := rfl
@[simp] theorem length_D : D.length = 2 := rfl
@[simp] theorem length_T : T.length = 3 := rfl
theorem length_pos (b : TriBlock) : 0 < b.length := by cases b <;> decide

/-- Number of trimers (`1` for `T`, `0` otherwise) in a `TriBlock`. -/
def trimers : TriBlock → ℕ | M => 0 | D => 0 | T => 1
@[simp] theorem trimers_M : M.trimers = 0 := rfl
@[simp] theorem trimers_D : D.trimers = 0 := rfl
@[simp] theorem trimers_T : T.trimers = 1 := rfl

/-- Number of slanted dimers (`1` for `D`, `0` otherwise) in a `TriBlock`. -/
def dimers : TriBlock → ℕ | M => 0 | D => 1 | T => 0
@[simp] theorem dimers_M : M.dimers = 0 := rfl
@[simp] theorem dimers_D : D.dimers = 1 := rfl
@[simp] theorem dimers_T : T.dimers = 0 := rfl

/-- Number of monomers (`1` for `M`, `0` otherwise) in a `TriBlock`. -/
def monomers : TriBlock → ℕ | M => 1 | D => 0 | T => 0
@[simp] theorem monomers_M : M.monomers = 1 := rfl
@[simp] theorem monomers_D : D.monomers = 0 := rfl
@[simp] theorem monomers_T : T.monomers = 0 := rfl

theorem monomers_add_two_mul_dimers_add_three_mul_trimers (b : TriBlock) :
    b.monomers + 2 * b.dimers + 3 * b.trimers = b.length := by cases b <;> decide

/-- Canonical single-tile partition of `Finset.Icc 1 b.length` represented by `b : TriBlock`. -/
def toTiling : (b : TriBlock) → Finpartition (Finset.Icc 1 b.length)
  | M => { parts := {{1}}, supIndep := by simp, sup_parts := by decide, bot_notMem := by decide }
  | D => { parts := {{1, 2}}, supIndep := by simp, sup_parts := by decide, bot_notMem := by decide }
  | T => { parts := {{1, 2, 3}}, supIndep := by simp, sup_parts := by decide,
           bot_notMem := by decide }

theorem isTriTiling_toTiling (b : TriBlock) : IsTriTiling b.toTiling := by
  simp only [isTriTiling_iff, isTriTile_iff, isMonomer_iff, isSlantedDimer_iff, isTrimer_iff]
  cases b <;> intro I hI <;> simp only [toTiling, Finset.mem_singleton] at hI <;> subst hI
  · exact Or.inl ⟨1, le_rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨1, le_rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, le_rfl, rfl⟩)

@[simp] theorem trimerCount_toTiling (b : TriBlock) : trimerCount b.toTiling = b.trimers := by
  rw [trimerCount_def]; cases b <;> decide
@[simp] theorem slantedDimerCount_toTiling (b : TriBlock) :
    slantedDimerCount b.toTiling = b.dimers := by rw [slantedDimerCount_def]; cases b <;> decide
@[simp] theorem triMonomerCount_toTiling (b : TriBlock) :
    triMonomerCount b.toTiling = b.monomers := by rw [triMonomerCount_def]; cases b <;> decide

end TriBlock

private lemma disjoint_parts_appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) :
    Disjoint T₁.parts (T₂.parts.image fun I ↦ I.image (· + m)) := by
  rw [Finset.disjoint_left]; intro A hA1 hA2
  rcases Finset.mem_image.mp hA2 with ⟨J, hJ, rfl⟩
  rcases T₂.nonempty_of_mem_parts hJ with ⟨y, hy⟩
  have := (Finset.mem_Icc.mp (T₁.subset hA1 (Finset.mem_image_of_mem _ hy))).2
  have := (Finset.mem_Icc.mp (T₂.subset hJ hy)).1; omega

private lemma isTriTile_image_add_iff {m : ℕ} {I : Finset ℕ} (hpos : ∀ x ∈ I, 1 ≤ x) :
    IsTriTile (I.image (· + m)) ↔ IsTriTile I := by
  have hinj : Function.Injective (· + m) := fun _ _ h ↦ Nat.add_right_cancel h
  have hImg_eq : ∀ s : Finset ℕ, I.image (· + m) = s.image (· + m) → I = s := fun s h ↦
    Finset.ext fun x ↦ by
      have := Finset.ext_iff.mp h (x + m); simpa [Finset.mem_image, hinj.eq_iff] using this
  have hpair_img : ∀ a : ℕ, ({a, a + 1} : Finset ℕ).image (· + m) = {a + m, a + m + 1} :=
    fun a ↦ by simp [Finset.image_insert, Nat.add_right_comm]
  have htrip_img : ∀ a : ℕ,
      ({a, a + 1, a + 2} : Finset ℕ).image (· + m) = {a + m, a + m + 1, a + m + 2} :=
    fun a ↦ by simp [Finset.image_insert, Nat.add_right_comm]
  simp only [isTriTile_iff, isMonomer_iff, isSlantedDimer_iff, isTrimer_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨i, _, heq⟩ | ⟨i, _, heq⟩ | ⟨i, _, heq⟩
    · rcases Finset.mem_image.mp (heq ▸ Finset.mem_singleton_self i) with ⟨a, ha, rfl⟩
      exact Or.inl ⟨a, hpos a ha, hImg_eq {a} (by simpa using heq)⟩
    · rcases Finset.mem_image.mp (heq ▸ Finset.mem_insert_self i _) with ⟨a, ha, rfl⟩
      exact Or.inr (Or.inl ⟨a, hpos a ha, hImg_eq {a, a + 1} (heq.trans (hpair_img a).symm)⟩)
    · rcases Finset.mem_image.mp (heq ▸ Finset.mem_insert_self i _) with ⟨a, ha, rfl⟩
      exact Or.inr (Or.inr
        ⟨a, hpos a ha, hImg_eq {a, a + 1, a + 2} (heq.trans (htrip_img a).symm)⟩)
  · rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i + m, by omega, by simp⟩
    · exact Or.inr (Or.inl ⟨i + m, by omega, hpair_img i⟩)
    · exact Or.inr (Or.inr ⟨i + m, by omega, htrip_img i⟩)

theorem isTriTiling_appendTiling_iff {m n : ℕ} {T₁ : Finpartition (Finset.Icc 1 m)}
    {T₂ : Finpartition (Finset.Icc 1 n)} :
    IsTriTiling (appendTiling T₁ T₂) ↔ IsTriTiling T₁ ∧ IsTriTiling T₂ := by
  simp only [isTriTiling_iff, mem_parts_appendTiling_iff]
  refine ⟨fun h ↦ ⟨fun I hI ↦ h I (Or.inl hI), fun J hJ ↦ ?_⟩, fun ⟨h1, h2⟩ I hI ↦ ?_⟩
  · exact (isTriTile_image_add_iff (fun x hx ↦ (Finset.mem_Icc.mp (T₂.subset hJ hx)).1)).mp
      (h _ (Or.inr ⟨J, hJ, rfl⟩))
  · exact hI.elim (fun hI1 ↦ h1 I hI1) fun ⟨J, hJ, hJI⟩ ↦ hJI ▸
      (isTriTile_image_add_iff (fun x hx ↦ (Finset.mem_Icc.mp (T₂.subset hJ hx)).1)).mpr (h2 J hJ)

private lemma card_filter_appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) (c : ℕ) :
    #((appendTiling T₁ T₂).parts.filter fun I ↦ #I = c) =
      #(T₁.parts.filter fun I ↦ #I = c) + #(T₂.parts.filter fun I ↦ #I = c) := by
  rw [parts_appendTiling, Finset.filter_union,
    Finset.card_union_of_disjoint ((disjoint_parts_appendTiling T₁ T₂).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  have hinj_add : Function.Injective (· + m) := fun _ _ h ↦ Nat.add_right_cancel h
  have hinj_img : Function.Injective (fun I : Finset ℕ ↦ I.image (· + m)) := fun I J h ↦ by
    ext x; have := Finset.ext_iff.mp h (x + m)
    simpa [Finset.mem_image, hinj_add.eq_iff] using this
  have hfilt : (T₂.parts.image fun I ↦ I.image (· + m)).filter (fun I ↦ #I = c) =
      (T₂.parts.filter fun I ↦ #I = c).image (fun I ↦ I.image (· + m)) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨I, hI, hIA⟩, hc⟩ ↦ ⟨I, ⟨hI, by
        rw [← hIA, Finset.card_image_of_injective I hinj_add] at hc; exact hc⟩, hIA⟩,
      fun ⟨I, ⟨hI, hc⟩, hIA⟩ ↦ ⟨⟨I, hI, hIA⟩, by
        rw [← hIA, Finset.card_image_of_injective I hinj_add]; exact hc⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ hinj_img]

@[simp] theorem trimerCount_appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) :
    trimerCount (appendTiling T₁ T₂) = trimerCount T₁ + trimerCount T₂ :=
  card_filter_appendTiling T₁ T₂ 3
@[simp] theorem slantedDimerCount_appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) :
    slantedDimerCount (appendTiling T₁ T₂) = slantedDimerCount T₁ + slantedDimerCount T₂ :=
  card_filter_appendTiling T₁ T₂ 2
@[simp] theorem triMonomerCount_appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) :
    triMonomerCount (appendTiling T₁ T₂) = triMonomerCount T₁ + triMonomerCount T₂ :=
  card_filter_appendTiling T₁ T₂ 1
@[simp] theorem trimerCount_cast {m n : ℕ} (h : m = n) (T : Finpartition (Finset.Icc 1 m)) :
    trimerCount (h ▸ T : Finpartition (Finset.Icc 1 n)) = trimerCount T := by subst h; rfl
@[simp] theorem slantedDimerCount_cast {m n : ℕ} (h : m = n) (T : Finpartition (Finset.Icc 1 m)) :
    slantedDimerCount (h ▸ T : Finpartition (Finset.Icc 1 n)) = slantedDimerCount T := by
  subst h; rfl
@[simp] theorem triMonomerCount_cast {m n : ℕ} (h : m = n) (T : Finpartition (Finset.Icc 1 m)) :
    triMonomerCount (h ▸ T : Finpartition (Finset.Icc 1 n)) = triMonomerCount T := by subst h; rfl
theorem isTriTiling_cast_iff {m n : ℕ} (h : m = n) (T : Finpartition (Finset.Icc 1 m)) :
    IsTriTiling (h ▸ T : Finpartition (Finset.Icc 1 n)) ↔ IsTriTiling T := by subst h; rfl

/-- The tribonacci tiling obtained by concatenating a word `L : List TriBlock`. -/
def tilingOfTriBlocks : (L : List TriBlock) →
    Finpartition (Finset.Icc 1 (L.map TriBlock.length).sum)
  | [] => ⊥
  | b :: L => appendTiling b.toTiling (tilingOfTriBlocks L)

@[simp] theorem tilingOfTriBlocks_nil :
    tilingOfTriBlocks [] = (⊥ : Finpartition (Finset.Icc 1 0)) := rfl
@[simp] theorem tilingOfTriBlocks_cons (b : TriBlock) (L : List TriBlock) :
    tilingOfTriBlocks (b :: L) = appendTiling b.toTiling (tilingOfTriBlocks L) := rfl

theorem isTriTiling_tilingOfTriBlocks (L : List TriBlock) : IsTriTiling (tilingOfTriBlocks L) := by
  induction L with
  | nil =>
    change IsTriTiling (⊥ : Finpartition (Finset.Icc 1 0))
    rw [isTriTiling_iff]; intro I hI
    rw [(⊥ : Finpartition (Finset.Icc 1 0)).parts_eq_empty_iff.mpr (by simp)] at hI
    exact (Finset.notMem_empty I hI).elim
  | cons b L ih => exact isTriTiling_appendTiling_iff.mpr ⟨b.isTriTiling_toTiling, ih⟩

@[simp] theorem trimerCount_tilingOfTriBlocks (L : List TriBlock) :
    trimerCount (tilingOfTriBlocks L) = (L.map TriBlock.trimers).sum := by
  induction L with | nil => rw [trimerCount_def]; decide | cons b L ih =>
    change trimerCount (appendTiling b.toTiling (tilingOfTriBlocks L)) = _
    rw [trimerCount_appendTiling, TriBlock.trimerCount_toTiling, List.map_cons, List.sum_cons, ih]

@[simp] theorem slantedDimerCount_tilingOfTriBlocks (L : List TriBlock) :
    slantedDimerCount (tilingOfTriBlocks L) = (L.map TriBlock.dimers).sum := by
  induction L with | nil => rw [slantedDimerCount_def]; decide | cons b L ih =>
    change slantedDimerCount (appendTiling b.toTiling (tilingOfTriBlocks L)) = _
    rw [slantedDimerCount_appendTiling, TriBlock.slantedDimerCount_toTiling, List.map_cons,
      List.sum_cons, ih]

@[simp] theorem triMonomerCount_tilingOfTriBlocks (L : List TriBlock) :
    triMonomerCount (tilingOfTriBlocks L) = (L.map TriBlock.monomers).sum := by
  induction L with | nil => rw [triMonomerCount_def]; decide | cons b L ih =>
    change triMonomerCount (appendTiling b.toTiling (tilingOfTriBlocks L)) = _
    rw [triMonomerCount_appendTiling, TriBlock.triMonomerCount_toTiling, List.map_cons,
      List.sum_cons, ih]

theorem tilingOfTriBlocks_append (L₁ L₂ : List TriBlock) :
    tilingOfTriBlocks (L₁ ++ L₂) =
      (show (L₁.map TriBlock.length).sum + (L₂.map TriBlock.length).sum =
          ((L₁ ++ L₂).map TriBlock.length).sum by simp) ▸
        appendTiling (tilingOfTriBlocks L₁) (tilingOfTriBlocks L₂) := by
  induction L₁ with
  | nil =>
    refine eq_of_parts_subset fun I hI ↦ ?_
    rw [parts_cast (by simp), mem_parts_appendTiling_iff]; exact Or.inr ⟨I, hI, by simp⟩
  | cons b L₁ ih =>
    refine eq_of_parts_subset fun I hI ↦ ?_
    rw [List.cons_append, tilingOfTriBlocks_cons, mem_parts_appendTiling_iff] at hI
    rw [parts_cast (by simp [Nat.add_assoc]), mem_parts_appendTiling_iff]
    rcases hI with hb | ⟨J, hJ, rfl⟩
    · exact Or.inl (mem_parts_appendTiling_iff.mpr (Or.inl hb))
    · rw [ih, parts_cast (by simp), mem_parts_appendTiling_iff] at hJ
      exact hJ.imp (fun hJ1 ↦ mem_parts_appendTiling_iff.mpr (Or.inr ⟨J, hJ1, rfl⟩))
        fun ⟨K, hK, hKJ⟩ ↦ ⟨K, hK, by
          rw [← hKJ, Finset.image_image]; congr 1; funext x; dsimp
          simp only [List.map_cons, List.sum_cons]; omega⟩

private lemma appendTiling_triBlock_injective_first {b₁ b₂ : TriBlock} {n₁ n₂ : ℕ}
    {T₁ : Finpartition (Finset.Icc 1 n₁)} {T₂ : Finpartition (Finset.Icc 1 n₂)}
    (hlen : b₁.length + n₁ = b₂.length + n₂)
    (heq : appendTiling b₁.toTiling T₁ = hlen.symm ▸ appendTiling b₂.toTiling T₂) :
    b₁ = b₂ := by
  have hparts : (appendTiling b₁.toTiling T₁).parts = (appendTiling b₂.toTiling T₂).parts := by
    rw [heq, parts_cast]
  have h1 : ∀ b : TriBlock, ∃ I ∈ b.toTiling.parts, 1 ∈ I := fun b ↦ by
    cases b
    · exact ⟨{1}, by simp [TriBlock.toTiling], by decide⟩
    · exact ⟨{1, 2}, by simp [TriBlock.toTiling], by decide⟩
    · exact ⟨{1, 2, 3}, by simp [TriBlock.toTiling], by decide⟩
  rcases h1 b₁ with ⟨I₁, hI₁, h1I₁⟩; rcases h1 b₂ with ⟨I₂, hI₂, h1I₂⟩
  have hIeq : I₁ = I₂ := (appendTiling b₁.toTiling T₁).eq_of_mem_parts
    (mem_parts_appendTiling_iff.mpr (Or.inl hI₁))
    (hparts ▸ mem_parts_appendTiling_iff.mpr (Or.inl hI₂)) h1I₁ h1I₂
  cases b₁ <;> cases b₂ <;> first
    | rfl
    | (simp only [TriBlock.toTiling, Finset.mem_singleton] at hI₁ hI₂; subst hI₁ hI₂
       exact absurd hIeq (by decide))

private lemma appendTiling_cancel_left {m n : ℕ} {T : Finpartition (Finset.Icc 1 m)}
    {U₁ U₂ : Finpartition (Finset.Icc 1 n)}
    (h : appendTiling T U₁ = appendTiling T U₂) : U₁ = U₂ := by
  refine eq_of_parts_subset fun I hI ↦ ?_
  have himg : I.image (· + m) ∈ (appendTiling T U₁).parts :=
    mem_parts_appendTiling_iff.mpr (Or.inr ⟨I, hI, rfl⟩)
  rw [h, mem_parts_appendTiling_iff] at himg
  rcases himg with h1 | ⟨J, hJ, hJI⟩
  · exact (Finset.disjoint_left.mp (disjoint_parts_appendTiling T U₁) h1
      (Finset.mem_image_of_mem _ hI)).elim
  · have hinj : Function.Injective (· + m) := fun _ _ he ↦ Nat.add_right_cancel he
    have hIJ : J = I := Finset.ext fun x ↦ by
      have := Finset.ext_iff.mp hJI (x + m); simpa [Finset.mem_image, hinj.eq_iff] using this
    exact hIJ ▸ hJ

theorem tilingOfTriBlocks_injective {n : ℕ}
    {L₁ L₂ : {L : List TriBlock // (L.map TriBlock.length).sum = n}}
    (h : (L₁.2 ▸ tilingOfTriBlocks L₁.1 : Finpartition (Finset.Icc 1 n)) =
      (L₂.2 ▸ tilingOfTriBlocks L₂.1 : Finpartition (Finset.Icc 1 n))) : L₁ = L₂ := by
  rcases L₁ with ⟨L₁, h₁⟩; rcases L₂ with ⟨L₂, h₂⟩; apply Subtype.ext; dsimp
  have hparts_eq : (tilingOfTriBlocks L₁).parts = (tilingOfTriBlocks L₂).parts := by
    have := congrArg Finpartition.parts h; rwa [parts_cast, parts_cast] at this
  clear h; induction L₁ generalizing n L₂ with
  | nil => cases L₂ with | nil => rfl | cons b _ => have := b.length_pos; simp at h₁ h₂; omega
  | cons b₁ L₁ ih =>
    cases L₂ with
    | nil => have := b₁.length_pos; simp at h₁ h₂; omega
    | cons b₂ L₂ =>
      simp only [List.map_cons, List.sum_cons] at h₁ h₂
      have hlen := h₁.trans h₂.symm
      rw [tilingOfTriBlocks_cons, tilingOfTriBlocks_cons] at hparts_eq
      have hb : b₁ = b₂ := appendTiling_triBlock_injective_first hlen
        (eq_of_parts_subset fun I hI ↦ by rw [parts_cast, ← hparts_eq]; exact hI)
      subst hb
      have hsum : (L₁.map TriBlock.length).sum = (L₂.map TriBlock.length).sum := by omega
      have htail : tilingOfTriBlocks L₁ = hsum.symm ▸ tilingOfTriBlocks L₂ :=
        appendTiling_cancel_left (eq_of_parts_subset fun I hI ↦ by
          rw [hparts_eq] at hI; rw [mem_parts_appendTiling_iff] at hI ⊢
          exact hI.imp id fun ⟨J, hJ, hJI⟩ ↦ ⟨J, by rwa [parts_cast], hJI⟩)
      congr 1; exact ih rfl (L₂ := L₂) hsum.symm (by rw [htail, parts_cast])

private lemma exists_prefix_triBlock {n : ℕ} (hn : 1 ≤ n) {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsTriTiling T) :
    ∃ (b : TriBlock), b.length ≤ n ∧ (∀ I ∈ b.toTiling.parts, I ∈ T.parts) ∧
      (b.length < n → IsBreakableAt T b.length) := by
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hpart1 := T.part_mem.mpr h1mem; have hself1 := T.mem_part_self.mpr h1mem
  have hbreak : ∀ (b : TriBlock),
      (∀ I ∈ b.toTiling.parts, I ∈ T.parts) → b.length < n → IsBreakableAt T b.length :=
    fun b hsub hlt ↦ isBreakableAt_iff.mpr ⟨b.length_pos, hlt, fun I hI ↦
      if hIb : I ∈ b.toTiling.parts then
        Or.inl fun x hx ↦ (Finset.mem_Icc.mp (b.toTiling.subset hIb hx)).2
      else Or.inr fun x hx ↦ by
        by_contra hle; push Not at hle
        rcases b.toTiling.exists_mem
          (Finset.mem_Icc.mp (T.subset hI hx) |> fun hx' ↦
            Finset.mem_Icc.mpr ⟨hx'.1, hle⟩) with ⟨J, hJ, hxJ⟩
        exact hIb (T.eq_of_mem_parts hI (hsub J hJ) hx hxJ ▸ hJ)⟩
  have mk_sub : ∀ (b : TriBlock), b.toTiling.parts = {T.part 1} →
      ∀ I ∈ b.toTiling.parts, I ∈ T.parts := fun b hparts I hI ↦ by
    rw [hparts, Finset.mem_singleton] at hI; exact hI ▸ hpart1
  have ht1 := isTriTile_iff.mp (isTriTiling_iff.mp hT _ hpart1)
  rw [isMonomer_iff, isSlantedDimer_iff, isTrimer_iff] at ht1
  rcases ht1 with ⟨i, _, heq⟩ | ⟨i, _, heq⟩ | ⟨i, _, heq⟩
  · rw [show i = 1 from (Finset.mem_singleton.mp (heq ▸ hself1)).symm] at heq
    have hs := mk_sub .M (by simp [TriBlock.toTiling, heq]); exact ⟨.M, hn, hs, hbreak .M hs⟩
  · have hi1 : i = 1 := by
      rw [heq] at hself1; simp only [Finset.mem_insert, Finset.mem_singleton] at hself1; omega
    subst hi1
    have h2le := (Finset.mem_Icc.mp (T.part_subset 1 (heq ▸ by simp : 2 ∈ T.part 1))).2
    have hs := mk_sub .D (by simp [TriBlock.toTiling, heq]); exact ⟨.D, h2le, hs, hbreak .D hs⟩
  · have hi1 : i = 1 := by
      rw [heq] at hself1; simp only [Finset.mem_insert, Finset.mem_singleton] at hself1; omega
    subst hi1
    have h3le := (Finset.mem_Icc.mp (T.part_subset 1 (heq ▸ by simp : 3 ∈ T.part 1))).2
    have hs := mk_sub .T (by simp [TriBlock.toTiling, heq]); exact ⟨.T, h3le, hs, hbreak .T hs⟩

theorem exists_triBlocks_of_isTriTiling (n : ℕ) (T : Finpartition (Finset.Icc 1 n))
    (hT : IsTriTiling T) :
    ∃ (L : List TriBlock) (hL : (L.map TriBlock.length).sum = n),
      T = hL ▸ tilingOfTriBlocks L := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  by_cases hn : n = 0
  · subst hn; refine ⟨[], rfl, eq_of_parts_subset fun I hI ↦ ?_⟩
    rw [T.parts_eq_empty_iff.mpr (by simp)] at hI; exact (Finset.notMem_empty I hI).elim
  · rcases exists_prefix_triBlock (Nat.pos_of_ne_zero hn) hT with ⟨b, hbl, hsub, hbr⟩
    rcases eq_or_lt_of_le hbl with hbeq | hblt
    · refine ⟨[b], by simp [hbeq], eq_of_parts_subset fun I hI ↦ ?_⟩
      have hTb : T = hbeq ▸ b.toTiling :=
        (eq_of_parts_subset fun J hJ ↦ by rw [parts_cast hbeq] at hJ; exact hsub J hJ).symm
      rw [hTb, parts_cast hbeq] at hI
      rw [parts_cast (by simp [hbeq]), tilingOfTriBlocks_cons, mem_parts_appendTiling_iff]
      exact Or.inl hI
    · rcases (isBreakableAt_iff_exists_appendTiling T b.length_pos hblt).mp (hbr hblt) with
        ⟨T₁, T₂, hTsplit⟩
      have hT12 : IsTriTiling T₁ ∧ IsTriTiling T₂ := by
        rw [hTsplit, isTriTiling_cast_iff, isTriTiling_appendTiling_iff] at hT; exact hT
      have hT1eq : T₁ = b.toTiling := (eq_of_parts_subset fun I hI ↦ by
        have hIT := hsub I hI; rw [hTsplit, parts_cast, mem_parts_appendTiling_iff] at hIT
        refine hIT.resolve_right fun ⟨J, hJ, hJI⟩ ↦ ?_
        rcases b.toTiling.nonempty_of_mem_parts hI with ⟨x, hx⟩
        have := (Finset.mem_Icc.mp (b.toTiling.subset hI hx)).2
        rcases Finset.mem_image.mp (hJI ▸ hx) with ⟨y, hy, rfl⟩
        have := (Finset.mem_Icc.mp (T₂.subset hJ hy)).1; omega).symm
      rcases ih (n - b.length) (by have := b.length_pos; omega) T₂ hT12.2 with ⟨L, hL, hT2⟩
      have hsum : ((b :: L).map TriBlock.length).sum = n := by
        simp only [List.map_cons, List.sum_cons, hL]; omega
      refine ⟨b :: L, hsum, eq_of_parts_subset fun I hI ↦ ?_⟩
      rw [hTsplit, hT1eq, hT2, parts_cast, mem_parts_appendTiling_iff] at hI
      rw [parts_cast hsum, tilingOfTriBlocks_cons, mem_parts_appendTiling_iff]
      exact hI.imp id fun ⟨J, hJ, hJI⟩ ↦ ⟨J, by rwa [parts_cast hL] at hJ, hJI⟩

/-- Canonical bijection between tribonacci tilings of $H_n$ and words over `{M, D, T}` whose
block lengths sum to `n`. -/
noncomputable def triTilingsEquivWord (n : ℕ) :
    {T : Finpartition (Finset.Icc 1 n) // IsTriTiling T} ≃
      {L : List TriBlock // (L.map TriBlock.length).sum = n} :=
  (Equiv.ofBijective
    (fun L : {L : List TriBlock // (L.map TriBlock.length).sum = n} ↦
      ⟨L.2 ▸ tilingOfTriBlocks L.1,
        (isTriTiling_cast_iff L.2 _).mpr (isTriTiling_tilingOfTriBlocks L.1)⟩)
    ⟨fun _ _ h ↦ tilingOfTriBlocks_injective (congrArg Subtype.val h), fun ⟨T, hT⟩ ↦ by
      rcases exists_triBlocks_of_isTriTiling n T hT with ⟨L, hL, hTeq⟩
      exact ⟨⟨L, hL⟩, Subtype.ext hTeq.symm⟩⟩).symm

@[simp] theorem coe_triTilingsEquivWord_symm_apply {n : ℕ}
    (L : {L : List TriBlock // (L.map TriBlock.length).sum = n}) :
    ((triTilingsEquivWord n).symm L : Finpartition (Finset.Icc 1 n)) =
      L.2 ▸ tilingOfTriBlocks L.1 := rfl

theorem trimerCount_eq_sum_trimers_word {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // IsTriTiling T}) :
    trimerCount T.1 = ((triTilingsEquivWord n T).1.map TriBlock.trimers).sum := by
  have h := congrArg (fun x ↦ trimerCount x.1) ((triTilingsEquivWord n).symm_apply_apply T)
  rwa [coe_triTilingsEquivWord_symm_apply, trimerCount_cast, trimerCount_tilingOfTriBlocks,
    eq_comm] at h

theorem slantedDimerCount_eq_sum_dimers_word {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // IsTriTiling T}) :
    slantedDimerCount T.1 = ((triTilingsEquivWord n T).1.map TriBlock.dimers).sum := by
  have h := congrArg (fun x ↦ slantedDimerCount x.1) ((triTilingsEquivWord n).symm_apply_apply T)
  rwa [coe_triTilingsEquivWord_symm_apply, slantedDimerCount_cast,
    slantedDimerCount_tilingOfTriBlocks, eq_comm] at h

theorem triMonomerCount_eq_sum_monomers_word {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // IsTriTiling T}) :
    triMonomerCount T.1 = ((triTilingsEquivWord n T).1.map TriBlock.monomers).sum := by
  have h := congrArg (fun x ↦ triMonomerCount x.1) ((triTilingsEquivWord n).symm_apply_apply T)
  rwa [coe_triTilingsEquivWord_symm_apply, triMonomerCount_cast,
    triMonomerCount_tilingOfTriBlocks, eq_comm] at h

theorem triTilingsEquivWord_append {m n : ℕ}
    (T₁ : {T : Finpartition (Finset.Icc 1 m) // IsTriTiling T})
    (T₂ : {T : Finpartition (Finset.Icc 1 n) // IsTriTiling T}) :
    (triTilingsEquivWord (m + n)
      ⟨appendTiling T₁.1 T₂.1, isTriTiling_appendTiling_iff.mpr ⟨T₁.2, T₂.2⟩⟩).1 =
      (triTilingsEquivWord m T₁).1 ++ (triTilingsEquivWord n T₂).1 := by
  let L₁ := triTilingsEquivWord m T₁; let L₂ := triTilingsEquivWord n T₂
  have hsum : ((L₁.1 ++ L₂.1).map TriBlock.length).sum = m + n := by simp [L₁.2, L₂.2]
  have h1 : T₁.1 = L₁.2 ▸ tilingOfTriBlocks L₁.1 :=
    (congrArg Subtype.val ((triTilingsEquivWord m).symm_apply_apply T₁)).symm
  have h2 : T₂.1 = L₂.2 ▸ tilingOfTriBlocks L₂.1 :=
    (congrArg Subtype.val ((triTilingsEquivWord n).symm_apply_apply T₂)).symm
  have happ : appendTiling T₁.1 T₂.1 = hsum ▸ tilingOfTriBlocks (L₁.1 ++ L₂.1) :=
    eq_of_parts_subset fun I hI ↦ by
      rw [parts_cast hsum, tilingOfTriBlocks_append, parts_cast, mem_parts_appendTiling_iff]
      exact (mem_parts_appendTiling_iff.mp hI).imp (fun hI1 ↦ by rwa [h1, parts_cast L₁.2] at hI1)
        fun ⟨J, hJ, hJI⟩ ↦ ⟨J, by rwa [h2, parts_cast L₂.2] at hJ, by rw [L₁.2, hJI]⟩
  rw [show (⟨appendTiling T₁.1 T₂.1, isTriTiling_appendTiling_iff.mpr ⟨T₁.2, T₂.2⟩⟩ :
    {T : Finpartition (Finset.Icc 1 (m + n)) // IsTriTiling T}) =
    (triTilingsEquivWord (m + n)).symm ⟨L₁.1 ++ L₂.1, hsum⟩ from Subtype.ext happ,
    (triTilingsEquivWord (m + n)).apply_symm_apply]

theorem triTilingsEquivWord_cons {n : ℕ} (b : TriBlock)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsTriTiling T}) :
    (triTilingsEquivWord (b.length + n)
      ⟨appendTiling b.toTiling T.1,
        isTriTiling_appendTiling_iff.mpr ⟨b.isTriTiling_toTiling, T.2⟩⟩).1 =
      b :: (triTilingsEquivWord n T).1 := by
  have hlen : ([b].map TriBlock.length).sum = b.length := by simp
  have hb : (triTilingsEquivWord b.length ⟨b.toTiling, b.isTriTiling_toTiling⟩).1 = [b] := by
    rw [show (⟨b.toTiling, b.isTriTiling_toTiling⟩ :
      {T : Finpartition (Finset.Icc 1 b.length) // IsTriTiling T}) =
      (triTilingsEquivWord b.length).symm ⟨[b], hlen⟩ from Subtype.ext
        (eq_of_parts_subset fun I hI ↦ by
          rw [coe_triTilingsEquivWord_symm_apply, parts_cast hlen, tilingOfTriBlocks_cons,
            mem_parts_appendTiling_iff]; exact Or.inl hI),
      (triTilingsEquivWord b.length).apply_symm_apply]
  rw [triTilingsEquivWord_append ⟨b.toTiling, b.isTriTiling_toTiling⟩ T, hb]; rfl

end WordBijection

/-! ### 3. Enumerating Words and Theorem 8 ($g_n = T_{n+2}$) -/

section Theorem8

/-- The finite set of all words over `{M, D, T}` whose block lengths sum to `n`. -/
def triWords : ℕ → Finset (List TriBlock)
  | 0 => {[]}
  | 1 => {[.M]}
  | 2 => {[.M, .M], [.D]}
  | n + 3 =>
      ((triWords (n + 2)).image (TriBlock.M :: ·) ∪
        (triWords (n + 1)).image (TriBlock.D :: ·)) ∪
      (triWords n).image (TriBlock.T :: ·)

@[simp, grind =] theorem mem_triWords_iff :
    ∀ (n : ℕ) (L : List TriBlock), L ∈ triWords n ↔ (L.map TriBlock.length).sum = n
  | 0, L => by
    simp only [triWords, Finset.mem_singleton]
    cases L with | nil => simp | cons b _ => have := b.length_pos; simp; omega
  | 1, L => by
    simp only [triWords, Finset.mem_singleton]
    cases L with
    | nil => simp
    | cons b₁ L₁ => cases b₁ <;> cases L₁ with
      | nil => simp | cons b₂ _ => have := b₂.length_pos; simp; omega
  | 2, L => by
    simp only [triWords, Finset.mem_insert, Finset.mem_singleton]
    cases L with
    | nil => simp
    | cons b₁ L₁ => cases L₁ with
      | nil => cases b₁ <;> simp
      | cons b₂ L₂ => cases L₂ with
        | nil => cases b₁ <;> cases b₂ <;> simp
        | cons b₃ _ => have := b₃.length_pos; cases b₁ <;> cases b₂ <;> simp <;> omega
  | n + 3, L => by
    simp only [triWords, Finset.mem_union, Finset.mem_image]
    cases L with | nil => simp | cons b L' => cases b <;> simp [mem_triWords_iff] <;> omega

theorem card_triWords_filter_add_three (n : ℕ) (P : List TriBlock → Prop)
    [DecidablePred P] :
    #((triWords (n + 3)).filter P) =
      #((triWords (n + 2)).filter fun L ↦ P (.M :: L)) +
      #((triWords (n + 1)).filter fun L ↦ P (.D :: L)) +
      #((triWords n).filter fun L ↦ P (.T :: L)) := by
  simp only [triWords, Finset.filter_union]
  have hd12 : Disjoint (((triWords (n + 2)).image (TriBlock.M :: ·)).filter P)
      (((triWords (n + 1)).image (TriBlock.D :: ·)).filter P) := by
    rw [Finset.disjoint_left]; intro L h1 h2
    simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
    rcases h1 with ⟨⟨_, _, rfl⟩, _⟩; rcases h2 with ⟨⟨_, _, h⟩, _⟩; cases h
  have hd123 : Disjoint
      ((((triWords (n + 2)).image (TriBlock.M :: ·)).filter P) ∪
        (((triWords (n + 1)).image (TriBlock.D :: ·)).filter P))
      (((triWords n).image (TriBlock.T :: ·)).filter P) := by
    rw [Finset.disjoint_left]; intro L h12 h3
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at h12 h3
    rcases h3 with ⟨⟨_, _, rfl⟩, _⟩
    rcases h12 with ⟨⟨_, _, h⟩, _⟩ | ⟨⟨_, _, h⟩, _⟩ <;> cases h
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hstep : ∀ (b : TriBlock) (S : Finset (List TriBlock)),
      #((S.image (b :: ·)).filter P) = #(S.filter fun L ↦ P (b :: L)) := fun b S ↦ by
    have hfilt : (S.image (b :: ·)).filter P = (S.filter fun L ↦ P (b :: L)).image (b :: ·) := by
      ext L; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨L', hL', hEq⟩, hP⟩ ↦ ⟨L', ⟨hL', hEq ▸ hP⟩, hEq⟩,
        fun ⟨L', ⟨hL', hP⟩, hEq⟩ ↦ ⟨⟨L', hL', hEq⟩, hEq ▸ hP⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ (List.cons_injective)]
  rw [hstep .M _, hstep .D _, hstep .T _]

private lemma card_triTilings_filter_eq_card_triWords_filter (n : ℕ)
    (PT : Finpartition (Finset.Icc 1 n) → Prop) [DecidablePred PT]
    (PL : List TriBlock → Prop) [DecidablePred PL]
    (hPTL : ∀ (T : Finpartition (Finset.Icc 1 n)) (hT : IsTriTiling T),
      PT T ↔ PL (triTilingsEquivWord n ⟨T, hT⟩).1) :
    #((triTilings n).filter PT) = #((triWords n).filter PL) :=
  Finset.card_bij
    (fun T hT ↦ (triTilingsEquivWord n ⟨T, (mem_triTilings_iff.mp (Finset.mem_filter.mp hT).1)⟩).1)
    (fun T hT ↦ by
      rcases Finset.mem_filter.mp hT with ⟨hTm, hPT⟩
      have hT' := mem_triTilings_iff.mp hTm
      exact Finset.mem_filter.mpr
        ⟨(mem_triWords_iff n _).mpr (triTilingsEquivWord n ⟨T, hT'⟩).2, (hPTL T hT').mp hPT⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val ((triTilingsEquivWord n).injective (Subtype.ext h)))
    (fun L hL ↦ by
      rcases Finset.mem_filter.mp hL with ⟨hLm, hPL⟩
      have hlen := (mem_triWords_iff n L).mp hLm
      let T := (triTilingsEquivWord n).symm ⟨L, hlen⟩
      have hL' : (triTilingsEquivWord n T).1 = L :=
        congrArg Subtype.val ((triTilingsEquivWord n).apply_symm_apply ⟨L, hlen⟩)
      exact ⟨T.1, Finset.mem_filter.mpr
        ⟨mem_triTilings_iff.mpr T.2, (hPTL T.1 T.2).mpr (hL' ▸ hPL)⟩, hL'⟩)

private lemma totalTriTilingCount_eq_card_triWords (n : ℕ) :
    totalTriTilingCount n = #(triWords n) := by
  rw [totalTriTilingCount_def, ← Finset.filter_true (triTilings n),
    ← Finset.filter_true (triWords n)]
  exact card_triTilings_filter_eq_card_triWords_filter n _ _ fun _ _ ↦ Iff.rfl

theorem triTilingTrimerCount_eq_card_triWords (n k : ℕ) :
    triTilingTrimerCount n k = #((triWords n).filter fun L ↦ (L.map TriBlock.trimers).sum = k) :=
  card_triTilings_filter_eq_card_triWords_filter n _ _
    fun T hT ↦ by rw [trimerCount_eq_sum_trimers_word ⟨T, hT⟩]

theorem triTilingDimerCount_eq_card_triWords (n k : ℕ) :
    triTilingDimerCount n k = #((triWords n).filter fun L ↦ (L.map TriBlock.dimers).sum = k) :=
  card_triTilings_filter_eq_card_triWords_filter n _ _
    fun T hT ↦ by rw [slantedDimerCount_eq_sum_dimers_word ⟨T, hT⟩]

theorem triTilingMonomerCount_eq_card_triWords (n k : ℕ) :
    triTilingMonomerCount n k =
      #((triWords n).filter fun L ↦ (L.map TriBlock.monomers).sum = k) :=
  card_triTilings_filter_eq_card_triWords_filter n _ _
    fun T hT ↦ by rw [triMonomerCount_eq_sum_monomers_word ⟨T, hT⟩]

theorem triTilingExactCount_eq_card_triWords (n k l : ℕ) :
    triTilingExactCount n k l =
      #((triWords n).filter fun L ↦
        (L.map TriBlock.trimers).sum = k ∧ (L.map TriBlock.dimers).sum = l) :=
  card_triTilings_filter_eq_card_triWords_filter n _ _ fun T hT ↦ by
    rw [trimerCount_eq_sum_trimers_word ⟨T, hT⟩, slantedDimerCount_eq_sum_dimers_word ⟨T, hT⟩]

@[simp] theorem totalTriTilingCount_zero : totalTriTilingCount 0 = 1 := by
  rw [totalTriTilingCount_eq_card_triWords]; decide
@[simp] theorem totalTriTilingCount_one : totalTriTilingCount 1 = 1 := by
  rw [totalTriTilingCount_eq_card_triWords]; decide
@[simp] theorem totalTriTilingCount_two : totalTriTilingCount 2 = 2 := by
  rw [totalTriTilingCount_eq_card_triWords]; decide

/-- **Theorem 8 (Tribonacci recurrence)**: $g_{n+3} = g_{n+2} + g_{n+1} + g_n$. -/
theorem totalTriTilingCount_add_three (n : ℕ) :
    totalTriTilingCount (n + 3) =
      totalTriTilingCount (n + 2) + totalTriTilingCount (n + 1) + totalTriTilingCount n := by
  have htf : ∀ m, totalTriTilingCount m = #((triWords m).filter fun _ ↦ True) := fun m ↦ by
    rw [totalTriTilingCount_eq_card_triWords, Finset.filter_true]
  rw [htf (n + 3), htf (n + 2), htf (n + 1), htf n]
  exact card_triWords_filter_add_three n (fun _ ↦ True)

/-- **Theorem 8**: The number $g_n$ of tribonacci tilings of $H_n$ equals $T_{n+2}$. -/
theorem totalTriTilingCount_eq_tribonacci (n : ℕ) : totalTriTilingCount n = tribonacci (n + 2) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  match n with
  | 0 => simp | 1 => simp | 2 => simp
  | m + 3 =>
    rw [totalTriTilingCount_add_three, ih (m + 2) (by omega), ih (m + 1) (by omega),
      ih m (by omega), show m + 3 + 2 = (m + 2) + 3 by omega, tribonacci_add_three]; rfl

end Theorem8

end Papers.arxiv_2203_11761

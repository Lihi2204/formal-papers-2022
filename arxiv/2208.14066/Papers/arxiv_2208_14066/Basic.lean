module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefano Della Fiore, Marco Dalai, Ugo Vaccaro, "Achievable Rates and Algorithms for Group Testing
with Runlength Constraints", arXiv:2208.14066 (v1), https://arxiv.org/abs/2208.14066. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Foundations of Runlength-Constrained Superimposed Codes

This module formalizes the foundational definitions, enumerative combinatorics, and explicit
diagonal and disjoint-block constructions of runlength-constrained superimposed codes from
Section II of Della Fiore, Dalai, and Vaccaro, *Achievable Rates and Algorithms for Group Testing
with Runlength Constraints* (`arXiv:2208.14066v1`).

## Main declarations

- `Papers.arxiv_2208_14066.supportFinset`: support `{i : Fin t | v i = true}` of a binary vector
  `v : Fin t → Bool`.
- `Papers.arxiv_2208_14066.hammingWeight`: Hamming weight `|(supportFinset v)|` of a binary
  vector.
- `Papers.arxiv_2208_14066.IsRunlengthVector`: predicate that any two `1`'s in `v : Fin t → Bool`
  are separated by at least `d` intermediate indices
  (`i < j → v i = true → v j = true → i.1 + d < j.1`), together with
  `Papers.arxiv_2208_14066.isRunlengthVector_iff_consecutive_run_of_zeros`.
- `Papers.arxiv_2208_14066.weightFinset` and `Papers.arxiv_2208_14066.runlengthWeightFinset`:
  finite sets of weight-`w` binary vectors and `(d, w)`-runlength-constrained binary vectors of
  length `t`.
- `Papers.arxiv_2208_14066.runlengthWeightEquiv` and
  `Papers.arxiv_2208_14066.card_runlengthWeightFinset`: explicit order-embedding bijection and
  enumerative formula `|(runlengthWeightFinset t d w)| = (t - (w - 1) * d).choose w`.
- `Papers.arxiv_2208_14066.IsRunlengthSuperimposedCode` and
  `Papers.arxiv_2208_14066.IsWeightedRunlengthSuperimposedCode`: `(k, n, d)`-superimposed and
  `(k, n, d, w)`-superimposed binary test matrices of length `t`.
- `Papers.arxiv_2208_14066.diagBoolMatrix`, `Papers.arxiv_2208_14066.idBoolMatrix`,
  `Papers.arxiv_2208_14066.isWeightedRunlengthSuperimposedCode_diagBoolMatrix`,
  `Papers.arxiv_2208_14066.isWeightedRunlengthSuperimposedCode_idBoolMatrix`, and
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSuperimposedCode_of_mul_le`: explicit
  diagonal and disjoint-block constructions of weighted runlength-constrained superimposed codes.

## Source correspondence

- Section II, Definition 2.1 (unlabelled, lines 95–98):
  `Papers.arxiv_2208_14066.IsRunlengthSuperimposedCode`,
  `Papers.arxiv_2208_14066.isRunlengthSuperimposedCode_iff_embedding`.
- Section II, Definition 2.2 (unlabelled, lines 100–102):
  `Papers.arxiv_2208_14066.IsWeightedRunlengthSuperimposedCode`.
- Section II, Lemma 2.3 (`\label{lem:enumerative}`, lines 106–116):
  `Papers.arxiv_2208_14066.runlengthWeightEquiv`,
  `Papers.arxiv_2208_14066.card_runlengthWeightFinset`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14066

/-! ### Supports, Hamming weight, and $d$-runlength binary vectors -/

/-- The support of a binary vector `v : Fin t → Bool`, consisting of all coordinates `i : Fin t`
where `v i = true`. -/
def supportFinset {t : ℕ} (v : Fin t → Bool) : Finset (Fin t) :=
  Finset.univ.filter (fun i ↦ v i = true)

theorem supportFinset_def {t : ℕ} (v : Fin t → Bool) :
    supportFinset v = Finset.univ.filter (fun i ↦ v i = true) :=
  rfl

@[simp, grind =]
theorem mem_supportFinset {t : ℕ} {v : Fin t → Bool} {i : Fin t} :
    i ∈ supportFinset v ↔ v i = true := by
  simp [supportFinset]

theorem supportFinset_inj {t : ℕ} {v₁ v₂ : Fin t → Bool}
    (h : supportFinset v₁ = supportFinset v₂) : v₁ = v₂ := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [← mem_supportFinset, h]

@[simp]
theorem supportFinset_decide_mem {t : ℕ} (S : Finset (Fin t)) :
    supportFinset (fun i : Fin t ↦ decide (i ∈ S)) = S := by
  ext i
  simp

/-- The Hamming weight (number of `true` entries) of a binary vector `v : Fin t → Bool`. -/
def hammingWeight {t : ℕ} (v : Fin t → Bool) : ℕ :=
  (supportFinset v).card

theorem hammingWeight_def {t : ℕ} (v : Fin t → Bool) :
    hammingWeight v = (supportFinset v).card :=
  rfl

/-- The Hamming weight of a binary vector of length `t` is at most `t`. -/
theorem hammingWeight_le {t : ℕ} (v : Fin t → Bool) : hammingWeight v ≤ t := by
  simpa [hammingWeight] using Finset.card_le_univ (supportFinset v)

@[simp]
theorem hammingWeight_decide_mem {t : ℕ} (S : Finset (Fin t)) :
    hammingWeight (fun i : Fin t ↦ decide (i ∈ S)) = S.card := by
  simp [hammingWeight]

/-- A binary vector `v : Fin t → Bool` satisfies the `d`-runlength constraint if any two distinct
`true` entries at positions `i < j` satisfy `i.1 + d < j.1` (equivalently, have at least `d`
intervening positions). -/
def IsRunlengthVector (d : ℕ) {t : ℕ} (v : Fin t → Bool) : Prop :=
  ∀ i j : Fin t, i < j → v i = true → v j = true → i.1 + d < j.1

theorem isRunlengthVector_def (d : ℕ) {t : ℕ} (v : Fin t → Bool) :
    IsRunlengthVector d v = (∀ i j : Fin t, i < j → v i = true → v j = true → i.1 + d < j.1) :=
  rfl

@[simp, grind =]
theorem isRunlengthVector_iff {d t : ℕ} {v : Fin t → Bool} :
    IsRunlengthVector d v ↔ ∀ i j : Fin t, i < j → v i = true → v j = true → i.1 + d < j.1 :=
  Iff.rfl

/-- Decidability of the `d`-runlength constraint on finite binary vectors. -/
instance instDecidableIsRunlengthVector (d : ℕ) {t : ℕ} (v : Fin t → Bool) :
    Decidable (IsRunlengthVector d v) :=
  inferInstanceAs (Decidable (∀ i j : Fin t, i < j → v i = true → v j = true → i.1 + d < j.1))

/-- The `d`-runlength condition is antitone in the minimum gap `d`. -/
theorem IsRunlengthVector.anti {d₁ d₂ t : ℕ} {v : Fin t → Bool}
    (h : d₁ ≤ d₂) (hv : IsRunlengthVector d₂ v) : IsRunlengthVector d₁ v := by
  intro i j hij hvi hvj
  have h2 := hv i j hij hvi hvj
  omega

/-- Any binary vector of Hamming weight at most `1` satisfies the `d`-runlength constraint for
every `d`. -/
theorem isRunlengthVector_of_hammingWeight_le_one (d : ℕ) {t : ℕ} {v : Fin t → Bool}
    (hw : hammingWeight v ≤ 1) : IsRunlengthVector d v := by
  intro i j hij hvi hvj
  have hi : i ∈ supportFinset v := mem_supportFinset.mpr hvi
  have hj : j ∈ supportFinset v := mem_supportFinset.mpr hvj
  have hne : i ≠ j := ne_of_lt hij
  have hgt : 1 < (supportFinset v).card := Finset.one_lt_card_iff.mpr ⟨i, j, hi, hj, hne⟩
  exact absurd hgt (not_lt_of_ge hw)

/-- A binary vector satisfies `IsRunlengthVector d v` if and only if every pair of consecutive
`true` entries at `i < j` (with `v r = false` for all `i < r < j`) is separated by a run of at
least `d` intermediate `false` entries (`d ≤ j.1 - (i.1 + 1)`). -/
theorem isRunlengthVector_iff_consecutive_run_of_zeros {d t : ℕ} {v : Fin t → Bool} :
    IsRunlengthVector d v ↔
      ∀ i j : Fin t, i < j → v i = true → v j = true →
        (∀ r : Fin t, i < r → r < j → v r = false) → d ≤ j.1 - (i.1 + 1) := by
  constructor
  · intro hv i j hij hvi hvj _
    have hlt := hv i j hij hvi hvj
    omega
  · intro hc i j hij hvi hvj
    let A : Finset (Fin t) := (supportFinset v).filter (fun r ↦ i < r ∧ r ≤ j)
    have hjA : j ∈ A := by
      simp [A, hvj, hij]
    let r : Fin t := A.min' ⟨j, hjA⟩
    have hrA : r ∈ A := Finset.min'_mem A ⟨j, hjA⟩
    have hvr : v r = true := (Finset.mem_filter.mp hrA).1 |> mem_supportFinset.mp
    have hir : i < r := (Finset.mem_filter.mp hrA).2.1
    have hrj : r ≤ j := (Finset.mem_filter.mp hrA).2.2
    have hcons : ∀ s : Fin t, i < s → s < r → v s = false := by
      intro s his hsr
      by_contra hvs
      have hvs_true : v s = true := Bool.eq_true_of_not_eq_false hvs
      have hsA : s ∈ A := by
        simp only [A, Finset.mem_filter, mem_supportFinset]
        exact ⟨hvs_true, his, le_of_lt (lt_of_lt_of_le hsr hrj)⟩
      have hrs : r ≤ s := Finset.min'_le A s hsA
      exact not_lt_of_ge hrs hsr
    have hd : d ≤ r.1 - (i.1 + 1) := hc i r hir hvi hvr hcons
    have hir_val : i.1 < r.1 := hir
    have hrj_val : r.1 ≤ j.1 := hrj
    omega

/-- The finite set of all binary vectors of length `m` and Hamming weight `w`. -/
def weightFinset (m w : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun v ↦ hammingWeight v = w)

theorem weightFinset_def (m w : ℕ) :
    weightFinset m w = Finset.univ.filter (fun v ↦ hammingWeight v = w) :=
  rfl

@[simp, grind =]
theorem mem_weightFinset {m w : ℕ} {v : Fin m → Bool} :
    v ∈ weightFinset m w ↔ hammingWeight v = w := by
  simp [weightFinset]

/-- The number of binary vectors of length `m` and Hamming weight `w` is `m.choose w`. -/
theorem card_weightFinset (m w : ℕ) :
    (weightFinset m w).card = m.choose w := by
  have hbij : (weightFinset m w).card = ((Finset.univ : Finset (Fin m)).powersetCard w).card := by
    refine Finset.card_bij (fun v _ ↦ supportFinset v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, mem_weightFinset.mp hv⟩
    · intro v₁ _ v₂ _ hEq
      exact supportFinset_inj hEq
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun i ↦ decide (i ∈ S), ?_, supportFinset_decide_mem S⟩
      rw [mem_weightFinset, hammingWeight_decide_mem]
      exact hS.2
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The finite set of all binary vectors of length `t` and Hamming weight `w` satisfying the
`d`-runlength constraint. -/
def runlengthWeightFinset (t d w : ℕ) : Finset (Fin t → Bool) :=
  Finset.univ.filter (fun v ↦ hammingWeight v = w ∧ IsRunlengthVector d v)

theorem runlengthWeightFinset_def (t d w : ℕ) :
    runlengthWeightFinset t d w =
      Finset.univ.filter (fun v ↦ hammingWeight v = w ∧ IsRunlengthVector d v) :=
  rfl

@[simp, grind =]
theorem mem_runlengthWeightFinset {t d w : ℕ} {v : Fin t → Bool} :
    v ∈ runlengthWeightFinset t d w ↔ hammingWeight v = w ∧ IsRunlengthVector d v := by
  simp [runlengthWeightFinset]

/-! ### Enumerative combinatorics of runlength-constrained vectors (Lemma 2.3) -/

private lemma map_univ_orderEmbOfFin {m w : ℕ} (S : Finset (Fin m)) (hS : S.card = w) :
    Finset.univ.map (S.orderEmbOfFin hS).toEmbedding = S := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hS])
  rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
  exact Finset.orderEmbOfFin_mem S hS k

private lemma orderEmbOfFin_add_mul_le_of_isRunlengthVector_aux {t d w : ℕ} {v : Fin t → Bool}
    (hv : IsRunlengthVector d v) (hS : (supportFinset v).card = w) :
    ∀ {a b : ℕ} (ha : a < w) (hb : b < w), a ≤ b →
      ((supportFinset v).orderEmbOfFin hS ⟨a, ha⟩).1 + (b - a) * (d + 1) ≤
        ((supportFinset v).orderEmbOfFin hS ⟨b, hb⟩).1 := by
  intro a b ha hb hab
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      have hb' : b < w := Nat.lt_of_succ_lt hb
      have h1 := ih hb' hab'
      have h_lt : (⟨b, hb'⟩ : Fin w) < ⟨b + 1, hb⟩ := Nat.lt_succ_self b
      have he_lt :
          (supportFinset v).orderEmbOfFin hS ⟨b, hb'⟩ <
            (supportFinset v).orderEmbOfFin hS ⟨b + 1, hb⟩ :=
        ((supportFinset v).orderEmbOfFin hS).strictMono h_lt
      have hvb : v ((supportFinset v).orderEmbOfFin hS ⟨b, hb'⟩) = true :=
        mem_supportFinset.mp (Finset.orderEmbOfFin_mem (supportFinset v) hS ⟨b, hb'⟩)
      have hvb1 : v ((supportFinset v).orderEmbOfFin hS ⟨b + 1, hb⟩) = true :=
        mem_supportFinset.mp (Finset.orderEmbOfFin_mem (supportFinset v) hS ⟨b + 1, hb⟩)
      have hstep :
          ((supportFinset v).orderEmbOfFin hS ⟨b, hb'⟩).1 + d <
            ((supportFinset v).orderEmbOfFin hS ⟨b + 1, hb⟩).1 :=
        hv _ _ he_lt hvb hvb1
      have hsub : (b + 1 - a) * (d + 1) = (b - a) * (d + 1) + d + 1 := by
        have : b + 1 - a = (b - a) + 1 := by omega
        rw [this, Nat.succ_mul]
        omega
      omega

private lemma orderEmbOfFin_add_mul_le_of_isRunlengthVector {t d w : ℕ} {v : Fin t → Bool}
    (hv : IsRunlengthVector d v) (hS : (supportFinset v).card = w)
    {a b : Fin w} (hab : a ≤ b) :
    ((supportFinset v).orderEmbOfFin hS a).1 + (b.1 * d - a.1 * d) + (b.1 - a.1) ≤
      ((supportFinset v).orderEmbOfFin hS b).1 := by
  have h := orderEmbOfFin_add_mul_le_of_isRunlengthVector_aux hv hS a.2 b.2 hab
  have hmul : (b.1 - a.1) * (d + 1) = (b.1 * d - a.1 * d) + (b.1 - a.1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul]
  have ha_eq : (⟨a.1, a.2⟩ : Fin w) = a := Fin.eta a a.2
  have hb_eq : (⟨b.1, b.2⟩ : Fin w) = b := Fin.eta b b.2
  rw [ha_eq, hb_eq, hmul] at h
  omega

/-- Any `d`-runlength vector `v : Fin t → Bool` of positive Hamming weight `w ≥ 1` requires vector
length at least `(w - 1) * d + w`. -/
theorem length_ge_of_isRunlengthVector {t d : ℕ} {v : Fin t → Bool}
    (hv : IsRunlengthVector d v) (hw : 1 ≤ hammingWeight v) :
    (hammingWeight v - 1) * d + hammingWeight v ≤ t := by
  set w := hammingWeight v
  have hS : (supportFinset v).card = w := rfl
  let a0 : Fin w := ⟨0, hw⟩
  let b1 : Fin w := ⟨w - 1, Nat.sub_lt hw Nat.one_pos⟩
  have hab : a0 ≤ b1 := Nat.zero_le (w - 1)
  have hle := orderEmbOfFin_add_mul_le_of_isRunlengthVector hv hS hab
  have hlt : ((supportFinset v).orderEmbOfFin hS b1).1 < t :=
    ((supportFinset v).orderEmbOfFin hS b1).2
  change ((supportFinset v).orderEmbOfFin hS a0).1 + ((w - 1) * d - 0 * d) + (w - 1 - 0) ≤
    ((supportFinset v).orderEmbOfFin hS b1).1 at hle
  rw [Nat.zero_mul, Nat.sub_zero, Nat.sub_zero] at hle
  omega

/-- Membership in `runlengthWeightFinset t d w` with `1 ≤ w` implies `(w - 1) * d + w ≤ t`. -/
theorem length_ge_of_mem_runlengthWeightFinset {t d w : ℕ} {v : Fin t → Bool}
    (hv : v ∈ runlengthWeightFinset t d w) (hw : 1 ≤ w) :
    (w - 1) * d + w ≤ t := by
  rcases mem_runlengthWeightFinset.mp hv with ⟨hcard, hrun⟩
  rw [← hcard] at hw ⊢
  exact length_ge_of_isRunlengthVector hrun hw

private lemma compress_val_lt {t d w : ℕ} {v : Fin t → Bool}
    (hv : hammingWeight v = w) (hrun : IsRunlengthVector d v) (k : Fin w) :
    ((supportFinset v).orderEmbOfFin hv k).1 - k.1 * d < t - (w - 1) * d := by
  have h0 : 0 < w := lt_of_le_of_lt (Nat.zero_le k.1) k.2
  let a0 : Fin w := ⟨0, h0⟩
  let b1 : Fin w := ⟨w - 1, Nat.sub_lt h0 Nat.one_pos⟩
  have h1 := orderEmbOfFin_add_mul_le_of_isRunlengthVector hrun hv (a := a0) (b := k)
    (Nat.zero_le k.1)
  have h2 := orderEmbOfFin_add_mul_le_of_isRunlengthVector hrun hv (a := k) (b := b1)
    (Nat.le_sub_one_of_lt k.2)
  have hlt : ((supportFinset v).orderEmbOfFin hv b1).1 < t :=
    ((supportFinset v).orderEmbOfFin hv b1).2
  change ((supportFinset v).orderEmbOfFin hv a0).1 + (k.1 * d - 0 * d) + (k.1 - 0) ≤
    ((supportFinset v).orderEmbOfFin hv k).1 at h1
  change ((supportFinset v).orderEmbOfFin hv k).1 + ((w - 1) * d - k.1 * d) + (w - 1 - k.1) ≤
    ((supportFinset v).orderEmbOfFin hv b1).1 at h2
  have hk_mul : k.1 * d ≤ (w - 1) * d := Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt k.2)
  omega

private lemma compress_strictMono {t d w : ℕ} {v : Fin t → Bool}
    (hv : hammingWeight v = w) (hrun : IsRunlengthVector d v)
    {k₁ k₂ : Fin w} (hk : k₁ < k₂) :
    ((supportFinset v).orderEmbOfFin hv k₁).1 - k₁.1 * d <
      ((supportFinset v).orderEmbOfFin hv k₂).1 - k₂.1 * d := by
  have h0 : 0 < w := lt_of_le_of_lt (Nat.zero_le k₁.1) k₁.2
  let a0 : Fin w := ⟨0, h0⟩
  have h1 := orderEmbOfFin_add_mul_le_of_isRunlengthVector hrun hv (a := a0) (b := k₁)
    (Nat.zero_le k₁.1)
  have h2 := orderEmbOfFin_add_mul_le_of_isRunlengthVector hrun hv (a := k₁) (b := k₂)
    (le_of_lt hk)
  change ((supportFinset v).orderEmbOfFin hv a0).1 + (k₁.1 * d - 0 * d) + (k₁.1 - 0) ≤
    ((supportFinset v).orderEmbOfFin hv k₁).1 at h1
  change ((supportFinset v).orderEmbOfFin hv k₁).1 + (k₂.1 * d - k₁.1 * d) + (k₂.1 - k₁.1) ≤
    ((supportFinset v).orderEmbOfFin hv k₂).1 at h2
  have hk_mul : k₁.1 * d ≤ k₂.1 * d := Nat.mul_le_mul_right d (le_of_lt hk)
  have hk_val : k₁.1 < k₂.1 := hk
  omega

private lemma expand_val_lt {t d w : ℕ}
    {u : Fin (t - (w - 1) * d) → Bool} (hu : hammingWeight u = w) (k : Fin w) :
    ((supportFinset u).orderEmbOfFin hu k).1 + k.1 * d < t := by
  have h1 : ((supportFinset u).orderEmbOfFin hu k).1 < t - (w - 1) * d :=
    ((supportFinset u).orderEmbOfFin hu k).2
  have h2 : k.1 ≤ w - 1 := Nat.le_sub_one_of_lt k.2
  have h3 : k.1 * d ≤ (w - 1) * d := Nat.mul_le_mul_right d h2
  omega

private lemma expand_strictMono {t d w : ℕ}
    {u : Fin (t - (w - 1) * d) → Bool} (hu : hammingWeight u = w)
    {k₁ k₂ : Fin w} (hk : k₁ < k₂) :
    ((supportFinset u).orderEmbOfFin hu k₁).1 + k₁.1 * d <
      ((supportFinset u).orderEmbOfFin hu k₂).1 + k₂.1 * d := by
  have h1 : ((supportFinset u).orderEmbOfFin hu k₁).1 <
      ((supportFinset u).orderEmbOfFin hu k₂).1 :=
    ((supportFinset u).orderEmbOfFin hu).strictMono hk
  have h2 : k₁.1 * d ≤ k₂.1 * d := Nat.mul_le_mul_right d (le_of_lt hk)
  omega

private lemma orderEmbOfFin_map_univ {m w : ℕ} (f : Fin w ↪o Fin m) (k : Fin w) :
    (Finset.univ.map f.toEmbedding).orderEmbOfFin (by simp) k = f k := by
  have h :=
    Finset.orderEmbOfFin_unique
      (s := Finset.univ.map f.toEmbedding)
      (by simp)
      (fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      f.strictMono
  exact (congrFun h k).symm

private lemma expand_isRunlengthVector {t d w : ℕ}
    {u : Fin (t - (w - 1) * d) → Bool} (hu : hammingWeight u = w) :
    IsRunlengthVector d
      (fun i : Fin t ↦ decide (i ∈ Finset.univ.map
        (OrderEmbedding.ofStrictMono
          (fun k : Fin w ↦ ⟨((supportFinset u).orderEmbOfFin hu k).1 + k.1 * d,
            expand_val_lt hu k⟩)
          (fun _ _ hk ↦ expand_strictMono hu hk)).toEmbedding)) := by
  let g : Fin w ↪o Fin t :=
    OrderEmbedding.ofStrictMono
      (fun k : Fin w ↦ ⟨((supportFinset u).orderEmbOfFin hu k).1 + k.1 * d,
        expand_val_lt hu k⟩)
      (fun _ _ hk ↦ expand_strictMono hu hk)
  intro i j hij hvi hvj
  rcases Finset.mem_map.mp (of_decide_eq_true hvi) with ⟨k₁, _, rfl⟩
  rcases Finset.mem_map.mp (of_decide_eq_true hvj) with ⟨k₂, _, rfl⟩
  have hk : k₁ < k₂ := g.strictMono.lt_iff_lt.mp hij
  have h1 : ((supportFinset u).orderEmbOfFin hu k₁).1 <
      ((supportFinset u).orderEmbOfFin hu k₂).1 :=
    ((supportFinset u).orderEmbOfFin hu).strictMono hk
  have h2 : (k₁.1 + 1) * d ≤ k₂.1 * d := Nat.mul_le_mul_right d hk
  have h3 : k₁.1 * d + d ≤ k₂.1 * d := by
    simpa [Nat.add_mul, Nat.one_mul] using h2
  change ((supportFinset u).orderEmbOfFin hu k₁).1 + k₁.1 * d + d <
    ((supportFinset u).orderEmbOfFin hu k₂).1 + k₂.1 * d
  omega

/-- Explicit bijection between binary vectors of length `t - (w - 1) * d` and weight `w` and
`d`-runlength binary vectors of length `t` and weight `w`, obtained by inserting `d` zeros after
each of the first `w - 1` ones (shifting the `k`-th one by `k * d`). -/
def runlengthWeightEquiv (t d w : ℕ) :
    weightFinset (t - (w - 1) * d) w ≃ runlengthWeightFinset t d w where
  toFun u :=
    let hu : hammingWeight u.1 = w := mem_weightFinset.mp u.2
    let g : Fin w ↪o Fin t :=
      OrderEmbedding.ofStrictMono
        (fun k : Fin w ↦ ⟨((supportFinset u.1).orderEmbOfFin hu k).1 + k.1 * d, by
          exact expand_val_lt hu k⟩)
        (by
          intro k₁ k₂ hk
          exact expand_strictMono hu hk)
    ⟨fun i ↦ decide (i ∈ Finset.univ.map g.toEmbedding), by
      rw [mem_runlengthWeightFinset]
      refine ⟨?_, expand_isRunlengthVector hu⟩
      rw [hammingWeight_decide_mem, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
  invFun v :=
    let hv : hammingWeight v.1 = w := (mem_runlengthWeightFinset.mp v.2).1
    let hrun : IsRunlengthVector d v.1 := (mem_runlengthWeightFinset.mp v.2).2
    let f : Fin w ↪o Fin (t - (w - 1) * d) :=
      OrderEmbedding.ofStrictMono
        (fun k : Fin w ↦ ⟨((supportFinset v.1).orderEmbOfFin hv k).1 - k.1 * d, by
          exact compress_val_lt hv hrun k⟩)
        (by
          intro k₁ k₂ hk
          exact compress_strictMono hv hrun hk)
    ⟨fun i ↦ decide (i ∈ Finset.univ.map f.toEmbedding), by
      rw [mem_weightFinset, hammingWeight_decide_mem, Finset.card_map, Finset.card_univ,
        Fintype.card_fin]⟩
  left_inv u := by
    ext i
    have hu : hammingWeight u.1 = w := mem_weightFinset.mp u.2
    let g : Fin w ↪o Fin t :=
      OrderEmbedding.ofStrictMono
        (fun k : Fin w ↦ ⟨((supportFinset u.1).orderEmbOfFin hu k).1 + k.1 * d,
          expand_val_lt hu k⟩)
        (fun _ _ hk ↦ expand_strictMono hu hk)
    let S : Finset (Fin t) := Finset.univ.map g.toEmbedding
    let v : Fin t → Bool := fun x ↦ decide (x ∈ S)
    have h_ord_v : ∀ (hv' : hammingWeight v = w) (k : Fin w),
        (supportFinset v).orderEmbOfFin hv' k = g k := by
      intro hv' k
      have hsupp : supportFinset v = S := supportFinset_decide_mem S
      have h1 : (supportFinset v).orderEmbOfFin hv' = S.orderEmbOfFin (by simp [S]) := by
        congr 1
      rw [h1, orderEmbOfFin_map_univ g k]
    have hEq :
        ∀ (hv' : hammingWeight v = w) (hrun : IsRunlengthVector d v),
          Finset.univ.map
            (OrderEmbedding.ofStrictMono
              (fun k : Fin w ↦ ⟨((supportFinset v).orderEmbOfFin hv' k).1 - k.1 * d,
                compress_val_lt hv' hrun k⟩)
              (fun _ _ hk ↦ compress_strictMono hv' hrun hk)).toEmbedding =
            supportFinset u.1 := by
      intro hv' hrun
      rw [← map_univ_orderEmbOfFin (supportFinset u.1) hu]
      congr 1
      ext k
      change ((supportFinset v).orderEmbOfFin hv' k).1 - k.1 * d =
        ((supportFinset u.1).orderEmbOfFin hu k).1
      rw [h_ord_v hv' k]
      change ((supportFinset u.1).orderEmbOfFin hu k).1 + k.1 * d - k.1 * d =
        ((supportFinset u.1).orderEmbOfFin hu k).1
      omega
    dsimp only
    rw [hEq _ (expand_isRunlengthVector hu)]
    cases hui : u.1 i <;> simp [hui]
  right_inv v := by
    ext i
    have hv : hammingWeight v.1 = w := (mem_runlengthWeightFinset.mp v.2).1
    have hrun : IsRunlengthVector d v.1 := (mem_runlengthWeightFinset.mp v.2).2
    let f : Fin w ↪o Fin (t - (w - 1) * d) :=
      OrderEmbedding.ofStrictMono
        (fun k : Fin w ↦ ⟨((supportFinset v.1).orderEmbOfFin hv k).1 - k.1 * d,
          compress_val_lt hv hrun k⟩)
        (fun _ _ hk ↦ compress_strictMono hv hrun hk)
    let S : Finset (Fin (t - (w - 1) * d)) := Finset.univ.map f.toEmbedding
    let u : Fin (t - (w - 1) * d) → Bool := fun x ↦ decide (x ∈ S)
    have hu : hammingWeight u = w := by
      change hammingWeight (fun x ↦ decide (x ∈ S)) = w
      rw [hammingWeight_decide_mem]
      simp [S]
    have h_ord_u : ∀ (hu' : hammingWeight u = w) (k : Fin w),
        (supportFinset u).orderEmbOfFin hu' k = f k := by
      intro hu' k
      have hsupp : supportFinset u = S := supportFinset_decide_mem S
      have h1 : (supportFinset u).orderEmbOfFin hu' = S.orderEmbOfFin (by simp [S]) := by
        congr 1
      rw [h1, orderEmbOfFin_map_univ f k]
    have hEq :
        ∀ (hu' : hammingWeight u = w),
          Finset.univ.map
            (OrderEmbedding.ofStrictMono
              (fun k : Fin w ↦ ⟨((supportFinset u).orderEmbOfFin hu' k).1 + k.1 * d,
                expand_val_lt hu' k⟩)
              (fun _ _ hk ↦ expand_strictMono hu' hk)).toEmbedding =
            supportFinset v.1 := by
      intro hu'
      rw [← map_univ_orderEmbOfFin (supportFinset v.1) hv]
      congr 1
      ext k
      change ((supportFinset u).orderEmbOfFin hu' k).1 + k.1 * d =
        ((supportFinset v.1).orderEmbOfFin hv k).1
      rw [h_ord_u hu' k]
      change ((supportFinset v.1).orderEmbOfFin hv k).1 - k.1 * d + k.1 * d =
        ((supportFinset v.1).orderEmbOfFin hv k).1
      have h0 : 0 < w := lt_of_le_of_lt (Nat.zero_le k.1) k.2
      let a0 : Fin w := ⟨0, h0⟩
      have h1 := orderEmbOfFin_add_mul_le_of_isRunlengthVector hrun hv (a := a0) (b := k)
        (Nat.zero_le k.1)
      change ((supportFinset v.1).orderEmbOfFin hv a0).1 + (k.1 * d - 0 * d) + (k.1 - 0) ≤
        ((supportFinset v.1).orderEmbOfFin hv k).1 at h1
      omega
    dsimp only
    rw [hEq]
    cases hvi : v.1 i <;> simp [hvi]

/-- For all `t, d, w : ℕ`, the number of `d`-runlength binary vectors of length `t` and Hamming
weight `w` equals `(t - (w - 1) * d).choose w`. -/
theorem card_runlengthWeightFinset (t d w : ℕ) :
    (runlengthWeightFinset t d w).card = (t - (w - 1) * d).choose w := by
  rw [← Fintype.card_coe (runlengthWeightFinset t d w),
    ← Fintype.card_congr (runlengthWeightEquiv t d w),
    Fintype.card_coe (weightFinset (t - (w - 1) * d) w),
    card_weightFinset]

/-- When `1 ≤ w` and `(w - 1) * d + w ≤ t`, the set `runlengthWeightFinset t d w` of
`d`-runlength binary vectors of length `t` and weight `w` is nonempty (`0 < card`). -/
theorem card_runlengthWeightFinset_pos {t d w : ℕ} (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t) :
    0 < (runlengthWeightFinset t d w).card := by
  rw [card_runlengthWeightFinset]
  exact Nat.choose_pos (by omega)

/-! ### Runlength-constrained superimposed codes (Definitions 2.1 and 2.2) -/

/-- The `j`-th column vector `fun i ↦ M i j` of a binary matrix
`M : Matrix (Fin t) (Fin n) Bool`. -/
def colVec {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool) (j : Fin n) : Fin t → Bool :=
  fun i ↦ M i j

theorem colVec_def {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool) (j : Fin n) :
    colVec M j = fun i ↦ M i j :=
  rfl

@[simp, grind =]
theorem colVec_apply {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (j : Fin n) (i : Fin t) :
    colVec M j i = M i j :=
  rfl

/-- Column `c` is isolated within a column subset `S` in matrix `M` if there exists a row `i`
where `M i c = true` and `M i c' = false` for all other columns `c' ∈ S` with `c' ≠ c`. -/
def IsColIsolatedIn {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (S : Finset (Fin n)) (c : Fin n) : Prop :=
  ∃ i : Fin t, M i c = true ∧ ∀ c' ∈ S, c' ≠ c → M i c' = false

theorem isColIsolatedIn_def {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (S : Finset (Fin n)) (c : Fin n) :
    IsColIsolatedIn M S c = (∃ i : Fin t, M i c = true ∧ ∀ c' ∈ S, c' ≠ c → M i c' = false) :=
  rfl

@[simp, grind =]
theorem isColIsolatedIn_iff {t n : ℕ} {M : Matrix (Fin t) (Fin n) Bool}
    {S : Finset (Fin n)} {c : Fin n} :
    IsColIsolatedIn M S c ↔ ∃ i : Fin t, M i c = true ∧ ∀ c' ∈ S, c' ≠ c → M i c' = false :=
  Iff.rfl

/-- A `t × n` binary matrix `M` is a `(k, n, d)`-superimposed code of length `t` if every column
satisfies the `d`-runlength constraint and for every `k`-subset `S` of columns and every column
`c ∈ S`, there exists a row isolating `c` within `S`. -/
def IsRunlengthSuperimposedCode (k d : ℕ) {t n : ℕ}
    (M : Matrix (Fin t) (Fin n) Bool) : Prop :=
  (∀ j : Fin n, IsRunlengthVector d (colVec M j)) ∧
    ∀ S : Finset (Fin n), S.card = k → ∀ c ∈ S, IsColIsolatedIn M S c

theorem isRunlengthSuperimposedCode_def (k d : ℕ) {t n : ℕ}
    (M : Matrix (Fin t) (Fin n) Bool) :
    IsRunlengthSuperimposedCode k d M =
      ((∀ j : Fin n, IsRunlengthVector d (colVec M j)) ∧
        ∀ S : Finset (Fin n), S.card = k → ∀ c ∈ S, IsColIsolatedIn M S c) :=
  rfl

@[simp, grind =]
theorem isRunlengthSuperimposedCode_iff {k d t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool} :
    IsRunlengthSuperimposedCode k d M ↔
      (∀ j : Fin n, IsRunlengthVector d (colVec M j)) ∧
        ∀ S : Finset (Fin n), S.card = k → ∀ c ∈ S, IsColIsolatedIn M S c :=
  Iff.rfl

/-- Equivalence between the `k`-subset formulation and the `k`-tuple (`Fin k ↪ Fin n`) formulation
of a `(k, n, d)`-superimposed code. -/
theorem isRunlengthSuperimposedCode_iff_embedding {k d t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool} :
    IsRunlengthSuperimposedCode k d M ↔
      (∀ j : Fin n, IsRunlengthVector d (colVec M j)) ∧
        ∀ (f : Fin k ↪ Fin n) (a : Fin k),
          ∃ i : Fin t, M i (f a) = true ∧ ∀ b : Fin k, b ≠ a → M i (f b) = false := by
  rw [isRunlengthSuperimposedCode_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · intro h f a
    let S : Finset (Fin n) := Finset.univ.map f
    have hS : S.card = k := by simp [S]
    have hfa : f a ∈ S := Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
    rcases h S hS (f a) hfa with ⟨i, hi1, hi2⟩
    refine ⟨i, hi1, fun b hba ↦ hi2 (f b) (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩) ?_⟩
    exact fun hfb ↦ hba (f.injective hfb)
  · intro h S hS c hc
    let e : Fin k ↪o Fin n := S.orderEmbOfFin hS
    have hc_range : c ∈ Finset.univ.map e.toEmbedding := by
      rwa [map_univ_orderEmbOfFin S hS]
    rcases Finset.mem_map.mp hc_range with ⟨a, _, rfl⟩
    rcases h e.toEmbedding a with ⟨i, hi1, hi2⟩
    refine ⟨i, hi1, fun c' hc' hne ↦ ?_⟩
    have hc'_range : c' ∈ Finset.univ.map e.toEmbedding := by
      rwa [map_univ_orderEmbOfFin S hS]
    rcases Finset.mem_map.mp hc'_range with ⟨b, _, rfl⟩
    exact hi2 b (fun hba ↦ hne (by rw [hba]))

/-- A `t × n` binary matrix `M` is a `(k, n, d, w)`-superimposed code of length `t` if it is a
`(k, n, d)`-superimposed code and every column has Hamming weight `w`. -/
def IsWeightedRunlengthSuperimposedCode (k d w : ℕ) {t n : ℕ}
    (M : Matrix (Fin t) (Fin n) Bool) : Prop :=
  IsRunlengthSuperimposedCode k d M ∧ ∀ j : Fin n, hammingWeight (colVec M j) = w

theorem isWeightedRunlengthSuperimposedCode_def (k d w : ℕ) {t n : ℕ}
    (M : Matrix (Fin t) (Fin n) Bool) :
    IsWeightedRunlengthSuperimposedCode k d w M =
      (IsRunlengthSuperimposedCode k d M ∧ ∀ j : Fin n, hammingWeight (colVec M j) = w) :=
  rfl

@[simp, grind =]
theorem isWeightedRunlengthSuperimposedCode_iff {k d w t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool} :
    IsWeightedRunlengthSuperimposedCode k d w M ↔
      IsRunlengthSuperimposedCode k d M ∧ ∀ j : Fin n, hammingWeight (colVec M j) = w :=
  Iff.rfl

/-- Every `(k, n, d, w)`-superimposed code is a `(k, n, d)`-superimposed code. -/
theorem IsWeightedRunlengthSuperimposedCode.isRunlengthSuperimposedCode
    {k d w t n : ℕ} {M : Matrix (Fin t) (Fin n) Bool}
    (hM : IsWeightedRunlengthSuperimposedCode k d w M) :
    IsRunlengthSuperimposedCode k d M :=
  hM.1

/-! ### Diagonal, identity, and disjoint-block constructions -/

/-- The `t × n` diagonal Boolean matrix with `true` on the main diagonal `i.1 = j.1` and `false`
elsewhere. -/
def diagBoolMatrix (t n : ℕ) : Matrix (Fin t) (Fin n) Bool :=
  fun i j ↦ decide (i.1 = j.1)

theorem diagBoolMatrix_def (t n : ℕ) :
    diagBoolMatrix t n = fun i j ↦ decide (i.1 = j.1) :=
  rfl

@[simp, grind =]
theorem diagBoolMatrix_apply (t n : ℕ) (i : Fin t) (j : Fin n) :
    diagBoolMatrix t n i j = decide (i.1 = j.1) :=
  rfl

/-- The `n × n` identity Boolean matrix with `true` on the diagonal and `false` off the diagonal. -/
def idBoolMatrix (n : ℕ) : Matrix (Fin n) (Fin n) Bool :=
  diagBoolMatrix n n

theorem idBoolMatrix_def (n : ℕ) :
    idBoolMatrix n = diagBoolMatrix n n :=
  rfl

@[simp, grind =]
theorem idBoolMatrix_apply (n : ℕ) (i j : Fin n) :
    idBoolMatrix n i j = decide (i.1 = j.1) :=
  rfl

private lemma supportFinset_diagBoolMatrix_colVec {t n : ℕ} (hnt : n ≤ t) (j : Fin n) :
    supportFinset (colVec (diagBoolMatrix t n) j) = {⟨j.1, lt_of_lt_of_le j.2 hnt⟩} := by
  ext i
  simp [Fin.ext_iff]

/-- For `n ≤ t`, the `t × n` diagonal Boolean matrix is a `(k, n, d, 1)`-superimposed code for
every `k` and `d`. -/
theorem isWeightedRunlengthSuperimposedCode_diagBoolMatrix {k t n d : ℕ}
    (hnt : n ≤ t) :
    IsWeightedRunlengthSuperimposedCode k d 1 (diagBoolMatrix t n) := by
  have hweight : ∀ j : Fin n, hammingWeight (colVec (diagBoolMatrix t n) j) = 1 := by
    intro j
    rw [hammingWeight_def, supportFinset_diagBoolMatrix_colVec hnt j, Finset.card_singleton]
  refine ⟨⟨?_, ?_⟩, hweight⟩
  · intro j
    exact isRunlengthVector_of_hammingWeight_le_one d (le_of_eq (hweight j))
  · intro S _ c _
    refine ⟨⟨c.1, lt_of_lt_of_le c.2 hnt⟩, by simp, ?_⟩
    intro c' _ hne
    simp only [diagBoolMatrix_apply, decide_eq_false_iff_not]
    exact fun hEq ↦ hne (Fin.ext hEq.symm)

/-- The `n × n` identity Boolean matrix is a `(k, n, d, 1)`-superimposed code of length `n` for
every `k` and `d`. -/
theorem isWeightedRunlengthSuperimposedCode_idBoolMatrix (k n d : ℕ) :
    IsWeightedRunlengthSuperimposedCode k d 1 (idBoolMatrix n) :=
  isWeightedRunlengthSuperimposedCode_diagBoolMatrix le_rfl

private def disjointBlockSupport {t n d w : ℕ} (ht : n * ((w - 1) * d + w) ≤ t) (j : Fin n) :
    Finset (Fin t) :=
  Finset.univ.map
    ⟨fun r : Fin w ↦
      ⟨j.1 * ((w - 1) * d + w) + r.1 * (d + 1), by
        have hr : r.1 * (d + 1) < (w - 1) * d + w := by
          have hr1 : r.1 ≤ w - 1 := Nat.le_sub_one_of_lt r.2
          have hr2 : r.1 * (d + 1) ≤ (w - 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) hr1
          have hr3 : (w - 1) * (d + 1) = (w - 1) * d + (w - 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          have hw_pos : 0 < w := lt_of_le_of_lt (Nat.zero_le r.1) r.2
          omega
        have hj : (j.1 + 1) * ((w - 1) * d + w) ≤ n * ((w - 1) * d + w) :=
          Nat.mul_le_mul_right ((w - 1) * d + w) j.2
        have hj2 : (j.1 + 1) * ((w - 1) * d + w) = j.1 * ((w - 1) * d + w) + ((w - 1) * d + w) :=
          Nat.succ_mul j.1 ((w - 1) * d + w)
        omega⟩,
    by
      intro r₁ r₂ hEq
      have h1 :
          j.1 * ((w - 1) * d + w) + r₁.1 * (d + 1) =
            j.1 * ((w - 1) * d + w) + r₂.1 * (d + 1) :=
        Fin.mk.inj hEq
      have h2 : r₁.1 * (d + 1) = r₂.1 * (d + 1) := Nat.add_left_cancel h1
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) h2)⟩

/-- Whenever `1 ≤ w` and `n * ((w - 1) * d + w) ≤ t`, there exists a `(k, n, d, w)`-superimposed
code of length `t` (constructed by assigning each column `j` a disjoint block of `(w - 1) * d + w`
rows containing `w` ones spaced `d + 1` apart). -/
theorem exists_isWeightedRunlengthSuperimposedCode_of_mul_le {k d w t n : ℕ}
    (hw : 1 ≤ w) (ht : n * ((w - 1) * d + w) ≤ t) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSuperimposedCode k d w M := by
  let S : Fin n → Finset (Fin t) := disjointBlockSupport ht
  let M : Matrix (Fin t) (Fin n) Bool := fun i j ↦ decide (i ∈ S j)
  refine ⟨M, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro j i₁ i₂ hi hi1 hi2
    have h1 : i₁ ∈ S j := of_decide_eq_true hi1
    have h2 : i₂ ∈ S j := of_decide_eq_true hi2
    rcases Finset.mem_map.mp h1 with ⟨r₁, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨r₂, _, rfl⟩
    change j.1 * ((w - 1) * d + w) + r₁.1 * (d + 1) + d <
      j.1 * ((w - 1) * d + w) + r₂.1 * (d + 1)
    have hi_val :
        j.1 * ((w - 1) * d + w) + r₁.1 * (d + 1) <
          j.1 * ((w - 1) * d + w) + r₂.1 * (d + 1) := hi
    have hr_lt : r₁.1 < r₂.1 := by
      by_contra hge
      have hle : r₂.1 * (d + 1) ≤ r₁.1 * (d + 1) :=
        Nat.mul_le_mul_right (d + 1) (not_lt.mp hge)
      omega
    have hr_step : (r₁.1 + 1) * (d + 1) ≤ r₂.1 * (d + 1) :=
      Nat.mul_le_mul_right (d + 1) hr_lt
    have hr_expand : (r₁.1 + 1) * (d + 1) = r₁.1 * (d + 1) + d + 1 := by
      rw [Nat.succ_mul]
      omega
    omega
  · intro A _ c _
    let r₀ : Fin w := ⟨0, hw⟩
    let i₀ : Fin t :=
      ⟨c.1 * ((w - 1) * d + w) + r₀.1 * (d + 1), by
        have hL_pos : 1 ≤ (w - 1) * d + w := le_trans hw (Nat.le_add_left w ((w - 1) * d))
        have hc1 : (c.1 + 1) * ((w - 1) * d + w) ≤ n * ((w - 1) * d + w) :=
          Nat.mul_le_mul_right _ c.2
        have hc2 : (c.1 + 1) * ((w - 1) * d + w) =
            c.1 * ((w - 1) * d + w) + ((w - 1) * d + w) :=
          Nat.succ_mul c.1 _
        dsimp [r₀]
        omega⟩
    have hi₀ : i₀ ∈ S c := by
      refine Finset.mem_map.mpr ⟨r₀, Finset.mem_univ r₀, rfl⟩
    refine ⟨i₀, decide_eq_true hi₀, ?_⟩
    intro c' _ hne
    simp only [M, decide_eq_false_iff_not]
    intro hi₀'
    rcases Finset.mem_map.mp hi₀' with ⟨r, _, hr_eq⟩
    have hval : c'.1 * ((w - 1) * d + w) + r.1 * (d + 1) = c.1 * ((w - 1) * d + w) := by
      have hraw : c'.1 * ((w - 1) * d + w) + r.1 * (d + 1) =
          c.1 * ((w - 1) * d + w) + r₀.1 * (d + 1) :=
        congrArg Fin.val hr_eq
      simpa [r₀] using hraw
    have hr_lt : r.1 * (d + 1) < (w - 1) * d + w := by
      have hr1 : r.1 ≤ w - 1 := Nat.le_sub_one_of_lt r.2
      have hr2 : r.1 * (d + 1) ≤ (w - 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) hr1
      have hr3 : (w - 1) * (d + 1) = (w - 1) * d + (w - 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    rcases lt_trichotomy c'.1 c.1 with hlt | hEq | hgt
    · have h1 : (c'.1 + 1) * ((w - 1) * d + w) ≤ c.1 * ((w - 1) * d + w) :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.succ_mul] at h1
      omega
    · exact hne (Fin.ext hEq)
    · have h1 : (c.1 + 1) * ((w - 1) * d + w) ≤ c'.1 * ((w - 1) * d + w) :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.succ_mul] at h1
      omega
  · intro j
    change hammingWeight (fun i ↦ decide (i ∈ S j)) = w
    rw [hammingWeight_decide_mem]
    simp [S, disjointBlockSupport]

end Papers.arxiv_2208_14066

end

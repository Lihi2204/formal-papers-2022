module

/- Source paper attribution (adapted work):
Title: Saturation of multidimensional 0-1 matrices
Authors: Shen-Fu Tsai
Source: arXiv:2208.12682 (v1), https://arxiv.org/abs/2208.12682v1
Copyright: Copyright (c) 2022 Shen-Fu Tsai
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2208_12682.Defs
public import Papers.arxiv_2208_12682.Basics
public import Papers.arxiv_2208_12682.Extremal
public import Papers.arxiv_2208_12682.CrossSectionLowerBound

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Push

/-!
# Bounded Semisaturation for Multidimensional 0-1 Matrices

Characterization of bounded semisaturation `ssat(n; P, d) = O(1)` (under standard Lean axioms)
and concrete 2-dimensional and 3-dimensional witnesses from Section 4
(`\label{theorem:bounded-ssat}`, lines 128–149) of Shen-Fu Tsai,
*Saturation of multidimensional 0-1 matrices* (`arXiv:2208.12682v1`).

The general `O(n^{d - 1})` and `Θ(n^{d - 1})` saturation asymptotics are formalized in
`Papers.arxiv_2208_12682.SaturationAsymptotics`, and cross-section isolation and the
`Ω(n^{d - d'})` semisaturation lower bound are formalized in
`Papers.arxiv_2208_12682.CrossSectionLowerBound`.

## Main declarations

* `ZeroOneMatrix.HasFaceOrthogonalIsolatedOne`, `ZeroOneMatrix.HasHyperplaneIsolatedOne`,
  `ZeroOneMatrix.hasHyperplaneIsolatedOne_iff_coord`,
  `ZeroOneMatrix.hasFaceOrthogonalIsolatedOne_iff_coord`: face-orthogonal and hyperplane isolation
  predicates and their coordinatewise characterizations.
* `ZeroOneMatrix.cornerBoxMatrix`, `ZeroOneMatrix.weight_cornerBoxMatrix_le`,
  `ZeroOneMatrix.isSemisaturating_cornerBoxMatrix`: corner-box semisaturating matrix construction
  of `n`-independent bounded weight `∏ i, (2 * (l i - 1))`.
* `ZeroOneMatrix.le_mul_ssatUnif_of_not_hasFaceOrthogonalIsolatedOne`,
  `ZeroOneMatrix.linear_isBigO_ssatUnif_of_not_bounded`: quantitative `n ≤ (2 * d) * ssatUnif n P`
  and asymptotic `Ω(n)` semisaturation lower bounds when isolation fails.
* `ZeroOneMatrix.ssatUnif_isBigO_one_iff`, `ZeroOneMatrix.exists_forall_ssatUnif_le_iff`: necessary
  and sufficient characterization of `ssat(n; P, d) = O(1)` and uniform boundedness `∃ C, ∀ n,
  ssatUnif n P ≤ C`.
* `ZeroOneMatrix.ssatUnif_identityMatrix_two_isBigO_one`,
  `ZeroOneMatrix.not_ssatUnif_identityMatrix_three_isBigO_one`,
  `ZeroOneMatrix.exists_bounded_ssat_pattern_dim_three`: concrete 2D and 3D witnesses illustrating
  the dimensional separation on identity matrices and non-vacuity of the bounded-semisaturation
  characterization in dimension `3` with side lengths `> 1`.

## Source correspondence

Corresponds to Section 4 (`\label{theorem:bounded-ssat}`, lines 128–149) of Shen-Fu Tsai,
*Saturation of multidimensional 0-1 matrices*, `arXiv:2208.12682v1`.

## Formalization notes

* **Minor proof-prose slips in `\label{theorem:bounded-ssat}` (lines 134 and 148) of
  `arXiv:2208.12682v1`**: Line 134 writes "saturating for `P`" where *semisaturating* for `P` is
  meant (and restricts orthogonal hyperplane neighbors of `f'` to `M - f'`, whereas an orthogonal
  hyperplane can also meet `f'` at another `1`-entry; counting all `1`-entries of `M` yields
  `n ^ d' ≤ (1 + d' * n ^ (d' - 1)) * weight M` directly), and line 148 writes the index set
  `{z_i, n - l_i + 2, n - l_i + 1, ..., n}` where `{z_i, n - l_i + 2, n - l_i + 3, ..., n}` is
  meant. The statement of `\label{theorem:bounded-ssat}` holds as written for all `0 < d`.
-/

namespace Papers.arxiv_2208_12682

public section

open scoped Finset

namespace ZeroOneMatrix

/-! ### Characterization of Bounded Semisaturation -/

section BoundedSemisaturation

variable {d : ℕ} {l : Fin d → ℕ}

/-- Face-orthogonal isolation condition on a `d`-dimensional pattern `P`: for every `d'` with
`1 ≤ d' ≤ d - 1`, every `d'`-dimensional face `f` of `P` contains a `1`-entry `o` that is the
unique `1`-entry in every `(d - 1)`-dimensional cross section orthogonal to `f` intersecting `f`
at `o`. -/
def HasFaceOrthogonalIsolatedOne (P : ZeroOneMatrix l) : Prop :=
  ∀ d' : ℕ, 1 ≤ d' → d' ≤ d - 1 → ∀ f : CrossSection l, f.dim = d' → f.IsFace →
    ∃ o ∈ f, P o = true ∧
      ∀ H : CrossSection l, H.dim = d - 1 → H.IsOrthogonal f → o ∈ H →
        ∀ y ∈ H, P y = true → y = o

theorem hasFaceOrthogonalIsolatedOne_def (P : ZeroOneMatrix l) :
    HasFaceOrthogonalIsolatedOne P ↔
      ∀ d' : ℕ, 1 ≤ d' → d' ≤ d - 1 → ∀ f : CrossSection l, f.dim = d' → f.IsFace →
        ∃ o ∈ f, P o = true ∧
          ∀ H : CrossSection l, H.dim = d - 1 → H.IsOrthogonal f → o ∈ H →
            ∀ y ∈ H, P y = true → y = o :=
  Iff.rfl

/-- Hyperplane isolation condition on a `d`-dimensional pattern `P`: `P` contains a `1`-entry that
is the unique `1`-entry in every `(d - 1)`-dimensional cross section containing it. -/
def HasHyperplaneIsolatedOne (P : ZeroOneMatrix l) : Prop :=
  ∃ o, IsUniqueOneInCrossSectionsOfDim P (d - 1) o

theorem hasHyperplaneIsolatedOne_def (P : ZeroOneMatrix l) :
    HasHyperplaneIsolatedOne P ↔ ∃ o, IsUniqueOneInCrossSectionsOfDim P (d - 1) o :=
  Iff.rfl

/-- Coordinatewise hyperplane characterization of `HasHyperplaneIsolatedOne P` for `0 < d`. -/
theorem hasHyperplaneIsolatedOne_iff_coord (hd : 0 < d) {P : ZeroOneMatrix l} :
    HasHyperplaneIsolatedOne P ↔
      ∃ o, P o = true ∧ ∀ j : Fin d, ∀ y, y j = o j → P y = true → y = o := by
  rw [hasHyperplaneIsolatedOne_def]
  refine exists_congr fun o ↦ ?_
  rw [isUniqueOneInCrossSectionsOfDim_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h j y hyj hyP
    exact h (CrossSection.hyperplane j (o j)) (CrossSection.dim_hyperplane j (o j))
      (CrossSection.mem_hyperplane.mpr rfl) y (CrossSection.mem_hyperplane.mpr hyj) hyP
  · intro h H hdim hoH y hyH hyP
    obtain ⟨j, c, rfl⟩ := (CrossSection.dim_eq_sub_one_iff_exists_hyperplane hd).mp hdim
    have hoc : o j = c := CrossSection.mem_hyperplane.mp hoH
    have hyc : y j = c := CrossSection.mem_hyperplane.mp hyH
    exact h j y (hyc.trans hoc.symm) hyP

/-- Coordinatewise characterization of `HasFaceOrthogonalIsolatedOne P` for `0 < d`: on every face
`f` of dimension `1 ≤ f.dim ≤ d - 1`, some `1`-entry `o ∈ f` shares no coordinate along unfixed
axes `j ∉ f.fixedDims` with any other `1`-entry of `P`. -/
theorem hasFaceOrthogonalIsolatedOne_iff_coord (hd : 0 < d) {P : ZeroOneMatrix l} :
    HasFaceOrthogonalIsolatedOne P ↔
      ∀ d' : ℕ, 1 ≤ d' → d' ≤ d - 1 → ∀ f : CrossSection l, f.dim = d' → f.IsFace →
        ∃ o ∈ f, P o = true ∧
          ∀ j ∉ f.fixedDims, ∀ y, y j = o j → P y = true → y = o := by
  rw [hasFaceOrthogonalIsolatedOne_def]
  refine forall_congr' fun d' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    forall_congr' fun f ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      exists_congr fun o ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h j hj y hyj hyP
    exact h (CrossSection.hyperplane j (o j)) (CrossSection.dim_hyperplane j (o j))
      (CrossSection.isOrthogonal_hyperplane_iff.mpr hj) (CrossSection.mem_hyperplane.mpr rfl)
      y (CrossSection.mem_hyperplane.mpr hyj) hyP
  · intro h H hdim horth hoH y hyH hyP
    obtain ⟨j, c, rfl⟩ := (CrossSection.dim_eq_sub_one_iff_exists_hyperplane hd).mp hdim
    have hj : j ∉ f.fixedDims := CrossSection.isOrthogonal_hyperplane_iff.mp horth
    have hoc : o j = c := CrossSection.mem_hyperplane.mp hoH
    have hyc : y j = c := CrossSection.mem_hyperplane.mp hyH
    exact h j hj y (hyc.trans hoc.symm) hyP

/-- The `n × ⋯ × n` corner-box 0-1 matrix associated to side lengths `l : Fin d → ℕ`, whose entry
at `x'` is `true` (`1`) if and only if `(x' i : ℕ) + 1 < l i` or `n < (x' i : ℕ) + l i` along every
axis `i`. -/
@[expose] def cornerBoxMatrix (l : Fin d → ℕ) (n : ℕ) : ZeroOneMatrix (fun _ : Fin d ↦ n) :=
  fun x' ↦ decide (∀ i : Fin d, (x' i : ℕ) + 1 < l i ∨ n < (x' i : ℕ) + l i)

theorem cornerBoxMatrix_def (l : Fin d → ℕ) (n : ℕ) :
    cornerBoxMatrix l n =
      fun x' ↦ decide (∀ i : Fin d, (x' i : ℕ) + 1 < l i ∨ n < (x' i : ℕ) + l i) :=
  rfl

@[simp, grind =]
theorem cornerBoxMatrix_eq_true_iff {n : ℕ} {x' : Fin d → Fin n} :
    cornerBoxMatrix l n x' = true ↔
      ∀ i : Fin d, (x' i : ℕ) + 1 < l i ∨ n < (x' i : ℕ) + l i := by
  simp [cornerBoxMatrix]

theorem cornerBoxMatrix_eq_false_iff {n : ℕ} {x' : Fin d → Fin n} :
    cornerBoxMatrix l n x' = false ↔
      ∃ i : Fin d, l i ≤ (x' i : ℕ) + 1 ∧ (x' i : ℕ) + l i ≤ n := by
  simp only [cornerBoxMatrix, decide_eq_false_iff_not]
  push Not
  exact exists_congr fun _ ↦ by omega

/-- For every grid size `n`, the weight of `cornerBoxMatrix l n` is bounded by the `n`-independent
constant `∏ i, (2 * (l i - 1))`. -/
theorem weight_cornerBoxMatrix_le (l : Fin d → ℕ) (n : ℕ) :
    weight (cornerBoxMatrix l n) ≤ ∏ i : Fin d, (2 * (l i - 1)) := by
  let B : Fin d → Finset (Fin n) := fun i ↦
    Finset.univ.filter fun t : Fin n ↦ (t : ℕ) + 1 < l i ∨ n < (t : ℕ) + l i
  have hones :
      (Finset.univ.filter fun x' : Fin d → Fin n ↦ cornerBoxMatrix l n x' = true) =
        Fintype.piFinset B := by
    ext x'
    simp [B, Fintype.mem_piFinset]
  rw [weight_def, hones, Fintype.card_piFinset]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  by_cases hli : l i = 0
  · simp [B, hli]
  · let S₁ : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < l i - 1
    let S₂ : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ n < (t : ℕ) + l i
    have hsub : B i ⊆ S₁ ∪ S₂ := fun t ht ↦ by
      simp only [B, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ht ⊢
      omega
    have hS₁ : #S₁ ≤ l i - 1 := card_filter_fin_lt_le fun _ h ↦ h
    have hS₂ : #S₂ ≤ l i - 1 := card_filter_fin_rev_le fun t h ↦ by have := t.isLt; omega
    calc
      #(B i) ≤ #S₁ + #S₂ := (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
      _ ≤ (l i - 1) + (l i - 1) := Nat.add_le_add hS₁ hS₂
      _ = 2 * (l i - 1) := by omega

private lemma sliceOrderEmb_in_corner {l₀ n : ℕ} (o : Fin l₀) (z : Fin n)
    (hlo : (o : ℕ) ≤ (z : ℕ)) (hhi : (z : ℕ) + (l₀ - (o : ℕ)) ≤ n)
    {y : Fin l₀} (hy : y ≠ o) :
    (sliceOrderEmb o z hlo hhi y : ℕ) + 1 < l₀ ∨
      n < (sliceOrderEmb o z hlo hhi y : ℕ) + l₀ := by
  have hylt : (y : ℕ) < l₀ := y.isLt
  have holt : (o : ℕ) < l₀ := o.isLt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hy) with hlt | hgt
  · left
    rw [sliceOrderEmb_apply_lt o z hlo hhi hlt]
    omega
  · right
    rw [sliceOrderEmb_apply_gt o z hlo hhi hgt]
    omega

/-- If `0 < d`, `P` satisfies both `HasFaceOrthogonalIsolatedOne P` and
`HasHyperplaneIsolatedOne P`, and `2 * l i ≤ n` for every axis `i`, then `cornerBoxMatrix l n` is
semisaturating for `P`. -/
theorem isSemisaturating_cornerBoxMatrix {P : ZeroOneMatrix l} (hd : 0 < d)
    (hface : HasFaceOrthogonalIsolatedOne P) (hhyp : HasHyperplaneIsolatedOne P)
    {n : ℕ} (hn : ∀ i : Fin d, 2 * l i ≤ n) :
    IsSemisaturating (cornerBoxMatrix l n) P := by
  obtain ⟨o₀, ho₀P, ho₀_iso⟩ := (hasHyperplaneIsolatedOne_iff_coord hd).mp hhyp
  rw [isSemisaturating_def]
  intro z hz
  have hl_pos : ∀ i : Fin d, 0 < l i := fun i ↦ (o₀ i).pos
  let Z : Finset (Fin d) :=
    Finset.univ.filter fun i : Fin d ↦ l i ≤ (z i : ℕ) + 1 ∧ (z i : ℕ) + l i ≤ n
  have hZ_ne : Z.Nonempty := by
    obtain ⟨i, hi⟩ := cornerBoxMatrix_eq_false_iff.mp hz
    exact ⟨i, by simp [Z, hi]⟩
  by_cases hZ_all : Z = Finset.univ
  · have hz_mid : ∀ i : Fin d, l i ≤ (z i : ℕ) + 1 ∧ (z i : ℕ) + l i ≤ n := fun i ↦ by
      have hi : i ∈ Z := hZ_all ▸ Finset.mem_univ i; simpa [Z] using hi
    have hlo : ∀ i : Fin d, (o₀ i : ℕ) ≤ (z i : ℕ) := fun i ↦ by
      have := (o₀ i).isLt; have := (hz_mid i).1; omega
    have hhi : ∀ i : Fin d, (z i : ℕ) + (l i - (o₀ i : ℕ)) ≤ n := fun i ↦ by
      have := (hz_mid i).2; omega
    let φ : GridEmb l (fun _ : Fin d ↦ n) :=
      fun i ↦ sliceOrderEmb (o₀ i) (z i) (hlo i) (hhi i)
    refine ⟨φ, (introducesNewCopy_iff_of_eq_false hz).mpr ⟨o₀, ho₀P,
      funext fun i ↦ sliceOrderEmb_apply_self (o₀ i) (z i) (hlo i) (hhi i), fun y hyP hyne ↦ ?_⟩⟩
    rw [cornerBoxMatrix_eq_true_iff]
    exact fun i ↦ sliceOrderEmb_in_corner (o₀ i) (z i) (hlo i) (hhi i)
      (fun heq ↦ hyne (ho₀_iso i y heq hyP))
  · let XY : Finset (Fin d) := Zᶜ
    have hXY_ne : XY.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hZ_all <| by
      ext i; simp only [Finset.mem_univ, iff_true]; by_contra hi
      exact Finset.notMem_empty i (hemp ▸ Finset.mem_compl.mpr hi)
    let f : CrossSection l :=
      { fixedDims := XY
        fixedVal := fun i ↦
          if (z i.1 : ℕ) + 1 < l i.1 then ⟨0, hl_pos i.1⟩
          else ⟨l i.1 - 1, Nat.sub_lt (hl_pos i.1) Nat.one_pos⟩ }
    have hZ_le : #Z ≤ d := by simpa using Z.card_le_univ
    have hf_dim : f.dim = #Z := by
      simp only [CrossSection.dim_def, f, XY, Finset.card_compl, Fintype.card_fin]; omega
    have hd'_hi : #Z ≤ d - 1 := by
      have hXY_pos : 1 ≤ #XY := Finset.card_pos.mpr hXY_ne
      have hXY_card : #XY = d - #Z := by dsimp only [XY]; rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hf_face : f.IsFace := CrossSection.isFace_iff.mpr fun i ↦ by
      simp only [f]; split_ifs
      · exact Or.inl rfl
      · right; have := hl_pos i.1; dsimp only; omega
    obtain ⟨o, hof, hoP, ho_iso⟩ := (hasFaceOrthogonalIsolatedOne_iff_coord hd).mp hface
      #Z (Finset.card_pos.mpr hZ_ne) hd'_hi f hf_dim hf_face
    have hXY_cases : ∀ i : XY, (z i.1 : ℕ) + 1 < l i.1 ∨ n < (z i.1 : ℕ) + l i.1 := fun i ↦ by
      have hiZ : i.1 ∉ Z := Finset.mem_compl.mp i.2
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hiZ; omega
    have hlo : ∀ i : Fin d, (o i : ℕ) ≤ (z i : ℕ) := fun i ↦ by
      by_cases hi : i ∈ XY
      · have hoi := CrossSection.mem_iff.mp hof ⟨i, hi⟩
        simp only [f] at hoi; split_ifs at hoi with hlt
        · rw [hoi]; exact Nat.zero_le _
        · have := (hXY_cases ⟨i, hi⟩).resolve_left hlt; have := hn i; rw [hoi]; dsimp only; omega
      · have hiZ : i ∈ Z := Finset.notMem_compl.mp hi
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hiZ
        have := (o i).isLt; omega
    have hhi : ∀ i : Fin d, (z i : ℕ) + (l i - (o i : ℕ)) ≤ n := fun i ↦ by
      by_cases hi : i ∈ XY
      · have hoi := CrossSection.mem_iff.mp hof ⟨i, hi⟩
        simp only [f] at hoi; split_ifs at hoi with hlt
        · have := hn i; rw [hoi]; dsimp only; omega
        · have := (z i).isLt; have := hl_pos i; rw [hoi]; dsimp only; omega
      · have hiZ : i ∈ Z := Finset.notMem_compl.mp hi
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hiZ; omega
    let φ : GridEmb l (fun _ : Fin d ↦ n) :=
      fun i ↦ sliceOrderEmb (o i) (z i) (hlo i) (hhi i)
    refine ⟨φ, (introducesNewCopy_iff_of_eq_false hz).mpr ⟨o, hoP,
      funext fun i ↦ sliceOrderEmb_apply_self (o i) (z i) (hlo i) (hhi i), fun y hyP hyne ↦ ?_⟩⟩
    rw [cornerBoxMatrix_eq_true_iff]
    intro i
    by_cases hi : i ∈ XY
    · by_cases hyo : y i = o i
      · rw [GridEmb.applyPoint_apply, hyo, sliceOrderEmb_apply_self (o i) (z i) (hlo i) (hhi i)]
        exact hXY_cases ⟨i, hi⟩
      · exact sliceOrderEmb_in_corner (o i) (z i) (hlo i) (hhi i) hyo
    · exact sliceOrderEmb_in_corner (o i) (z i) (hlo i) (hhi i)
        (fun heq ↦ hyne (ho_iso i hi y heq hyP))

private lemma card_face_hyperplane_inter {n : ℕ} (f' : CrossSection (fun _ : Fin d ↦ n))
    {j : Fin d} (hj : j ∉ f'.fixedDims) (c : Fin n) :
    #(f'.toFinset.filter fun z ↦ z j = c) = n ^ (f'.dim - 1) := by
  let L : CrossSection (fun _ : Fin d ↦ n) :=
    { fixedDims := insert j f'.fixedDims
      fixedVal := fun i ↦
        if hij : i.1 = j then c
        else f'.fixedVal ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hij⟩ }
  have hset : (f'.toFinset.filter fun z ↦ z j = c) = L.toFinset := by
    ext z
    simp only [Finset.mem_filter, CrossSection.mem_toFinset, CrossSection.mem_iff, L]
    constructor
    · rintro ⟨hzf, hzj⟩ ⟨i, hi⟩
      split_ifs with hij
      · dsimp only at hij ⊢
        rw [hij, hzj]
      · exact hzf ⟨i, (Finset.mem_insert.mp hi).resolve_left hij⟩
    · intro hzL
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
      · have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
        have h := hzL ⟨i, Finset.mem_insert_of_mem hi⟩
        simpa [hij] using h
      · have h := hzL ⟨j, Finset.mem_insert_self j f'.fixedDims⟩
        simpa using h
  have hdim : L.dim = f'.dim - 1 := by
    simp only [CrossSection.dim_def, L, Finset.card_insert_of_notMem hj]
    omega
  rw [hset, L.card_toFinset_unif, hdim]

/-- Quantitative linear lower bound when `HasFaceOrthogonalIsolatedOne P` fails: if `0 < d`,
`¬ HasFaceOrthogonalIsolatedOne P`, `0 < l i` for every axis `i`, and `0 < n`, then
`n ≤ (2 * d) * ssatUnif n P`. -/
theorem le_mul_ssatUnif_of_not_hasFaceOrthogonalIsolatedOne {P : ZeroOneMatrix l} (hd : 0 < d)
    (hnot : ¬ HasFaceOrthogonalIsolatedOne P) (hl : ∀ i : Fin d, 0 < l i)
    {n : ℕ} (hn_pos : 0 < n) :
    n ≤ (2 * d) * ssatUnif n P := by
  rw [hasFaceOrthogonalIsolatedOne_iff_coord hd] at hnot
  push Not at hnot
  obtain ⟨d', hd'_lo, hd'_hi, f, hf_dim, hf_face, hf_no⟩ := hnot
  obtain ⟨M, hM, hw⟩ := exists_isSemisaturating_weight_eq_ssat (fun _ : Fin d ↦ n) P
  rw [ssatUnif_def, ← hw]
  let f' : CrossSection (fun _ : Fin d ↦ n) :=
    { fixedDims := f.fixedDims
      fixedVal := fun i ↦
        if (f.fixedVal i : ℕ) = 0 then ⟨0, hn_pos⟩
        else ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ }
  have hf'_dim : f'.dim = d' := by
    rw [CrossSection.dim_def, ← hf_dim, CrossSection.dim_def]
  let onesAll : Finset (Fin d → Fin n) := Finset.univ.filter fun x ↦ M x = true
  let onesF : Finset (Fin d → Fin n) := f'.toFinset.filter fun x ↦ M x = true
  let zerosF : Finset (Fin d → Fin n) := f'.toFinset.filter fun z ↦ M z = false
  have hpartF : #onesF + #zerosF = n ^ d' := by
    have h :=
      Finset.card_filter_add_card_filter_not (s := f'.toFinset)
        (fun x : Fin d → Fin n ↦ M x = true)
    rw [f'.card_toFinset_unif, hf'_dim] at h
    simpa [onesF, zerosF, Bool.not_eq_true] using h
  have honesF_le : #onesF ≤ #onesAll := by
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [onesF, onesAll, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  have hzerosF_sub :
      zerosF ⊆ onesAll.biUnion fun x ↦
        f'.fixedDimsᶜ.biUnion fun j ↦ f'.toFinset.filter fun z ↦ z j = x j := by
    intro z hz
    simp only [zerosF, Finset.mem_filter, CrossSection.mem_toFinset] at hz
    obtain ⟨hzf', hzM⟩ := hz
    obtain ⟨o, hpm⟩ := hM.exists_potentiallyMatches hzM
    obtain ⟨-, hoP, φ, hφo, hφrest⟩ := potentiallyMatches_iff.mp hpm
    have hof : o ∈ f := by
      rw [CrossSection.mem_iff]
      intro i
      have hzi := CrossSection.mem_iff.mp hzf' i
      simp only [f'] at hzi
      have hface_i := CrossSection.isFace_iff.mp hf_face i
      split_ifs at hzi with hfv0
      · have hle := φ.val_le_applyPoint o i.1
        have happly : (φ.applyPoint o i.1 : ℕ) = 0 := by rw [hφo, hzi]
        exact Fin.ext (by omega)
      · have hfv_last : (f.fixedVal i : ℕ) + 1 = l i.1 := hface_i.resolve_left hfv0
        have hhi := φ.applyPoint_add_sub_le o i.1
        have happly : (φ.applyPoint o i.1 : ℕ) = n - 1 := by rw [hφo, hzi]
        have ho_lt : (o i.1 : ℕ) < l i.1 := (o i.1).isLt
        have := hl i.1
        exact Fin.ext (by omega)
    obtain ⟨j, hj_notMem, y, hyj, hyP, hyne⟩ := hf_no o hof hoP
    let x : Fin d → Fin n := φ.applyPoint y
    have hxM : M x = true := hφrest y hyP hyne
    have hzx_j : z j = x j := by
      rw [← hφo]
      simp [x, hyj]
    refine Finset.mem_biUnion.mpr ⟨x, by simp [onesAll, hxM], ?_⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_compl.mpr hj_notMem, ?_⟩
    simp [CrossSection.mem_toFinset, hzf', hzx_j]
  have hcompl_card : #f'.fixedDimsᶜ = d' := by
    have hsum := f.dim_add_card_fixedDims
    rw [Finset.card_compl, Fintype.card_fin]
    change d - #f.fixedDims = d'
    omega
  have hzerosF_le : #zerosF ≤ #onesAll * (d' * n ^ (d' - 1)) := by
    calc
      #zerosF ≤ #(onesAll.biUnion fun x ↦
          f'.fixedDimsᶜ.biUnion fun j ↦ f'.toFinset.filter fun z ↦ z j = x j) :=
        Finset.card_le_card hzerosF_sub
      _ ≤ ∑ x ∈ onesAll, #(f'.fixedDimsᶜ.biUnion fun j ↦ f'.toFinset.filter fun z ↦ z j = x j) :=
        Finset.card_biUnion_le
      _ ≤ ∑ x ∈ onesAll, ∑ j ∈ f'.fixedDimsᶜ, #(f'.toFinset.filter fun z ↦ z j = x j) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ = ∑ _x ∈ onesAll, d' * n ^ (d' - 1) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hinner :
            ∑ j ∈ f'.fixedDimsᶜ, #(f'.toFinset.filter fun z ↦ z j = x j) =
              ∑ _j ∈ f'.fixedDimsᶜ, n ^ (d' - 1) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [card_face_hyperplane_inter f' (Finset.mem_compl.mp hj) (x j), hf'_dim]
        rw [hinner, Finset.sum_const, hcompl_card, smul_eq_mul]
      _ = #onesAll * (d' * n ^ (d' - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
  have hpow_pos : 0 < n ^ (d' - 1) := Nat.pow_pos hn_pos
  have hd'_le_d : d' ≤ d := by omega
  have hcoeff : 1 + d' * n ^ (d' - 1) ≤ (2 * d) * n ^ (d' - 1) := by
    calc
      1 + d' * n ^ (d' - 1) ≤ d * n ^ (d' - 1) + d * n ^ (d' - 1) := by
        refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hd'_le_d)
        calc
          1 = 1 * 1 := rfl
          _ ≤ d * n ^ (d' - 1) := Nat.mul_le_mul hd hpow_pos
      _ = (2 * d) * n ^ (d' - 1) := by ring
  have hmain : n * n ^ (d' - 1) ≤ ((2 * d) * #onesAll) * n ^ (d' - 1) := by
    calc
      n * n ^ (d' - 1) = n ^ (1 + (d' - 1)) := by rw [Nat.pow_add, Nat.pow_one]
      _ = n ^ d' := by rw [Nat.add_sub_of_le hd'_lo]
      _ = #onesF + #zerosF := hpartF.symm
      _ ≤ #onesAll + #onesAll * (d' * n ^ (d' - 1)) := Nat.add_le_add honesF_le hzerosF_le
      _ = (1 + d' * n ^ (d' - 1)) * #onesAll := by ring
      _ ≤ ((2 * d) * n ^ (d' - 1)) * #onesAll := Nat.mul_le_mul_right _ hcoeff
      _ = ((2 * d) * #onesAll) * n ^ (d' - 1) := by ring
  rw [weight_def]
  exact Nat.le_of_mul_le_mul_right hmain hpow_pos

/-- Linear lower bound dichotomy: whenever `0 < d` and `P` fails at least one of
`HasFaceOrthogonalIsolatedOne P` or `HasHyperplaneIsolatedOne P`, `ssat(n; P, d) = Ω(n)`. -/
theorem linear_isBigO_ssatUnif_of_not_bounded {P : ZeroOneMatrix l} (hd : 0 < d)
    (hnot : ¬ (HasFaceOrthogonalIsolatedOne P ∧ HasHyperplaneIsolatedOne P)) :
    (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (ssatUnif n P : ℝ)) := by
  by_cases hP : IsNonzero P
  · by_cases hhyp : HasHyperplaneIsolatedOne P
    · have hnot_face : ¬ HasFaceOrthogonalIsolatedOne P := fun hf ↦ hnot ⟨hf, hhyp⟩
      obtain ⟨x₀, _⟩ := isNonzero_iff.mp hP
      have hl_pos : ∀ i : Fin d, 0 < l i := fun i ↦ (x₀ i).pos
      refine Asymptotics.IsBigO.of_bound ((2 * d : ℕ) : ℝ) ?_
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
      have hlin := le_mul_ssatUnif_of_not_hasFaceOrthogonalIsolatedOne hd hnot_face hl_pos hn_pos
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hlin
    · rw [hasHyperplaneIsolatedOne_def] at hhyp
      have hbig := pow_isBigO_ssatUnif (Nat.sub_lt hd Nat.one_pos) hP hhyp
      have hsub : d - (d - 1) = 1 := by omega
      simpa [hsub] using hbig
  · have hzero : P = zeroMatrix l := by
      funext y
      cases hPy : P y
      · rfl
      · exact absurd (isNonzero_iff.mpr ⟨y, hPy⟩) hP
    subst hzero
    refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
    have hssat : ssatUnif n (zeroMatrix l) = n ^ d := by
      rw [ssatUnif_def, ssat_zeroMatrix_eq_prod, Finset.prod_const, Finset.card_fin]
    have hle : n ≤ n ^ d := Nat.le_self_pow hd.ne' n
    rw [one_mul, hssat, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle

/-- Necessary and sufficient condition for bounded semisaturation: for every positive dimension `d`
(`0 < d`) and every `d`-dimensional 0-1 pattern `P`, `ssat(n; P, d) = O(1)` as `n → ∞` if and only
if `HasFaceOrthogonalIsolatedOne P` and `HasHyperplaneIsolatedOne P` both hold. -/
theorem ssatUnif_isBigO_one_iff (hd : 0 < d) (P : ZeroOneMatrix l) :
    ((fun n : ℕ ↦ (ssatUnif n P : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) ↔
      HasFaceOrthogonalIsolatedOne P ∧ HasHyperplaneIsolatedOne P := by
  constructor
  · intro hbdd
    by_contra hnot
    have hlin := linear_isBigO_ssatUnif_of_not_bounded hd hnot
    have hn_bdd : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      hlin.trans hbdd
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hn_bdd
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
    let M : ℕ := max N (Nat.ceil (max c 0) + 1)
    have hM_ge : N ≤ M := le_max_left _ _
    have hM_bound := hN M hM_ge
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), norm_one, mul_one] at hM_bound
    have hceil : c < (M : ℝ) := by
      have h1 : c ≤ max c 0 := le_max_left c 0
      have h2 : max c 0 ≤ (Nat.ceil (max c 0) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (max c 0) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_max_right N (Nat.ceil (max c 0) + 1)
      push_cast at h3
      linarith
    linarith
  · rintro ⟨hface, hhyp⟩
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
    let L : ℕ := 2 * Finset.univ.sup' hne l
    refine Asymptotics.IsBigO.of_bound (((∏ i : Fin d, (2 * (l i - 1)) : ℕ) : ℝ)) ?_
    refine Filter.eventually_atTop.mpr ⟨L, fun n hn ↦ ?_⟩
    have h2l : ∀ i : Fin d, 2 * l i ≤ n := fun i ↦ by
      have hi : l i ≤ Finset.univ.sup' hne l := Finset.le_sup' l (Finset.mem_univ i)
      exact (Nat.mul_le_mul_left 2 hi).trans hn
    have hssat : ssatUnif n P ≤ ∏ i : Fin d, (2 * (l i - 1)) := by
      rw [ssatUnif_def]
      exact (ssat_le_weight_of_isSemisaturating
        (isSemisaturating_cornerBoxMatrix hd hface hhyp h2l)).trans
        (weight_cornerBoxMatrix_le l n)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), norm_one, mul_one]
    exact_mod_cast hssat

/-- Uniform boundedness characterization of semisaturation: for `0 < d`, there exists a constant
`C : ℕ` bounding `ssatUnif n P` for all `n : ℕ` if and only if both
`HasFaceOrthogonalIsolatedOne P` and `HasHyperplaneIsolatedOne P` hold. -/
theorem exists_forall_ssatUnif_le_iff (hd : 0 < d) (P : ZeroOneMatrix l) :
    (∃ C : ℕ, ∀ n : ℕ, ssatUnif n P ≤ C) ↔
      HasFaceOrthogonalIsolatedOne P ∧ HasHyperplaneIsolatedOne P := by
  rw [← ssatUnif_isBigO_one_iff hd P]
  constructor
  · rintro ⟨C, hC⟩
    refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
    refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), norm_one, mul_one]
    exact_mod_cast hC n
  · intro hbig
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hbig
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
    let C : ℕ := max (N ^ d) (Nat.ceil (max c 0))
    refine ⟨C, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hbound := hN n hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), norm_one, mul_one] at hbound
      have hceil : (ssatUnif n P : ℝ) ≤ (Nat.ceil (max c 0) : ℝ) :=
        hbound.trans ((le_max_left c 0).trans (Nat.le_ceil _))
      have hnat : ssatUnif n P ≤ Nat.ceil (max c 0) := by exact_mod_cast hceil
      exact hnat.trans (le_max_right _ _)
    · have hn_le : n ≤ N := by omega
      have htriv : ssatUnif n P ≤ n ^ d := by
        rw [ssatUnif_def]
        exact (ssat_le_weight_of_isSemisaturating isSemisaturating_onesMatrix).trans
          (by simp)
      exact (htriv.trans (Nat.pow_le_pow_left hn_le d)).trans (le_max_left _ _)

end BoundedSemisaturation

/-! ### Dimensional Separation and Non-Vacuity Witnesses (`d = 2` vs `d = 3`) -/

section BoundedSemisaturationWitnesses

/-- In dimension `d = 2`, the `2 × 2` identity matrix `identityMatrix 2 2` has bounded
semisaturation `ssat(n; I₂, 2) = O(1)`. -/
theorem ssatUnif_identityMatrix_two_isBigO_one :
    (fun n : ℕ ↦ (ssatUnif n (identityMatrix 2 2) : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [ssatUnif_isBigO_one_iff (by decide : 0 < 2)]
  constructor
  · rw [hasFaceOrthogonalIsolatedOne_iff_coord (by decide : 0 < 2)]
    intro d' hd'1 hd'2 f hfdim _
    have hd'_eq : d' = 1 := by omega
    subst hd'_eq
    have hcard : #f.fixedDims = 1 := by have := f.dim_add_card_fixedDims; omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    have hi₀_mem : i₀ ∈ f.fixedDims := hi₀ ▸ Finset.mem_singleton_self i₀
    let c : Fin 2 := f.fixedVal ⟨i₀, hi₀_mem⟩
    refine ⟨fun _ ↦ c, CrossSection.mem_iff.mpr fun ⟨i, hi⟩ ↦ ?_, by simp, fun j _ y hyj hyP ↦ ?_⟩
    · obtain rfl : i = i₀ := Finset.mem_singleton.mp (hi₀ ▸ hi); rfl
    · exact funext fun k ↦ ((identityMatrix_apply_eq_true y).mp hyP k j).trans hyj
  · rw [hasHyperplaneIsolatedOne_iff_coord (by decide : 0 < 2)]
    exact ⟨fun _ ↦ 0, by simp, fun j y hyj hyP ↦
      funext fun k ↦ ((identityMatrix_apply_eq_true y).mp hyP k j).trans hyj⟩

/-- In dimension `d = 3`, the `2 × 2 × 2` identity matrix `identityMatrix 3 2` fails
`HasFaceOrthogonalIsolatedOne` (since off-diagonal `1`-dimensional edges contain no `1`-entries)
and therefore does *not* have bounded semisaturation. -/
theorem not_ssatUnif_identityMatrix_three_isBigO_one :
    ¬ ((fun n : ℕ ↦ (ssatUnif n (identityMatrix 3 2) : ℝ)) =O[Filter.atTop]
        (fun _ : ℕ ↦ (1 : ℝ))) := by
  rw [ssatUnif_isBigO_one_iff (by decide : 0 < 3)]
  rintro ⟨hface, -⟩
  rw [hasFaceOrthogonalIsolatedOne_iff_coord (by decide : 0 < 3)] at hface
  let f : CrossSection (fun _ : Fin 3 ↦ 2) :=
    { fixedDims := {0, 1}, fixedVal := fun i ↦ if i.1 = 0 then 0 else 1 }
  have hf_face : f.IsFace := by rw [CrossSection.isFace_iff]; decide
  obtain ⟨o, hof, hoP, -⟩ := hface 1 le_rfl (by decide) f (by decide) hf_face
  have ho0 : o 0 = 0 := CrossSection.mem_iff.mp hof ⟨0, by decide⟩
  have ho1 : o 1 = 1 := CrossSection.mem_iff.mp hof ⟨1, by decide⟩
  have hall := (identityMatrix_apply_eq_true o).mp hoP 0 1
  rw [ho0, ho1] at hall
  exact absurd hall (by decide)

private def dimThreeAxisTag (s b : Bool) : ℕ :=
  if s then if b then 2 else 1 else 0

private lemma dimThreeAxisTag_lt (s b : Bool) : dimThreeAxisTag s b < 3 := by
  cases s <;> cases b <;> decide

private lemma dimThreeAxisTag_inj {s₁ b₁ s₂ b₂ : Bool}
    (h : dimThreeAxisTag s₁ b₁ = dimThreeAxisTag s₂ b₂) :
    s₁ = s₂ ∧ (s₁ = true → b₁ = b₂) := by
  cases s₁ <;> cases b₁ <;> cases s₂ <;> cases b₂ <;> simp_all [dimThreeAxisTag]

private def dimThreeWitnessCoord (S : Finset (Fin 3)) (b : Fin 3 → Bool) : ℕ :=
  1 + dimThreeAxisTag (decide ((0 : Fin 3) ∈ S)) (b 0) +
    3 * dimThreeAxisTag (decide ((1 : Fin 3) ∈ S)) (b 1) +
    9 * dimThreeAxisTag (decide ((2 : Fin 3) ∈ S)) (b 2)

private lemma dimThreeWitnessCoord_bounds (S : Finset (Fin 3)) (b : Fin 3 → Bool) :
    1 ≤ dimThreeWitnessCoord S b ∧ dimThreeWitnessCoord S b ≤ 27 := by
  have := dimThreeAxisTag_lt (decide ((0 : Fin 3) ∈ S)) (b 0)
  have := dimThreeAxisTag_lt (decide ((1 : Fin 3) ∈ S)) (b 1)
  have := dimThreeAxisTag_lt (decide ((2 : Fin 3) ∈ S)) (b 2)
  dsimp only [dimThreeWitnessCoord]; omega

private lemma dimThreeWitnessCoord_inj {S₁ S₂ : Finset (Fin 3)} {b₁ b₂ : Fin 3 → Bool}
    (h : dimThreeWitnessCoord S₁ b₁ = dimThreeWitnessCoord S₂ b₂) :
    S₁ = S₂ ∧ ∀ i ∈ S₁, b₁ i = b₂ i := by
  have := dimThreeAxisTag_lt (decide ((0 : Fin 3) ∈ S₁)) (b₁ 0)
  have := dimThreeAxisTag_lt (decide ((1 : Fin 3) ∈ S₁)) (b₁ 1)
  have := dimThreeAxisTag_lt (decide ((2 : Fin 3) ∈ S₁)) (b₁ 2)
  have := dimThreeAxisTag_lt (decide ((0 : Fin 3) ∈ S₂)) (b₂ 0)
  have := dimThreeAxisTag_lt (decide ((1 : Fin 3) ∈ S₂)) (b₂ 1)
  have := dimThreeAxisTag_lt (decide ((2 : Fin 3) ∈ S₂)) (b₂ 2)
  dsimp only [dimThreeWitnessCoord] at h
  obtain ⟨hs0, hb0⟩ := dimThreeAxisTag_inj (by omega :
    dimThreeAxisTag (decide ((0 : Fin 3) ∈ S₁)) (b₁ 0) =
      dimThreeAxisTag (decide ((0 : Fin 3) ∈ S₂)) (b₂ 0))
  obtain ⟨hs1, hb1⟩ := dimThreeAxisTag_inj (by omega :
    dimThreeAxisTag (decide ((1 : Fin 3) ∈ S₁)) (b₁ 1) =
      dimThreeAxisTag (decide ((1 : Fin 3) ∈ S₂)) (b₂ 1))
  obtain ⟨hs2, hb2⟩ := dimThreeAxisTag_inj (by omega :
    dimThreeAxisTag (decide ((2 : Fin 3) ∈ S₁)) (b₁ 2) =
      dimThreeAxisTag (decide ((2 : Fin 3) ∈ S₂)) (b₂ 2))
  refine ⟨?_, fun i hi ↦ ?_⟩
  · ext i; fin_cases i
    · simpa using hs0
    · simpa using hs1
    · simpa using hs2
  · fin_cases i
    · exact hb0 (decide_eq_true hi)
    · exact hb1 (decide_eq_true hi)
    · exact hb2 (decide_eq_true hi)

private def dimThreeWitnessPt (S : Finset (Fin 3)) (b : Fin 3 → Bool) : Fin 3 → Fin 29 :=
  fun i ↦ if i ∈ S then (if b i then ⟨28, by decide⟩ else ⟨0, by decide⟩)
    else ⟨dimThreeWitnessCoord S b, by have := (dimThreeWitnessCoord_bounds S b).2; omega⟩

/-- Explicit `3`-dimensional `29 × 29 × 29` 0-1 pattern placing `1`-entries at `dimThreeWitnessPt`
for every proper fixed-axis set `S` (`#S < 3`, including `S = ∅`) and endpoint assignment `b`. -/
private def dimThreeBoundedPattern : ZeroOneMatrix (fun _ : Fin 3 ↦ 29) :=
  fun x ↦ decide (∃ S : Finset (Fin 3), #S < 3 ∧ ∃ b : Fin 3 → Bool, x = dimThreeWitnessPt S b)

/-- Intended-domain non-vacuity witness in dimension `d = 3`: there exists a non-degenerate
`29 × 29 × 29` 0-1 pattern `P` satisfying both `HasFaceOrthogonalIsolatedOne P` and
`HasHyperplaneIsolatedOne P`, and hence achieving `ssat(n; P, 3) = O(1)`. -/
theorem exists_bounded_ssat_pattern_dim_three :
    ∃ P : ZeroOneMatrix (fun _ : Fin 3 ↦ 29),
      HasFaceOrthogonalIsolatedOne P ∧ HasHyperplaneIsolatedOne P ∧
        ((fun n : ℕ ↦ (ssatUnif n P : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
  refine ⟨dimThreeBoundedPattern, ?_⟩
  have hiso : ∀ (S : Finset (Fin 3)) (b : Fin 3 → Bool) (j : Fin 3),
      j ∉ S → ∀ y, y j = dimThreeWitnessPt S b j → dimThreeBoundedPattern y = true →
        y = dimThreeWitnessPt S b := by
    intro S b j hj y hyj hyP
    simp only [dimThreeBoundedPattern, decide_eq_true_eq] at hyP
    obtain ⟨S', _, b', rfl⟩ := hyP
    have hj_val : (dimThreeWitnessPt S' b' j : ℕ) = dimThreeWitnessCoord S b := by
      have h := congrArg Fin.val hyj
      simpa [dimThreeWitnessPt, hj] using h
    have hj' : j ∉ S' := by
      intro hjS'
      have hbds := dimThreeWitnessCoord_bounds S b
      simp only [dimThreeWitnessPt, hjS', ↓reduceIte] at hj_val
      split_ifs at hj_val <;> dsimp only at hj_val <;> omega
    have hcoord_eq : dimThreeWitnessCoord S' b' = dimThreeWitnessCoord S b := by
      simpa [dimThreeWitnessPt, hj'] using hj_val
    obtain ⟨rfl, hb⟩ := dimThreeWitnessCoord_inj hcoord_eq
    funext i
    by_cases hi : i ∈ S'
    · simp [dimThreeWitnessPt, hi, hb i hi]
    · simp [dimThreeWitnessPt, hi, hcoord_eq]
  have hhyp : HasHyperplaneIsolatedOne dimThreeBoundedPattern := by
    rw [hasHyperplaneIsolatedOne_iff_coord (by decide : 0 < 3)]
    refine ⟨dimThreeWitnessPt ∅ (fun _ ↦ false), ?_, fun j y hyj hyP ↦ ?_⟩
    · simp only [dimThreeBoundedPattern, decide_eq_true_eq]
      exact ⟨∅, by decide, fun _ ↦ false, rfl⟩
    · exact hiso ∅ (fun _ ↦ false) j (Finset.notMem_empty j) y hyj hyP
  have hface : HasFaceOrthogonalIsolatedOne dimThreeBoundedPattern := by
    rw [hasFaceOrthogonalIsolatedOne_iff_coord (by decide : 0 < 3)]
    intro d' hd'1 _ f hfdim hfface
    have hcard_lt : #f.fixedDims < 3 := by
      have := f.dim_add_card_fixedDims
      omega
    let b : Fin 3 → Bool := fun i ↦
      if hi : i ∈ f.fixedDims then decide ((f.fixedVal ⟨i, hi⟩ : ℕ) ≠ 0) else false
    refine ⟨dimThreeWitnessPt f.fixedDims b, ?_, ?_, fun j hj y hyj hyP ↦
      hiso f.fixedDims b j hj y hyj hyP⟩
    · rw [CrossSection.mem_iff]
      intro ⟨i, hi⟩
      have hface_i := CrossSection.isFace_iff.mp hfface ⟨i, hi⟩
      have hbi : b i = decide ((f.fixedVal ⟨i, hi⟩ : ℕ) ≠ 0) := by simp [b, hi]
      rcases hface_i with h0 | h28
      · have hbf : b i = false := by rw [hbi, h0]; decide
        simp only [dimThreeWitnessPt, hi, hbf, Bool.false_eq_true, ↓reduceIte]
        exact Fin.ext h0.symm
      · have hne0 : (f.fixedVal ⟨i, hi⟩ : ℕ) ≠ 0 := by omega
        have hbt : b i = true := by rw [hbi]; exact decide_eq_true hne0
        simp only [dimThreeWitnessPt, hi, hbt, ↓reduceIte]
        exact Fin.ext (by change 28 = (f.fixedVal ⟨i, hi⟩ : ℕ); omega)
    · simp only [dimThreeBoundedPattern, decide_eq_true_eq]
      exact ⟨f.fixedDims, hcard_lt, b, rfl⟩
  exact ⟨hface, hhyp, (ssatUnif_isBigO_one_iff (by decide : 0 < 3) _).mpr ⟨hface, hhyp⟩⟩

end BoundedSemisaturationWitnesses

end ZeroOneMatrix

end

end Papers.arxiv_2208_12682

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Li, Chuan-Shi Dong, Dong-Hui Du, Fu-Wen
   Shu, "Improved proof-by-contraction method and relative homologous entropy inequalities",
   arXiv:2204.03192 (v2), https://arxiv.org/abs/2204.03192, DOI:
   https://doi.org/10.1007/JHEP06(2022)153. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Relative Homologous Entropy, Bulk Pieces, and Pasted Contraction Cuts

This module defines the combinatorial and geometric objects underlying the proof-by-contraction
method for relative homologous entropy (RHE) inequalities.

## Main declarations

* `Bitstring`, `bitToReal`, `charBitstring`, `flipBit`, `weightedHammingDist`: length-`m`
  bitstrings, boundary-region indicator bitstrings `x^{(i)}`, single-coordinate bit flips,
  and weighted Hamming distance `d_ω(y, y')` connected to `hammingDist`.
* `IsBoundaryCollar`, `IsRelHomCut`, `IsRegularIn`: open bulk region `M'` in a manifold with
  boundary `M`, boundary subregions `A_i` with collar neighborhoods `W_i`, open RH cuts
  `U ⊆ M'`, and regularity inside `M'`.
* `interiorFrontier`, `eArea`, `relHomEEntropy`, `relHomEntropy`, `relHomEntropy_compl`:
  codimension-1 bulk frontier `M' ∩ frontier U`, Hausdorff area, extended and real-valued RHE
  `S~_I`, and complement symmetry `S~_([n] \ I) = S~_I`.
* `signedCut`, `bulkPiece`, `surfaceFragment`, `pastedOpenCut`, `pastedSurface`: open bulk
  pieces `σ(x)`, codimension-1 surface fragments `m(x, x')`, and pasted open cuts `U_r`
  constructed from a map `f : Bitstring L → Bitstring R`.

## Source correspondence

* `RHE_revised.tex` Section 1 (Eq. (1.3)): `weightedHammingDist`.
* `RHE_revised.tex` Section 2 (Eq. (2.6)): `IsBoundaryCollar`, `IsRelHomCut`,
  `relHomEntropy`, `relHomEntropy_compl`.
* `RHE_revised.tex` Section 3.2 (Eqs. (3.3)–(3.5)): `bulkPiece`, `surfaceFragment`.
* `RHE_revised.tex` Section 3.3 (Eqs. (3.9), (3.11)–(3.13)): `charBitstring`,
  `pastedOpenCut`, `isRelHomCut_pastedOpenCut`.

-/

public section

open MeasureTheory Set
open scoped ENNReal Manifold

namespace Papers.arxiv_2204_03192

/-! ### Bitstrings and Weighted Hamming Distance -/

/-- A binary string of length `n`, modelling `{0, 1}^n`. -/
@[nolint defsWithUnderscore]
abbrev Bitstring (n : ℕ) : Type := Fin n → Bool

/-- Conversion of a Boolean bit to `0` or `1` in `ℝ`. -/
@[nolint defsWithUnderscore]
def bitToReal (b : Bool) : ℝ :=
  if b then 1 else 0

lemma bitToReal_def (b : Bool) : bitToReal b = if b then 1 else 0 := by rfl

@[simp]
lemma bitToReal_true : bitToReal true = 1 := by rfl

@[simp]
lemma bitToReal_false : bitToReal false = 0 := by rfl

lemma abs_bitToReal_sub (a b : Bool) :
    |bitToReal a - bitToReal b| = if a = b then 0 else 1 := by
  cases a <;> cases b <;> norm_num [bitToReal_def]

/-- Boundary-region characteristic bitstring `x^{(i)}`, whose `l`-th bit tests `i ∈ I l`. -/
@[nolint defsWithUnderscore]
def charBitstring {n L : ℕ} (I : Fin L → Finset (Fin n)) (i : Fin n) : Bitstring L :=
  fun l ↦ decide (i ∈ I l)

lemma charBitstring_def {n L : ℕ} (I : Fin L → Finset (Fin n)) (i : Fin n) :
    charBitstring I i = fun l ↦ decide (i ∈ I l) := by rfl

@[simp]
lemma charBitstring_apply {n L : ℕ} (I : Fin L → Finset (Fin n)) (i : Fin n) (l : Fin L) :
    charBitstring I i l = decide (i ∈ I l) := by rfl

/-- Single-coordinate negation `x ⊕ e_l`, flipping coordinate `l` of `x`. -/
@[nolint defsWithUnderscore]
def flipBit {L : ℕ} (x : Bitstring L) (l : Fin L) : Bitstring L :=
  Function.update x l (!x l)

lemma flipBit_def {L : ℕ} (x : Bitstring L) (l : Fin L) :
    flipBit x l = Function.update x l (!x l) := by rfl

@[simp]
lemma flipBit_self {L : ℕ} (x : Bitstring L) (l : Fin L) :
    flipBit x l l = !x l := by
  simp [flipBit_def]

@[simp]
lemma flipBit_ne {L : ℕ} (x : Bitstring L) {l j : Fin L} (hj : j ≠ l) :
    flipBit x l j = x j := by
  simp [flipBit_def, hj]

lemma flipBit_flipBit {L : ℕ} (x : Bitstring L) (l : Fin L) :
    flipBit (flipBit x l) l = x := by
  ext j
  by_cases hj : j = l
  · subst hj; simp
  · simp [hj]

lemma flipBit_ne_self {L : ℕ} (x : Bitstring L) (l : Fin L) :
    flipBit x l ≠ x := by
  intro h
  have h0 := congrFun h l
  simp only [flipBit_self] at h0
  cases hx : x l <;> simp [hx] at h0

@[simp]
lemma hammingDist_flipBit {L : ℕ} (x : Bitstring L) (l : Fin L) :
    hammingDist x (flipBit x l) = 1 := by
  rw [hammingDist]
  have heq : Finset.univ.filter (fun i : Fin L ↦ x i ≠ flipBit x l i) = {l} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = l
    · subst hj
      cases hx : x j <;> simp [hx]
    · simp [hj]
  rw [heq, Finset.card_singleton]

/-- Weighted Hamming distance `d_ω(y, y') = ∑ i, ω_i |y_i - y'_i|` on `Bitstring m`. -/
@[nolint defsWithUnderscore]
def weightedHammingDist {m : ℕ} (ω : Fin m → ℝ) (y y' : Bitstring m) : ℝ :=
  ∑ i : Fin m, if y i = y' i then 0 else ω i

lemma weightedHammingDist_def {m : ℕ} (ω : Fin m → ℝ) (y y' : Bitstring m) :
    weightedHammingDist ω y y' = ∑ i : Fin m, if y i = y' i then 0 else ω i := by rfl

lemma weightedHammingDist_eq_sum_abs {m : ℕ} (ω : Fin m → ℝ) (y y' : Bitstring m) :
    weightedHammingDist ω y y' = ∑ i : Fin m, ω i * |bitToReal (y i) - bitToReal (y' i)| := by
  rw [weightedHammingDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_bitToReal_sub]
  split_ifs <;> ring

@[simp]
lemma weightedHammingDist_self {m : ℕ} (ω : Fin m → ℝ) (y : Bitstring m) :
    weightedHammingDist ω y y = 0 := by
  simp [weightedHammingDist_def]

lemma weightedHammingDist_comm {m : ℕ} (ω : Fin m → ℝ) (y y' : Bitstring m) :
    weightedHammingDist ω y y' = weightedHammingDist ω y' y := by
  simp only [weightedHammingDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : y i = y' i
  · simp [h]
  · simp [h, Ne.symm h]

lemma weightedHammingDist_nonneg {m : ℕ} {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (y y' : Bitstring m) : 0 ≤ weightedHammingDist ω y y' := by
  rw [weightedHammingDist_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hω i

lemma weightedHammingDist_triangle {m : ℕ} {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (x y z : Bitstring m) :
    weightedHammingDist ω x z ≤ weightedHammingDist ω x y + weightedHammingDist ω y z := by
  simp only [weightedHammingDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  cases x i <;> cases y i <;> cases z i <;> simp <;> linarith [hω i]

@[simp]
lemma weightedHammingDist_flipBit {m : ℕ} (ω : Fin m → ℝ) (x : Bitstring m) (l : Fin m) :
    weightedHammingDist ω x (flipBit x l) = ω l := by
  rw [weightedHammingDist_def, Finset.sum_eq_single l]
  · simp [flipBit_self, Bool.eq_not_self]
  · intro j _ hjl
    simp [hjl]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

lemma weightedHammingDist_one_eq_hammingDist {m : ℕ} (x y : Bitstring m) :
    weightedHammingDist (fun _ ↦ 1) x y = (hammingDist x y : ℝ) := by
  rw [weightedHammingDist_def, hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i
  · simp [h]
  · simp [h]

/-! ### Relative Homologous Bulk Manifolds, Collar Regions, and Cuts -/

section Topological

variable {M : Type*} [TopologicalSpace M]

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- An open bulk region `M'` inside a manifold with boundary `M`, equipped with disjoint
boundary subregions `A_i ⊆ ∂M` and open collar neighborhoods `W_i` enclosing `A_i`. -/
structure IsBoundaryCollar [ChartedSpace H M] {n : ℕ} (I_model : ModelWithCorners ℝ E H)
    (M' : Set M) (A W : Fin n → Set M) : Prop where
  isOpen_bulk : IsOpen M'
  bulk_interior : M' ⊆ {x : M | I_model.IsInteriorPoint x}
  boundary_sub : ∀ i, A i ⊆ I_model.boundary M
  isOpen_collar : ∀ i, IsOpen (W i)
  subset_collar : ∀ i, A i ⊆ W i
  boundary_subset_closure : ∀ i, A i ⊆ closure (W i ∩ M')
  pairwise_disjoint_collar : Pairwise (fun i j ↦ Disjoint (W i ∩ M') (W j ∩ M'))

end Collar

/-- An open bulk subregion `U ⊆ M'` representing a cut homologous to `A_S` relative to `R`,
containing the collar `W_i ∩ M'` for `i ∈ S` and disjoint from `W_i ∩ M'` for `i ∉ S`. -/
structure IsRelHomCut {n : ℕ} (M' : Set M) (W : Fin n → Set M)
    (S : Finset (Fin n)) (U : Set M) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ M'
  contains_collar : ∀ i ∈ S, W i ∩ M' ⊆ U
  disjoint_collar : ∀ i ∉ S, Disjoint (W i ∩ M') U

/-- Regularity inside `M'`: an open cut `U` has no codimension-`≥ 1` interior pinholes in `M'`. -/
@[nolint defsWithUnderscore]
def IsRegularIn (M' U : Set M) : Prop :=
  M' ∩ interior (closure U) ⊆ U

lemma isRegularIn_def (M' U : Set M) :
    IsRegularIn M' U ↔ M' ∩ interior (closure U) ⊆ U := by rfl

/-- Canonical open collar cut `⋃ i ∈ S, W i ∩ M'`, showing the cut family is always nonempty. -/
@[nolint defsWithUnderscore]
def trivialCut {n : ℕ} (M' : Set M) (W : Fin n → Set M) (S : Finset (Fin n)) : Set M :=
  ⋃ i ∈ S, W i ∩ M'

omit [TopologicalSpace M] in
lemma trivialCut_def {n : ℕ} (M' : Set M) (W : Fin n → Set M) (S : Finset (Fin n)) :
    trivialCut M' W S = ⋃ i ∈ S, W i ∩ M' := by rfl

lemma isRelHomCut_trivialCut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I_model : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {n : ℕ} {M' : Set M} {A W : Fin n → Set M} (hBC : IsBoundaryCollar I_model M' A W)
    (S : Finset (Fin n)) :
    IsRelHomCut M' W S (trivialCut M' W S) where
  isOpen := isOpen_biUnion fun i _ ↦ (hBC.isOpen_collar i).inter hBC.isOpen_bulk
  subset := iUnion₂_subset fun _ _ ↦ inter_subset_right
  contains_collar i hi := by
    intro p hp
    exact mem_biUnion hi hp
  disjoint_collar i hi := by
    rw [trivialCut_def, disjoint_iUnion₂_right]
    intro j hj
    exact hBC.pairwise_disjoint_collar (fun hij ↦ hi (hij ▸ hj))

/-- Complementary open cut `M' \ closure U` associated to an open cut `U`. -/
@[nolint defsWithUnderscore]
def complCut (M' U : Set M) : Set M :=
  M' \ closure U

lemma complCut_def (M' U : Set M) :
    complCut M' U = M' \ closure U := by rfl

lemma isOpen_complCut {M' : Set M} (hM' : IsOpen M') (U : Set M) :
    IsOpen (complCut M' U) :=
  hM'.sdiff isClosed_closure

lemma isRelHomCut_complCut {n : ℕ} {M' : Set M} (hM' : IsOpen M') {W : Fin n → Set M}
    (hW : ∀ i, IsOpen (W i)) {S : Finset (Fin n)} {U : Set M} (hU : IsRelHomCut M' W S U) :
    IsRelHomCut M' W (Finset.univ \ S) (complCut M' U) where
  isOpen := isOpen_complCut hM' U
  subset := sdiff_subset
  contains_collar i hi := by
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    have hWM_open : IsOpen (W i ∩ M') := IsOpen.inter (hW i) hM'
    have hdisj : Disjoint (W i ∩ M') (closure U) :=
      (hU.disjoint_collar i hiS).closure_right hWM_open
    exact fun x hx ↦ ⟨hx.2, hdisj.notMem_of_mem_left hx⟩
  disjoint_collar i hi := by
    have hiS : i ∈ S := by
      by_contra h
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩)
    rw [disjoint_iff_inter_eq_empty]
    ext x
    simp only [mem_inter_iff, complCut_def, mem_sdiff, mem_empty_iff_false, iff_false, not_and,
      not_not]
    intro hx _
    exact subset_closure (hU.contains_collar i hiS hx)

/-- The bulk frontier `M' ∩ frontier U` of a cut `U`, excluding parts lying on `∂M'`. -/
@[nolint defsWithUnderscore]
def interiorFrontier (M' U : Set M) : Set M :=
  M' ∩ frontier U

lemma interiorFrontier_def (M' U : Set M) :
    interiorFrontier M' U = M' ∩ frontier U := by rfl

@[simp]
lemma mem_interiorFrontier {M' U : Set M} {x : M} :
    x ∈ interiorFrontier M' U ↔ x ∈ M' ∧ x ∈ frontier U := by rfl

lemma interiorFrontier_complCut_subset {M' U : Set M} (hM' : IsOpen M') (hU : IsOpen U) :
    interiorFrontier M' (complCut M' U) ⊆ interiorFrontier M' U := by
  intro x ⟨hxM', hxfr⟩
  refine ⟨hxM', ?_⟩
  rw [hU.frontier_eq]
  refine ⟨?_, ?_⟩
  · have hnot : x ∉ complCut M' U := by
      have hc := hxfr.2
      rwa [(isOpen_complCut hM' U).interior_eq] at hc
    by_contra hxclU
    exact hnot ⟨hxM', hxclU⟩
  · intro hxU
    have hdisj : Disjoint U (complCut M' U) :=
      disjoint_iff_inter_eq_empty.mpr (by
        ext y
        simp only [mem_inter_iff, complCut_def, mem_sdiff, mem_empty_iff_false, iff_false, not_and,
          not_not]
        intro hy _
        exact subset_closure hy)
    have hcl : Disjoint U (closure (complCut M' U)) :=
      hdisj.closure_right hU
    exact hcl.notMem_of_mem_left hxU hxfr.1

/-! ### Bulk Pieces, Surface Fragments, and Pasted Open Cuts -/

/-- Open half-space piece associated to bit `b`: `U` if `b = true`, and `M' \ closure U`
if `b = false`. -/
@[nolint defsWithUnderscore]
def signedCut (M' U : Set M) (b : Bool) : Set M :=
  if b then U else M' \ closure U

lemma signedCut_def (M' U : Set M) (b : Bool) :
    signedCut M' U b = if b then U else M' \ closure U := by rfl

@[simp]
lemma signedCut_true (M' U : Set M) :
    signedCut M' U true = U := by rfl

@[simp]
lemma signedCut_false (M' U : Set M) :
    signedCut M' U false = M' \ closure U := by rfl

lemma isOpen_signedCut {M' U : Set M} (hM' : IsOpen M') (hU : IsOpen U) (b : Bool) :
    IsOpen (signedCut M' U b) := by
  cases b
  · exact hM'.sdiff isClosed_closure
  · exact hU

lemma signedCut_subset {M' U : Set M} (hU : U ⊆ M') (b : Bool) :
    signedCut M' U b ⊆ M' := by
  cases b
  · exact sdiff_subset
  · exact hU

lemma disjoint_signedCut_true_false (M' U : Set M) :
    Disjoint (signedCut M' U true) (signedCut M' U false) := by
  rw [disjoint_iff_inter_eq_empty]
  ext x
  simp only [signedCut_true, signedCut_false, mem_inter_iff, mem_sdiff, mem_empty_iff_false,
    iff_false, not_and, not_not]
  intro hx _
  exact subset_closure hx

lemma disjoint_signedCut_of_ne {M' U : Set M} {a b : Bool} (hab : a ≠ b) :
    Disjoint (signedCut M' U a) (signedCut M' U b) := by
  cases a <;> cases b
  · exact absurd rfl hab
  · exact (disjoint_signedCut_true_false M' U).symm
  · exact disjoint_signedCut_true_false M' U
  · exact absurd rfl hab

/-- Open bulk piece `σ(x) = M' ∩ ⋂ l, signedCut M' (σ l) (x l)` encoded by `x : Bitstring L`. -/
@[nolint defsWithUnderscore]
def bulkPiece {L : ℕ} (M' : Set M) (σ : Fin L → Set M) (x : Bitstring L) : Set M :=
  M' ∩ ⋂ l : Fin L, signedCut M' (σ l) (x l)

lemma bulkPiece_def {L : ℕ} (M' : Set M) (σ : Fin L → Set M) (x : Bitstring L) :
    bulkPiece M' σ x = M' ∩ ⋂ l : Fin L, signedCut M' (σ l) (x l) := by rfl

@[simp]
lemma mem_bulkPiece {L : ℕ} {M' : Set M} {σ : Fin L → Set M} {x : Bitstring L} {p : M} :
    p ∈ bulkPiece M' σ x ↔ p ∈ M' ∧ ∀ l : Fin L, p ∈ signedCut M' (σ l) (x l) := by
  simp [bulkPiece_def]

lemma isOpen_bulkPiece {L : ℕ} {M' : Set M} (hM' : IsOpen M') {σ : Fin L → Set M}
    (hσ : ∀ l, IsOpen (σ l)) (x : Bitstring L) :
    IsOpen (bulkPiece M' σ x) :=
  hM'.inter (isOpen_iInter_of_finite fun l ↦ isOpen_signedCut hM' (hσ l) (x l))

lemma bulkPiece_subset {L : ℕ} (M' : Set M) (σ : Fin L → Set M) (x : Bitstring L) :
    bulkPiece M' σ x ⊆ M' :=
  inter_subset_left

lemma bulkPiece_subset_signedCut {L : ℕ} (M' : Set M) (σ : Fin L → Set M)
    (x : Bitstring L) (l : Fin L) :
    bulkPiece M' σ x ⊆ signedCut M' (σ l) (x l) := by
  intro p hp
  exact (mem_bulkPiece.mp hp).2 l

lemma disjoint_bulkPiece_of_ne {L : ℕ} (M' : Set M) (σ : Fin L → Set M)
    {x x' : Bitstring L} (hne : x ≠ x') :
    Disjoint (bulkPiece M' σ x) (bulkPiece M' σ x') := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ x' l := by
    by_contra h
    push Not at h
    exact hne (funext h)
  exact (disjoint_signedCut_of_ne hl).mono
    (bulkPiece_subset_signedCut M' σ x l) (bulkPiece_subset_signedCut M' σ x' l)

lemma collar_subset_bulkPiece_charBitstring {n L : ℕ} {M' : Set M} (hM' : IsOpen M')
    {W : Fin n → Set M} (hW : ∀ i, IsOpen (W i)) {I : Fin L → Finset (Fin n)}
    {σ : Fin L → Set M} (hCut : ∀ l, IsRelHomCut M' W (I l) (σ l)) (i : Fin n) :
    W i ∩ M' ⊆ bulkPiece M' σ (charBitstring I i) := by
  intro p hp
  refine mem_bulkPiece.mpr ⟨hp.2, fun l ↦ ?_⟩
  by_cases hi : i ∈ I l
  · simp only [charBitstring_apply, decide_eq_true_eq.mpr hi, signedCut_true]
    exact (hCut l).contains_collar i hi hp
  · simp only [charBitstring_apply, decide_eq_false hi, signedCut_false]
    have hWM_open : IsOpen (W i ∩ M') := IsOpen.inter (hW i) hM'
    have hdisj : Disjoint (W i ∩ M') (closure (σ l)) :=
      ((hCut l).disjoint_collar i hi).closure_right hWM_open
    exact ⟨hp.2, hdisj.notMem_of_mem_left hp⟩

lemma disjoint_collar_closure_bulkPiece_of_ne {n L : ℕ} {M' : Set M} (hM' : IsOpen M')
    {W : Fin n → Set M} (hW : ∀ i, IsOpen (W i)) {I : Fin L → Finset (Fin n)}
    {σ : Fin L → Set M} (hCut : ∀ l, IsRelHomCut M' W (I l) (σ l))
    {i : Fin n} {x' : Bitstring L} (hne : x' ≠ charBitstring I i) :
    Disjoint (W i ∩ M') (closure (bulkPiece M' σ x')) := by
  have hWM_open : IsOpen (W i ∩ M') := IsOpen.inter (hW i) hM'
  exact ((disjoint_bulkPiece_of_ne M' σ hne).symm.mono_left
    (collar_subset_bulkPiece_charBitstring hM' hW hCut i)).closure_right hWM_open

private lemma exists_open_refined_split :
    ∀ (k : ℕ) (U₀ : Set M) (_ : IsOpen U₀) (_ : U₀.Nonempty)
      (σ : Fin k → Set M) (_ : ∀ j, IsOpen (σ j)),
      ∃ U₁ : Set M, IsOpen U₁ ∧ U₁.Nonempty ∧ U₁ ⊆ U₀ ∧
        ∀ j : Fin k, U₁ ⊆ σ j ∨ Disjoint U₁ (closure (σ j))
  | 0, U₀, hU₀_open, hU₀_ne, _, _ =>
    ⟨U₀, hU₀_open, hU₀_ne, Subset.rfl, fun j ↦ Fin.elim0 j⟩
  | k + 1, U₀, hU₀_open, hU₀_ne, σ, hσ => by
    obtain ⟨U₁, hU₁_open, hU₁_ne, hU₁_sub, hU₁_prop⟩ :=
      exists_open_refined_split k U₀ hU₀_open hU₀_ne (fun j ↦ σ j.castSucc)
        (fun j ↦ hσ j.castSucc)
    by_cases hne : (U₁ ∩ σ (Fin.last k)).Nonempty
    · refine ⟨U₁ ∩ σ (Fin.last k), IsOpen.inter hU₁_open (hσ (Fin.last k)), hne,
        inter_subset_left.trans hU₁_sub, fun j ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact Or.inl inter_subset_right
      · rcases hU₁_prop i with hsub | hdisj
        · exact Or.inl (inter_subset_left.trans hsub)
        · exact Or.inr (hdisj.mono_left inter_subset_left)
    · rw [not_nonempty_iff_eq_empty] at hne
      have hdisj_last : Disjoint U₁ (closure (σ (Fin.last k))) :=
        (disjoint_iff_inter_eq_empty.mpr hne).closure_right hU₁_open
      refine ⟨U₁, hU₁_open, hU₁_ne, hU₁_sub, fun j ↦ ?_⟩
      exact Fin.lastCases (Or.inr hdisj_last) hU₁_prop j

lemma bulkPiece_closure_cover {L : ℕ} {M' : Set M} (hM' : IsOpen M')
    {σ : Fin L → Set M} (hσ : ∀ l, IsOpen (σ l)) :
    M' ⊆ ⋃ x : Bitstring L, closure (bulkPiece M' σ x) := by
  intro p hpM'
  have hcl : p ∈ closure (⋃ x : Bitstring L, bulkPiece M' σ x) := by
    rw [mem_closure_iff]
    intro V hV_open hpV
    obtain ⟨U₁, -, ⟨q, hqU₁⟩, hU₁_sub, hsplit⟩ :=
      exists_open_refined_split L (V ∩ M') (IsOpen.inter hV_open hM') ⟨p, hpV, hpM'⟩ σ hσ
    classical
    let x : Bitstring L := fun l ↦ decide (U₁ ⊆ σ l)
    refine ⟨q, (hU₁_sub hqU₁).1, mem_iUnion.mpr ⟨x, mem_bulkPiece.mpr ?_⟩⟩
    refine ⟨(hU₁_sub hqU₁).2, fun l ↦ ?_⟩
    by_cases hx : U₁ ⊆ σ l
    · simp only [x, decide_eq_true_eq.mpr hx, signedCut_true]
      exact hx hqU₁
    · simp only [x, decide_eq_false hx, signedCut_false]
      have hdisj : Disjoint U₁ (closure (σ l)) := (hsplit l).resolve_left hx
      exact ⟨(hU₁_sub hqU₁).2, hdisj.notMem_of_mem_left hqU₁⟩
  rw [closure_iUnion_of_finite] at hcl
  exact hcl

/-- Codimension-1 surface fragment `m(x, x') = M' ∩ closure (σ(x)) ∩ closure (σ(x'))`. -/
@[nolint defsWithUnderscore]
def surfaceFragment {L : ℕ} (M' : Set M) (σ : Fin L → Set M) (x x' : Bitstring L) : Set M :=
  M' ∩ closure (bulkPiece M' σ x) ∩ closure (bulkPiece M' σ x')

lemma surfaceFragment_def {L : ℕ} (M' : Set M) (σ : Fin L → Set M) (x x' : Bitstring L) :
    surfaceFragment M' σ x x' =
      M' ∩ closure (bulkPiece M' σ x) ∩ closure (bulkPiece M' σ x') := by rfl

@[simp]
lemma mem_surfaceFragment {L : ℕ} {M' : Set M} {σ : Fin L → Set M} {x x' : Bitstring L} {p : M} :
    p ∈ surfaceFragment M' σ x x' ↔
      p ∈ M' ∧ p ∈ closure (bulkPiece M' σ x) ∧ p ∈ closure (bulkPiece M' σ x') := by
  simp [surfaceFragment_def, and_assoc]

lemma surfaceFragment_comm {L : ℕ} (M' : Set M) (σ : Fin L → Set M) (x x' : Bitstring L) :
    surfaceFragment M' σ x x' = surfaceFragment M' σ x' x := by
  ext p
  simp [and_comm]

lemma surfaceFragment_subset_bulk {L : ℕ} (M' : Set M) (σ : Fin L → Set M)
    (x x' : Bitstring L) :
    surfaceFragment M' σ x x' ⊆ M' := by
  intro p hp
  exact (mem_surfaceFragment.mp hp).1

lemma surfaceFragment_subset_interiorFrontier {L : ℕ} {M' : Set M}
    {σ : Fin L → Set M} (hσ : ∀ l, IsOpen (σ l)) {x x' : Bitstring L} {l : Fin L}
    (hdiff : x l ≠ x' l) :
    surfaceFragment M' σ x x' ⊆ interiorFrontier M' (σ l) := by
  have helper : ∀ a b : Bitstring L, a l = true → b l = false →
      surfaceFragment M' σ a b ⊆ interiorFrontier M' (σ l) := by
    intro a b ha hb p hp
    rcases mem_surfaceFragment.mp hp with ⟨hpM', hpa, hpb⟩
    refine ⟨hpM', ?_⟩
    rw [(hσ l).frontier_eq]
    have ha_sub : bulkPiece M' σ a ⊆ σ l := by
      simpa [ha] using bulkPiece_subset_signedCut M' σ a l
    have hb_sub : bulkPiece M' σ b ⊆ (σ l)ᶜ := by
      intro q hq hqσ
      have hq' := bulkPiece_subset_signedCut M' σ b l hq
      simp only [hb, signedCut_false, mem_sdiff] at hq'
      exact hq'.2 (subset_closure hqσ)
    have hcl_a : p ∈ closure (σ l) := closure_mono ha_sub hpa
    have hcl_b : p ∈ (σ l)ᶜ :=
      (isClosed_compl_iff.mpr (hσ l)).closure_subset_iff.mpr hb_sub hpb
    exact ⟨hcl_a, hcl_b⟩
  cases hx : x l <;> cases hx' : x' l
  · exact absurd (hx.trans hx'.symm) hdiff
  · rw [surfaceFragment_comm]
    exact helper x' x hx' hx
  · exact helper x x' hx hx'
  · exact absurd (hx.trans hx'.symm) hdiff

/-- Pasted open cut `U_r = M' \ ⋃_{f(x')_r = false} closure (σ(x'))` associated to a map
`f : Bitstring L → Bitstring R` and index `r : Fin R`. -/
@[nolint defsWithUnderscore]
def pastedOpenCut {L R : ℕ} (M' : Set M) (σ : Fin L → Set M)
    (f : Bitstring L → Bitstring R) (r : Fin R) : Set M :=
  M' \ ⋃ x' ∈ Finset.univ.filter (fun x' ↦ !f x' r), closure (bulkPiece M' σ x')

lemma pastedOpenCut_def {L R : ℕ} (M' : Set M) (σ : Fin L → Set M)
    (f : Bitstring L → Bitstring R) (r : Fin R) :
    pastedOpenCut M' σ f r =
      M' \ ⋃ x' ∈ Finset.univ.filter (fun x' ↦ !f x' r), closure (bulkPiece M' σ x') := by rfl

lemma isOpen_pastedOpenCut {L R : ℕ} {M' : Set M} (hM' : IsOpen M') (σ : Fin L → Set M)
    (f : Bitstring L → Bitstring R) (r : Fin R) :
    IsOpen (pastedOpenCut M' σ f r) := by
  rw [pastedOpenCut_def]
  exact hM'.sdiff (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure)

lemma pastedOpenCut_subset {L R : ℕ} (M' : Set M) (σ : Fin L → Set M)
    (f : Bitstring L → Bitstring R) (r : Fin R) :
    pastedOpenCut M' σ f r ⊆ M' := by
  rw [pastedOpenCut_def]
  exact sdiff_subset

/-- If `f(x^{(i)})_r = decide (i ∈ J r)` for all `i`, then `pastedOpenCut M' σ f r` is a valid
open RH cut for `J r`. -/
lemma isRelHomCut_pastedOpenCut {n L R : ℕ} {M' : Set M} (hM' : IsOpen M')
    {W : Fin n → Set M} (hW : ∀ i, IsOpen (W i)) {I : Fin L → Finset (Fin n)}
    {J : Fin R → Finset (Fin n)} {σ : Fin L → Set M} (hCut : ∀ l, IsRelHomCut M' W (I l) (σ l))
    {f : Bitstring L → Bitstring R} (hf : ∀ i r, f (charBitstring I i) r = decide (i ∈ J r))
    (r : Fin R) :
    IsRelHomCut M' W (J r) (pastedOpenCut M' σ f r) where
  isOpen := isOpen_pastedOpenCut hM' σ f r
  subset := pastedOpenCut_subset M' σ f r
  contains_collar i hi := by
    intro p hp
    refine ⟨hp.2, ?_⟩
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro x' hx'
    have hne : x' ≠ charBitstring I i := by
      intro heq
      rw [heq, hf i r, decide_eq_true_eq.mpr hi] at hx'
      simp at hx'
    exact (disjoint_collar_closure_bulkPiece_of_ne hM' hW hCut hne).notMem_of_mem_left hp
  disjoint_collar i hi := by
    rw [disjoint_iff_inter_eq_empty]
    ext p
    simp only [mem_inter_iff, pastedOpenCut_def, mem_sdiff, mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, mem_empty_iff_false, iff_false, not_and]
    intro hp _ hnot
    refine hnot (charBitstring I i) ?_
      (subset_closure (collar_subset_bulkPiece_charBitstring hM' hW hCut i hp))
    simp [hf i r, hi]

/-- Surface union `m'(J_r) = ⋃_{f(x)_r = true, f(x')_r = false} m(x, x')`. -/
@[nolint defsWithUnderscore]
def pastedSurface {L R : ℕ} (M' : Set M) (σ : Fin L → Set M)
    (f : Bitstring L → Bitstring R) (r : Fin R) : Set M :=
  ⋃ x ∈ Finset.univ.filter (fun x ↦ f x r),
    ⋃ x' ∈ Finset.univ.filter (fun x' ↦ !f x' r), surfaceFragment M' σ x x'

lemma pastedSurface_def {L R : ℕ} (M' : Set M) (σ : Fin L → Set M)
    (f : Bitstring L → Bitstring R) (r : Fin R) :
    pastedSurface M' σ f r =
      ⋃ x ∈ Finset.univ.filter (fun x ↦ f x r),
        ⋃ x' ∈ Finset.univ.filter (fun x' ↦ !f x' r), surfaceFragment M' σ x x' := by rfl

lemma interiorFrontier_pastedOpenCut_subset {L R : ℕ} {M' : Set M} (hM' : IsOpen M')
    {σ : Fin L → Set M} (hσ : ∀ l, IsOpen (σ l)) (f : Bitstring L → Bitstring R) (r : Fin R) :
    interiorFrontier M' (pastedOpenCut M' σ f r) ⊆ pastedSurface M' σ f r := by
  have hsub_pos : pastedOpenCut M' σ f r ⊆
      ⋃ x ∈ Finset.univ.filter (fun x ↦ f x r), closure (bulkPiece M' σ x) := by
    intro q ⟨hqM', hq_not⟩
    obtain ⟨x, hqx⟩ := mem_iUnion.mp (bulkPiece_closure_cover hM' hσ hqM')
    have hfx : f x r = true := by
      cases h : f x r
      · exfalso
        exact hq_not (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨by simp [h], hqx⟩⟩)
      · rfl
    exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩) hqx
  have hcl_pos : closure (pastedOpenCut M' σ f r) ⊆
      ⋃ x ∈ Finset.univ.filter (fun x ↦ f x r), closure (bulkPiece M' σ x) :=
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).closure_subset_iff.mpr hsub_pos
  intro p ⟨hpM', hpfr⟩
  rw [(isOpen_pastedOpenCut hM' σ f r).frontier_eq] at hpfr
  rcases mem_iUnion₂.mp (hcl_pos hpfr.1) with ⟨x, hx, hpx⟩
  have hp_not_cut := hpfr.2
  simp only [pastedOpenCut_def, mem_sdiff, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, not_and, not_not] at hp_not_cut
  rcases hp_not_cut hpM' with ⟨x', hx', hpx'⟩
  refine mem_biUnion hx (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩) ?_)
  exact mem_surfaceFragment.mpr ⟨hpM', hpx, hpx'⟩

end Topological

/-! ### Hausdorff Area and Relative Homologous Entropy -/

section Measure

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

lemma measurableSet_interiorFrontier {M' : Set M} (hM' : IsOpen M') (U : Set M) :
    MeasurableSet (interiorFrontier M' U) :=
  hM'.measurableSet.inter measurableSet_frontier

lemma measurableSet_surfaceFragment {L : ℕ} {M' : Set M} (hM' : IsOpen M')
    (σ : Fin L → Set M) (x x' : Bitstring L) :
    MeasurableSet (surfaceFragment M' σ x x') :=
  (hM'.measurableSet.inter isClosed_closure.measurableSet).inter isClosed_closure.measurableSet

/-- Extended `d`-dimensional Hausdorff area `μH[d] s` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
noncomputable def eArea (d : ℝ) (s : Set M) : ℝ≥0∞ :=
  μH[d] s

lemma eArea_def (d : ℝ) (s : Set M) :
    eArea d s = μH[d] s := by rfl

lemma eArea_mono {d : ℝ} {s t : Set M} (h : s ⊆ t) :
    eArea d s ≤ eArea d t :=
  measure_mono h

lemma eArea_union_le (d : ℝ) (s t : Set M) :
    eArea d (s ∪ t) ≤ eArea d s + eArea d t :=
  measure_union_le s t

lemma eArea_iUnion_finset_le {ι : Type*} (d : ℝ) (I : Finset ι) (s : ι → Set M) :
    eArea d (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, eArea d (s i) :=
  measure_biUnion_finset_le I s

/-- Extended relative homologous entropy `S~_S` in `ℝ≥0∞`, defined as the infimum of
`μH[d] (interiorFrontier M' U)` over all open cuts `IsRelHomCut M' W S U`. -/
@[nolint defsWithUnderscore]
noncomputable def relHomEEntropy {n : ℕ} (M' : Set M) (W : Fin n → Set M) (d : ℝ)
    (S : Finset (Fin n)) : ℝ≥0∞ :=
  ⨅ (U : Set M) (_ : IsRelHomCut M' W S U), eArea d (interiorFrontier M' U)

lemma relHomEEntropy_def {n : ℕ} (M' : Set M) (W : Fin n → Set M) (d : ℝ)
    (S : Finset (Fin n)) :
    relHomEEntropy M' W d S =
      ⨅ (U : Set M) (_ : IsRelHomCut M' W S U), eArea d (interiorFrontier M' U) := by rfl

lemma relHomEEntropy_le {n : ℕ} {M' : Set M} {W : Fin n → Set M} {d : ℝ}
    {S : Finset (Fin n)} {U : Set M} (hU : IsRelHomCut M' W S U) :
    relHomEEntropy M' W d S ≤ eArea d (interiorFrontier M' U) := by
  rw [relHomEEntropy_def]
  exact iInf₂_le U hU

lemma le_relHomEEntropy {n : ℕ} {M' : Set M} {W : Fin n → Set M} {d : ℝ}
    {S : Finset (Fin n)} {c : ℝ≥0∞}
    (hc : ∀ U, IsRelHomCut M' W S U → c ≤ eArea d (interiorFrontier M' U)) :
    c ≤ relHomEEntropy M' W d S := by
  rw [relHomEEntropy_def]
  exact le_iInf₂ hc

/-- Complement symmetry of extended relative homologous entropy: `S~_([n] \ S) = S~_S`. -/
theorem relHomEEntropy_compl {n : ℕ} {M' : Set M} (hM' : IsOpen M') {W : Fin n → Set M}
    (hW : ∀ i, IsOpen (W i)) (d : ℝ) (S : Finset (Fin n)) :
    relHomEEntropy M' W d (Finset.univ \ S) = relHomEEntropy M' W d S := by
  refine le_antisymm ?_ ?_
  · refine le_relHomEEntropy fun U hU ↦ ?_
    have hUc : IsRelHomCut M' W (Finset.univ \ S) (complCut M' U) :=
      isRelHomCut_complCut hM' hW hU
    exact (relHomEEntropy_le hUc).trans
      (eArea_mono (interiorFrontier_complCut_subset hM' hU.isOpen))
  · refine le_relHomEEntropy fun U hU ↦ ?_
    have hUc : IsRelHomCut M' W (Finset.univ \ (Finset.univ \ S)) (complCut M' U) :=
      isRelHomCut_complCut hM' hW hU
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] at hUc
    exact (relHomEEntropy_le hUc).trans
      (eArea_mono (interiorFrontier_complCut_subset hM' hU.isOpen))

/-- Real-valued relative homologous entropy `S~_S = (relHomEEntropy M' W d S).toReal`. -/
@[nolint defsWithUnderscore]
noncomputable def relHomEntropy {n : ℕ} (M' : Set M) (W : Fin n → Set M) (d : ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (relHomEEntropy M' W d S).toReal

lemma relHomEntropy_def {n : ℕ} (M' : Set M) (W : Fin n → Set M) (d : ℝ)
    (S : Finset (Fin n)) :
    relHomEntropy M' W d S = (relHomEEntropy M' W d S).toReal := by rfl

lemma relHomEntropy_nonneg {n : ℕ} (M' : Set M) (W : Fin n → Set M) (d : ℝ)
    (S : Finset (Fin n)) : 0 ≤ relHomEntropy M' W d S :=
  ENNReal.toReal_nonneg

lemma relHomEntropy_le {n : ℕ} {M' : Set M} {W : Fin n → Set M} {d : ℝ}
    {S : Finset (Fin n)} {U : Set M} (hU : IsRelHomCut M' W S U)
    (hfin : eArea d (interiorFrontier M' U) ≠ ⊤) :
    relHomEntropy M' W d S ≤ (eArea d (interiorFrontier M' U)).toReal :=
  ENNReal.toReal_mono hfin (relHomEEntropy_le hU)

/-- Complement symmetry of real-valued relative homologous entropy: `S~_([n] \ S) = S~_S`. -/
theorem relHomEntropy_compl {n : ℕ} {M' : Set M} (hM' : IsOpen M') {W : Fin n → Set M}
    (hW : ∀ i, IsOpen (W i)) (d : ℝ) (S : Finset (Fin n)) :
    relHomEntropy M' W d (Finset.univ \ S) = relHomEntropy M' W d S := by
  simp only [relHomEntropy_def, relHomEEntropy_compl hM' hW d S]

end Measure

end Papers.arxiv_2204_03192

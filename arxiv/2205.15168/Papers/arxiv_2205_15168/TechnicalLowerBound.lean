module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and optimal reduction of scalar multiplications to generic tensors",
   arXiv:2205.15168, https://arxiv.org/abs/2205.15168, DOI: https://doi.org/10.1112/jlms.12963.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15168.TopLeftSlices
public import Papers.arxiv_2205_15168.SubspaceDecompDefs

/-!
# Technical Lower Bounds on Generic Subrank (Theorem 3.1 and Footnote 8)

Tail top-left slice projections, diagonal-plus-tail extensions into $X_r$, head and tail slice
spans for 3-tensors, the general-order and 3-tensor technical lower bounds (Theorem 3.1), the
`decompSet` corollary, and Footnote 8 from Section 3 of Harm Derksen, Visu Makam, and Jeroen
Zuiddam, *Subrank and optimal reduction of scalar multiplications to generic tensors*
(`main-arxiv.tex`, `arXiv:2205.15168`), formalized under standard
Lean axioms.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 3, Theorem 3.1 (`\label{thm:technical-lower-bound}`, lines 636–641, 781–796) and
  higher-order generalization (lines 880–881): `tailTopLeftSlices`, `extendWithDiagAndTail`,
  `headSliceSpan1`/`2`/`3`, `tailSliceSpan1`/`2`/`3`,
  `le_genericSubrank_of_isOpen_coordSlotSubmodule_iSup_eq_top`,
  `le_genericSubrank_of_mem_decompSet`, `technical_lower_bound`.
- Section 3, Footnote 8 (line 637): `le_genericSubrank_of_pow_le_sub`,
  `le_genericSubrank_of_sq_lt_sub_three`, `le_genericSubrank_of_forall_sq_lt_sub_three`.

## Formalization notes

None.
-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct AlgebraicGeometry

/-! ### Tail top-left slice projection and diagonal-plus-tail extension -/

/-- Linear projection extracting the tail top-left $r^{\iota \setminus \{i\}}$ slices
`r ≤ a < n i` along each mode `i` from a tensor in the tangent space $Y_r$. -/
noncomputable def tailTopLeftSlices (K : Type*) [CommSemiring K] {ι : Type*} [DecidableEq ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    subrankTangentSubmodule K n r hr →ₗ[K]
      (∀ i : ι, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i) where
  toFun T i a := topLeftCoordSlice r hr T.1 i ⟨r + a.1, by have := hr i; have := a.2; omega⟩
  map_add' _ _ := by ext i a z; simp [topLeftCoordSlice_apply]
  map_smul' _ _ := by ext i a z; simp [topLeftCoordSlice_apply]

theorem tailTopLeftSlices_def (K : Type*) [CommSemiring K] {ι : Type*} [DecidableEq ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) (T : subrankTangentSubmodule K n r hr) :
    tailTopLeftSlices K n r hr T =
      fun i a ↦ topLeftCoordSlice r hr T.1 i ⟨r + a.1, by have := hr i; have := a.2; omega⟩ := by
  rfl

@[simp, grind =] theorem tailTopLeftSlices_apply {K ι : Type*} [CommSemiring K] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i} (T : subrankTangentSubmodule K n r hr) (i : ι)
    (a : Fin (n i - r)) (z : ({i}ᶜ : Set ι) → Fin r) :
    tailTopLeftSlices K n r hr T i a z =
      topLeftCoordSlice r hr T.1 i ⟨r + a.1, by have := hr i; have := a.2; omega⟩ z := by rfl

/-- Extension of a tuple of tail slice frames `F` to an order-`ι` coordinate tensor with
`diagCoord K ι r` on `[r]^ι`, `F i` on `{y | r ≤ y i ∧ ∀ j ≠ i, y j < r}`, and `0` elsewhere. -/
noncomputable def extendWithDiagAndTail (K : Type*) [CommSemiring K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) (r : ℕ)
    (F : ∀ i, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i) : (∀ i, Fin (n i)) → K :=
  fun y ↦
    (if hy : ∀ j, (y j : ℕ) < r then diagCoord K ι r (fun j ↦ ⟨(y j : ℕ), hy j⟩) else 0) +
      ∑ i : ι, if hi : r ≤ (y i : ℕ) ∧ ∀ j : ({i}ᶜ : Set ι), (y j.1 : ℕ) < r then
        F i ⟨(y i : ℕ) - r, by have := (y i).2; omega⟩
          (fun j : ({i}ᶜ : Set ι) ↦ ⟨(y j.1 : ℕ), hi.2 j⟩)
      else 0

theorem extendWithDiagAndTail_def (K : Type*) [CommSemiring K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) (r : ℕ)
    (F : ∀ i, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i) :
    extendWithDiagAndTail K n r F = fun y ↦
      (if hy : ∀ j, (y j : ℕ) < r then diagCoord K ι r (fun j ↦ ⟨(y j : ℕ), hy j⟩) else 0) +
        ∑ i : ι, if hi : r ≤ (y i : ℕ) ∧ ∀ j : ({i}ᶜ : Set ι), (y j.1 : ℕ) < r then
          F i ⟨(y i : ℕ) - r, by have := (y i).2; omega⟩
            (fun j : ({i}ᶜ : Set ι) ↦ ⟨(y j.1 : ℕ), hi.2 j⟩)
        else 0 := by rfl

theorem extendWithDiagAndTail_apply {K ι : Type*} [CommSemiring K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (F : ∀ i, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i)
    (y : ∀ i, Fin (n i)) :
    extendWithDiagAndTail K n r F y =
      (if hy : ∀ j, (y j : ℕ) < r then diagCoord K ι r (fun j ↦ ⟨(y j : ℕ), hy j⟩) else 0) +
        ∑ i : ι, if hi : r ≤ (y i : ℕ) ∧ ∀ j : ({i}ᶜ : Set ι), (y j.1 : ℕ) < r then
          F i ⟨(y i : ℕ) - r, by have := (y i).2; omega⟩
            (fun j : ({i}ᶜ : Set ι) ↦ ⟨(y j.1 : ℕ), hi.2 j⟩)
        else 0 := by rfl

@[simp] theorem extendWithDiagAndTail_castLE {K ι : Type*} [CommSemiring K] [Fintype ι]
    [DecidableEq ι] {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (F : ∀ i, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i) (x : ι → Fin r) :
    extendWithDiagAndTail K n r F (fun i ↦ Fin.castLE (hr i) (x i)) = diagCoord K ι r x := by
  have hlt : ∀ j, ((Fin.castLE (hr j) (x j) : Fin (n j)) : ℕ) < r := fun j ↦ (x j).2
  rw [extendWithDiagAndTail_apply]
  split_ifs
  have hsum : (∑ i : ι, if hi : r ≤ ((Fin.castLE (hr i) (x i) : Fin (n i)) : ℕ) ∧
      ∀ j : ({i}ᶜ : Set ι), ((Fin.castLE (hr j.1) (x j.1) : Fin (n j.1)) : ℕ) < r then
        F i ⟨((Fin.castLE (hr i) (x i) : Fin (n i)) : ℕ) - r, by have := (x i).2; omega⟩
          (fun j : ({i}ᶜ : Set ι) ↦ ⟨((Fin.castLE (hr j.1) (x j.1) : Fin (n j.1)) : ℕ), hi.2 j⟩)
      else 0) = 0 := Finset.sum_eq_zero fun i _ ↦
    dite_eq_right_iff.mpr fun hi ↦ absurd hi.1 (Nat.not_le.mpr (x i).2)
  rw [hsum, add_zero]; rfl

theorem extendWithDiagAndTail_mem_subrankTangentSubmodule {K ι : Type*} [CommSemiring K]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (F : ∀ i, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i) :
    extendWithDiagAndTail K n r F ∈ subrankTangentSubmodule K n r hr := by
  rw [mem_subrankTangentSubmodule_iff]; intro x hx
  rw [extendWithDiagAndTail_castLE hr F x, diagCoord_apply]
  exact ite_eq_right_iff.mpr fun ⟨a, ha⟩ ↦
    (hx fun i j ↦ (congrFun ha i).trans (congrFun ha j).symm).elim

theorem extendWithDiagAndTail_mem_subrankSupportSpace {K ι : Type*} [Field K] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (F : ∀ i, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i) :
    extendWithDiagAndTail K n r F ∈ subrankSupportSpace K n r hr := by
  rw [mem_subrankSupportSpace_iff_mem_subrankTangentSubmodule]
  refine ⟨extendWithDiagAndTail_mem_subrankTangentSubmodule hr F, fun a ↦ ?_⟩
  rw [extendWithDiagAndTail_castLE hr F (fun _ ↦ a), diagCoord_apply,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨a, rfl⟩).elim]
  exact one_ne_zero

theorem extendWithDiagAndTail_mem_subrankSupportOpenSet {K ι : Type*} [Field K] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (F : ∀ i, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i) :
    (⟨extendWithDiagAndTail K n r F, extendWithDiagAndTail_mem_subrankTangentSubmodule hr F⟩ :
      subrankTangentSubmodule K n r hr) ∈ subrankSupportOpenSet K n r hr :=
  mem_subrankSupportOpenSet_iff.mpr (extendWithDiagAndTail_mem_subrankSupportSpace hr F)

@[simp] theorem tailTopLeftSlices_extendWithDiagAndTail {K ι : Type*} [CommSemiring K] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (F : ∀ i, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i) :
    tailTopLeftSlices K n r hr
      ⟨extendWithDiagAndTail K n r F, extendWithDiagAndTail_mem_subrankTangentSubmodule hr F⟩ =
      F := by
  ext i a z
  rw [tailTopLeftSlices_apply, topLeftCoordSlice_apply]
  change extendWithDiagAndTail K n r F _ = F i a z
  rw [extendWithDiagAndTail_apply]
  let y : ∀ j, Fin (n j) :=
    Function.subtypeNeLift i (fun j : ({i}ᶜ : Set ι) ↦ Fin.castLE (hr j.1) (z j))
      ⟨r + a.1, by have := hr i; have := a.2; omega⟩
  have hyi : (y i : ℕ) = r + a.1 := by simp [y, Function.subtypeNeLift_compl_self]
  have hyne : ∀ j : ({i}ᶜ : Set ι), (y j.1 : ℕ) < r := fun j ↦ by
    have hval : y j.1 = Fin.castLE (hr j.1) (z j) :=
      Function.subtypeNeLift_compl_of_ne _ _ _ _ j.2
    simp [hval]
  have hfirst : (if hy : ∀ j, (y j : ℕ) < r then
      diagCoord K ι r (fun j ↦ ⟨(y j : ℕ), hy j⟩) else 0) = 0 :=
    dite_eq_right_iff.mpr fun h ↦ by have := h i; omega
  change (if hy : ∀ j, (y j : ℕ) < r then
      diagCoord K ι r (fun j ↦ ⟨(y j : ℕ), hy j⟩) else 0) +
      ∑ k : ι, (if hk : r ≤ (y k : ℕ) ∧ ∀ j : ({k}ᶜ : Set ι), (y j.1 : ℕ) < r then
        F k ⟨(y k : ℕ) - r, by have := (y k).2; omega⟩
          (fun j : ({k}ᶜ : Set ι) ↦ ⟨(y j.1 : ℕ), hk.2 j⟩) else 0) = F i a z
  rw [hfirst, zero_add, Finset.sum_eq_single i]
  · have hi : r ≤ (y i : ℕ) ∧ ∀ j : ({i}ᶜ : Set ι), (y j.1 : ℕ) < r := ⟨by omega, hyne⟩
    split_ifs
    congr 1
    · ext; dsimp only; omega
    · ext j
      have hval : y j.1 = Fin.castLE (hr j.1) (z j) :=
        Function.subtypeNeLift_compl_of_ne _ _ _ _ j.2
      simp [hval]
  · intro k _ hki
    exact dite_eq_right_iff.mpr fun hk ↦ absurd hk.1 (Nat.not_le.mpr (hyne ⟨k, hki⟩))
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem span_range_tailTopLeftSlices_le_topLeftCoordSliceSpan {K ι : Type*} [CommSemiring K]
    [DecidableEq ι] {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i}
    (T : subrankTangentSubmodule K n r hr) (i : ι) :
    Submodule.span K (Set.range (tailTopLeftSlices K n r hr T i)) ≤
      topLeftCoordSliceSpan r hr T.1 i := by
  rw [topLeftCoordSliceSpan_def]
  exact Submodule.span_mono fun _ ⟨a, ha⟩ ↦
    ⟨⟨r + a.1, by have := hr i; have := a.2; omega⟩, ha⟩

/-! ### Head and tail top-left slice spans for 3-tensors -/

/-- Span $P_1 = \mathrm{span}(\widehat{L_1}, \dots, \widehat{L_r})$ of the first $r$ top-left
first-mode slices of a 3-tensor $T$. -/
def headSliceSpan1 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin r) (Fin r) K) :=
  Submodule.span K (Set.range fun a : Fin r ↦ topLeftSlice1 r hr T (Fin.castLE (hr 0) a))
/-- Span $P_2 = \mathrm{span}(\widehat{M_1}, \dots, \widehat{M_r})$ of the first $r$ top-left
second-mode slices of a 3-tensor $T$. -/
def headSliceSpan2 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin r) (Fin r) K) :=
  Submodule.span K (Set.range fun b : Fin r ↦ topLeftSlice2 r hr T (Fin.castLE (hr 1) b))
/-- Span $P_3 = \mathrm{span}(\widehat{N_1}, \dots, \widehat{N_r})$ of the first $r$ top-left
third-mode slices of a 3-tensor $T$. -/
def headSliceSpan3 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin r) (Fin r) K) :=
  Submodule.span K (Set.range fun c : Fin r ↦ topLeftSlice3 r hr T (Fin.castLE (hr 2) c))

/-- Span $\mathcal{X}_1 = \mathrm{span}(\widehat{L_{r+1}}, \dots, \widehat{L_{n_1}})$ of the tail
top-left first-mode slices of a 3-tensor $T$. -/
def tailSliceSpan1 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin r) (Fin r) K) :=
  Submodule.span K (Set.range fun a : Fin (n 0 - r) ↦
    topLeftSlice1 r hr T ⟨r + a.1, by have := hr 0; have := a.2; omega⟩)
/-- Span $\mathcal{X}_2 = \mathrm{span}(\widehat{M_{r+1}}, \dots, \widehat{M_{n_2}})$ of the tail
top-left second-mode slices of a 3-tensor $T$. -/
def tailSliceSpan2 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin r) (Fin r) K) :=
  Submodule.span K (Set.range fun b : Fin (n 1 - r) ↦
    topLeftSlice2 r hr T ⟨r + b.1, by have := hr 1; have := b.2; omega⟩)
/-- Span $\mathcal{X}_3 = \mathrm{span}(\widehat{N_{r+1}}, \dots, \widehat{N_{n_3}})$ of the tail
top-left third-mode slices of a 3-tensor $T$. -/
def tailSliceSpan3 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin r) (Fin r) K) :=
  Submodule.span K (Set.range fun c : Fin (n 2 - r) ↦
    topLeftSlice3 r hr T ⟨r + c.1, by have := hr 2; have := c.2; omega⟩)

theorem headSliceSpan1_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : headSliceSpan1 r hr T =
      Submodule.span K (Set.range fun a : Fin r ↦ topLeftSlice1 r hr T (Fin.castLE (hr 0) a)) := by
  rfl
theorem headSliceSpan2_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : headSliceSpan2 r hr T =
      Submodule.span K (Set.range fun b : Fin r ↦ topLeftSlice2 r hr T (Fin.castLE (hr 1) b)) := by
  rfl
theorem headSliceSpan3_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : headSliceSpan3 r hr T =
      Submodule.span K (Set.range fun c : Fin r ↦ topLeftSlice3 r hr T (Fin.castLE (hr 2) c)) := by
  rfl
theorem tailSliceSpan1_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : tailSliceSpan1 r hr T =
      Submodule.span K (Set.range fun a : Fin (n 0 - r) ↦
        topLeftSlice1 r hr T ⟨r + a.1, by have := hr 0; have := a.2; omega⟩) := by rfl
theorem tailSliceSpan2_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : tailSliceSpan2 r hr T =
      Submodule.span K (Set.range fun b : Fin (n 1 - r) ↦
        topLeftSlice2 r hr T ⟨r + b.1, by have := hr 1; have := b.2; omega⟩) := by rfl
theorem tailSliceSpan3_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : tailSliceSpan3 r hr T =
      Submodule.span K (Set.range fun c : Fin (n 2 - r) ↦
        topLeftSlice3 r hr T ⟨r + c.1, by have := hr 2; have := c.2; omega⟩) := by rfl

private lemma span_range_eq_tail_sup_head {K M : Type*} [CommSemiring K] [AddCommMonoid M]
    [Module K M] {m r : ℕ} (hr : r ≤ m) (f : Fin m → M) :
    Submodule.span K (Set.range f) =
      Submodule.span K (Set.range fun a : Fin (m - r) ↦ f ⟨r + a.1, by have := a.2; omega⟩) ⊔
        Submodule.span K (Set.range fun a : Fin r ↦ f (Fin.castLE hr a)) := by
  rw [← Submodule.span_union]; congr 1; ext v; simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨x, rfl⟩; by_cases hx : (x : ℕ) < r
    · exact Or.inr ⟨⟨x.1, hx⟩, rfl⟩
    · refine Or.inl ⟨⟨x.1 - r, by have := x.2; omega⟩, ?_⟩; congr 1; ext; dsimp only; omega
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact ⟨_, rfl⟩

theorem topLeftSliceSpan1_eq_sup {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    topLeftSliceSpan1 r hr T = tailSliceSpan1 r hr T ⊔ headSliceSpan1 r hr T := by
  rw [topLeftSliceSpan1_def, tailSliceSpan1_def, headSliceSpan1_def]
  exact span_range_eq_tail_sup_head (hr 0) (topLeftSlice1 r hr T)
theorem topLeftSliceSpan2_eq_sup {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    topLeftSliceSpan2 r hr T = tailSliceSpan2 r hr T ⊔ headSliceSpan2 r hr T := by
  rw [topLeftSliceSpan2_def, tailSliceSpan2_def, headSliceSpan2_def]
  exact span_range_eq_tail_sup_head (hr 1) (topLeftSlice2 r hr T)
theorem topLeftSliceSpan3_eq_sup {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    topLeftSliceSpan3 r hr T = tailSliceSpan3 r hr T ⊔ headSliceSpan3 r hr T := by
  rw [topLeftSliceSpan3_def, tailSliceSpan3_def, headSliceSpan3_def]
  exact span_range_eq_tail_sup_head (hr 2) (topLeftSlice3 r hr T)

theorem matSlotSubmodule1_sup {K : Type*} [CommSemiring K] (n : Fin 3 → ℕ)
    (W₁ W₂ : Submodule K (Matrix (Fin (n 1)) (Fin (n 2)) K)) :
    matSlotSubmodule1 n (W₁ ⊔ W₂) = matSlotSubmodule1 n W₁ ⊔ matSlotSubmodule1 n W₂ := by
  rw [matSlotSubmodule1_eq_coordSlotSubmodule, matSlotSubmodule1_eq_coordSlotSubmodule,
    matSlotSubmodule1_eq_coordSlotSubmodule, Submodule.map_sup, coordSlotSubmodule_sup]
theorem matSlotSubmodule2_sup {K : Type*} [CommSemiring K] (n : Fin 3 → ℕ)
    (W₁ W₂ : Submodule K (Matrix (Fin (n 0)) (Fin (n 2)) K)) :
    matSlotSubmodule2 n (W₁ ⊔ W₂) = matSlotSubmodule2 n W₁ ⊔ matSlotSubmodule2 n W₂ := by
  rw [matSlotSubmodule2_eq_coordSlotSubmodule, matSlotSubmodule2_eq_coordSlotSubmodule,
    matSlotSubmodule2_eq_coordSlotSubmodule, Submodule.map_sup, coordSlotSubmodule_sup]
theorem matSlotSubmodule3_sup {K : Type*} [CommSemiring K] (n : Fin 3 → ℕ)
    (W₁ W₂ : Submodule K (Matrix (Fin (n 0)) (Fin (n 1)) K)) :
    matSlotSubmodule3 n (W₁ ⊔ W₂) = matSlotSubmodule3 n W₁ ⊔ matSlotSubmodule3 n W₂ := by
  rw [matSlotSubmodule3_eq_coordSlotSubmodule, matSlotSubmodule3_eq_coordSlotSubmodule,
    matSlotSubmodule3_eq_coordSlotSubmodule, Submodule.map_sup, coordSlotSubmodule_sup]

/-! ### General-order technical lower bound, Theorem 3.1, and Footnote 8 -/

theorem embedTopLeftCoord_map_top_sup_subrankTangentSubmodule {K ι : Type*} [CommRing K]
    [Fintype ι] (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    (⊤ : Submodule K ((ι → Fin r) → K)).map (embedTopLeftCoord n r hr) ⊔
      subrankTangentSubmodule K n r hr = ⊤ := by
  rw [eq_top_iff]; intro S _
  have hsplit : S = embedTopLeftCoord n r hr (restrictTopLeftCoord n r hr S) +
      (S - embedTopLeftCoord n r hr (restrictTopLeftCoord n r hr S)) := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup ⟨restrictTopLeftCoord n r hr S, trivial, rfl⟩
    (sub_embedTopLeftCoord_restrict_mem_subrankTangentSubmodule n r hr S)

/-- Pulling back a nonempty Zariski-open Grassmannian tuple locus along `tailTopLeftSlices`
yields a nonempty Zariski-open subset of $X_r$. -/
theorem exists_isOpen_subrankSupport_tail_mem {K ι : Type*} [Field K] [Finite ι]
    [Nonempty ι] [DecidableEq ι] {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    {𝒢 : Set (∀ i : ι, Grassmannian K (n i - r) (coordHatSpace K (fun _ ↦ r) i))}
    (h𝒢 : @IsOpen _ (grassmannianTupleZariskiTopology K (fun i ↦ n i - r)
      (fun i ↦ coordHatSpace K (fun _ ↦ r) i)) 𝒢)
    (hne : 𝒢.Nonempty) :
    ∃ U : Set (subrankSupportOpenSet K n r hr),
      @IsOpen _ (@instTopologicalSpaceSubtype _ _ (Module.zariskiTopology K _)) U ∧ U.Nonempty ∧
      ∀ T ∈ U, ∃ hF : tailTopLeftSlices K n r hr T.1 ∈ fullRankFrameTupleSet K (fun i ↦ n i - r)
        (fun i ↦ coordHatSpace K (fun _ ↦ r) i),
        frameTupleSpan K (fun i ↦ n i - r) (fun i ↦ coordHatSpace K (fun _ ↦ r) i)
          ⟨tailTopLeftSlices K n r hr T.1, hF⟩ ∈ 𝒢 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : TopologicalSpace (subrankTangentSubmodule K n r hr) := Module.zariskiTopology K _
  let _ : TopologicalSpace (∀ i : ι, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i) :=
    Module.zariskiTopology K _
  have hO : IsOpen {F : ∀ i : ι, Fin (n i - r) → coordHatSpace K (fun _ ↦ r) i |
      ∃ hF : F ∈ fullRankFrameTupleSet K (fun i ↦ n i - r)
        (fun i ↦ coordHatSpace K (fun _ ↦ r) i),
      frameTupleSpan K (fun i ↦ n i - r) (fun i ↦ coordHatSpace K (fun _ ↦ r) i) ⟨F, hF⟩ ∈ 𝒢} :=
    isOpen_grassmannianTupleZariskiTopology_iff.mp h𝒢
  obtain ⟨W, hW⟩ := hne
  obtain ⟨F, rfl⟩ := frameTupleSpan_surjective K (fun i ↦ n i - r)
    (fun i ↦ coordHatSpace K (fun _ ↦ r) i) W
  refine ⟨Subtype.val ⁻¹' (tailTopLeftSlices K n r hr ⁻¹' _),
    (hO.preimage (LinearMap.continuous_zariski (tailTopLeftSlices K n r hr))).preimage
      continuous_subtype_val,
    ⟨⟨⟨extendWithDiagAndTail K n r F.1,
      extendWithDiagAndTail_mem_subrankTangentSubmodule hr F.1⟩,
      extendWithDiagAndTail_mem_subrankSupportOpenSet hr F.1⟩, ?_⟩, fun _ hT ↦ hT⟩
  have htail := tailTopLeftSlices_extendWithDiagAndTail hr F.1
  have hF' : tailTopLeftSlices K n r hr ⟨extendWithDiagAndTail K n r F.1,
      extendWithDiagAndTail_mem_subrankTangentSubmodule hr F.1⟩ ∈
      fullRankFrameTupleSet K (fun i ↦ n i - r) (fun i ↦ coordHatSpace K (fun _ ↦ r) i) :=
    htail.symm ▸ F.2
  refine ⟨hF', ?_⟩
  have hEq : (⟨tailTopLeftSlices K n r hr ⟨extendWithDiagAndTail K n r F.1,
      extendWithDiagAndTail_mem_subrankTangentSubmodule hr F.1⟩, hF'⟩ :
      FullRankFrameTuple K (fun i ↦ n i - r) (fun i ↦ coordHatSpace K (fun _ ↦ r) i)) = F :=
    Subtype.ext htail
  exact hEq.symm ▸ hW

/-- General-order technical lower bound (Section 3.1, lines 880–881): if a nonempty Zariski-open
set of Grassmannian tuples of dimensions `n i - r` in `coordHatSpace K (fun _ ↦ r) i` decomposes
`K^{r, ..., r}`, then `r ≤ genericSubrank K n`. -/
theorem le_genericSubrank_of_isOpen_coordSlotSubmodule_iSup_eq_top {K ι : Type*} [Field K]
    [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    {𝒢 : Set (∀ i : ι, Grassmannian K (n i - r) (coordHatSpace K (fun _ ↦ r) i))}
    (h𝒢 : @IsOpen _
      (grassmannianTupleZariskiTopology K (fun i ↦ n i - r)
        (fun i ↦ coordHatSpace K (fun _ ↦ r) i)) 𝒢)
    (hne : 𝒢.Nonempty)
    (hspan : ∀ W ∈ 𝒢, (⨆ i : ι, coordSlotSubmodule (fun _ ↦ r) i (W i).submodule) = ⊤) :
    r ≤ genericSubrank K n := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨U, hU_open, hU_ne, hU_mem⟩ := exists_isOpen_subrankSupport_tail_mem hr h𝒢 hne
  refine le_genericSubrank_of_isOpen_range_diffPsi_one_eq_top hι hr hU_open hU_ne fun T hT ↦ ?_
  obtain ⟨hF, hW⟩ := hU_mem T hT
  have hle_top :
      (⨆ i : ι, coordSlotSubmodule (fun _ ↦ r) i (topLeftCoordSliceSpan r hr T.1.1 i)) = ⊤ :=
    eq_top_iff.mpr <| (hspan _ hW) ▸ iSup_mono fun i ↦ coordSlotSubmodule_mono <| by
      rw [frameTupleSpan_submodule]
      exact span_range_tailTopLeftSlices_le_topLeftCoordSliceSpan T.1 i
  rw [range_diffPsi_one_eq_topLeft_sup, ← Submodule.map_iSup, hle_top,
    embedTopLeftCoord_map_top_sup_subrankTangentSubmodule]

/-- General-order technical lower bound from a single tuple of Grassmannian subspaces whose
slot-tensored sum fills `K^{r, ..., r}`. -/
theorem le_genericSubrank_of_exists_coordSlotSubmodule_iSup_eq_top {K ι : Type*} [Field K]
    [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (hW : ∃ W : ∀ i : ι, Grassmannian K (n i - r) (coordHatSpace K (fun _ ↦ r) i),
      (⨆ i : ι, coordSlotSubmodule (fun _ ↦ r) i (W i).submodule) = ⊤) :
    r ≤ genericSubrank K n := by
  have hiff := exists_isOpen_nonempty_coordSlotSubmodule_sup_eq_top_iff_exists (K := K)
    (fun _ : ι ↦ r) (fun i ↦ n i - r) ⊥
  simp only [sup_bot_eq] at hiff
  obtain ⟨𝒢, h𝒢, hne, hspan⟩ := hiff.mpr hW
  exact le_genericSubrank_of_isOpen_coordSlotSubmodule_iSup_eq_top hι hr h𝒢 hne hspan

/-- `decompSet` corollary of the general-order technical lower bound: membership of the matrix
with top row `r` and bottom row `n i - r` in `decompSet K k` (`k ≥ 2`) implies
`r ≤ genericSubrank K n`. -/
theorem le_genericSubrank_of_mem_decompSet {K : Type*} [Field K] [Infinite K] {k : ℕ}
    (hk : 2 ≤ k) {n : Fin k → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (hM : decompMat (fun _ : Fin k ↦ r) (fun i ↦ n i - r) ∈ decompSet K k) :
    r ≤ genericSubrank K n := by
  have h := mem_decompSet_iff_open_coordGrassmannian.mp hM
  rw [decompMat_zero, decompMat_one] at h
  obtain ⟨_, 𝒢, h𝒢, hne, hspan⟩ := h
  exact le_genericSubrank_of_isOpen_coordSlotSubmodule_iSup_eq_top
    (by simpa using hk : 2 ≤ Fintype.card (Fin k)) hr h𝒢 hne hspan

/-- Modewise linear equivalence identifying `Matrix (Fin r) (Fin r) K` with
`coordHatSpace K (fun _ : Fin 3 ↦ r) i` for each `i : Fin 3`. -/
def matHatEquiv3 (K : Type*) [CommSemiring K] (r : ℕ) :
    ∀ i : Fin 3, Matrix (Fin r) (Fin r) K ≃ₗ[K] coordHatSpace K (fun _ : Fin 3 ↦ r) i :=
  Fin.cases (matEquivCoordHat1 K (fun _ ↦ r))
    (Fin.cases (matEquivCoordHat2 K (fun _ ↦ r))
      (Fin.cases (matEquivCoordHat3 K (fun _ ↦ r)) finZeroElim))

theorem matHatEquiv3_zero (K : Type*) [CommSemiring K] (r : ℕ) :
    matHatEquiv3 K r 0 = matEquivCoordHat1 K (fun _ ↦ r) := by rfl
theorem matHatEquiv3_one (K : Type*) [CommSemiring K] (r : ℕ) :
    matHatEquiv3 K r 1 = matEquivCoordHat2 K (fun _ ↦ r) := by rfl
theorem matHatEquiv3_two (K : Type*) [CommSemiring K] (r : ℕ) :
    matHatEquiv3 K r 2 = matEquivCoordHat3 K (fun _ ↦ r) := by rfl

private lemma grassmannian_mapEquiv_symm_apply {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {k : ℕ} (e : V ≃ₗ[K] W)
    (U : Grassmannian K k V) :
    Grassmannian.mapEquiv e.symm (Grassmannian.mapEquiv e U) = U :=
  Grassmannian.ext <| by
    rw [Grassmannian.mapEquiv_submodule, Grassmannian.mapEquiv_submodule]
    ext v; simp

private lemma grassmannian_mapEquiv_apply_symm {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {k : ℕ} (e : V ≃ₗ[K] W)
    (U : Grassmannian K k W) :
    Grassmannian.mapEquiv e (Grassmannian.mapEquiv e.symm U) = U :=
  grassmannian_mapEquiv_symm_apply e.symm U

/-- Transporting a nonempty Zariski-open subset of 3-tensor matrix Grassmannians to coordinate
complementary-slice Grassmannians via `matHatEquiv3`. -/
theorem pullback_isOpen_matGrassmannian3 {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ}
    {𝒢 : Set (∀ i : Fin 3, Grassmannian K (n i - r) (Matrix (Fin r) (Fin r) K))}
    (h𝒢 : @IsOpen _ (grassmannianTupleZariskiTopology K (fun i ↦ n i - r)
      (fun _ ↦ Matrix (Fin r) (Fin r) K)) 𝒢)
    (hne : 𝒢.Nonempty) :
    @IsOpen _ (grassmannianTupleZariskiTopology K (fun i ↦ n i - r)
        (fun i ↦ coordHatSpace K (fun _ ↦ r) i))
        ((fun (W : ∀ i : Fin 3, Grassmannian K (n i - r) (coordHatSpace K (fun _ ↦ r) i)) i ↦
          Grassmannian.mapEquiv (matHatEquiv3 K r i).symm (W i)) ⁻¹' 𝒢) ∧
      ((fun (W : ∀ i : Fin 3, Grassmannian K (n i - r) (coordHatSpace K (fun _ ↦ r) i)) i ↦
          Grassmannian.mapEquiv (matHatEquiv3 K r i).symm (W i)) ⁻¹' 𝒢).Nonempty := by
  refine ⟨(isOpen_grassmannianTupleZariski_mapEquiv_iff
    (fun i ↦ (matHatEquiv3 K r i).symm)).mpr h𝒢, ?_⟩
  obtain ⟨X, hX⟩ := hne
  refine ⟨fun i ↦ Grassmannian.mapEquiv (matHatEquiv3 K r i) (X i), ?_⟩
  have hEq : (fun i ↦ Grassmannian.mapEquiv (matHatEquiv3 K r i).symm
      (Grassmannian.mapEquiv (matHatEquiv3 K r i) (X i))) = X :=
    funext fun i ↦ grassmannian_mapEquiv_symm_apply (matHatEquiv3 K r i) (X i)
  change (fun i ↦ Grassmannian.mapEquiv (matHatEquiv3 K r i).symm
    (Grassmannian.mapEquiv (matHatEquiv3 K r i) (X i))) ∈ 𝒢
  exact hEq.symm ▸ hX

private lemma iSup_coordSlot_mapEquiv_eq_matSlot {K : Type*} [Field K] (r : ℕ) (a : Fin 3 → ℕ)
    (X : ∀ i : Fin 3, Grassmannian K (a i) (Matrix (Fin r) (Fin r) K)) :
    (⨆ i : Fin 3, coordSlotSubmodule (fun _ : Fin 3 ↦ r) i
      (Grassmannian.mapEquiv (matHatEquiv3 K r i) (X i)).submodule) =
      matSlotSubmodule1 (fun _ ↦ r) (X 0).submodule ⊔
      matSlotSubmodule2 (fun _ ↦ r) (X 1).submodule ⊔
      matSlotSubmodule3 (fun _ ↦ r) (X 2).submodule := by
  have hiSup : ∀ f : Fin 3 → Submodule K ((Fin 3 → Fin r) → K),
      (⨆ i : Fin 3, f i) = f 0 ⊔ f 1 ⊔ f 2 := fun f ↦ le_antisymm
    (iSup_le fun i ↦ by fin_cases i <;> [exact le_sup_left.trans le_sup_left;
      exact le_sup_right.trans le_sup_left; exact le_sup_right])
    (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2))
  rw [hiSup, Grassmannian.mapEquiv_submodule, Grassmannian.mapEquiv_submodule,
    Grassmannian.mapEquiv_submodule, matHatEquiv3_zero, matHatEquiv3_one, matHatEquiv3_two,
    ← matSlotSubmodule1_eq_coordSlotSubmodule, ← matSlotSubmodule2_eq_coordSlotSubmodule,
    ← matSlotSubmodule3_eq_coordSlotSubmodule]

/-- **Theorem 3.1** (`\label{thm:technical-lower-bound}`): if for generic `(n i - r)`-dimensional
subspaces `X i ⊆ Mat_{r, r}` we have `X₁[1] + X₂[2] + X₃[3] = K^{r,r,r}`, then
`r ≤ genericSubrank K n`. -/
theorem technical_lower_bound {K : Type*} [Field K] [Infinite K] {n : Fin 3 → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i)
    {𝒢 : Set (∀ i : Fin 3, Grassmannian K (n i - r) (Matrix (Fin r) (Fin r) K))}
    (h𝒢 : @IsOpen _
      (grassmannianTupleZariskiTopology K (fun i ↦ n i - r)
        (fun _ ↦ Matrix (Fin r) (Fin r) K)) 𝒢)
    (hne : 𝒢.Nonempty)
    (hspan : ∀ X ∈ 𝒢,
      matSlotSubmodule1 (fun _ ↦ r) (X 0).submodule ⊔
      matSlotSubmodule2 (fun _ ↦ r) (X 1).submodule ⊔
      matSlotSubmodule3 (fun _ ↦ r) (X 2).submodule = ⊤) :
    r ≤ genericSubrank K n := by
  obtain ⟨h𝒢'_open, h𝒢'_ne⟩ := pullback_isOpen_matGrassmannian3 h𝒢 hne
  refine le_genericSubrank_of_isOpen_coordSlotSubmodule_iSup_eq_top (by decide) hr h𝒢'_open h𝒢'_ne
    fun W hW ↦ ?_
  have hWeq : W = fun i ↦ Grassmannian.mapEquiv (matHatEquiv3 K r i)
      (Grassmannian.mapEquiv (matHatEquiv3 K r i).symm (W i)) :=
    funext fun i ↦ (grassmannian_mapEquiv_apply_symm (matHatEquiv3 K r i) (W i)).symm
  rw [hWeq, iSup_coordSlot_mapEquiv_eq_matSlot]
  exact hspan (fun i ↦ Grassmannian.mapEquiv (matHatEquiv3 K r i).symm (W i)) hW

/-- General-order version of Footnote 8: if `r ≤ n i` for all `i` and
`r ^ (Fintype.card ι - 1) ≤ n i₀ - r` for some mode `i₀`, then `r ≤ genericSubrank K n`. -/
theorem le_genericSubrank_of_pow_le_sub {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (hpow : ∃ i₀ : ι, r ^ (Fintype.card ι - 1) ≤ n i₀ - r) :
    r ≤ genericSubrank K n := by
  classical
  obtain ⟨i₀, hi₀⟩ := hpow
  let m : ι → ℕ := Function.update (fun _ : ι ↦ r) i₀ (r + r ^ (Fintype.card ι - 1))
  have hm_le_n : ∀ i, m i ≤ n i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp only [m, Function.update_self]; have := hr i; omega
    · simp only [m, Function.update_of_ne hi]; exact hr i
  have hm_ge_r : ∀ i, r ≤ m i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp only [m, Function.update_self]; omega
    · simp only [m, Function.update_of_ne hi]; exact le_rfl
  have hfinrank : Module.finrank K (coordHatSpace K (fun _ : ι ↦ r) i₀) = m i₀ - r := by
    simp only [m, Function.update_self, Nat.add_sub_cancel_left]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_of_subtype (Finset.univ.erase i₀) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let W : ∀ i : ι, Grassmannian K (m i - r) (coordHatSpace K (fun _ ↦ r) i) := fun i ↦
    if hi : i = i₀ then hi ▸ Grassmannian.ofFinrankEq hfinrank
    else ⟨⊥, (Submodule.isGrassmannianSubspace_iff _ _).mpr
      ⟨inferInstance, by simp [m, Function.update_of_ne hi]⟩⟩
  have hWtop : (⨆ i : ι, coordSlotSubmodule (fun _ ↦ r) i (W i).submodule) = ⊤ := by
    rw [eq_top_iff]
    refine le_trans ?_ (le_iSup (fun i ↦ coordSlotSubmodule (fun _ ↦ r) i (W i).submodule) i₀)
    have hWi₀ : W i₀ = Grassmannian.ofFinrankEq hfinrank :=
      dite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    rw [hWi₀, Grassmannian.ofFinrankEq_submodule, coordSlotSubmodule_top]
  exact (le_genericSubrank_of_exists_coordSlotSubmodule_iSup_eq_top hι hm_ge_r ⟨W, hWtop⟩).trans
    (genericSubrank_mono_of_le hι hm_le_n)

/-- Footnote 8 (3-tensor single-mode form): if `r ≤ n i` for all `i` and `r ^ 2 < n i₀ - r` for
some mode `i₀`, then `r ≤ genericSubrank K n`. -/
theorem le_genericSubrank_of_sq_lt_sub_three {K : Type*} [Field K] [Infinite K] {n : Fin 3 → ℕ}
    {r : ℕ} (hr : ∀ i, r ≤ n i) (hgt : ∃ i₀ : Fin 3, r ^ 2 < n i₀ - r) :
    r ≤ genericSubrank K n :=
  le_genericSubrank_of_pow_le_sub (by decide) hr
    (let ⟨i₀, hi₀⟩ := hgt; ⟨i₀, by simpa using Nat.le_of_lt hi₀⟩)

/-- Footnote 8 (3-tensor all-modes form): if `r ≤ n i` and `r ^ 2 < n i - r` for all `i : Fin 3`,
then `r ≤ genericSubrank K n`. -/
theorem le_genericSubrank_of_forall_sq_lt_sub_three {K : Type*} [Field K] [Infinite K]
    {n : Fin 3 → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (hgt : ∀ i : Fin 3, r ^ 2 < n i - r) :
    r ≤ genericSubrank K n :=
  le_genericSubrank_of_sq_lt_sub_three hr ⟨0, hgt 0⟩

end Papers.arxiv_2205_15168

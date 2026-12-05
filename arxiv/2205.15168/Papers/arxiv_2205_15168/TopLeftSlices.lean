module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and optimal reduction of scalar multiplications to generic tensors",
   arXiv:2205.15168, https://arxiv.org/abs/2205.15168, DOI: https://doi.org/10.1112/jlms.12963.
   Original paper copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15168.DifferentialPsi

/-!
# Top-Left $r \times r$ Slices and Proposition 3.8

Top-left $r \times \dots \times r$ slice projections, zero-padded coordinate embeddings, and
Proposition 3.8 (`\label{prop:im-d}`) of Harm Derksen, Visu Makam, and Jeroen Zuiddam, *Subrank
and optimal reduction of scalar multiplications to generic tensors*
(`main-arxiv.tex`, `arXiv:2205.15168`), formalized under standard
Lean axioms.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 3.1, Proposition 3.8 (`\label{prop:im-d}`, lines 762–776):
  `topLeftSlice1`/`2`/`3`, `topLeftSliceSpan1`/`2`/`3`, `embedTopLeftCoord`,
  `restrictTopLeftCoord`, `restrictCoordHat`, `topLeftCoordSlice`, `topLeftCoordSliceSpan`,
  `range_diffPsi_one_eq_topLeft_sup`, `range_diffPsi3_one_eq_topLeft_sup`.

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct AlgebraicGeometry

/-- Top-left $r \times r$ submatrix $\widehat{L_i}$ of the first-mode slice $L_i$. -/
def topLeftSlice1 {K : Type*} {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) (i : Fin (n 0)) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun j k ↦ T (vec3Dep i (Fin.castLE (hr 1) j) (Fin.castLE (hr 2) k))
/-- Top-left $r \times r$ submatrix $\widehat{M_j}$ of the second-mode slice $M_j$. -/
def topLeftSlice2 {K : Type*} {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) (j : Fin (n 1)) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i k ↦ T (vec3Dep (Fin.castLE (hr 0) i) j (Fin.castLE (hr 2) k))
/-- Top-left $r \times r$ submatrix $\widehat{N_k}$ of the third-mode slice $N_k$. -/
def topLeftSlice3 {K : Type*} {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) (k : Fin (n 2)) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j ↦ T (vec3Dep (Fin.castLE (hr 0) i) (Fin.castLE (hr 1) j) k)
@[simp, grind =] theorem topLeftSlice1_apply {K : Type*} {n : Fin 3 → ℕ} (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) (i : Fin (n 0)) (j k : Fin r) :
    topLeftSlice1 r hr T i j k = T (vec3Dep i (Fin.castLE (hr 1) j) (Fin.castLE (hr 2) k)) := by
  rfl
@[simp, grind =] theorem topLeftSlice2_apply {K : Type*} {n : Fin 3 → ℕ} (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) (j : Fin (n 1)) (i k : Fin r) :
    topLeftSlice2 r hr T j i k = T (vec3Dep (Fin.castLE (hr 0) i) j (Fin.castLE (hr 2) k)) := by
  rfl
@[simp, grind =] theorem topLeftSlice3_apply {K : Type*} {n : Fin 3 → ℕ} (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) (k : Fin (n 2)) (i j : Fin r) :
    topLeftSlice3 r hr T k i j = T (vec3Dep (Fin.castLE (hr 0) i) (Fin.castLE (hr 1) j) k) := by
  rfl

/-- Span $\widehat{\mathcal{L}}$ of the top-left $r \times r$ first-mode slices. -/
def topLeftSliceSpan1 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin r) (Fin r) K) :=
  Submodule.span K (Set.range (topLeftSlice1 r hr T))
/-- Span $\widehat{\mathcal{M}}$ of the top-left $r \times r$ second-mode slices. -/
def topLeftSliceSpan2 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin r) (Fin r) K) :=
  Submodule.span K (Set.range (topLeftSlice2 r hr T))
/-- Span $\widehat{\mathcal{N}}$ of the top-left $r \times r$ third-mode slices. -/
def topLeftSliceSpan3 {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ) (hr : ∀ i, r ≤ n i)
    (T : (∀ i : Fin 3, Fin (n i)) → K) : Submodule K (Matrix (Fin r) (Fin r) K) :=
  Submodule.span K (Set.range (topLeftSlice3 r hr T))
theorem topLeftSliceSpan1_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    topLeftSliceSpan1 r hr T = Submodule.span K (Set.range (topLeftSlice1 r hr T)) := by rfl
theorem topLeftSliceSpan2_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    topLeftSliceSpan2 r hr T = Submodule.span K (Set.range (topLeftSlice2 r hr T)) := by rfl
theorem topLeftSliceSpan3_def {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    topLeftSliceSpan3 r hr T = Submodule.span K (Set.range (topLeftSlice3 r hr T)) := by rfl

/-- Zero-padding `K`-linear embedding of `((ι → Fin r) → K)` into the top-left $r^\iota$ block of
`((∀ i, Fin (n i)) → K)`. -/
def embedTopLeftCoord {K ι : Type*} [CommSemiring K] [Fintype ι] (n : ι → ℕ) (r : ℕ)
    (_hr : ∀ i, r ≤ n i) : ((ι → Fin r) → K) →ₗ[K] ((∀ i, Fin (n i)) → K) where
  toFun U y := if hy : ∀ i, (y i : ℕ) < r then U (fun i ↦ ⟨y i, hy i⟩) else 0
  map_add' _ _ := by ext y; by_cases hy : ∀ i, (y i : ℕ) < r <;> simp [hy]
  map_smul' _ _ := by ext y; by_cases hy : ∀ i, (y i : ℕ) < r <;> simp [hy]

/-- Restriction `K`-linear map projecting `((∀ i, Fin (n i)) → K)` onto its top-left $r^\iota$
subtensor `((ι → Fin r) → K)`. -/
def restrictTopLeftCoord {K ι : Type*} [CommSemiring K] (n : ι → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) : ((∀ i, Fin (n i)) → K) →ₗ[K] ((ι → Fin r) → K) where
  toFun S x := S (fun i ↦ Fin.castLE (hr i) (x i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem embedTopLeftCoord_apply {K ι : Type*} [CommSemiring K] [Fintype ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) (U : (ι → Fin r) → K) (y : ∀ i, Fin (n i)) :
    embedTopLeftCoord n r hr U y =
      if hy : ∀ i, (y i : ℕ) < r then U (fun i ↦ ⟨y i, hy i⟩) else 0 := by rfl
theorem embedTopLeftCoord_castLE {K ι : Type*} [CommSemiring K] [Fintype ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) (U : (ι → Fin r) → K) (x : ι → Fin r) :
    embedTopLeftCoord n r hr U (fun i ↦ Fin.castLE (hr i) (x i)) = U x := by
  simp [embedTopLeftCoord_apply]
@[simp, grind =] theorem restrictTopLeftCoord_apply {K ι : Type*} [CommSemiring K]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) (S : (∀ i, Fin (n i)) → K) (x : ι → Fin r) :
    restrictTopLeftCoord n r hr S x = S (fun i ↦ Fin.castLE (hr i) (x i)) := by rfl
@[simp] theorem restrictTopLeftCoord_embedTopLeftCoord {K ι : Type*} [CommSemiring K] [Fintype ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) (U : (ι → Fin r) → K) :
    restrictTopLeftCoord n r hr (embedTopLeftCoord n r hr U) = U := by ext x; simp

theorem sub_embedTopLeftCoord_restrict_mem_subrankTangentSubmodule {K ι : Type*} [CommRing K]
    [Fintype ι] (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) (S : (∀ i, Fin (n i)) → K) :
    S - embedTopLeftCoord n r hr (restrictTopLeftCoord n r hr S) ∈
      subrankTangentSubmodule K n r hr :=
  mem_subrankTangentSubmodule_iff.mpr fun _ _ ↦ by simp

/-- Projection from `coordHatSpace K n i` onto its top-left $r^{\iota \setminus \{i\}}$ block. -/
def restrictCoordHat {K ι : Type*} [CommSemiring K] (n : ι → ℕ) (r : ℕ) (hr : ∀ j, r ≤ n j)
    (i : ι) : coordHatSpace K n i →ₗ[K] coordHatSpace K (fun _ : ι ↦ r) i where
  toFun S z := S (fun j : ({i}ᶜ : Set ι) ↦ Fin.castLE (hr j.1) (z j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem restrictCoordHat_apply {K ι : Type*} [CommSemiring K] (n : ι → ℕ)
    (r : ℕ) (hr : ∀ j, r ≤ n j) (i : ι) (S : coordHatSpace K n i) (z : ({i}ᶜ : Set ι) → Fin r) :
    restrictCoordHat n r hr i S z = S (fun j : ({i}ᶜ : Set ι) ↦ Fin.castLE (hr j.1) (z j)) := by
  rfl

/-- Top-left $r^{\iota \setminus \{i\}}$ slice of an order-`ι` tensor `T` along mode `i`. -/
noncomputable def topLeftCoordSlice {K ι : Type*} [CommSemiring K] {n : ι → ℕ} (r : ℕ)
    (hr : ∀ j, r ≤ n j) (T : (∀ j, Fin (n j)) → K) (i : ι) (a : Fin (n i)) :
    coordHatSpace K (fun _ : ι ↦ r) i := restrictCoordHat n r hr i (coordSlice T i a)

/-- Span of the top-left slices of `T` along mode `i`. -/
noncomputable def topLeftCoordSliceSpan {K ι : Type*} [CommSemiring K] {n : ι → ℕ} (r : ℕ)
    (hr : ∀ j, r ≤ n j) (T : (∀ j, Fin (n j)) → K) (i : ι) :
    Submodule K (coordHatSpace K (fun _ : ι ↦ r) i) :=
  Submodule.span K (Set.range (topLeftCoordSlice r hr T i))

theorem topLeftCoordSlice_apply {K ι : Type*} [CommSemiring K] [DecidableEq ι] {n : ι → ℕ}
    (r : ℕ) (hr : ∀ j, r ≤ n j) (T : (∀ j, Fin (n j)) → K) (i : ι) (a : Fin (n i))
    (z : ({i}ᶜ : Set ι) → Fin r) :
    topLeftCoordSlice r hr T i a z =
      T (Function.subtypeNeLift i (fun j : ({i}ᶜ : Set ι) ↦ Fin.castLE (hr j.1) (z j)) a) :=
  coordSlice_apply T i a (fun j : ({i}ᶜ : Set ι) ↦ Fin.castLE (hr j.1) (z j))

theorem topLeftCoordSliceSpan_def {K ι : Type*} [CommSemiring K] {n : ι → ℕ} (r : ℕ)
    (hr : ∀ j, r ≤ n j) (T : (∀ j, Fin (n j)) → K) (i : ι) :
    topLeftCoordSliceSpan r hr T i =
      Submodule.span K (Set.range (topLeftCoordSlice r hr T i)) := by rfl

private lemma coordSlotSubmodule_sup_subrankTangentSubmodule_eq_topLeft {K ι : Type*}
    [CommRing K] [Fintype ι] (n : ι → ℕ) (r : ℕ) (hr : ∀ j, r ≤ n j)
    (T : (∀ j, Fin (n j)) → K) (i : ι) :
    coordSlotSubmodule n i (coordSliceSpan T i) ⊔ subrankTangentSubmodule K n r hr =
      (coordSlotSubmodule (fun _ : ι ↦ r) i (topLeftCoordSliceSpan r hr T i)).map
        (embedTopLeftCoord n r hr) ⊔ subrankTangentSubmodule K n r hr := by
  classical
  have hmap_span : (coordSliceSpan T i).map (restrictCoordHat n r hr i) =
      topLeftCoordSliceSpan r hr T i := by
    rw [coordSliceSpan_def, topLeftCoordSliceSpan_def, Submodule.map_span, ← Set.range_comp]; rfl
  refine le_antisymm (sup_le (fun S hS ↦ ?_) le_sup_right)
    (sup_le (Submodule.map_le_iff_le_comap.mpr fun U hU ↦ ?_) le_sup_right)
  · have hU : restrictTopLeftCoord n r hr S ∈
        coordSlotSubmodule (fun _ : ι ↦ r) i (topLeftCoordSliceSpan r hr T i) := by
      rw [mem_coordSlotSubmodule_iff_subtypeNeLift] at hS ⊢
      intro a; rw [← hmap_span]; refine ⟨_, hS (Fin.castLE (hr i) a), funext fun z ↦ ?_⟩
      simp only [restrictCoordHat_apply, restrictTopLeftCoord_apply]
      congr 1; ext j; by_cases hj : j = i <;> [subst hj; skip] <;>
        simp [*, Function.subtypeNeLift_compl_self, Function.subtypeNeLift_compl_of_ne]
    exact (sub_add_cancel S (embedTopLeftCoord n r hr (restrictTopLeftCoord n r hr S))).symm ▸
      add_comm (S - embedTopLeftCoord n r hr (restrictTopLeftCoord n r hr S)) _ ▸
      Submodule.add_mem_sup ⟨_, hU, rfl⟩
        (sub_embedTopLeftCoord_restrict_mem_subrankTangentSubmodule n r hr S)
  · rw [mem_coordSlotSubmodule_iff_subtypeNeLift] at hU
    choose c hc using fun a : Fin r ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hU a)
    let S' : (∀ j, Fin (n j)) → K := fun y ↦ if hy : (y i : ℕ) < r then
      ∑ t : Fin (n i), c ⟨y i, hy⟩ t * T (Function.update y i t) else 0
    have hS'_mem : S' ∈ coordSlotSubmodule n i (coordSliceSpan T i) := by
      rw [mem_coordSlotSubmodule_iff_subtypeNeLift]; intro a; by_cases ha : (a : ℕ) < r
      · rw [coordSliceSpan_def, Submodule.mem_span_range_iff_exists_fun]
        refine ⟨c ⟨a, ha⟩, funext fun w ↦ ?_⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordSlice_apply, S',
          Function.subtypeNeLift_compl_self, ha, ↓reduceDIte]
        refine Finset.sum_congr rfl fun t _ ↦ congrArg (c ⟨a, ha⟩ t * T ·) (funext fun j ↦ ?_)
        by_cases hj : j = i <;> [subst hj; skip] <;> simp [*, Function.subtypeNeLift_compl_self,
          Function.subtypeNeLift_compl_of_ne]
      · have hzero : (fun w : ∀ j : ({i}ᶜ : Set ι), Fin (n j) ↦
            S' (Function.subtypeNeLift i w a)) = 0 := by
          ext w; simp [S', Function.subtypeNeLift_compl_self, ha]
        rw [hzero]; exact zero_mem _
    have hdiff : embedTopLeftCoord n r hr U - S' ∈ subrankTangentSubmodule K n r hr := by
      rw [mem_subrankTangentSubmodule_iff]
      intro x _; have hx := congrFun (hc (x i)) (fun j : ({i}ᶜ : Set ι) ↦ x j.1)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, topLeftCoordSlice_apply,
        Function.subtypeNeLift_restriction_eq_update, Function.update_eq_self] at hx
      have heq_sum : (∑ t : Fin (n i), c (x i) t *
          T (Function.update (fun j ↦ Fin.castLE (hr j) (x j)) i t)) = U x := by
        rw [← hx]; refine Finset.sum_congr rfl fun t _ ↦ congrArg (c (x i) t * T ·)
          (funext fun j ↦ ?_)
        by_cases hj : j = i <;> [subst hj; skip] <;> simp [*, Function.subtypeNeLift_compl_self,
          Function.subtypeNeLift_compl_of_ne]
      simp [S', heq_sum]
    have hsum : embedTopLeftCoord n r hr U = S' + (embedTopLeftCoord n r hr U - S') := by abel
    rw [Submodule.mem_comap, hsum]; exact Submodule.add_mem_sup hS'_mem hdiff

/-- General-order top-left slice decomposition of $\mathrm{im}((d\psi_r)_{(1, T)})$. -/
theorem range_diffPsi_one_eq_topLeft_sup {K ι : Type*} [Field K] [Fintype ι]
    (n : ι → ℕ) (r : ℕ) (hr : ∀ j, r ≤ n j) (T : (∀ j, Fin (n j)) → K) :
    LinearMap.range (diffPsi K n r hr 1 T) =
      (⨆ i : ι, (coordSlotSubmodule (fun _ : ι ↦ r) i (topLeftCoordSliceSpan r hr T i)).map
        (embedTopLeftCoord n r hr)) ⊔ subrankTangentSubmodule K n r hr := by
  rw [range_diffPsi_one_eq_sup]
  refine le_antisymm
    (sup_le (iSup_le fun i ↦ (le_sup_left.trans_eq
      (coordSlotSubmodule_sup_subrankTangentSubmodule_eq_topLeft n r hr T i)).trans
      (sup_le (le_iSup (fun j ↦ (coordSlotSubmodule _ j _).map _) i |>.trans le_sup_left)
        le_sup_right)) le_sup_right)
    (sup_le (iSup_le fun i ↦ (le_sup_left.trans_eq
      (coordSlotSubmodule_sup_subrankTangentSubmodule_eq_topLeft n r hr T i).symm).trans
      (sup_le (le_iSup (fun j ↦ coordSlotSubmodule n j _) i |>.trans le_sup_left)
        le_sup_right)) le_sup_right)

private lemma coordSlot_topLeft_eq_matSlot {K : Type*} [CommSemiring K] {n : Fin 3 → ℕ} (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) {idx : Fin 3}
    {M : Type*} [AddCommMonoid M] [Module K M] (e : M ≃ₗ[K] coordHatSpace K (fun _ ↦ r) idx)
    (f : Fin (n idx) → M)
    (hf : ∀ a (z : ({idx}ᶜ : Set (Fin 3)) → Fin r),
      T (Function.subtypeNeLift idx (fun j : ({idx}ᶜ : Set (Fin 3)) ↦
        Fin.castLE (hr j.1) (z j)) a) = e (f a) z) :
    coordSlotSubmodule (fun _ : Fin 3 ↦ r) idx (topLeftCoordSliceSpan r hr T idx) =
      coordSlotSubmodule (fun _ : Fin 3 ↦ r) idx
        ((Submodule.span K (Set.range f)).map e.toLinearMap) := by
  congr 1; rw [topLeftCoordSliceSpan_def, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span K) (congrArg Set.range (funext fun a ↦ funext fun z ↦
    (topLeftCoordSlice_apply r hr T idx a z).trans (hf a z)))

/-- Top-left $r \times r$ slice decomposition
$\mathrm{im}(d) = \widehat{\mathcal{L}}[1] + \widehat{\mathcal{M}}[2] + \widehat{\mathcal{N}}[3] +
Y_r$ for $3$-tensors. -/
theorem range_diffPsi3_one_eq_topLeft_sup {K : Type*} [Field K] (n : Fin 3 → ℕ) (r : ℕ)
    (hr : ∀ i, r ≤ n i) (T : (∀ i : Fin 3, Fin (n i)) → K) :
    LinearMap.range (diffPsi3 K n r hr 1 1 1 T) =
      (matSlotSubmodule1 (fun _ ↦ r) (topLeftSliceSpan1 r hr T)).map (embedTopLeftCoord n r hr) ⊔
      (matSlotSubmodule2 (fun _ ↦ r) (topLeftSliceSpan2 r hr T)).map (embedTopLeftCoord n r hr) ⊔
      (matSlotSubmodule3 (fun _ ↦ r) (topLeftSliceSpan3 r hr T)).map (embedTopLeftCoord n r hr) ⊔
      subrankTangentSubmodule K n r hr := by
  rw [range_diffPsi3_eq_range_diffPsi, vec3Fam_one_eq_one, range_diffPsi_one_eq_topLeft_sup]
  have h0 : coordSlotSubmodule (fun _ : Fin 3 ↦ r) 0 (topLeftCoordSliceSpan r hr T 0) =
      matSlotSubmodule1 (fun _ ↦ r) (topLeftSliceSpan1 r hr T) := by
    rw [matSlotSubmodule1_eq_coordSlotSubmodule, topLeftSliceSpan1_def]
    refine coordSlot_topLeft_eq_matSlot r hr T (matEquivCoordHat1 K (fun _ ↦ r)) _ fun a z ↦ ?_
    rw [matEquivCoordHat1_apply, topLeftSlice1_apply]; refine congrArg T (funext fun s ↦ ?_)
    fin_cases s <;> simp [Function.subtypeNeLift] <;> rfl
  have h1 : coordSlotSubmodule (fun _ : Fin 3 ↦ r) 1 (topLeftCoordSliceSpan r hr T 1) =
      matSlotSubmodule2 (fun _ ↦ r) (topLeftSliceSpan2 r hr T) := by
    rw [matSlotSubmodule2_eq_coordSlotSubmodule, topLeftSliceSpan2_def]
    refine coordSlot_topLeft_eq_matSlot r hr T (matEquivCoordHat2 K (fun _ ↦ r)) _ fun b z ↦ ?_
    rw [matEquivCoordHat2_apply, topLeftSlice2_apply]; refine congrArg T (funext fun s ↦ ?_)
    fin_cases s <;> simp [Function.subtypeNeLift] <;> rfl
  have h2 : coordSlotSubmodule (fun _ : Fin 3 ↦ r) 2 (topLeftCoordSliceSpan r hr T 2) =
      matSlotSubmodule3 (fun _ ↦ r) (topLeftSliceSpan3 r hr T) := by
    rw [matSlotSubmodule3_eq_coordSlotSubmodule, topLeftSliceSpan3_def]
    refine coordSlot_topLeft_eq_matSlot r hr T (matEquivCoordHat3 K (fun _ ↦ r)) _ fun c z ↦ ?_
    rw [matEquivCoordHat3_apply, topLeftSlice3_apply]; refine congrArg T (funext fun s ↦ ?_)
    fin_cases s <;> simp [Function.subtypeNeLift] <;> rfl
  have hiSup : ∀ f : Fin 3 → Submodule K ((∀ i : Fin 3, Fin (n i)) → K),
      (⨆ i : Fin 3, f i) = f 0 ⊔ f 1 ⊔ f 2 := fun f ↦ le_antisymm
    (iSup_le fun i ↦ by fin_cases i <;> [exact le_sup_left.trans le_sup_left;
      exact le_sup_right.trans le_sup_left; exact le_sup_right])
    (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2))
  rw [hiSup, h0, h1, h2]

end Papers.arxiv_2205_15168

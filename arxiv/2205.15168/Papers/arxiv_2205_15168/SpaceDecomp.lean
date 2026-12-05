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

public import Papers.arxiv_2205_15168.SpaceDecompBasic

/-!
# Order-Three Tensor Space Decomposition, Matrix Obstruction, and Blow-Up

Proof of the base-case order-three tensor-space decomposition (`3 × 3 × 3`), its Zariski-genericity
and direct-sum optimality, the negative remark for `n × n` matrices, and the general coordinate
blow-up lemma with its order-three specialization from Harm Derksen, Visu Makam, and Jeroen Zuiddam,
*Subrank and optimal reduction of scalar multiplications to generic tensors*
(`main-arxiv.tex`, `arXiv:2205.15168`), formalized under standard
Lean axioms.

## Main declarations

- `iSupIndep_coordSlotSubmodule_of_mem_decompDimSet`,
  `iSupIndep_slotSubmodule_of_mem_decompDimSet`: direct-sum optimality (`iSupIndep`).
- `mem_decompSet_222_301`, `mem_decompSet_222_031`, `mem_decompSet_333_333`: `2 × 2 × 2` base case
  over any field and `3 × 3 × 3` decomposition over any infinite field (Lemma 4.2).
- `exists_isOpen_nonempty_matSlotSubmodule_iff_exists`, `exists_isOpen_nonempty_spaceDecomp_333`,
  `exists_spaceDecomp_333`, `exists_piTensorProduct_spaceDecomp_333`: Zariski-open, existential,
  direct-sum optimal, and `PiTensorProduct` forms (Theorem 1.7, Footnote 5, Lemma 3.10).
- `not_exists_matrix_row_col_spaceDecomp`, `not_exists_coordSlotSubmodule_matrix_decomp`,
  `not_exists_tensorProduct_matrix_decomp`: negative matrix remark over any field (Section 1.2).
- `mem_decompSet_blowup`, `mem_decompSet_333_blowup`,
  `exists_isOpen_nonempty_spaceDecomp_333_blowup`, `exists_spaceDecomp_333_blowup`: general
  coordinate blow-up and `3d × 3d × 3d` blow-up decomposition (Lemma 3.11).

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 1.2, lines 323–337 (`thm:space-decomp-333`, Footnote 5, negative matrix remark).
- Section 3.3, lines 855–866 (Lemmas 3.10–3.11, `lem:333`, `lem:333-blowup`).
- Section 4.2, lines 1010–1052 (Lemma 4.2, `lem:333-333`).

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct

universe u

/-! ### Direct-sum optimality (`iSupIndep`) for dimension-matched decompositions -/

private lemma finrank_iSup_finset_le {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (s : Finset ι) (f : ι → Submodule K V) :
    Module.finrank K (⨆ i ∈ s, f i : Submodule K V) ≤ ∑ i ∈ s, Module.finrank K (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hb : (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ := by simp
    rw [hb, Finset.sum_empty, finrank_bot]
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ i ∈ s, f i)
    omega

/-- A finite family of submodules whose sum of `finrank`s is at most the `finrank` of their
supremum is independent (`iSupIndep`), i.e., their sum is direct. -/
theorem iSupIndep_of_sum_finrank_le_finrank_iSup {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] {f : ι → Submodule K V}
    (h : ∑ i : ι, Module.finrank K (f i) ≤ Module.finrank K (⨆ i : ι, f i : Submodule K V)) :
    iSupIndep f := by
  classical
  rw [iSupIndep_def]
  intro i
  have hrest : (⨆ (j : ι) (_ : j ≠ i), f j) = ⨆ j ∈ Finset.univ.erase i, f j :=
    le_antisymm
      (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.mem_erase.2 ⟨hj, by simp⟩) le_rfl)
      (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.ne_of_mem_erase hj) le_rfl)
  rw [hrest]
  have hsup_eq : f i ⊔ (⨆ j ∈ Finset.univ.erase i, f j) = ⨆ j : ι, f j := by
    refine le_antisymm (sup_le (le_iSup f i) (iSup₂_le fun j _ ↦ le_iSup f j)) (iSup_le fun j ↦ ?_)
    by_cases hj : j = i
    · subst hj; exact le_sup_left
    · exact le_trans (le_iSup₂_of_le j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) le_rfl)
        le_sup_right
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (f i) (⨆ j ∈ Finset.univ.erase i, f j)
  rw [hsup_eq] at hgrass
  have hle_rest := finrank_iSup_finset_le (Finset.univ.erase i) f
  have hsum_split : Module.finrank K (f i) + ∑ j ∈ Finset.univ.erase i, Module.finrank K (f j) =
      ∑ j : ι, Module.finrank K (f j) :=
    Finset.add_sum_erase Finset.univ (fun j ↦ Module.finrank K (f j)) (Finset.mem_univ i)
  rw [disjoint_iff]
  exact Submodule.finrank_eq_zero.1 (by omega)

/-- Any spanning coordinate slot-subspace decomposition matching a matrix in `decompDimSet d`
is a direct sum (`iSupIndep`). -/
theorem iSupIndep_coordSlotSubmodule_of_mem_decompDimSet {K : Type*} [Field K] {d : ℕ}
    {n a : Fin d → ℕ} (hdim : decompMat n a ∈ decompDimSet d)
    {W : ∀ i : Fin d, Submodule K (coordHatSpace K n i)}
    (hW : ∀ i, Module.finrank K (W i) = a i)
    (htop : (⨆ i : Fin d, coordSlotSubmodule n i (W i)) = ⊤) :
    iSupIndep (fun i : Fin d ↦ coordSlotSubmodule n i (W i)) := by
  rw [mem_decompDimSet_iff, decompMat_zero, decompMat_one] at hdim
  refine iSupIndep_of_sum_finrank_le_finrank_iSup ?_
  rw [htop, finrank_top, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_pi, Fintype.card_fin]
  have hsum : ∑ i : Fin d, Module.finrank K (coordSlotSubmodule n i (W i)) =
      ∑ i : Fin d, a i * n i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [finrank_coordSlotSubmodule, hW i]
  rw [hsum, hdim.2]

/-- Any spanning abstract `PiTensorProduct` slot-subspace decomposition matching a matrix in
`decompDimSet d` is a direct sum (`iSupIndep`). -/
theorem iSupIndep_slotSubmodule_of_mem_decompDimSet {K : Type*} [Field K] {d : ℕ}
    {n a : Fin d → ℕ} {V : Fin d → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)] (hdim : decompMat n a ∈ decompDimSet d)
    (hV : ∀ j, Module.finrank K (V j) = n j)
    {W : ∀ i : Fin d, Submodule K (hatTensorSpace K V i)}
    (hW : ∀ i, Module.finrank K (W i) = a i)
    (htop : (⨆ i : Fin d, slotSubmodule i (W i)) = ⊤) :
    iSupIndep (fun i : Fin d ↦ slotSubmodule i (W i)) := by
  rw [mem_decompDimSet_iff, decompMat_zero, decompMat_one] at hdim
  refine iSupIndep_of_sum_finrank_le_finrank_iSup ?_
  rw [htop, finrank_top]
  have hfin_pi : Module.finrank K (⨂[K] j : Fin d, V j) = ∏ j : Fin d, n j := by
    let b := Basis.piTensorProduct fun j : Fin d ↦ Module.finBasis K (V j)
    rw [Module.finrank_eq_card_basis b, Fintype.card_pi]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [hV j]
  have hsum : ∑ i : Fin d, Module.finrank K (slotSubmodule i (W i)) =
      ∑ i : Fin d, a i * n i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [finrank_slotSubmodule, hW i, hV i]
  rw [hfin_pi, hsum, hdim.2]

/-! ### Lemma 4.2: Base-case `2 × 2 × 2` and `3 × 3 × 3` decompositions -/

private def sym2Submodule (K : Type*) [CommSemiring K] :
    Submodule K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 0 1 = M 1 0}
  add_mem' {A B} h₁ h₂ := by
    change A 0 1 = A 1 0 at h₁; change B 0 1 = B 1 0 at h₂
    change A 0 1 + B 0 1 = A 1 0 + B 1 0; rw [h₁, h₂]
  zero_mem' := rfl
  smul_mem' c {A} h := by
    change A 0 1 = A 1 0 at h; change c * A 0 1 = c * A 1 0; rw [h]

private lemma finrank_sym2Submodule (K : Type*) [Field K] :
    Module.finrank K (sym2Submodule K) = 3 := by
  let e : sym2Submodule K ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun M ↦ ![M.1 0 0, M.1 0 1, M.1 1 1]
      invFun := fun v ↦ ⟨!![v 0, v 1; v 1, v 2], rfl⟩
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      left_inv := fun ⟨M, hM⟩ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        change M 0 1 = M 1 0 at hM
        fin_cases i <;> fin_cases j <;> simp [hM]
      right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Explicit `2 × 2 × 2` base decomposition over any field `K` (of arbitrary characteristic):
taking `W₀` to be the `3`-dimensional space of symmetric `2 × 2` matrices, `W₁ = ⊥`, and `W₂`
to be the span of the `2 × 2` identity matrix gives a direct sum decomposition of `K^{2,2,2}`. -/
theorem mem_decompSet_222_301 {K : Type u} [Field K] :
    decompMat ![2, 2, 2] ![3, 0, 1] ∈ decompSet K 3 := by
  have h2eq : (![2, 2, 2] : Fin 3 → ℕ) = fun _ : Fin 3 ↦ 2 := funext fun i ↦ by fin_cases i <;> rfl
  rw [h2eq]
  let n : Fin 3 → ℕ := fun _ ↦ 2
  let W₀ : Submodule K (Matrix (Fin 2) (Fin 2) K) := sym2Submodule K
  let W₂ : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
    Submodule.span K {(1 : Matrix (Fin 2) (Fin 2) K)}
  have hW₀ : Module.finrank K W₀ = 3 := finrank_sym2Submodule K
  have h1ne : (1 : Matrix (Fin 2) (Fin 2) K) ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp at h00
  have hW₂ : Module.finrank K W₂ = 1 := finrank_span_singleton h1ne
  have hdisj : matSlotSubmodule1 n W₀ ⊓ matSlotSubmodule3 n W₂ = ⊥ := by
    rw [eq_bot_iff]; intro T hT
    rcases Submodule.mem_inf.1 hT with ⟨hT₁, hT₃⟩
    rw [mem_matSlotSubmodule1_iff] at hT₁
    rw [mem_matSlotSubmodule3_iff] at hT₃
    have hsym (i : Fin 2) : T (vec3Dep (n := n) i 0 1) = T (vec3Dep (n := n) i 1 0) := hT₁ i
    choose p hp using fun k : Fin 2 ↦ Submodule.mem_span_singleton.1 (hT₃ k)
    have hval (i j k : Fin 2) :
        T (vec3Dep (n := n) i j k) = if i = j then p k else 0 := by
      have hjk := congrFun (congrFun (hp k) i) j
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply] at hjk
      split_ifs with hij <;> simpa [hij] using hjk.symm
    have hp1 : p 1 = 0 := by
      have h0 := hsym 0; rw [hval 0 0 1, hval 0 1 0] at h0; simpa using h0
    have hp0 : p 0 = 0 := by
      have h1 := hsym 1; rw [hval 1 0 1, hval 1 1 0] at h1; simpa using h1.symm
    rw [Submodule.mem_bot]; ext x
    rw [← vec3Dep_eta x, hval]
    have hpk : p (x 2) = 0 := by
      rcases Fin.eq_zero_or_eq_succ (x 2) with h2 | ⟨q, hq⟩
      · simpa [h2] using hp0
      · rw [Subsingleton.elim q 0] at hq; simpa [hq] using hp1
    simp [hpk]
  have hsup_top : matSlotSubmodule1 n W₀ ⊔ matSlotSubmodule3 n W₂ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (matSlotSubmodule1 n W₀) (matSlotSubmodule3 n W₂)
    rw [hdisj, finrank_bot, add_zero, finrank_matSlotSubmodule1, finrank_matSlotSubmodule3,
      hW₀, hW₂] at hgrass
    have htot : Module.finrank K ((∀ i : Fin 3, Fin (n i)) → K) = 8 := by
      rw [Module.finrank_pi_fintype]; simp [n]
    rw [htot, hgrass]; rfl
  rw [mem_decompSet_iff_exists_coord, mem_decompDimSet_iff, decompMat_zero, decompMat_one]
  refine ⟨⟨fun _ ↦ by decide, by simp [Fin.sum_univ_three]⟩, ?_⟩
  let W : ∀ i : Fin 3, Submodule K (coordHatSpace K n i) :=
    Fin.cases (W₀.map (matEquivCoordHat1 K n).toLinearMap)
      (Fin.cases ⊥ (Fin.cases (W₂.map (matEquivCoordHat3 K n).toLinearMap) finZeroElim))
  refine ⟨W, fun i ↦ by
      fin_cases i
      · change Module.finrank K (W₀.map (matEquivCoordHat1 K n).toLinearMap) = 3
        rw [LinearEquiv.finrank_map_eq, hW₀]
      · change Module.finrank K (⊥ : Submodule K (coordHatSpace K n 1)) = 0
        exact finrank_bot K _
      · change Module.finrank K (W₂.map (matEquivCoordHat3 K n).toLinearMap) = 1
        rw [LinearEquiv.finrank_map_eq, hW₂], ?_⟩
  refine top_unique ?_
  rw [← hsup_top, matSlotSubmodule1_eq_coordSlotSubmodule, matSlotSubmodule3_eq_coordSlotSubmodule]
  exact sup_le (le_iSup (fun i : Fin 3 ↦ coordSlotSubmodule n i (W i)) 0)
    (le_iSup (fun i : Fin 3 ↦ coordSlotSubmodule n i (W i)) 2)

/-- Column-permuted `2 × 2 × 2` base decomposition `decompMat ![2, 2, 2] ![0, 3, 1] ∈ decompSet K 3`
over any field `K`. -/
theorem mem_decompSet_222_031 {K : Type u} [Field K] :
    decompMat ![2, 2, 2] ![0, 3, 1] ∈ decompSet K 3 := by
  have hsub : (decompMat ![2, 2, 2] ![3, 0, 1]).submatrix id (Equiv.swap (0 : Fin 3) 1) =
      decompMat ![2, 2, 2] ![0, 3, 1] := by
    rw [decompMat_def, decompMat_def]
    ext r c; fin_cases r <;> fin_cases c <;> decide
  rw [← hsub, mem_decompSet_submatrix_perm]
  exact mem_decompSet_222_301

private lemma directSum3 {K : Type u} [Field K] [Infinite K] (j : Fin 3)
    {n₁ n₂ n₃ a₁ a₂ a₃ : Fin 3 → ℕ}
    (h₁ : decompMat n₁ a₁ ∈ decompSet K 3) (h₂ : decompMat n₂ a₂ ∈ decompSet K 3)
    (hn : ∀ i, i ≠ j → n₁ i = n₃ i ∧ n₂ i = n₃ i := by
      intro i hi; fin_cases i <;> first | exact (hi rfl).elim | decide)
    (hnj : n₁ j + n₂ j = n₃ j := by rfl)
    (ha : ∀ i, i ≠ j → a₁ i + a₂ i = a₃ i := by
      intro i hi; fin_cases i <;> first | exact (hi rfl).elim | decide)
    (haj : a₁ j = a₃ j ∧ a₂ j = a₃ j := by exact ⟨rfl, rfl⟩) :
    decompMat n₃ a₃ ∈ decompSet K 3 :=
  mem_decompSet_directSum_at j hn hnj ha haj h₁ h₂

private lemma singleMode3 {K : Type u} [Field K] (j : Fin 3) {n a : Fin 3 → ℕ}
    (hn : ∀ i, 0 < n i := by intro i; fin_cases i <;> decide)
    (haj : a j = ∏ i ∈ ({j}ᶜ : Finset (Fin 3)), n i := by decide)
    (ha : ∀ i, i ≠ j → a i = 0 := by
      intro i hi; fin_cases i <;> first | exact (hi rfl).elim | rfl) :
    decompMat n a ∈ decompSet K 3 :=
  mem_decompSet_of_single_mode hn j haj ha

/-- Lemma 4.2 (`lem:333-333`): Over any infinite field `K`, the `3 × 3 × 3` balanced parameter
matrix `decompMat ![3, 3, 3] ![3, 3, 3]` lies in `decompSet K 3`. -/
theorem mem_decompSet_333_333 {K : Type u} [Field K] [Infinite K] :
    decompMat ![3, 3, 3] ![3, 3, 3] ∈ decompSet K 3 := by
  have h122 : decompMat ![1, 2, 2] ![0, 0, 2] ∈ decompSet K 3 := singleMode3 2
  have h322 : decompMat ![3, 2, 2] ![0, 3, 3] ∈ decompSet K 3 :=
    directSum3 0 mem_decompSet_222_031 h122
  have h311_100 : decompMat ![3, 1, 1] ![1, 0, 0] ∈ decompSet K 3 := singleMode3 0
  have h311_030 : decompMat ![3, 1, 1] ![0, 3, 0] ∈ decompSet K 3 := singleMode3 1
  have h312 : decompMat ![3, 1, 2] ![1, 3, 0] ∈ decompSet K 3 := directSum3 2 h311_100 h311_030
  have h332 : decompMat ![3, 3, 2] ![1, 3, 3] ∈ decompSet K 3 := directSum3 1 h322 h312
  have h311_003 : decompMat ![3, 1, 1] ![0, 0, 3] ∈ decompSet K 3 := singleMode3 2
  have h321 : decompMat ![3, 2, 1] ![2, 0, 0] ∈ decompSet K 3 := directSum3 1 h311_100 h311_100
  have h331 : decompMat ![3, 3, 1] ![2, 0, 3] ∈ decompSet K 3 := directSum3 1 h321 h311_003
  exact directSum3 2 h331 h332

private lemma mem_decompSet_const_three {K : Type u} [Field K] [Infinite K] :
    decompMat (fun _ : Fin 3 ↦ 3) (fun _ : Fin 3 ↦ 3) ∈ decompSet K 3 := by
  have heq : (fun _ : Fin 3 ↦ (3 : ℕ)) = ![3, 3, 3] := funext fun i ↦ by fin_cases i <;> rfl
  rw [heq]; exact mem_decompSet_333_333

/-! ### Theorem 1.7, Footnote 5, and Lemma 3.10 (`3 × 3 × 3` space decomposition) -/

/-- Footnote 5 equivalence for `3`-tensor matrix-slice decompositions: there exists a nonempty
Zariski-open locus of triples `(X₁, X₂, X₃)` in the product of Grassmannians spanning
`K^{n₀, n₁, n₂}` if and only if at least one such triple exists. -/
theorem exists_isOpen_nonempty_matSlotSubmodule_iff_exists {K : Type*} [Field K]
    (n a : Fin 3 → ℕ) :
    (∃ 𝒢 : Set (∀ i : Fin 3, Grassmannian K (a i) (matHatSpace3 K n i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K a (matHatSpace3 K n)) 𝒢 ∧ 𝒢.Nonempty ∧
      ∀ W ∈ 𝒢, matSlotSubmodule1 n (W 0).submodule ⊔ matSlotSubmodule2 n (W 1).submodule ⊔
        matSlotSubmodule3 n (W 2).submodule = ⊤) ↔
    (∃ (X₁ : Submodule K (Matrix (Fin (n 1)) (Fin (n 2)) K))
      (X₂ : Submodule K (Matrix (Fin (n 0)) (Fin (n 2)) K))
      (X₃ : Submodule K (Matrix (Fin (n 0)) (Fin (n 1)) K)),
      Module.finrank K X₁ = a 0 ∧ Module.finrank K X₂ = a 1 ∧ Module.finrank K X₃ = a 2 ∧
      matSlotSubmodule1 n X₁ ⊔ matSlotSubmodule2 n X₂ ⊔ matSlotSubmodule3 n X₃ = ⊤) := by
  have hiff := exists_isOpen_nonempty_matSlotSubmodule_sup_eq_top_iff_exists (K := K) n a ⊥
  simp only [sup_bot_eq] at hiff
  rw [hiff]
  refine ⟨fun ⟨W, hW⟩ ↦ ⟨(W 0).submodule, (W 1).submodule, (W 2).submodule,
    (W 0).finrank_submodule, (W 1).finrank_submodule, (W 2).finrank_submodule, hW⟩,
    fun ⟨X₁, X₂, X₃, h₁, h₂, h₃, htop⟩ ↦ ?_⟩
  let W : ∀ i : Fin 3, Grassmannian K (a i) (matHatSpace3 K n i) :=
    Fin.cases ⟨X₁, (Submodule.isGrassmannianSubspace_iff _ _).2 ⟨inferInstance, h₁⟩⟩
      (Fin.cases ⟨X₂, (Submodule.isGrassmannianSubspace_iff _ _).2 ⟨inferInstance, h₂⟩⟩
        (Fin.cases ⟨X₃, (Submodule.isGrassmannianSubspace_iff _ _).2 ⟨inferInstance, h₃⟩⟩
          finZeroElim))
  exact ⟨W, htop⟩

private lemma iSup_fin3 {α : Type*} [CompleteLattice α] (f : Fin 3 → α) :
    (⨆ i : Fin 3, f i) = f 0 ⊔ f 1 ⊔ f 2 :=
  le_antisymm
    (iSup_le fun i ↦ by
      fin_cases i <;> [exact le_sup_left.trans le_sup_left;
        exact le_sup_right.trans le_sup_left; exact le_sup_right])
    (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2))

private lemma exists_matSlotSubmodule_of_mem_decompSet {K : Type u} [Field K] {n a : Fin 3 → ℕ}
    (hM : decompMat n a ∈ decompSet K 3) :
    ∃ 𝒢 : Set (∀ i : Fin 3, Grassmannian K (a i) (matHatSpace3 K n i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K a (matHatSpace3 K n)) 𝒢 ∧ 𝒢.Nonempty ∧
      ∀ W ∈ 𝒢,
        matSlotSubmodule1 n (W 0).submodule ⊔ matSlotSubmodule2 n (W 1).submodule ⊔
          matSlotSubmodule3 n (W 2).submodule = ⊤ ∧
        iSupIndep ![matSlotSubmodule1 n (W 0).submodule, matSlotSubmodule2 n (W 1).submodule,
          matSlotSubmodule3 n (W 2).submodule] := by
  rw [mem_decompSet_iff_exists_coord, decompMat_zero, decompMat_one] at hM
  rcases hM with ⟨hdim, Wc, hWc_dim, hWc_top⟩
  let X₁ := (Wc 0).map (matEquivCoordHat1 K n).symm.toLinearMap
  let X₂ := (Wc 1).map (matEquivCoordHat2 K n).symm.toLinearMap
  let X₃ := (Wc 2).map (matEquivCoordHat3 K n).symm.toLinearMap
  have htopX : matSlotSubmodule1 n X₁ ⊔ matSlotSubmodule2 n X₂ ⊔ matSlotSubmodule3 n X₃ = ⊤ := by
    rw [matSlotSubmodule1_eq_coordSlotSubmodule, matSlotSubmodule2_eq_coordSlotSubmodule,
      matSlotSubmodule3_eq_coordSlotSubmodule,
      show X₁.map (matEquivCoordHat1 K n).toLinearMap = Wc 0 by ext f; simp [X₁],
      show X₂.map (matEquivCoordHat2 K n).toLinearMap = Wc 1 by ext f; simp [X₂],
      show X₃.map (matEquivCoordHat3 K n).toLinearMap = Wc 2 by ext f; simp [X₃],
      ← iSup_fin3 (fun i ↦ coordSlotSubmodule n i (Wc i)), hWc_top]
  obtain ⟨𝒢, h𝒢_open, h𝒢_ne, h𝒢_top⟩ :=
    (exists_isOpen_nonempty_matSlotSubmodule_iff_exists n a).2
      ⟨X₁, X₂, X₃, by rw [LinearEquiv.finrank_map_eq, hWc_dim 0],
        by rw [LinearEquiv.finrank_map_eq, hWc_dim 1],
        by rw [LinearEquiv.finrank_map_eq, hWc_dim 2], htopX⟩
  refine ⟨𝒢, h𝒢_open, h𝒢_ne, fun W hW ↦ ⟨h𝒢_top W hW, ?_⟩⟩
  let e : ∀ i : Fin 3, matHatSpace3 K n i ≃ₗ[K] coordHatSpace K n i :=
    Fin.cases (matEquivCoordHat1 K n)
      (Fin.cases (matEquivCoordHat2 K n) (Fin.cases (matEquivCoordHat3 K n) finZeroElim))
  let Wc' : ∀ i : Fin 3, Submodule K (coordHatSpace K n i) :=
    fun i ↦ (W i).submodule.map (e i).toLinearMap
  have hslot_eq :
      ![matSlotSubmodule1 n (W 0).submodule, matSlotSubmodule2 n (W 1).submodule,
        matSlotSubmodule3 n (W 2).submodule] =
      fun i : Fin 3 ↦ coordSlotSubmodule n i (Wc' i) := funext fun i ↦ by
    fin_cases i
    · exact matSlotSubmodule1_eq_coordSlotSubmodule n (W 0).submodule
    · exact matSlotSubmodule2_eq_coordSlotSubmodule n (W 1).submodule
    · exact matSlotSubmodule3_eq_coordSlotSubmodule n (W 2).submodule
  rw [hslot_eq]
  refine iSupIndep_coordSlotSubmodule_of_mem_decompDimSet hdim
    (fun i ↦ by rw [LinearEquiv.finrank_map_eq, (W i).finrank_submodule]) ?_
  rw [← hslot_eq, iSup_fin3]
  exact h𝒢_top W hW

/-- Lemma 3.10 (`lem:333`) and Footnote 5: Over any infinite field `K`, there exists a nonempty
Zariski-open locus of triples `(X₁, X₂, X₃)` of `3`-dimensional subspaces of `Matrix (Fin 3)
(Fin 3) K` whose slot-tensored subspaces form a direct-sum decomposition of `K^{3,3,3}`. -/
theorem exists_isOpen_nonempty_spaceDecomp_333 {K : Type u} [Field K] [Infinite K] :
    ∃ 𝒢 : Set (∀ _ : Fin 3, Grassmannian K 3 (Matrix (Fin 3) (Fin 3) K)),
      @IsOpen _ (grassmannianTupleZariskiTopology K (fun _ : Fin 3 ↦ 3)
        (fun _ : Fin 3 ↦ Matrix (Fin 3) (Fin 3) K)) 𝒢 ∧
      𝒢.Nonempty ∧ ∀ W ∈ 𝒢,
        matSlotSubmodule1 (fun _ : Fin 3 ↦ 3) (W 0).submodule ⊔
          matSlotSubmodule2 (fun _ : Fin 3 ↦ 3) (W 1).submodule ⊔
          matSlotSubmodule3 (fun _ : Fin 3 ↦ 3) (W 2).submodule = ⊤ ∧
        iSupIndep ![matSlotSubmodule1 (fun _ : Fin 3 ↦ 3) (W 0).submodule,
          matSlotSubmodule2 (fun _ : Fin 3 ↦ 3) (W 1).submodule,
          matSlotSubmodule3 (fun _ : Fin 3 ↦ 3) (W 2).submodule] :=
  exists_matSlotSubmodule_of_mem_decompSet mem_decompSet_const_three

/-- Theorem 1.7 (`thm:space-decomp-333`): Over any infinite field `K`, there exist `3`-dimensional
subspaces `X₁, X₂, X₃ ⊆ Matrix (Fin 3) (Fin 3) K` such that `X₁[1] + X₂[2] + X₃[3] = K^{3,3,3}`,
and the decomposition is optimal (a direct sum with `finrank`s summing to `27`). -/
theorem exists_spaceDecomp_333 {K : Type u} [Field K] [Infinite K] :
    ∃ X₁ X₂ X₃ : Submodule K (Matrix (Fin 3) (Fin 3) K),
      Module.finrank K X₁ = 3 ∧ Module.finrank K X₂ = 3 ∧ Module.finrank K X₃ = 3 ∧
      matSlotSubmodule1 (fun _ : Fin 3 ↦ 3) X₁ ⊔ matSlotSubmodule2 (fun _ : Fin 3 ↦ 3) X₂ ⊔
        matSlotSubmodule3 (fun _ : Fin 3 ↦ 3) X₃ = ⊤ ∧
      iSupIndep ![matSlotSubmodule1 (fun _ : Fin 3 ↦ 3) X₁,
        matSlotSubmodule2 (fun _ : Fin 3 ↦ 3) X₂,
        matSlotSubmodule3 (fun _ : Fin 3 ↦ 3) X₃] ∧
      Module.finrank K (matSlotSubmodule1 (fun _ : Fin 3 ↦ 3) X₁) +
        Module.finrank K (matSlotSubmodule2 (fun _ : Fin 3 ↦ 3) X₂) +
        Module.finrank K (matSlotSubmodule3 (fun _ : Fin 3 ↦ 3) X₃) = 27 := by
  obtain ⟨_, _, ⟨W, hW⟩, h𝒢⟩ := exists_isOpen_nonempty_spaceDecomp_333 (K := K)
  rcases h𝒢 W hW with ⟨htop, hindep⟩
  refine ⟨(W 0).submodule, (W 1).submodule, (W 2).submodule,
    (W 0).finrank_submodule, (W 1).finrank_submodule, (W 2).finrank_submodule,
    htop, hindep, ?_⟩
  rw [finrank_matSlotSubmodule1, finrank_matSlotSubmodule2, finrank_matSlotSubmodule3,
    (W 0).finrank_submodule, (W 1).finrank_submodule, (W 2).finrank_submodule]

/-- `PiTensorProduct` formulation of Theorem 1.7 (`thm:space-decomp-333`): for any three
`3`-dimensional vector spaces `V 0, V 1, V 2` over an infinite field `K` (in particular
`V _ = (Fin 3 → K)`), there is a nonempty Zariski-open locus of `3`-dimensional slice subspaces
`X i ⊆ hatTensorSpace K V i` yielding a direct-sum decomposition of `⨂[K] j : Fin 3, V j`. -/
theorem exists_piTensorProduct_spaceDecomp_333 {K : Type u} [Field K] [Infinite K]
    (V : Fin 3 → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)] (hV : ∀ j, Module.finrank K (V j) = 3) :
    ∃ 𝒢 : Set (∀ i : Fin 3, Grassmannian K 3 (hatTensorSpace K V i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K (fun _ : Fin 3 ↦ 3)
        (fun i ↦ hatTensorSpace K V i)) 𝒢 ∧
      𝒢.Nonempty ∧ ∀ W ∈ 𝒢,
        (⨆ i : Fin 3, slotSubmodule i (W i).submodule) = ⊤ ∧
        iSupIndep (fun i : Fin 3 ↦ slotSubmodule i (W i).submodule) := by
  have h333 := mem_decompSet_const_three (K := K)
  rw [mem_decompSet_iff, decompMat_zero, decompMat_one] at h333
  rcases h333 with ⟨hdim, hV_all⟩
  obtain ⟨𝒢, h𝒢_open, h𝒢_ne, h𝒢_top⟩ := hV_all V hV
  refine ⟨𝒢, h𝒢_open, h𝒢_ne, fun W hW ↦ ⟨h𝒢_top W hW, ?_⟩⟩
  exact iSupIndep_slotSubmodule_of_mem_decompDimSet hdim hV
    (fun i ↦ (W i).finrank_submodule) (h𝒢_top W hW)

/-! ### Negative matrix remark (Section 1.2) -/

private def matrixRowSubmodule {K : Type*} [CommSemiring K] {n : ℕ}
    (R : Submodule K (Fin n → K)) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {A | ∀ i : Fin n, A i ∈ R}
  add_mem' h₁ h₂ i := add_mem (h₁ i) (h₂ i)
  zero_mem' _ := R.zero_mem
  smul_mem' c _ h i := R.smul_mem c (h i)

private def matrixColSubmodule {K : Type*} [CommSemiring K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {A | ∀ j : Fin n, (fun i ↦ A i j) ∈ C}
  add_mem' h₁ h₂ j := add_mem (h₁ j) (h₂ j)
  zero_mem' _ := C.zero_mem
  smul_mem' c _ h j := C.smul_mem c (h j)

private lemma finrank_matrixRowSubmodule {K : Type*} [Field K] {n : ℕ}
    (R : Submodule K (Fin n → K)) :
    Module.finrank K (matrixRowSubmodule R) = n * Module.finrank K R := by
  let e : matrixRowSubmodule R ≃ₗ[K] (Fin n → R) :=
    { toFun := fun A i ↦ ⟨A.1 i, A.2 i⟩
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ (f i).1 j, fun i ↦ (f i).2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]; simp

private lemma finrank_matrixColSubmodule {K : Type*} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    Module.finrank K (matrixColSubmodule C) = n * Module.finrank K C := by
  let e : matrixColSubmodule C ≃ₗ[K] matrixRowSubmodule C :=
    { toFun := fun A ↦ ⟨A.1.transpose, A.2⟩, invFun := fun A ↦ ⟨A.1.transpose, A.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ Subtype.ext (Matrix.transpose_transpose _)
      right_inv := fun _ ↦ Subtype.ext (Matrix.transpose_transpose _) }
  rw [e.finrank_eq, finrank_matrixRowSubmodule]

private lemma exists_ne_zero_of_finrank_pos {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} (h : 0 < Module.finrank K W) : ∃ v ∈ W, v ≠ 0 := by
  by_contra hall; push Not at hall
  have hbot : W = ⊥ := eq_bot_iff.2 fun v hv ↦ (Submodule.mem_bot K).2 (hall v hv)
  rw [hbot, finrank_bot] at h; exact Nat.lt_irrefl 0 h

/-- Negative matrix remark (Section 1.2): over any field `K` and any positive integer `n`, there
are no half-dimensional row and column spaces `R, C ⊆ K^n` (`2 * finrank = n`) such that every
`n × n` matrix decomposes as `A₁ + A₂` with rows of `A₁` in `R` and columns of `A₂` in `C`. -/
theorem not_exists_matrix_row_col_spaceDecomp {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    ¬ ∃ R C : Submodule K (Fin n → K),
        2 * Module.finrank K R = n ∧ 2 * Module.finrank K C = n ∧
        ∀ A : Matrix (Fin n) (Fin n) K, ∃ A₁ A₂ : Matrix (Fin n) (Fin n) K,
          (∀ i, A₁ i ∈ R) ∧ (∀ j, (fun i ↦ A₂ i j) ∈ C) ∧ A = A₁ + A₂ := by
  rintro ⟨R, C, hR, hC, hdecomp⟩
  obtain ⟨u, huR, hu0⟩ := exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank K R)
  obtain ⟨v, hvC, hv0⟩ := exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank K C)
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ v i * u j
  have hM_row : M ∈ matrixRowSubmodule R := fun i ↦ by
    have heq : M i = v i • u := funext fun _ ↦ rfl
    exact heq ▸ R.smul_mem (v i) huR
  have hM_col : M ∈ matrixColSubmodule C := fun j ↦ by
    have heq : (fun i ↦ M i j) = u j • v := funext fun i ↦ mul_comm (v i) (u j)
    exact heq ▸ C.smul_mem (u j) hvC
  have hM_ne : M ≠ 0 := by
    intro h0
    have hvi : ∃ i, v i ≠ 0 := by by_contra hv; push Not at hv; exact hv0 (funext hv)
    have huj : ∃ j, u j ≠ 0 := by by_contra hu; push Not at hu; exact hu0 (funext hu)
    rcases hvi with ⟨i, hi⟩; rcases huj with ⟨j, hj⟩
    exact (mul_ne_zero hi hj) (congrFun (congrFun h0 i) j)
  have hinf_pos : 0 < Module.finrank K (matrixRowSubmodule R ⊓ matrixColSubmodule C :
      Submodule K (Matrix (Fin n) (Fin n) K)) := by
    by_contra h0
    have hbot : matrixRowSubmodule R ⊓ matrixColSubmodule C = ⊥ :=
      Submodule.finrank_eq_zero.1 (Nat.eq_zero_of_not_pos h0)
    exact hM_ne ((Submodule.mem_bot K).1 (hbot ▸ Submodule.mem_inf.2 ⟨hM_row, hM_col⟩))
  have htop : matrixRowSubmodule R ⊔ matrixColSubmodule C = ⊤ := by
    rw [eq_top_iff]; rintro A -
    obtain ⟨A₁, A₂, hA₁, hA₂, rfl⟩ := hdecomp A
    exact Submodule.add_mem_sup hA₁ hA₂
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (matrixRowSubmodule R) (matrixColSubmodule C)
  rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin,
    finrank_matrixRowSubmodule, finrank_matrixColSubmodule] at hgrass
  have hsum : n * Module.finrank K R + n * Module.finrank K C = n * n := by
    rw [← Nat.mul_add, show Module.finrank K R + Module.finrank K C = n by omega]
  omega

/-- Coordinate-slot formulation of the negative matrix remark (Section 1.2): for any field `K`
and `0 < n`, there are no half-dimensional slice subspaces `X₁, X₂` whose coordinate slot
submodules span `K^{n, n}`. -/
theorem not_exists_coordSlotSubmodule_matrix_decomp {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    ¬ ∃ (X₁ : Submodule K (coordHatSpace K ![n, n] 0))
        (X₂ : Submodule K (coordHatSpace K ![n, n] 1)),
        2 * Module.finrank K X₁ = n ∧ 2 * Module.finrank K X₂ = n ∧
        coordSlotSubmodule ![n, n] 0 X₁ ⊔ coordSlotSubmodule ![n, n] 1 X₂ = ⊤ := by
  have hnn : (![n, n] : Fin 2 → ℕ) = fun _ : Fin 2 ↦ n := funext fun i ↦ by fin_cases i <;> rfl
  rw [hnn]
  rintro ⟨X₁, X₂, h₁, h₂, htop⟩
  let e₀ : coordHatSpace K (fun _ : Fin 2 ↦ n) 0 ≃ₗ[K] (Fin n → K) :=
    { toFun := fun S j ↦ S (fun _ ↦ j), invFun := fun u y ↦ u (y ⟨1, by decide⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ rfl
      left_inv := fun S ↦ funext fun y ↦ congrArg S <| funext fun ⟨s, hs⟩ ↦ by
        fin_cases s <;> first | exact (hs rfl).elim | rfl }
  let e₁ : coordHatSpace K (fun _ : Fin 2 ↦ n) 1 ≃ₗ[K] (Fin n → K) :=
    { toFun := fun S i ↦ S (fun _ ↦ i), invFun := fun v y ↦ v (y ⟨0, by decide⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ rfl
      left_inv := fun S ↦ funext fun y ↦ congrArg S <| funext fun ⟨s, hs⟩ ↦ by
        fin_cases s <;> first | exact (hs rfl).elim | rfl }
  apply not_exists_matrix_row_col_spaceDecomp (K := K) hn
  refine ⟨X₁.map e₀.toLinearMap, X₂.map e₁.toLinearMap,
    by rw [LinearEquiv.finrank_map_eq, h₁], by rw [LinearEquiv.finrank_map_eq, h₂], fun A ↦ ?_⟩
  let T : (Fin 2 → Fin n) → K := fun x ↦ A (x 0) (x 1)
  have hT : T ∈ coordSlotSubmodule (fun _ : Fin 2 ↦ n) 0 X₁ ⊔
      coordSlotSubmodule (fun _ : Fin 2 ↦ n) 1 X₂ := by rw [htop]; trivial
  rcases Submodule.mem_sup.1 hT with ⟨T₁, hT₁, T₂, hT₂, hsum⟩
  rw [mem_coordSlotSubmodule_iff_subtypeNeLift] at hT₁ hT₂
  let A₁ : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ T₁ ![i, j]
  let A₂ : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ T₂ ![i, j]
  refine ⟨A₁, A₂, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · refine ⟨fun y ↦ T₁ (Function.subtypeNeLift 0 y i), hT₁ i, funext fun j ↦ ?_⟩
    change T₁ (Function.subtypeNeLift 0 (fun _ ↦ j) i) = T₁ ![i, j]
    congr 1; funext s; fin_cases s
    · exact Function.subtypeNeLift_compl_self (M := fun _ : Fin 2 ↦ Fin n) 0 (fun _ ↦ j) i
    · exact Function.subtypeNeLift_compl_of_ne (M := fun _ : Fin 2 ↦ Fin n) 0 (fun _ ↦ j) i 1
        (by decide)
  · refine ⟨fun y ↦ T₂ (Function.subtypeNeLift 1 y j), hT₂ j, funext fun i ↦ ?_⟩
    change T₂ (Function.subtypeNeLift 1 (fun _ ↦ i) j) = T₂ ![i, j]
    congr 1; funext s; fin_cases s
    · exact Function.subtypeNeLift_compl_of_ne (M := fun _ : Fin 2 ↦ Fin n) 1 (fun _ ↦ i) j 0
        (by decide)
    · exact Function.subtypeNeLift_compl_self (M := fun _ : Fin 2 ↦ Fin n) 1 (fun _ ↦ i) j
  · ext i j; simpa [T, A₁, A₂] using (congrFun hsum ![i, j]).symm

/-- Tensor-product formulation of the negative matrix remark (Section 1.2): for any field `K`
and `0 < n`, there are no half-dimensional subspaces `X₁, X₂ ⊆ K^n` such that
`(K^n ⊗ X₁) + (X₂ ⊗ K^n) = K^n ⊗ K^n`. -/
theorem not_exists_tensorProduct_matrix_decomp {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    ¬ ∃ X₁ X₂ : Submodule K (Fin n → K),
        2 * Module.finrank K X₁ = n ∧ 2 * Module.finrank K X₂ = n ∧
        LinearMap.range (X₁.subtype.lTensor (Fin n → K)) ⊔
          LinearMap.range (X₂.subtype.rTensor (Fin n → K)) = ⊤ := by
  rintro ⟨X₁, X₂, h₁, h₂, htop⟩
  let toMat : ((Fin n → K) ⊗[K] (Fin n → K)) →ₗ[K] Matrix (Fin n) (Fin n) K :=
    TensorProduct.lift (LinearMap.mk₂ K (fun v u ↦ Matrix.of fun i j ↦ v i * u j)
      (fun _ _ _ ↦ Matrix.ext fun _ _ ↦ add_mul _ _ _)
      (fun _ _ _ ↦ Matrix.ext fun _ _ ↦ by simp [smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ Matrix.ext fun _ _ ↦ mul_add _ _ _)
      (fun _ _ _ ↦ Matrix.ext fun _ _ ↦ by simp [smul_eq_mul, mul_left_comm]))
  let ofMat : Matrix (Fin n) (Fin n) K →ₗ[K] ((Fin n → K) ⊗[K] (Fin n → K)) :=
    { toFun := fun A ↦ ∑ i : Fin n, ∑ j : Fin n,
        A i j • (Pi.single i (1 : K) ⊗ₜ[K] Pi.single j (1 : K))
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum] }
  have hto_of : toMat.comp ofMat = LinearMap.id := LinearMap.ext fun A ↦ Matrix.ext fun i j ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ofMat, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, toMat, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj'.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro i' _ hi'; simp [hi'.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hrow (z₁ : (Fin n → K) ⊗[K] X₁) : ∀ i, toMat (X₁.subtype.lTensor (Fin n → K) z₁) i ∈ X₁ := by
    induction z₁ using TensorProduct.inductionOn with
    | tmul v u =>
      intro i
      have heq : toMat (v ⊗ₜ[K] (u : Fin n → K)) i = v i • (u : Fin n → K) := funext fun _ ↦ rfl
      exact heq ▸ X₁.smul_mem (v i) u.2
    | add x y hx hy => intro i; rw [map_add, map_add]; exact add_mem (hx i) (hy i)
  have hcol (z₂ : X₂ ⊗[K] (Fin n → K)) :
      ∀ j, (fun i ↦ toMat (X₂.subtype.rTensor (Fin n → K) z₂) i j) ∈ X₂ := by
    induction z₂ using TensorProduct.inductionOn with
    | tmul v u =>
      intro j
      have heq : (fun i ↦ toMat ((v : Fin n → K) ⊗ₜ[K] u) i j) = u j • (v : Fin n → K) :=
        funext fun i ↦ mul_comm (v.1 i) (u j)
      exact heq ▸ X₂.smul_mem (u j) v.2
    | add x y hx hy => intro j; rw [map_add, map_add]; exact add_mem (hx j) (hy j)
  apply not_exists_matrix_row_col_spaceDecomp (K := K) hn
  refine ⟨X₁, X₂, h₁, h₂, fun A ↦ ?_⟩
  have hA : ofMat A ∈ LinearMap.range (X₁.subtype.lTensor (Fin n → K)) ⊔
      LinearMap.range (X₂.subtype.rTensor (Fin n → K)) := by rw [htop]; trivial
  rcases Submodule.mem_sup.1 hA with ⟨t₁, ⟨z₁, rfl⟩, t₂, ⟨z₂, rfl⟩, hsum⟩
  refine ⟨toMat (X₁.subtype.lTensor (Fin n → K) z₁), toMat (X₂.subtype.rTensor (Fin n → K) z₂),
    hrow z₁, hcol z₂, ?_⟩
  have h := congrArg toMat hsum
  rw [map_add, show toMat (ofMat A) = A from LinearMap.congr_fun hto_of A] at h
  exact h.symm

/-! ### General coordinate blow-up and Lemma 3.11 (`lem:333-blowup`) -/

private lemma exists_sum_of_mem_iSup_fin {K V : Type*} [CommSemiring K] [AddCommMonoid V]
    [Module K V] {d : ℕ} (S : Fin d → Submodule K V) {x : V} (hx : x ∈ (⨆ i : Fin d, S i)) :
    ∃ g : Fin d → V, (∀ i, g i ∈ S i) ∧ ∑ i : Fin d, g i = x := by
  have hfin : ∀ s : Finset (Fin d), ∀ y ∈ (⨆ i ∈ s, S i : Submodule K V),
      ∃ g : Fin d → V, (∀ i, g i ∈ S i) ∧ ∑ i ∈ s, g i = y := fun s ↦ by
    classical induction s using Finset.induction with
    | empty =>
      intro y hy; rw [show (⨆ i ∈ (∅ : Finset (Fin d)), S i) = ⊥ by simp, Submodule.mem_bot] at hy
      exact ⟨0, fun i ↦ (S i).zero_mem, by simp [hy]⟩
    | @insert a s ha ih =>
      intro y hy; rw [Finset.iSup_insert] at hy
      rcases Submodule.mem_sup.1 hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      obtain ⟨g, hg, hsum⟩ := ih y₂ hy₂
      refine ⟨Function.update g a y₁, fun i ↦ ?_, ?_⟩
      · by_cases hi : i = a <;> [subst hi; skip] <;> [simpa using hy₁; simpa [hi] using hg i]
      · rw [Finset.sum_insert ha, Function.update_self]
        have hs : ∑ i ∈ s, Function.update g a y₁ i = ∑ i ∈ s, g i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (fun h ↦ ha (by rwa [← h])) _ _
        rw [hs, hsum]
  exact hfin Finset.univ x (by simpa using hx)

private def piProdIdxEquiv {ι : Type*} (n m : ι → ℕ) :
    (∀ j : ι, Fin (n j * m j)) ≃ ((∀ j : ι, Fin (n j)) × (∀ j : ι, Fin (m j))) where
  toFun x := (fun j ↦ (finProdFinEquiv.symm (x j)).1, fun j ↦ (finProdFinEquiv.symm (x j)).2)
  invFun p j := finProdFinEquiv (p.1 j, p.2 j)
  left_inv x := funext fun j ↦ finProdFinEquiv.apply_symm_apply (x j)
  right_inv p := Prod.ext (funext fun j ↦ by simp) (funext fun j ↦ by simp)

private def curryProdEquiv (K : Type*) [CommSemiring K] {ι : Type*} (n m : ι → ℕ) :
    ((∀ j : ι, Fin (n j * m j)) → K) ≃ₗ[K]
      ((∀ j : ι, Fin (m j)) → ((∀ j : ι, Fin (n j)) → K)) where
  toFun T z y := T ((piProdIdxEquiv n m).symm (y, z))
  invFun F x := F (piProdIdxEquiv n m x).2 (piProdIdxEquiv n m x).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv T := funext fun x ↦ congrArg T ((piProdIdxEquiv n m).symm_apply_apply x)
  right_inv F := funext fun z ↦ funext fun y ↦ by
    change F (piProdIdxEquiv n m ((piProdIdxEquiv n m).symm (y, z))).2
      (piProdIdxEquiv n m ((piProdIdxEquiv n m).symm (y, z))).1 = F z y
    rw [(piProdIdxEquiv n m).apply_symm_apply]

/-- General coordinate blow-up lemma over any field `K`: multiplying mode dimensions `n i` by
positive integers `m i` scales the `i`-th slice subspace dimension `a i` by `∏ j ≠ i, m j` while
preserving membership in `decompSet K d`. -/
theorem mem_decompSet_blowup {K : Type u} [Field K] {d : ℕ} {n a m : Fin d → ℕ}
    (hM : decompMat n a ∈ decompSet K d) (hm : ∀ i : Fin d, 0 < m i) :
    decompMat (fun i ↦ n i * m i)
      (fun i ↦ a i * ∏ j ∈ ({i}ᶜ : Finset (Fin d)), m j) ∈ decompSet K d := by
  rw [mem_decompSet_iff_exists_coord, mem_decompDimSet_iff, decompMat_zero, decompMat_one] at hM ⊢
  rcases hM with ⟨⟨hn, hdim⟩, W, hW_dim, hW_top⟩
  refine ⟨⟨fun i ↦ Nat.mul_pos (hn i) (hm i), ?_⟩, ?_⟩
  · have hprod_i (i : Fin d) : (∏ j ∈ ({i}ᶜ : Finset (Fin d)), m j) * m i = ∏ j : Fin d, m j := by
      rw [mul_comm, ← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i)]
      exact congrArg (m i * ·) (Finset.prod_congr (Finset.ext fun j ↦ by simp) fun _ _ ↦ rfl)
    calc
      ∑ i : Fin d, (a i * ∏ j ∈ ({i}ᶜ : Finset (Fin d)), m j) * (n i * m i)
          = ∑ i : Fin d, (a i * n i) * ((∏ j ∈ ({i}ᶜ : Finset (Fin d)), m j) * m i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin d, (a i * n i) * (∏ j : Fin d, m j) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hprod_i i]
      _ = (∑ i : Fin d, a i * n i) * (∏ j : Fin d, m j) := (Finset.sum_mul ..).symm
      _ = (∏ i : Fin d, n i) * (∏ i : Fin d, m i) := by rw [hdim]
      _ = ∏ i : Fin d, (n i * m i) := Finset.prod_mul_distrib.symm
  · let Φ := curryProdEquiv K n m
    let Ψ (i : Fin d) := curryProdEquiv K (fun j : ({i}ᶜ : Set (Fin d)) ↦ n j)
      (fun j : ({i}ᶜ : Set (Fin d)) ↦ m j)
    let W' (i : Fin d) : Submodule K (coordHatSpace K (fun j ↦ n j * m j) i) :=
      (Submodule.pi Set.univ (fun _ : (∀ j : ({i}ᶜ : Set (Fin d)), Fin (m j)) ↦ W i)).map
        (Ψ i).symm.toLinearMap
    have hmem_W' (i : Fin d) (T : (∀ j : Fin d, Fin (n j * m j)) → K)
        (hT : ∀ z : (∀ j : Fin d, Fin (m j)), Φ T z ∈ coordSlotSubmodule n i (W i)) :
        T ∈ coordSlotSubmodule (fun j ↦ n j * m j) i (W' i) := by
      rw [mem_coordSlotSubmodule_iff_subtypeNeLift]; intro a
      refine ⟨Ψ i (fun u ↦ T (Function.subtypeNeLift i u a)), ?_, (Ψ i).symm_apply_apply _⟩
      intro z_hat _
      let a_n : Fin (n i) := (finProdFinEquiv.symm a).1
      let a_m : Fin (m i) := (finProdFinEquiv.symm a).2
      let z : ∀ j : Fin d, Fin (m j) := Function.subtypeNeLift i z_hat a_m
      have hz := (mem_coordSlotSubmodule_iff_subtypeNeLift.1 (hT z)) a_n
      have heq : Ψ i (fun u ↦ T (Function.subtypeNeLift i u a)) z_hat =
          fun y_hat ↦ Φ T z (Function.subtypeNeLift i y_hat a_n) := by
        ext y_hat
        let u_hat : ∀ c : ({i}ᶜ : Set (Fin d)), Fin (n c * m c) :=
          fun c ↦ finProdFinEquiv (y_hat c, z_hat c)
        change T (Function.subtypeNeLift i u_hat a) =
          T ((piProdIdxEquiv n m).symm (Function.subtypeNeLift i y_hat a_n, z))
        congr 1; funext j
        by_cases hj : j = i
        · subst hj
          rw [Function.subtypeNeLift_compl_self (M := fun c ↦ Fin (n c * m c)) j u_hat a]
          dsimp only [piProdIdxEquiv, Equiv.coe_fn_symm_mk, z, a_n, a_m]
          rw [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_compl_self]
          exact (finProdFinEquiv.apply_symm_apply a).symm
        · rw [Function.subtypeNeLift_compl_of_ne (M := fun c ↦ Fin (n c * m c)) i u_hat a j hj]
          dsimp only [piProdIdxEquiv, Equiv.coe_fn_symm_mk, z, u_hat]
          rw [Function.subtypeNeLift_compl_of_ne (M := fun c ↦ Fin (n c)) i y_hat a_n j hj,
            Function.subtypeNeLift_compl_of_ne (M := fun c ↦ Fin (m c)) i z_hat a_m j hj]
      exact heq ▸ hz
    refine ⟨W', fun i ↦ ?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq]
      let ePi : ↥(Submodule.pi Set.univ
          (fun _ : (∀ j : ({i}ᶜ : Set (Fin d)), Fin (m j)) ↦ W i)) ≃ₗ[K]
          ((∀ j : ({i}ᶜ : Set (Fin d)), Fin (m j)) → ↥(W i)) :=
        { toFun := fun F z ↦ ⟨F.1 z, F.2 z trivial⟩
          invFun := fun G ↦ ⟨fun z ↦ (G z).1, fun z _ ↦ (G z).2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
      rw [ePi.finrank_eq, Module.finrank_pi_fintype]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi,
        Fintype.card_fin, hW_dim i, mul_comm]
      exact congrArg (a i * ·)
        (Finset.prod_subtype ({i}ᶜ : Finset (Fin d)) (by simp) m).symm
    · rw [eq_top_iff]; rintro T -
      choose g hg hsum using fun z : (∀ j : Fin d, Fin (m j)) ↦
        exists_sum_of_mem_iSup_fin _ (by rw [hW_top]; trivial)
      have hT_eq : T = ∑ i : Fin d, Φ.symm (fun z ↦ g z i) := by
        apply Φ.injective; rw [map_sum]; ext z y
        simp only [Finset.sum_apply, LinearEquiv.apply_symm_apply]
        rw [← Finset.sum_apply, hsum z]
      rw [hT_eq]
      refine sum_mem fun i _ ↦
        (le_iSup (fun k : Fin d ↦ coordSlotSubmodule (fun j ↦ n j * m j) k (W' k)) i)
          (hmem_W' i _ fun z ↦ by rw [Φ.apply_symm_apply]; exact hg z i)

/-- Order-three blow-up parameter matrix: for any infinite field `K` and positive integer `d₀`,
`decompMat (fun _ : Fin 3 ↦ 3 * d₀) (fun _ : Fin 3 ↦ 3 * d₀ ^ 2) ∈ decompSet K 3`. -/
theorem mem_decompSet_333_blowup {K : Type u} [Field K] [Infinite K] {d₀ : ℕ} (hd : 0 < d₀) :
    decompMat (fun _ : Fin 3 ↦ 3 * d₀) (fun _ : Fin 3 ↦ 3 * d₀ ^ 2) ∈ decompSet K 3 := by
  have hblow := mem_decompSet_blowup (m := fun _ : Fin 3 ↦ d₀)
    (mem_decompSet_const_three (K := K)) (fun _ ↦ hd)
  have heq : (fun i : Fin 3 ↦ 3 * ∏ j ∈ ({i}ᶜ : Finset (Fin 3)), d₀) =
      (fun _ : Fin 3 ↦ 3 * d₀ ^ 2) := funext fun i ↦ by
    have hcard : ({i}ᶜ : Finset (Fin 3)).card = 2 := by fin_cases i <;> decide
    simp [Finset.prod_const, hcard]
  simpa only [heq] using hblow

/-- Lemma 3.11 (`lem:333-blowup`, Zariski-open form): for any infinite field `K` and positive
integer `d₀`, there is a nonempty Zariski-open locus of triples of `3 * d₀ ^ 2`-dimensional
subspaces of `Matrix (Fin (3 * d₀)) (Fin (3 * d₀)) K` whose slot-tensored subspaces form a
direct-sum decomposition of `K^{3d₀, 3d₀, 3d₀}`. -/
theorem exists_isOpen_nonempty_spaceDecomp_333_blowup {K : Type u} [Field K] [Infinite K]
    {d₀ : ℕ} (hd : 0 < d₀) :
    ∃ 𝒢 : Set (∀ _ : Fin 3, Grassmannian K (3 * d₀ ^ 2)
        (Matrix (Fin (3 * d₀)) (Fin (3 * d₀)) K)),
      @IsOpen _ (grassmannianTupleZariskiTopology K (fun _ : Fin 3 ↦ 3 * d₀ ^ 2)
        (fun _ : Fin 3 ↦ Matrix (Fin (3 * d₀)) (Fin (3 * d₀)) K)) 𝒢 ∧
      𝒢.Nonempty ∧ ∀ W ∈ 𝒢,
        matSlotSubmodule1 (fun _ : Fin 3 ↦ 3 * d₀) (W 0).submodule ⊔
          matSlotSubmodule2 (fun _ : Fin 3 ↦ 3 * d₀) (W 1).submodule ⊔
          matSlotSubmodule3 (fun _ : Fin 3 ↦ 3 * d₀) (W 2).submodule = ⊤ ∧
        iSupIndep ![matSlotSubmodule1 (fun _ : Fin 3 ↦ 3 * d₀) (W 0).submodule,
          matSlotSubmodule2 (fun _ : Fin 3 ↦ 3 * d₀) (W 1).submodule,
          matSlotSubmodule3 (fun _ : Fin 3 ↦ 3 * d₀) (W 2).submodule] :=
  exists_matSlotSubmodule_of_mem_decompSet (mem_decompSet_333_blowup hd)

/-- Lemma 3.11 (`lem:333-blowup`, existential form): for any infinite field `K` and positive
integer `d₀`, there exist `3 * d₀ ^ 2`-dimensional subspaces `X₁, X₂, X₃ ⊆ Matrix (Fin (3 * d₀))
(Fin (3 * d₀)) K` whose slot-tensored subspaces form a direct-sum decomposition of
`K^{3d₀, 3d₀, 3d₀}`. -/
theorem exists_spaceDecomp_333_blowup {K : Type u} [Field K] [Infinite K] {d₀ : ℕ} (hd : 0 < d₀) :
    ∃ X₁ X₂ X₃ : Submodule K (Matrix (Fin (3 * d₀)) (Fin (3 * d₀)) K),
      Module.finrank K X₁ = 3 * d₀ ^ 2 ∧ Module.finrank K X₂ = 3 * d₀ ^ 2 ∧
      Module.finrank K X₃ = 3 * d₀ ^ 2 ∧
      matSlotSubmodule1 (fun _ : Fin 3 ↦ 3 * d₀) X₁ ⊔
        matSlotSubmodule2 (fun _ : Fin 3 ↦ 3 * d₀) X₂ ⊔
        matSlotSubmodule3 (fun _ : Fin 3 ↦ 3 * d₀) X₃ = ⊤ ∧
      iSupIndep ![matSlotSubmodule1 (fun _ : Fin 3 ↦ 3 * d₀) X₁,
        matSlotSubmodule2 (fun _ : Fin 3 ↦ 3 * d₀) X₂,
        matSlotSubmodule3 (fun _ : Fin 3 ↦ 3 * d₀) X₃] := by
  obtain ⟨_, _, ⟨W, hW⟩, h𝒢⟩ := exists_isOpen_nonempty_spaceDecomp_333_blowup (K := K) hd
  rcases h𝒢 W hW with ⟨htop, hindep⟩
  exact ⟨(W 0).submodule, (W 1).submodule, (W 2).submodule,
    (W 0).finrank_submodule, (W 1).finrank_submodule, (W 2).finrank_submodule, htop, hindep⟩

end Papers.arxiv_2205_15168

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.IrreducibleLeafMatrices

/-!
# L-Subsets, Unique-CNAT Characterization, and Enumeration

This module characterizes the permutation matrices realized as the leaf matrix of a unique
complete non-ambiguous matrix (CNM) and proves that there are `2 ^ (n - 2)` such permutations
for every `2 ≤ n`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.lSubset`, `mem_lSubset`, `permLSubsetCount`,
  `permLSubsetCount_def`: `k`-th L-subsets of `Fin n × Fin n` and leaf counts on L-subsets.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.perm_ne_self_of_existsUnique_cnm` and
  `existsUnique_cnm_one_fixedPoint`: no fixed points for unique-CNM permutations of size
  `2 ≤ n`, together with the `n = 1` boundary witness.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.permLSubsetCount_last` and
  `permLSubsetCount_eq_one_of_existsUnique_cnm`: leaf counts on the final and intermediate
  L-subsets for permutations realizing a unique CNM.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.existsUnique_cnm_iff_lSubset_and_no_diag` and
  `decidableExistsUniqueCNMPerm`: exact characterization and decidability of unique-CNM
  realizability for `2 ≤ n`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.card_perm_existsUnique_cnm` and
  `card_perm_existsUnique_cnm_one`: exact count `2 ^ (n - 2)` for `2 ≤ n` and boundary count `1`
  at `n = 1`.

## Source correspondence

Corresponds to the second half of Section 3 (Definition 3.7, Lemma 3.8, Remark 3.9,
Lemma 3.10, Theorem 3.11, and Corollary 3.12) of Daniel Chen and Sebastian Ohlig,
*Associated Permutations of Complete Non-Ambiguous Trees*, `arXiv:2210.11117v2`.

## Formalization Notes

- Lemma 3.8 (`main.tex`, line 345), Theorem 3.11 (`main.tex`, line 382), and
  Corollary 3.12 (`main.tex`, line 400) omit the standing hypothesis `2 ≤ n`: for `n = 1`,
  `CNM.one` is the unique `1 × 1` CNM and its associated permutation fixes `0`, witnessed by
  `existsUnique_cnm_one_fixedPoint` and `card_perm_existsUnique_cnm_one` (`1` unique-CNM
  permutation rather than `2⁻¹`).
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

/-! ### Transpose Symmetry for Uniqueness -/

private lemma existsUnique_cnm_symm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∃! M : CNM n, M.perm = σ.symm) ↔ (∃! M : CNM n, M.perm = σ) := by
  have hdir : ∀ τ : Equiv.Perm (Fin n),
      (∃! M : CNM n, M.perm = τ) → (∃! M : CNM n, M.perm = τ.symm) := by
    rintro τ ⟨M, hM, huniq⟩
    refine ⟨M.transpose, ?_, fun M' hM' ↦ ?_⟩
    · dsimp only
      rw [CNM.transpose_perm, hM]
    · dsimp only at hM'
      have h1 : M'.transpose = M :=
        huniq _ (by dsimp only; rw [CNM.transpose_perm, hM', Equiv.symm_symm])
      rw [← CNM.transpose_transpose M', h1]
  exact ⟨fun h ↦ Equiv.symm_symm σ ▸ hdir σ.symm h, hdir σ⟩

/-! ### L-Subsets and Leaf Counts -/

/-- The `k`-th L-subset of `Fin n × Fin n`, consisting of entries `(i, j)` in row `k` with `j ≤ k`
or in column `k` with `i ≤ k`. -/
def lSubset (n : ℕ) (k : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ (p.1 = k ∧ p.2 ≤ k) ∨ (p.2 = k ∧ p.1 ≤ k)

@[simp]
theorem mem_lSubset {n : ℕ} {k : Fin n} {p : Fin n × Fin n} :
    p ∈ lSubset n k ↔ (p.1 = k ∧ p.2 ≤ k) ∨ (p.2 = k ∧ p.1 ≤ k) := by
  simp [lSubset]

/-- The number of leaves `(i, σ i)` of a permutation `σ` lying in the `k`-th L-subset. -/
def permLSubsetCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : ℕ :=
  ((lSubset n k).filter fun p ↦ σ p.1 = p.2).card

theorem permLSubsetCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    permLSubsetCount σ k = ((lSubset n k).filter fun p ↦ σ p.1 = p.2).card := by
  rw [permLSubsetCount]

private lemma permLSubsetCount_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    permLSubsetCount σ.symm k = permLSubsetCount σ k := by
  refine Finset.card_bij (fun p _ ↦ p.swap) (fun ⟨r, c⟩ hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun ⟨r, c⟩ hp ↦ ?_)
  · rcases Finset.mem_filter.mp hp with ⟨hl, heq⟩
    rw [mem_lSubset] at hl
    refine Finset.mem_filter.mpr ⟨mem_lSubset.mpr hl.symm, ?_⟩
    have heq' : σ.symm r = c := heq
    change σ c = r
    rw [← heq', σ.apply_symm_apply]
  · rcases Finset.mem_filter.mp hp with ⟨hl, heq⟩
    rw [mem_lSubset] at hl
    refine ⟨(c, r), Finset.mem_filter.mpr ⟨mem_lSubset.mpr hl.symm, ?_⟩, rfl⟩
    have heq' : σ r = c := heq
    change σ.symm c = r
    rw [← heq', σ.symm_apply_apply]

private lemma permLSubsetCount_eq_of_ne_self {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : Fin n}
    (hne : σ k ≠ k) :
    permLSubsetCount σ k = (if σ k < k then 1 else 0) + (if σ.symm k < k then 1 else 0) := by
  let A : Finset (Fin n × Fin n) := if σ k < k then {(k, σ k)} else ∅
  let B : Finset (Fin n × Fin n) := if σ.symm k < k then {(σ.symm k, k)} else ∅
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B] at hpA hpB
    split_ifs at hpA hpB
    · exact hne (Prod.mk.inj ((Finset.mem_singleton.mp hpA).symm.trans
        (Finset.mem_singleton.mp hpB))).2
    · exact absurd hpB (Finset.notMem_empty _)
    · exact absurd hpA (Finset.notMem_empty _)
    · exact absurd hpA (Finset.notMem_empty _)
  have hunion : ((lSubset n k).filter fun p ↦ σ p.1 = p.2) = A ∪ B := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, mem_lSubset, Finset.mem_union, A, B]
    constructor
    · rintro ⟨(⟨rfl, hle⟩ | ⟨rfl, hle⟩), rfl⟩
      · exact Or.inl (by simp only [lt_of_le_of_ne hle hne, ↓reduceIte, Finset.mem_singleton])
      · have hr : r = σ.symm (σ r) := (σ.symm_apply_apply r).symm
        have hlt : σ.symm (σ r) < σ r := lt_of_le_of_ne (hr ▸ hle) fun h ↦
          hne (by have := congrArg σ h; rw [σ.apply_symm_apply] at this; exact this.symm)
        refine Or.inr ?_
        simp only [hlt, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq, and_true]
        exact hr
    · rintro (h | h) <;> split_ifs at h with hlt
      · rcases Prod.mk.inj (Finset.mem_singleton.mp h) with ⟨rfl, rfl⟩
        exact ⟨Or.inl ⟨rfl, le_of_lt hlt⟩, rfl⟩
      · exact absurd h (Finset.notMem_empty _)
      · rcases Prod.mk.inj (Finset.mem_singleton.mp h) with ⟨rfl, hck⟩
        rw [hck]
        exact ⟨Or.inr ⟨rfl, le_of_lt hlt⟩, σ.apply_symm_apply k⟩
      · exact absurd h (Finset.notMem_empty _)
  rw [permLSubsetCount_def, hunion, Finset.card_union_of_disjoint hdisj]
  have hA : A.card = if σ k < k then 1 else 0 := by dsimp only [A]; split_ifs <;> simp
  have hB : B.card = if σ.symm k < k then 1 else 0 := by dsimp only [B]; split_ifs <;> simp
  rw [hA, hB]

/-- For `2 ≤ n`, any fixed-point-free permutation `σ` on `Fin n` has exactly two leaves in the
last L-subset. -/
theorem permLSubsetCount_last {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hdiag : ∀ i : Fin n, σ i ≠ i) : permLSubsetCount σ ⟨n - 1, by omega⟩ = 2 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have h1 : σ last < last := by
    rw [Fin.lt_def]
    have hlt := (σ last).isLt
    have hne : (σ last).val ≠ n - 1 := fun hv ↦ hdiag last (Fin.ext hv)
    change (σ last).val < n - 1
    omega
  have h2 : σ.symm last < last := by
    rw [Fin.lt_def]
    have hlt := (σ.symm last).isLt
    have hne : (σ.symm last).val ≠ n - 1 := fun hv ↦ hdiag last <| by
      have := congrArg σ (Fin.ext hv : σ.symm last = last)
      rw [σ.apply_symm_apply] at this
      exact this.symm
    change (σ.symm last).val < n - 1
    omega
  rw [permLSubsetCount_eq_of_ne_self σ (hdiag last)]
  simp [h1, h2]

/-! ### Last-Index Permutation Reduction -/

private lemma orderEmb_val_eq_of_lt_mem {n k : ℕ} (f : Fin k ↪o Fin n)
    {y : Fin k} (hdown : ∀ a : Fin n, a < f y → a ∈ Set.range f) :
    (f y).val = y.val := by
  symm
  rw [← Finset.card_range y.val, ← Finset.card_range (f y).val]
  refine Finset.card_bij (fun m hm ↦ (f ⟨m, lt_trans (Finset.mem_range.mp hm) y.isLt⟩).val)
    (fun m hm ↦ Finset.mem_range.mpr (f.strictMono (Finset.mem_range.mp hm)))
    (fun _ _ _ _ heq ↦ congrArg Fin.val (f.injective (Fin.ext heq))) (fun a ha ↦ ?_)
  have ha_lt : ⟨a, lt_trans (Finset.mem_range.mp ha) (f y).isLt⟩ < f y := Finset.mem_range.mp ha
  rcases hdown _ ha_lt with ⟨z, hz⟩
  exact ⟨z.val, Finset.mem_range.mpr (f.strictMono.lt_iff_lt.mp (hz.symm ▸ ha_lt)),
    congrArg Fin.val hz⟩

private def extendPermFixLast {n : ℕ} (σ' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun x ↦ (σ' x).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun y ↦ (σ'.symm y).castSucc)
  left_inv := Fin.lastCases (by simp) (fun x ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun y ↦ by simp)

private lemma extendPermFixLast_castSucc {n : ℕ} (σ' : Equiv.Perm (Fin n)) (x : Fin n) :
    extendPermFixLast σ' x.castSucc = (σ' x).castSucc := by
  simp [extendPermFixLast]

private lemma extendPermFixLast_last {n : ℕ} (σ' : Equiv.Perm (Fin n)) :
    extendPermFixLast σ' (Fin.last n) = Fin.last n := by
  simp [extendPermFixLast]

private def restrictPermFixLast {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hlast : τ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun x := (τ x.castSucc).castPred
    (fun heq ↦ Fin.castSucc_ne_last x (τ.injective (heq.trans hlast.symm)))
  invFun y := (τ.symm y.castSucc).castPred (fun heq ↦ Fin.castSucc_ne_last y
    (τ.symm.injective (heq.trans (by
      have := congrArg τ.symm hlast; rw [τ.symm_apply_apply] at this; exact this))))
  left_inv x := Fin.castSucc_injective _ (by simp [Fin.castSucc_castPred])
  right_inv y := Fin.castSucc_injective _ (by simp [Fin.castSucc_castPred])

private def reducePermLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  restrictPermFixLast (Equiv.swap (σ (Fin.last n)) (Fin.last n) * σ) (by simp)

private lemma reducePermLast_castSucc {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n) :
    (reducePermLast σ x).castSucc = Equiv.swap (σ (Fin.last n)) (Fin.last n) (σ x.castSucc) := by
  simp [reducePermLast, restrictPermFixLast, Fin.castSucc_castPred]

private lemma extendPermFixLast_reducePermLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    extendPermFixLast (reducePermLast σ) = Equiv.swap (σ (Fin.last n)) (Fin.last n) * σ := by
  refine Equiv.ext (Fin.lastCases (by simp [extendPermFixLast_last]) fun x ↦ ?_)
  rw [extendPermFixLast_castSucc, reducePermLast_castSucc]
  rfl

private lemma reducePermLast_symm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    reducePermLast σ.symm = (reducePermLast σ).symm := by
  refine Equiv.ext fun y ↦ Fin.castSucc_injective _ ?_
  have h1 := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f y.castSucc)
    (extendPermFixLast_reducePermLast σ.symm)
  have h2 := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f.symm y.castSucc)
    (extendPermFixLast_reducePermLast σ)
  simp only [extendPermFixLast_castSucc] at h1
  have h2' : ((reducePermLast σ).symm y).castSucc =
      σ.symm (Equiv.swap (σ (Fin.last n)) (Fin.last n) y.castSucc) := by
    have : ((reducePermLast σ).symm y).castSucc =
        (extendPermFixLast (reducePermLast σ)).symm y.castSucc := by
      simp [extendPermFixLast]
    rw [this, h2]
    rfl
  rw [h1, h2', Equiv.Perm.mul_apply]
  by_cases hy : y.castSucc = σ (Fin.last n)
  · rw [hy, Equiv.swap_apply_left, Equiv.symm_apply_apply, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne hy (Fin.castSucc_ne_last y),
      Equiv.swap_apply_of_ne_of_ne (fun heq ↦ Fin.castSucc_ne_last y (σ.symm.injective heq))
        (fun heq ↦ hy (by rw [← heq, σ.apply_symm_apply]))]

private lemma enclosedRows_eq_empty_of_existsUnique {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (huniq : ∃! M : CNM n, M.perm = σ) : enclosedRows hn σ = ∅ := by
  have hirr := (exists_cnm_perm_eq_iff_isIrreduciblePerm (by omega) σ).mp huniq.exists
  obtain ⟨M', hM'⟩ := (exists_cnm_perm_eq_iff_isIrreduciblePerm (stepSize_pos hn hirr)
    (stepPerm hn σ hirr)).mpr (isIrreduciblePerm_stepPerm hn σ hirr)
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  exact mkStepCNM_ne_of_choice_ne hn hirr M' hM'
    (fun h ↦ Bool.noConfusion (congrFun h ⟨i, hi⟩) :
      (fun _ : enclosedRows hn σ ↦ true) ≠ fun _ ↦ false)
    (huniq.unique (mkStepCNM_perm hn σ hirr M' hM' _) (mkStepCNM_perm hn σ hirr M' hM' _))

private lemma existsUnique_reducePermLast_of_existsUnique {m : ℕ} (hm : 1 ≤ m)
    {σ : Equiv.Perm (Fin (m + 1))} (huniq : ∃! M : CNM (m + 1), M.perm = σ) :
    ∃! M' : CNM m, M'.perm = reducePermLast σ := by
  have hn : 2 ≤ m + 1 := by omega
  have hirr := (exists_cnm_perm_eq_iff_isIrreduciblePerm (by omega) σ).mp huniq.exists
  have hE := enclosedRows_eq_empty_of_existsUnique hn huniq
  have hsize : stepSize hn σ = m := by
    have hU : unmarkedRows hn σ = Finset.univ.erase (stepLast hn) := by
      ext i
      simp [mem_unmarkedRows, hE]
    rw [stepSize_def, hU, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hrow_rng : ∀ a : Fin (m + 1), a ∈ unmarkedRows hn σ → a ∈ Set.range (rowEmb hn σ) := by
    intro a ha
    have himg : (Finset.univ.image (rowEmb hn σ)).card = (unmarkedRows hn σ).card := by
      rw [Finset.card_image_of_injective _ (rowEmb hn σ).injective, Finset.card_univ,
        Fintype.card_fin, stepSize_def]
    have hsub : Finset.univ.image (rowEmb hn σ) ⊆ unmarkedRows hn σ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact rowEmb_mem hn σ y
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rcases Finset.mem_image.mp (heq.symm ▸ ha) with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  have hcol_rng : ∀ b : Fin (m + 1), b ∈ unmarkedCols hn σ → b ∈ Set.range (colEmb hn σ) := by
    intro b hb
    have himg : (Finset.univ.image (colEmb hn σ)).card = (unmarkedCols hn σ).card := by
      rw [Finset.card_image_of_injective _ (colEmb hn σ).injective, Finset.card_univ,
        Fintype.card_fin, unmarkedCols_card]
    have hsub : Finset.univ.image (colEmb hn σ) ⊆ unmarkedCols hn σ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact colEmb_mem hn σ y
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rcases Finset.mem_image.mp (heq.symm ▸ hb) with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  have hrow : ∀ x : Fin (stepSize hn σ), (rowEmb hn σ x).val = x.val := fun x ↦ by
    have hlt_x : rowEmb hn σ x < stepLast hn := by
      have hne := ((mem_unmarkedRows hn σ _).mp (rowEmb_mem hn σ x)).1
      have hlt := (rowEmb hn σ x).isLt
      have hne' : (rowEmb hn σ x).val ≠ (m + 1) - 1 :=
        fun hv ↦ hne (Fin.ext (hv.trans (stepLast_val hn).symm))
      rw [Fin.lt_def, stepLast_val]
      omega
    exact orderEmb_val_eq_of_lt_mem (rowEmb hn σ) fun a ha ↦ hrow_rng a
      ((mem_unmarkedRows hn σ a).mpr ⟨ne_of_lt (lt_trans ha hlt_x), hE ▸ Finset.notMem_empty a⟩)
  have hcol : ∀ y : Fin (stepSize hn σ), (colEmb hn σ y).val = y.val := fun y ↦ by
    have hlt_y : colEmb hn σ y < stepLast hn := by
      have hne := ((mem_unmarkedCols hn σ _).mp (colEmb_mem hn σ y)).1
      have hlt := (colEmb hn σ y).isLt
      have hne' : (colEmb hn σ y).val ≠ (m + 1) - 1 :=
        fun hv ↦ hne (Fin.ext (hv.trans (stepLast_val hn).symm))
      rw [Fin.lt_def, stepLast_val]
      omega
    exact orderEmb_val_eq_of_lt_mem (colEmb hn σ) fun b hb ↦ hcol_rng b
      ((mem_unmarkedCols hn σ b).mpr ⟨ne_of_lt (lt_trans hb hlt_y), by simp [hE]⟩)
  have huniqS : ∃! M' : CNM (stepSize hn σ), M'.perm = stepPerm hn σ hirr :=
    existsUnique_of_exists_of_unique
      ((exists_cnm_perm_eq_iff_isIrreduciblePerm (stepSize_pos hn hirr) _).mpr
        (isIrreduciblePerm_stepPerm hn σ hirr))
      fun M₁' M₂' h₁ h₂ ↦ mkStepCNM_injective hn hirr h₁ h₂ (fun _ ↦ false) (fun _ ↦ false)
        (huniq.unique (mkStepCNM_perm hn σ hirr M₁' h₁ _) (mkStepCNM_perm hn σ hirr M₂' h₂ _))
  have hperm : ∀ x : Fin (stepSize hn σ),
      (stepPerm hn σ hirr x).val = (reducePermLast σ (x.cast hsize)).val := by
    intro x
    let xm : Fin m := x.cast hsize
    have hrx : rowEmb hn σ x = xm.castSucc := Fin.ext (hrow x)
    have hcs_eq := reducePermLast_castSucc σ xm
    have hlast_eq : stepLast hn = Fin.last m := Fin.ext (stepLast_val hn)
    by_cases hx : rowEmb hn σ x = stepRow₀ hn σ
    · rw [← hcol, colEmb_stepPerm_of_rowEmb_eq hn hirr hx, stepCol₀_def, hlast_eq]
      have h1 : σ xm.castSucc = Fin.last m := by
        rw [← hrx, hx, stepRow₀_def, hlast_eq, σ.apply_symm_apply]
      rw [h1, Equiv.swap_apply_right] at hcs_eq
      exact (congrArg Fin.val hcs_eq).symm
    · rw [← hcol, colEmb_stepPerm_of_rowEmb_ne hn hirr hx, hrx]
      have hne_last : σ xm.castSucc ≠ Fin.last m := fun heq ↦ hx <| by
        rw [hrx, stepRow₀_def, hlast_eq]
        exact σ.injective (heq.trans (σ.apply_symm_apply _).symm)
      have hne_c₀ : σ xm.castSucc ≠ σ (Fin.last m) := fun heq ↦
        Fin.castSucc_ne_last xm (σ.injective heq)
      rw [Equiv.swap_apply_of_ne_of_ne hne_c₀ hne_last] at hcs_eq
      exact (congrArg Fin.val hcs_eq).symm
  have hcast : ∀ (k : ℕ) (hk : k = m) (τ : Equiv.Perm (Fin k)),
      (∃! M' : CNM k, M'.perm = τ) →
      (∀ x : Fin k, (τ x).val = (reducePermLast σ (x.cast hk)).val) →
      ∃! M' : CNM m, M'.perm = reducePermLast σ := by
    rintro _ rfl τ hτ hpeq
    have : τ = reducePermLast σ := Equiv.ext fun x ↦ Fin.ext (hpeq x)
    rwa [this] at hτ
  exact hcast (stepSize hn σ) hsize (stepPerm hn σ hirr) huniqS hperm

/-! ### Fixed-Point Absence and L-Subset Counts for Unique-CNM Permutations -/

/-- Boundary witness at `n = 1`: `CNM.one` is the unique `1 × 1` CNM, and its associated
permutation `1` fixes `0`. -/
theorem existsUnique_cnm_one_fixedPoint :
    (∃! M : CNM 1, M.perm = 1) ∧ (1 : Equiv.Perm (Fin 1)) 0 = 0 := by
  refine ⟨⟨CNM.one, CNM.one_perm, fun M _ ↦ ?_⟩, rfl⟩
  ext ⟨r, c⟩
  fin_cases r
  fin_cases c
  exact ⟨fun _ ↦ CNM.one.root_mem, fun _ ↦ M.root_mem⟩

/-- If `2 ≤ n` and `σ` is the associated permutation of a unique `CNM n`, then `σ` has no fixed
points (no leaves on the main diagonal). -/
theorem perm_ne_self_of_existsUnique_cnm {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (h : ∃! M : CNM n, M.perm = σ) (i : Fin n) : σ i ≠ i := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hirr := (exists_cnm_perm_eq_iff_isIrreduciblePerm (by omega) σ).mp h.exists
    have hrc := stepRow₀_lt_and_stepCol₀_lt hn hirr
    have hlast : stepLast hn = Fin.last m := Fin.ext (stepLast_val hn)
    rw [stepRow₀_def, stepCol₀_def, hlast] at hrc
    rcases Nat.eq_or_lt_of_le hn with hm1 | hm2
    · have hm : m = 1 := by omega
      subst hm
      have hc0 : σ 1 = 0 := Fin.ext (by
        have hlt : (σ 1).val < 1 := hrc.2
        change (σ 1).val = 0
        omega)
      have hr0 : σ 0 = 1 := by
        have hs : σ.symm 1 = 0 := Fin.ext (by
          have hlt : (σ.symm 1).val < 1 := hrc.1
          change (σ.symm 1).val = 0
          omega)
        simpa using (congrArg σ hs).symm
      fin_cases i
      · change σ 0 ≠ 0; rw [hr0]; decide
      · change σ 1 ≠ 1; rw [hc0]; decide
    · have hdiag' := ih (by omega) (existsUnique_reducePermLast_of_existsUnique (by omega) h)
      refine Fin.lastCases (ne_of_lt hrc.2) (fun x heq ↦ ?_) i
      have hne_last : σ x.castSucc ≠ Fin.last m := heq.symm ▸ Fin.castSucc_ne_last x
      have hne_c₀ : σ x.castSucc ≠ σ (Fin.last m) := fun h' ↦
        Fin.castSucc_ne_last x (σ.injective h')
      have hfix : (reducePermLast σ x).castSucc = x.castSucc := by
        rw [reducePermLast_castSucc, Equiv.swap_apply_of_ne_of_ne hne_c₀ hne_last, heq]
      exact hdiag' x (Fin.castSucc_injective _ hfix)

private lemma permLSubsetCount_reducePermLast {n : ℕ} (hn : 2 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hr₀ : τ ⟨n - 1, by omega⟩ = Fin.last n) (hc₀ : τ (Fin.last n) < ⟨n - 1, by omega⟩)
    (hdiag : ∀ i : Fin (n + 1), τ i ≠ i) (hdiag' : ∀ i : Fin n, reducePermLast τ i ≠ i)
    (k' : Fin n) (hk' : k'.val + 1 < n) :
    permLSubsetCount τ k'.castSucc = permLSubsetCount (reducePermLast τ) k' := by
  let k₀ : Fin (n + 1) := ⟨n - 1, by omega⟩
  have hcs_lt : k'.castSucc < k₀ := by change k'.val < n - 1; omega
  have hiff₁ : τ k'.castSucc < k'.castSucc ↔ reducePermLast τ k' < k' := by
    have hval : (reducePermLast τ k').castSucc = τ k'.castSucc := by
      rw [reducePermLast_castSucc,
        Equiv.swap_apply_of_ne_of_ne (fun h' ↦ Fin.castSucc_ne_last k' (τ.injective h'))
          (fun h' ↦ ne_of_lt hcs_lt (τ.injective (h'.trans hr₀.symm)))]
    rw [← hval]
    exact Fin.castSucc_lt_castSucc_iff
  have hiff₂ : τ.symm k'.castSucc < k'.castSucc ↔ (reducePermLast τ).symm k' < k' := by
    rw [← reducePermLast_symm]
    by_cases hkc : k'.castSucc = τ (Fin.last n)
    · have h1 : ¬ τ.symm k'.castSucc < k'.castSucc := by
        rw [hkc, τ.symm_apply_apply]
        exact not_lt_of_ge (Fin.le_last _)
      have h2 : ¬ reducePermLast τ.symm k' < k' := by
        rw [← Fin.castSucc_lt_castSucc_iff, reducePermLast_castSucc, hkc, τ.symm_apply_apply,
          Equiv.swap_apply_right, show τ.symm (Fin.last n) = k₀ from by
            rw [← hr₀, τ.symm_apply_apply]]
        exact not_lt_of_gt hc₀
      simp [h1, h2]
    · have hval : (reducePermLast τ.symm k').castSucc = τ.symm k'.castSucc := by
        rw [reducePermLast_castSucc,
          Equiv.swap_apply_of_ne_of_ne (fun h' ↦ Fin.castSucc_ne_last k' (τ.symm.injective h'))
            (fun h' ↦ hkc (by rw [← h', τ.apply_symm_apply]))]
      rw [← hval]
      exact Fin.castSucc_lt_castSucc_iff
  rw [permLSubsetCount_eq_of_ne_self τ (hdiag k'.castSucc),
    permLSubsetCount_eq_of_ne_self (reducePermLast τ) (hdiag' k')]
  simp only [hiff₁, hiff₂]

private lemma permLSubsetCount_pred_eq_one {n : ℕ} (hn : 2 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hr₀ : τ ⟨n - 1, by omega⟩ = Fin.last n) (hc₀ : τ (Fin.last n) < ⟨n - 1, by omega⟩)
    (hdiag : ∀ i : Fin (n + 1), τ i ≠ i) : permLSubsetCount τ ⟨n - 1, by omega⟩ = 1 := by
  let k₀ : Fin (n + 1) := ⟨n - 1, by omega⟩
  rw [permLSubsetCount_eq_of_ne_self τ (hdiag k₀)]
  have h1 : ¬ τ k₀ < k₀ := by
    rw [hr₀]
    exact not_lt_of_ge (Fin.le_last _)
  have h2 : τ.symm k₀ < k₀ := by
    have hv1 : (τ.symm k₀).val ≠ n := fun hv ↦ ne_of_lt hc₀ <| by
      have := congrArg τ (Fin.ext hv : τ.symm k₀ = Fin.last n)
      rw [τ.apply_symm_apply] at this
      exact this.symm
    have hv2 : (τ.symm k₀).val ≠ n - 1 := fun hv ↦ hdiag k₀ <| by
      have := congrArg τ (Fin.ext hv : τ.symm k₀ = k₀)
      rw [τ.apply_symm_apply] at this
      exact this.symm
    have := (τ.symm k₀).isLt
    change (τ.symm k₀).val < n - 1
    omega
  simp [h1, h2]

/-- If `σ` is the associated permutation of a unique `CNM n`, then every intermediate L-subset
(`0 < k.val` and `k.val + 1 < n`) contains exactly one leaf of `σ`. -/
theorem permLSubsetCount_eq_one_of_existsUnique_cnm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : ∃! M : CNM n, M.perm = σ) (k : Fin n) (hk₁ : 0 < k.val) (hk₂ : k.val + 1 < n) :
    permLSubsetCount σ k = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hn : 2 ≤ m + 1 := by omega
    have hm : 2 ≤ m := by omega
    have huniq' := existsUnique_reducePermLast_of_existsUnique (by omega) h
    have hdiag := perm_ne_self_of_existsUnique_cnm hn h
    have hE := enclosedRows_eq_empty_of_existsUnique hn h
    have hE' := enclosedRows_eq_empty_of_existsUnique hm huniq'
    let k₀ : Fin (m + 1) := ⟨m - 1, by omega⟩
    let k₀' : Fin m := ⟨m - 1, by omega⟩
    have hk₀_cs : k₀'.castSucc = k₀ := rfl
    have hrc : σ k₀ = Fin.last m ∨ σ (Fin.last m) = k₀ := by
      by_contra hneither
      push Not at hneither
      have hr_lt : σ.symm (Fin.last m) < k₀ := by
        have h1 : (σ.symm (Fin.last m)).val ≠ m := fun hv ↦ hdiag (Fin.last m) <| by
          have := congrArg σ (Fin.ext hv : σ.symm (Fin.last m) = Fin.last m)
          rw [σ.apply_symm_apply] at this
          exact this.symm
        have h2 : (σ.symm (Fin.last m)).val ≠ m - 1 := fun hv ↦ hneither.1 <| by
          have := congrArg σ (Fin.ext hv : σ.symm (Fin.last m) = k₀)
          rw [σ.apply_symm_apply] at this
          exact this.symm
        have := (σ.symm (Fin.last m)).isLt
        change (σ.symm (Fin.last m)).val < m - 1
        omega
      have hc_lt : σ (Fin.last m) < k₀ := by
        have h1 : (σ (Fin.last m)).val ≠ m := fun hv ↦ hdiag (Fin.last m) (Fin.ext hv)
        have h2 : (σ (Fin.last m)).val ≠ m - 1 := fun hv ↦ hneither.2 (Fin.ext hv)
        have := (σ (Fin.last m)).isLt
        change (σ (Fin.last m)).val < m - 1
        omega
      let r' : Fin m := ⟨(σ.symm (Fin.last m)).val, lt_trans hr_lt (by change m - 1 < m; omega)⟩
      let c' : Fin m := ⟨(σ (Fin.last m)).val, lt_trans hc_lt (by change m - 1 < m; omega)⟩
      have hred_r' : reducePermLast σ r' = c' := Fin.castSucc_injective _ (by
        rw [reducePermLast_castSucc, show r'.castSucc = σ.symm (Fin.last m) from rfl,
          σ.apply_symm_apply, Equiv.swap_apply_right]
        rfl)
      have hlast : stepLast hn = Fin.last m := Fin.ext (stepLast_val hn)
      have hlast' : stepLast hm = k₀' := Fin.ext (stepLast_val hm)
      have hσk₀_lt : σ k₀ < σ (Fin.last m) := by
        have hle : σ k₀ ≤ σ (Fin.last m) := by
          by_contra hgt
          push Not at hgt
          have henc : k₀ ∈ enclosedRows hn σ := by
            rw [mem_enclosedRows, stepRow₀_def, stepCol₀_def, hlast]
            exact ⟨hr_lt, by rw [Fin.lt_def]; change m - 1 < m; omega, hgt⟩
          exact Finset.notMem_empty k₀ (hE ▸ henc)
        exact lt_of_le_of_ne hle fun heq ↦
          (by change m - 1 ≠ m; omega : k₀.val ≠ (Fin.last m).val)
            (congrArg Fin.val (σ.injective heq))
      have hc₁_lt : reducePermLast σ k₀' < c' := by
        rw [← Fin.castSucc_lt_castSucc_iff, reducePermLast_castSucc, hk₀_cs,
          Equiv.swap_apply_of_ne_of_ne (ne_of_lt hσk₀_lt) hneither.1]
        exact hσk₀_lt
      have hr₁_lt : (reducePermLast σ).symm k₀' < r' := by
        rw [← reducePermLast_symm, ← Fin.castSucc_lt_castSucc_iff, reducePermLast_castSucc, hk₀_cs]
        have hne_l : σ.symm k₀ ≠ Fin.last m := fun heq ↦ hneither.2 <| by
          have := congrArg σ heq
          rw [σ.apply_symm_apply] at this
          exact this.symm
        have hsk_lt : σ.symm k₀ < σ.symm (Fin.last m) := by
          have hle : σ.symm k₀ ≤ σ.symm (Fin.last m) := by
            by_contra hgt
            push Not at hgt
            have henc : σ.symm k₀ ∈ enclosedRows hn σ := by
              rw [mem_enclosedRows, stepRow₀_def, stepCol₀_def, hlast, σ.apply_symm_apply]
              refine ⟨hgt, Fin.lt_def.mpr ?_, hc_lt⟩
              have hv_ne : (σ.symm k₀).val ≠ m := fun h ↦ hne_l (Fin.ext h)
              have hv_lt := (σ.symm k₀).isLt
              change (σ.symm k₀).val < m
              omega
            exact Finset.notMem_empty (σ.symm k₀) (hE ▸ henc)
          exact lt_of_le_of_ne hle fun heq ↦ by
            have := congrArg σ heq
            rw [σ.apply_symm_apply, σ.apply_symm_apply] at this
            have hv := congrArg Fin.val this
            change m - 1 = m at hv
            omega
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hsk_lt) hne_l]
        exact hsk_lt
      have henc' : r' ∈ enclosedRows hm (reducePermLast σ) := by
        rw [mem_enclosedRows, stepRow₀_def, stepCol₀_def, hlast']
        exact ⟨hr₁_lt, hr_lt, hred_r' ▸ hc₁_lt⟩
      exact Finset.notMem_empty r' (hE' ▸ henc')
    have hcore : ∀ τ : Equiv.Perm (Fin (m + 1)), (∃! M : CNM (m + 1), M.perm = τ) →
        τ k₀ = Fin.last m → permLSubsetCount τ k = 1 := by
      intro τ hτ hr₀
      have hτ' := existsUnique_reducePermLast_of_existsUnique (by omega) hτ
      have hd := perm_ne_self_of_existsUnique_cnm hn hτ
      have hd' := perm_ne_self_of_existsUnique_cnm hm hτ'
      have hc₀_lt : τ (Fin.last m) < k₀ := by
        have h1 : (τ (Fin.last m)).val ≠ m := fun hv ↦ hd (Fin.last m) (Fin.ext hv)
        have h2 : (τ (Fin.last m)).val ≠ m - 1 := fun hv ↦ hd' k₀' (Fin.castSucc_injective _ (by
          rw [reducePermLast_castSucc, hk₀_cs, hr₀, Equiv.swap_apply_right]
          exact Fin.ext hv))
        have := (τ (Fin.last m)).isLt
        change (τ (Fin.last m)).val < m - 1
        omega
      by_cases hk_last : k = k₀
      · rw [hk_last]
        exact permLSubsetCount_pred_eq_one hm hr₀ hc₀_lt hd
      · have hk_lt : k.val < m - 1 := by
          have hne : k.val ≠ m - 1 := fun hv ↦ hk_last (Fin.ext hv)
          omega
        let k' : Fin m := ⟨k.val, by omega⟩
        change permLSubsetCount τ k'.castSucc = 1
        rw [permLSubsetCount_reducePermLast hm hr₀ hc₀_lt hd hd' k'
          (by change k.val + 1 < m; omega)]
        exact ih hτ' k' hk₁ (by change k.val + 1 < m; omega)
    rcases hrc with hr₀ | hc₀
    · exact hcore σ h hr₀
    · rw [← permLSubsetCount_symm σ k]
      exact hcore σ.symm ((existsUnique_cnm_symm_iff σ).mpr h) (by rw [← hc₀, σ.symm_apply_apply])

/-! ### Exact Characterization and Enumeration of Unique-CNM Permutations -/

private def isUniqueCNMPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ k : Fin n, 0 < k.val → k.val + 1 < n → permLSubsetCount σ k = 1) ∧ (∀ i : Fin n, σ i ≠ i)

private instance instDecidableIsUniqueCNMPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Decidable (isUniqueCNMPerm σ) := by
  unfold isUniqueCNMPerm
  infer_instance

private lemma isUniqueCNMPerm_symm {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : isUniqueCNMPerm σ) :
    isUniqueCNMPerm σ.symm :=
  ⟨fun k hk₁ hk₂ ↦ by rw [permLSubsetCount_symm]; exact h.1 k hk₁ hk₂,
    fun i heq ↦ h.2 i (by have := congrArg σ heq; rw [σ.apply_symm_apply] at this; exact this.symm)⟩

private lemma last_case_of_isUniqueCNMPerm {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin (n + 1))}
    (h : isUniqueCNMPerm σ) :
    (σ ⟨n - 1, by omega⟩ = Fin.last n ∧ σ (Fin.last n) < ⟨n - 1, by omega⟩) ∨
    (σ (Fin.last n) = ⟨n - 1, by omega⟩ ∧ σ.symm (Fin.last n) < ⟨n - 1, by omega⟩) := by
  let k₀ : Fin (n + 1) := ⟨n - 1, by omega⟩
  have hk₀ := h.1 k₀ (by change 0 < n - 1; omega) (by change n - 1 + 1 < n + 1; omega)
  rw [permLSubsetCount_eq_of_ne_self σ (h.2 k₀)] at hk₀
  by_cases h1 : σ k₀ < k₀ <;> by_cases h2 : σ.symm k₀ < k₀ <;> simp [h1, h2] at hk₀
  · refine Or.inr ⟨?_, ?_⟩
    · have hgt : k₀ < σ.symm k₀ := lt_of_le_of_ne (le_of_not_gt h2) fun heq ↦
        h.2 k₀ (by have := congrArg σ heq; rw [σ.apply_symm_apply] at this; exact this)
      have hlast : σ.symm k₀ = Fin.last n := Fin.ext (by
        have := (σ.symm k₀).isLt
        change n - 1 < (σ.symm k₀).val at hgt
        change _ = n
        omega)
      have := congrArg σ hlast
      rw [σ.apply_symm_apply] at this
      exact this.symm
    · have hne1 : (σ.symm (Fin.last n)).val ≠ n := fun hv ↦ h.2 (Fin.last n) <| by
        have := congrArg σ (Fin.ext hv : σ.symm (Fin.last n) = Fin.last n)
        rw [σ.apply_symm_apply] at this
        exact this.symm
      have hne2 : (σ.symm (Fin.last n)).val ≠ n - 1 := fun hv ↦ by
        have := congrArg σ (Fin.ext hv : σ.symm (Fin.last n) = k₀)
        rw [σ.apply_symm_apply] at this
        have hlt : (σ k₀).val < n - 1 := h1
        rw [← this] at hlt
        change n < n - 1 at hlt
        omega
      have := (σ.symm (Fin.last n)).isLt
      change (σ.symm (Fin.last n)).val < n - 1
      omega
  · refine Or.inl ⟨?_, ?_⟩
    · have hgt : k₀ < σ k₀ := lt_of_le_of_ne (le_of_not_gt h1) (h.2 k₀).symm
      exact Fin.ext (by
        have := (σ k₀).isLt
        have hlt' : n - 1 < (σ k₀).val := hgt
        change (σ k₀).val = n
        omega)
    · have hne1 : (σ (Fin.last n)).val ≠ n := fun hv ↦ h.2 (Fin.last n) (Fin.ext hv)
      have hne2 : (σ (Fin.last n)).val ≠ n - 1 := fun hv ↦ by
        have := congrArg σ.symm (Fin.ext hv : σ (Fin.last n) = k₀)
        rw [σ.symm_apply_apply] at this
        have hlt : (σ.symm k₀).val < n - 1 := h2
        rw [← this] at hlt
        change n < n - 1 at hlt
        omega
      have := (σ (Fin.last n)).isLt
      change (σ (Fin.last n)).val < n - 1
      omega

private lemma isUniqueCNMPerm_reducePermLast {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin (n + 1))} (h : isUniqueCNMPerm σ) :
    isUniqueCNMPerm (reducePermLast σ) := by
  have hcase : ∀ τ : Equiv.Perm (Fin (n + 1)), isUniqueCNMPerm τ →
      τ ⟨n - 1, by omega⟩ = Fin.last n → τ (Fin.last n) < ⟨n - 1, by omega⟩ →
      isUniqueCNMPerm (reducePermLast τ) := by
    intro τ hτ hr₀ hc₀
    have hdiag' : ∀ i : Fin n, reducePermLast τ i ≠ i := fun i heq ↦ by
      have hcs := congrArg Fin.castSucc heq
      rw [reducePermLast_castSucc] at hcs
      by_cases hi : i.castSucc = ⟨n - 1, by omega⟩
      · rw [hi, hr₀, Equiv.swap_apply_right] at hcs
        exact ne_of_lt hc₀ hcs
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h' ↦ Fin.castSucc_ne_last i (τ.injective h'))
          (fun h' ↦ hi (τ.injective (h'.trans hr₀.symm)))] at hcs
        exact hτ.2 i.castSucc hcs
    refine ⟨fun k hk₁ hk₂ ↦ ?_, hdiag'⟩
    rw [← permLSubsetCount_reducePermLast hn hr₀ hc₀ hτ.2 hdiag' k hk₂]
    exact hτ.1 k.castSucc hk₁ (by change k.val + 1 < n + 1; omega)
  rcases last_case_of_isUniqueCNMPerm hn h with ⟨hr₀, hc₀⟩ | ⟨hc₀, hr₀⟩
  · exact hcase σ h hr₀ hc₀
  · have hsymm := hcase σ.symm (isUniqueCNMPerm_symm h) (by rw [← hc₀, σ.symm_apply_apply]) hr₀
    rw [reducePermLast_symm] at hsymm
    exact Equiv.symm_symm (reducePermLast σ) ▸ isUniqueCNMPerm_symm hsymm

private lemma shrinkCNM_exists {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin (n + 1))}
    (hr₀ : σ ⟨n - 1, by omega⟩ = Fin.last n) (hc₀ : σ (Fin.last n) < ⟨n - 1, by omega⟩)
    (M : CNM (n + 1)) (hM : M.perm = σ) :
    ∃ M' : CNM n, M'.perm = reducePermLast σ ∧
      (∀ p' : Fin n × Fin n, p' ∈ M'.vertices ↔ (p'.1.castSucc, p'.2.castSucc) ∈ M.vertices) ∧
      (∀ c : Fin (n + 1), (Fin.last n, c) ∈ M.vertices ↔ c = σ (Fin.last n)) ∧
      (∀ r : Fin (n + 1), (r, Fin.last n) ∈ M.vertices ↔ r = ⟨n - 1, by omega⟩) := by
  let k₀ : Fin (n + 1) := ⟨n - 1, by omega⟩
  let c₀ : Fin (n + 1) := σ (Fin.last n)
  have hrow_last : ∀ c : Fin (n + 1), (Fin.last n, c) ∈ M.vertices ↔ c = c₀ := fun c ↦
    ⟨fun hmem ↦ by
      have hleaf : M.isLeaf (Fin.last n, c) :=
        (M.isLeaf_iff_bottommost hmem).mpr fun q _ _ ↦ Fin.le_last q.1
      rw [M.isLeaf_iff_perm_eq, hM] at hleaf
      exact hleaf.symm,
    fun h ↦ by
      rw [h]
      dsimp only [c₀]
      rw [← hM]
      exact M.perm_mem_vertices (Fin.last n)⟩
  have hcol_last : ∀ r : Fin (n + 1), (r, Fin.last n) ∈ M.vertices ↔ r = k₀ := fun r ↦
    ⟨fun hmem ↦ by
      have hleaf : M.isLeaf (r, Fin.last n) :=
        (M.isLeaf_iff_rightmost hmem).mpr fun q _ _ ↦ Fin.le_last q.2
      rw [M.isLeaf_iff_perm_eq, hM] at hleaf
      exact σ.injective (hleaf.trans hr₀.symm),
    fun h ↦ by
      rw [h, ← hr₀, ← hM]
      exact M.perm_mem_vertices k₀⟩
  have hk₀_row : ∀ c : Fin (n + 1), c < Fin.last n → (k₀, c) ∈ M.vertices → c = c₀ := by
    intro c hclt hmem
    obtain ⟨⟨qr, qc⟩, hq, hq2, hq1⟩ := (M.complete (k₀, c) hmem).mp
      ⟨(k₀, Fin.last n), (hcol_last k₀).mpr rfl, rfl, hclt⟩
    dsimp only at hq1 hq2
    have hqr : qr = Fin.last n := Fin.ext (by
      have := qr.isLt
      change n - 1 < qr.val at hq1
      change qr.val = n
      omega)
    rw [hqr, hq2] at hq
    exact (hrow_last c).mp hq
  have hk₀c₀_mem : (k₀, c₀) ∈ M.vertices := by
    have hne : (k₀, Fin.last n) ≠ M.root := fun heq ↦ by
      have hv := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.val) heq
      rw [M.root_fst_val] at hv
      change n - 1 = 0 at hv
      omega
    rcases M.nonAmbiguous (k₀, Fin.last n) ((hcol_last k₀).mpr rfl) hne with
        ⟨⟨⟨qr, qc⟩, hq, hq1, hq2⟩, _⟩ | ⟨⟨⟨qr, qc⟩, hq, hq2, hq1⟩, _⟩
    · dsimp only at hq1 hq2
      rw [hq1] at hq
      exact hk₀_row qc hq2 hq ▸ hq
    · dsimp only at hq1 hq2
      rw [hq2] at hq
      exact absurd ((hcol_last qr).mp hq ▸ hq1) (lt_irrefl _)
  let verts' := Finset.univ.filter fun p : Fin n × Fin n ↦ (p.1.castSucc, p.2.castSucc) ∈ M.vertices
  have hmem' : ∀ p' : Fin n × Fin n, p' ∈ verts' ↔ (p'.1.castSucc, p'.2.castSucc) ∈ M.vertices :=
    fun p' ↦ by simp [verts']
  let k₀' : Fin n := ⟨n - 1, by omega⟩
  let c₀' : Fin n := ⟨c₀.val, lt_trans hc₀ (by change n - 1 < n; omega)⟩
  have hk₀'_cs : k₀'.castSucc = k₀ := rfl
  have hc₀'_cs : c₀'.castSucc = c₀ := rfl
  let M' : CNM n :=
    { pos := by omega
      vertices := verts'
      root_mem := (hmem' _).mpr M.root_mem
      nonAmbiguous := fun p' hp' hne' ↦ by
        have hne : (p'.1.castSucc, p'.2.castSucc) ≠ M.root := fun heq ↦ hne' <| Prod.ext
          (Fin.ext (by have := congrArg (fun q : Fin (n + 1) × Fin (n + 1) ↦ q.1.val) heq
                       rwa [M.root_fst_val] at this))
          (Fin.ext (by have := congrArg (fun q : Fin (n + 1) × Fin (n + 1) ↦ q.2.val) heq
                       rwa [M.root_snd_val] at this))
        have hL : (∃ r ∈ verts', r.1 = p'.1 ∧ r.2 < p'.2) ↔
            (∃ r ∈ M.vertices, r.1 = p'.1.castSucc ∧ r.2 < p'.2.castSucc) :=
          ⟨fun ⟨r, hr, h1, h2⟩ ↦ ⟨(r.1.castSucc, r.2.castSucc), (hmem' r).mp hr,
              congrArg Fin.castSucc h1, h2⟩,
           fun ⟨⟨rr, rc⟩, hr, h1, h2⟩ ↦ by
            dsimp only at h1 h2
            have hlt : rc.val < n := lt_trans h2 p'.2.isLt
            exact ⟨(p'.1, ⟨rc.val, hlt⟩), (hmem' _).mpr ((Prod.ext h1.symm rfl :
              (p'.1.castSucc, (⟨rc.val, hlt⟩ : Fin n).castSucc) = (rr, rc)) ▸ hr), rfl, h2⟩⟩
        have hU : (∃ r ∈ verts', r.2 = p'.2 ∧ r.1 < p'.1) ↔
            (∃ r ∈ M.vertices, r.2 = p'.2.castSucc ∧ r.1 < p'.1.castSucc) :=
          ⟨fun ⟨r, hr, h2, h1⟩ ↦ ⟨(r.1.castSucc, r.2.castSucc), (hmem' r).mp hr,
              congrArg Fin.castSucc h2, h1⟩,
           fun ⟨⟨rr, rc⟩, hr, h2, h1⟩ ↦ by
            dsimp only at h1 h2
            have hlt : rr.val < n := lt_trans h1 p'.1.isLt
            exact ⟨(⟨rr.val, hlt⟩, p'.2), (hmem' _).mpr ((Prod.ext rfl h2.symm :
              ((⟨rr.val, hlt⟩ : Fin n).castSucc, p'.2.castSucc) = (rr, rc)) ▸ hr), rfl, h1⟩⟩
        rcases M.nonAmbiguous _ ((hmem' p').mp hp') hne with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨hL.mpr ha, fun h ↦ hb (hU.mp h)⟩
        · exact Or.inr ⟨hU.mpr ha, fun h ↦ hb (hL.mp h)⟩
      complete := fun p' hp' ↦ by
        have hp := (hmem' p').mp hp'
        by_cases hrk : p'.1 = k₀'
        · have hpc : p'.2 = c₀' := Fin.castSucc_injective _ (by
            rw [hc₀'_cs]
            exact hk₀_row p'.2.castSucc (Fin.castSucc_lt_last _) (by
              rw [← hk₀'_cs, ← hrk]; exact hp))
          refine ⟨fun ⟨q, hq, hq1, hq2⟩ ↦ ?_, fun ⟨q, _, _, hq1⟩ ↦ ?_⟩
          · have hqc : q.2 = c₀' := Fin.castSucc_injective _ (by
              rw [hc₀'_cs]
              exact hk₀_row q.2.castSucc (Fin.castSucc_lt_last _) (by
                rw [← hk₀'_cs, ← hrk, ← hq1]; exact (hmem' q).mp hq))
            rw [hpc, hqc] at hq2
            exact absurd hq2 (lt_irrefl _)
          · have := q.1.isLt
            rw [hrk] at hq1
            change n - 1 < q.1.val at hq1
            omega
        · have hR : (∃ q ∈ verts', q.1 = p'.1 ∧ p'.2 < q.2) ↔
              (∃ q ∈ M.vertices, q.1 = p'.1.castSucc ∧ p'.2.castSucc < q.2) :=
            ⟨fun ⟨q, hq, h1, h2⟩ ↦ ⟨(q.1.castSucc, q.2.castSucc), (hmem' q).mp hq,
                congrArg Fin.castSucc h1, h2⟩,
             fun ⟨⟨qr, qc⟩, hq, h1, h2⟩ ↦ by
              dsimp only at h1 h2
              have hlt : qc.val < n := Fin.lt_last_iff_ne_last.mpr fun heq ↦ hrk
                (Fin.castSucc_injective _ (h1.symm.trans ((hcol_last qr).mp (heq ▸ hq))))
              exact ⟨(p'.1, ⟨qc.val, hlt⟩), (hmem' _).mpr ((Prod.ext h1.symm rfl :
                (p'.1.castSucc, (⟨qc.val, hlt⟩ : Fin n).castSucc) = (qr, qc)) ▸ hq), rfl, h2⟩⟩
          by_cases hcc : p'.2 = c₀'
          · have hr_lt : p'.1 < k₀' := by
              have hne : p'.1.val ≠ n - 1 := fun hv ↦ hrk (Fin.ext hv)
              have := p'.1.isLt
              change p'.1.val < n - 1
              omega
            exact ⟨fun _ ↦ ⟨(k₀', c₀'), (hmem' _).mpr hk₀c₀_mem, hcc.symm, hr_lt⟩,
              fun _ ↦ hR.mpr ((M.complete _ hp).mpr
                ⟨(k₀, c₀), hk₀c₀_mem, congrArg Fin.castSucc hcc.symm, hr_lt⟩)⟩
          · have hD : (∃ q ∈ verts', q.2 = p'.2 ∧ p'.1 < q.1) ↔
                (∃ q ∈ M.vertices, q.2 = p'.2.castSucc ∧ p'.1.castSucc < q.1) :=
              ⟨fun ⟨q, hq, h2, h1⟩ ↦ ⟨(q.1.castSucc, q.2.castSucc), (hmem' q).mp hq,
                  congrArg Fin.castSucc h2, h1⟩,
               fun ⟨⟨qr, qc⟩, hq, h2, h1⟩ ↦ by
                dsimp only at h1 h2
                have hlt : qr.val < n := Fin.lt_last_iff_ne_last.mpr fun heq ↦ hcc
                  (Fin.castSucc_injective _ (h2.symm.trans ((hrow_last qc).mp (heq ▸ hq))))
                exact ⟨(⟨qr.val, hlt⟩, p'.2), (hmem' _).mpr ((Prod.ext rfl h2.symm :
                  ((⟨qr.val, hlt⟩ : Fin n).castSucc, p'.2.castSucc) = (qr, qc)) ▸ hq), rfl, h1⟩⟩
            exact hR.trans ((M.complete _ hp).trans hD.symm)
      row_nonempty := fun i ↦ by
        by_cases hi : i = k₀'
        · exact ⟨c₀', hi ▸ (hmem' _).mpr hk₀c₀_mem⟩
        · obtain ⟨c, hc⟩ := M.row_nonempty i.castSucc
          exact ⟨⟨c.val, Fin.lt_last_iff_ne_last.mpr fun heq ↦ hi (Fin.castSucc_injective _
            ((hcol_last i.castSucc).mp (heq ▸ hc)))⟩, (hmem' _).mpr hc⟩
      col_nonempty := fun j ↦ by
        by_cases hj : j = c₀'
        · exact ⟨k₀', hj ▸ (hmem' _).mpr hk₀c₀_mem⟩
        · obtain ⟨r, hr⟩ := M.col_nonempty j.castSucc
          exact ⟨⟨r.val, Fin.lt_last_iff_ne_last.mpr fun heq ↦ hj (Fin.castSucc_injective _
            ((hrow_last j.castSucc).mp (heq ▸ hr)))⟩, (hmem' _).mpr hr⟩ }
  refine ⟨M', Equiv.ext fun x ↦ ?_, hmem', hrow_last, hcol_last⟩
  rw [← M'.isLeaf_iff_perm_eq]
  by_cases hx : x = k₀'
  · have hrx : reducePermLast σ k₀' = c₀' := Fin.castSucc_injective _ (by
      rw [reducePermLast_castSucc, hk₀'_cs, hr₀, Equiv.swap_apply_right]
      rfl)
    have hkc : (k₀', c₀') ∈ M'.vertices := (hmem' (k₀', c₀')).mpr hk₀c₀_mem
    rw [hx, hrx, CNM.isLeaf_iff_rightmost hkc]
    intro q hq hq1
    have hq1' : q.1 = k₀' := hq1
    have hqc := hk₀_row q.2.castSucc (Fin.castSucc_lt_last _) (by
      rw [← hk₀'_cs, ← hq1']
      exact (hmem' q).mp hq)
    exact le_of_eq (Fin.castSucc_injective _ (hqc.trans hc₀'_cs.symm))
  · have hrx : (reducePermLast σ x).castSucc = σ x.castSucc := by
      rw [reducePermLast_castSucc,
        Equiv.swap_apply_of_ne_of_ne (fun h' ↦ Fin.castSucc_ne_last x (σ.injective h'))
          (fun h' ↦ hx (Fin.castSucc_injective _ (σ.injective (h'.trans hr₀.symm))))]
    have hm : (x, reducePermLast σ x) ∈ M'.vertices := (hmem' _).mpr (by
      rw [hrx, ← hM]
      exact M.perm_mem_vertices x.castSucc)
    rw [CNM.isLeaf_iff_rightmost hm]
    intro q hq hq1
    have hle := M.le_perm_of_mem (hq1 ▸ (hmem' q).mp hq)
    rw [hM, ← hrx] at hle
    exact Fin.castSucc_le_castSucc_iff.mp hle

private lemma eq_swap_zero_one_of_ne_self {σ : Equiv.Perm (Fin 2)} (h : ∀ i : Fin 2, σ i ≠ i) :
    σ = Equiv.swap 0 1 := by
  refine Equiv.ext fun i ↦ ?_
  fin_cases i
  · change σ 0 = Equiv.swap 0 1 0
    have := (σ 0).isLt
    have : (σ 0).val ≠ 0 := fun hv ↦ h 0 (Fin.ext hv)
    exact Fin.ext (by change (σ 0).val = 1; omega)
  · change σ 1 = Equiv.swap 0 1 1
    have := (σ 1).isLt
    have : (σ 1).val ≠ 1 := fun hv ↦ h 1 (Fin.ext hv)
    exact Fin.ext (by change (σ 1).val = 0; omega)

/-- A permutation `σ` on `Fin n` (for `2 ≤ n`) is the associated permutation of a unique `CNM n`
if and only if every intermediate L-subset contains exactly one leaf of `σ` and `σ` has no fixed
points. -/
theorem existsUnique_cnm_iff_lSubset_and_no_diag {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (∃! M : CNM n, M.perm = σ) ↔
      (∀ k : Fin n, 0 < k.val → k.val + 1 < n → permLSubsetCount σ k = 1) ∧
      (∀ i : Fin n, σ i ≠ i) := by
  refine ⟨fun h ↦ ⟨fun k hk₁ hk₂ ↦ permLSubsetCount_eq_one_of_existsUnique_cnm h k hk₁ hk₂,
    perm_ne_self_of_existsUnique_cnm hn h⟩, fun h ↦ ?_⟩
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hn with hm1 | hm2
    · have hm : m = 1 := by omega
      subst hm
      rw [eq_swap_zero_one_of_ne_self h.2]
      refine ⟨CNM.two, CNM.two_perm, fun M hM ↦ ?_⟩
      ext ⟨r, c⟩
      fin_cases r <;> fin_cases c
      · exact ⟨fun _ ↦ CNM.two.root_mem, fun _ ↦ M.root_mem⟩
      · have h1 : (0, (1 : Fin 2)) ∈ CNM.two.vertices :=
          (by rw [CNM.two_perm]; decide : CNM.two.perm 0 = 1) ▸ CNM.two.perm_mem_vertices 0
        have h2 : (0, (1 : Fin 2)) ∈ M.vertices :=
          (by rw [hM]; decide : M.perm 0 = 1) ▸ M.perm_mem_vertices 0
        exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
      · have h1 : ((1 : Fin 2), 0) ∈ CNM.two.vertices :=
          (by rw [CNM.two_perm]; decide : CNM.two.perm 1 = 0) ▸ CNM.two.perm_mem_vertices 1
        have h2 : ((1 : Fin 2), 0) ∈ M.vertices :=
          (by rw [hM]; decide : M.perm 1 = 0) ▸ M.perm_mem_vertices 1
        exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
      · have hnot : ∀ N : CNM 2, N.perm = Equiv.swap 0 1 → (1, 1) ∉ N.vertices := fun N hN hm ↦
          absurd (hN ▸ N.le_perm_of_mem hm) (by decide)
        exact ⟨fun hm ↦ absurd hm (hnot M hM), fun hm ↦ absurd hm (hnot CNM.two CNM.two_perm)⟩
    · have hm : 2 ≤ m := by omega
      have huniq' := ih hm _ (isUniqueCNMPerm_reducePermLast hm h)
      have hcase_uniq : ∀ τ : Equiv.Perm (Fin (m + 1)),
          (∃! M' : CNM m, M'.perm = reducePermLast τ) →
          τ ⟨m - 1, by omega⟩ = Fin.last m → τ (Fin.last m) < ⟨m - 1, by omega⟩ →
          ∃! M : CNM (m + 1), M.perm = τ := by
        intro τ hτ' hr₀ hc₀
        have hirr_τ' := (exists_cnm_perm_eq_iff_isIrreduciblePerm (by omega) _).mp hτ'.exists
        have hirr_τ : Dynamics.IsIrreduciblePerm τ := by
          rw [isIrreduciblePerm_iff_forall_prefix] at hirr_τ' ⊢
          intro j hj0 hjm hcl
          by_cases hjeq : j = m
          · have hlt := hcl ⟨m - 1, by omega⟩ (by change m - 1 < j; omega)
            rw [hr₀] at hlt
            change m < j at hlt
            omega
          · refine hirr_τ' j hj0 (by omega) fun x hx ↦ ?_
            have hx_ne : x.castSucc ≠ ⟨m - 1, by omega⟩ := fun heq ↦ by
              have hv := congrArg Fin.val heq
              change x.val = m - 1 at hv
              omega
            have hval : (reducePermLast τ x).val = (τ x.castSucc).val := by
              have := reducePermLast_castSucc τ x
              rw [Equiv.swap_apply_of_ne_of_ne (fun h' ↦ Fin.castSucc_ne_last x (τ.injective h'))
                (fun h' ↦ hx_ne (τ.injective (h'.trans hr₀.symm)))] at this
              exact congrArg Fin.val this
            rw [hval]
            exact hcl x.castSucc hx
        refine existsUnique_of_exists_of_unique
          ((exists_cnm_perm_eq_iff_isIrreduciblePerm (by omega) τ).mpr hirr_τ)
          fun M₁ M₂ hM₁ hM₂ ↦ ?_
        obtain ⟨M₁', hM₁'p, hM₁'m, hM₁'r, hM₁'c⟩ := shrinkCNM_exists hm hr₀ hc₀ M₁ hM₁
        obtain ⟨M₂', hM₂'p, hM₂'m, hM₂'r, hM₂'c⟩ := shrinkCNM_exists hm hr₀ hc₀ M₂ hM₂
        have heq' := hτ'.unique hM₁'p hM₂'p
        ext ⟨r, c⟩
        by_cases hr : r = Fin.last m
        · rw [hr, hM₁'r, hM₂'r]
        · by_cases hc : c = Fin.last m
          · rw [hc, hM₁'c, hM₂'c]
          · have h1 := hM₁'m (⟨r.val, Fin.lt_last_iff_ne_last.mpr hr⟩,
              ⟨c.val, Fin.lt_last_iff_ne_last.mpr hc⟩)
            have h2 := hM₂'m (⟨r.val, Fin.lt_last_iff_ne_last.mpr hr⟩,
              ⟨c.val, Fin.lt_last_iff_ne_last.mpr hc⟩)
            rw [heq'] at h1
            exact h1.symm.trans h2
      rcases last_case_of_isUniqueCNMPerm hm h with ⟨hr₀, hc₀⟩ | ⟨hc₀, hr₀⟩
      · exact hcase_uniq σ huniq' hr₀ hc₀
      · rw [← existsUnique_cnm_symm_iff σ]
        exact hcase_uniq σ.symm (by
          rw [reducePermLast_symm]; exact (existsUnique_cnm_symm_iff _).mpr huniq')
          (by rw [← hc₀, σ.symm_apply_apply]) hr₀

/-- Decidability of uniqueness of a CNM with a given associated permutation. -/
instance instDecidableExistsUniqueCNMPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Decidable (∃! M : CNM n, M.perm = σ) :=
  decidable_of_iff (∃ M : CNM n, M.perm = σ ∧ ∀ M' : CNM n, M'.perm = σ → M' = M) Iff.rfl

private def extendPermLast {n : ℕ} (hn : 2 ≤ n) (σ' : Equiv.Perm (Fin n)) (b : Bool) :
    Equiv.Perm (Fin (n + 1)) :=
  let k₀ : Fin n := ⟨n - 1, by omega⟩
  if b then Equiv.swap k₀.castSucc (Fin.last n) * extendPermFixLast σ'
  else Equiv.swap (σ' k₀).castSucc (Fin.last n) * extendPermFixLast σ'

private lemma extendPermLast_last {n : ℕ} (hn : 2 ≤ n) (σ' : Equiv.Perm (Fin n)) (b : Bool) :
    extendPermLast hn σ' b (Fin.last n) =
      if b then (⟨n - 1, by omega⟩ : Fin n).castSucc else (σ' ⟨n - 1, by omega⟩).castSucc := by
  cases b <;> simp [extendPermLast, extendPermFixLast_last]

private lemma reducePermLast_extendPermLast {n : ℕ} (hn : 2 ≤ n) (σ' : Equiv.Perm (Fin n))
    (b : Bool) : reducePermLast (extendPermLast hn σ' b) = σ' := by
  refine Equiv.ext fun x ↦ Fin.castSucc_injective _ ?_
  have h1 := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f x.castSucc)
    (extendPermFixLast_reducePermLast (extendPermLast hn σ' b))
  rw [extendPermFixLast_castSucc] at h1
  rw [h1]
  cases b <;> simp [extendPermLast, extendPermFixLast_last, extendPermFixLast_castSucc]

private lemma isUniqueCNMPerm_extendPermLast {n : ℕ} (hn : 2 ≤ n) {σ' : Equiv.Perm (Fin n)}
    (h' : isUniqueCNMPerm σ') (b : Bool) : isUniqueCNMPerm (extendPermLast hn σ' b) := by
  let k₀ : Fin n := ⟨n - 1, by omega⟩
  have hfalse : ∀ τ' : Equiv.Perm (Fin n), isUniqueCNMPerm τ' →
      isUniqueCNMPerm (extendPermLast hn τ' false) := by
    intro τ' hτ'
    let τ := extendPermLast hn τ' false
    have hτ_last : τ (Fin.last n) = (τ' k₀).castSucc := by
      simpa using extendPermLast_last hn τ' false
    have hτ_k₀ : τ k₀.castSucc = Fin.last n := by
      simp only [τ, extendPermLast, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_apply,
        extendPermFixLast_castSucc]
      exact Equiv.swap_apply_left _ _
    have hhc₀ : τ (Fin.last n) < k₀.castSucc := by
      rw [hτ_last, Fin.castSucc_lt_castSucc_iff]
      have hne : (τ' k₀).val ≠ n - 1 := fun hv ↦ hτ'.2 k₀ (Fin.ext hv)
      have := (τ' k₀).isLt
      change (τ' k₀).val < n - 1
      omega
    have hred : reducePermLast τ = τ' := reducePermLast_extendPermLast hn τ' false
    have hdiag : ∀ i : Fin (n + 1), τ i ≠ i := Fin.lastCases
      (by rw [hτ_last]; exact Fin.castSucc_ne_last _) fun x ↦ by
        by_cases hx : x = k₀
        · rw [hx, hτ_k₀]
          exact (Fin.castSucc_ne_last _).symm
        · intro heq
          have h1 : (reducePermLast τ x).castSucc = x.castSucc := by
            rw [reducePermLast_castSucc,
              Equiv.swap_apply_of_ne_of_ne (fun h ↦ Fin.castSucc_ne_last x (τ.injective h))
                (fun h ↦ hx (Fin.castSucc_injective _ (τ.injective (h.trans hτ_k₀.symm)))), heq]
          exact hτ'.2 x (hred ▸ Fin.castSucc_injective _ h1)
    refine ⟨fun k hk₁ hk₂ ↦ ?_, hdiag⟩
    let k' : Fin n := ⟨k.val, by omega⟩
    change permLSubsetCount τ k'.castSucc = 1
    by_cases hk₀ : k' = k₀
    · rw [hk₀]
      exact permLSubsetCount_pred_eq_one hn hτ_k₀ hhc₀ hdiag
    · have hk'_lt : k'.val + 1 < n := by
        have : k'.val ≠ n - 1 := fun hv ↦ hk₀ (Fin.ext hv)
        omega
      rw [permLSubsetCount_reducePermLast hn hτ_k₀ hhc₀ hdiag (hred ▸ hτ'.2) k' hk'_lt, hred]
      exact hτ'.1 k' hk₁ hk'_lt
  cases b
  · exact hfalse σ' h'
  · have hsymm_eq : extendPermLast hn σ' true = (extendPermLast hn σ'.symm false).symm := by
      have hred : reducePermLast (extendPermLast hn σ' true) =
          reducePermLast (extendPermLast hn σ'.symm false).symm := by
        rw [reducePermLast_extendPermLast, reducePermLast_symm, reducePermLast_extendPermLast,
          Equiv.symm_symm]
      have hlast : extendPermLast hn σ' true (Fin.last n) =
          (extendPermLast hn σ'.symm false).symm (Fin.last n) := by
        rw [extendPermLast_last]
        simp only [↓reduceIte]
        have h1 : extendPermLast hn σ'.symm false k₀.castSucc = Fin.last n := by
          simp only [extendPermLast, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_apply,
            extendPermFixLast_castSucc]
          exact Equiv.swap_apply_left _ _
        rw [← h1, Equiv.symm_apply_apply]
      have hext := congrArg extendPermFixLast hred
      rw [extendPermFixLast_reducePermLast, extendPermFixLast_reducePermLast, hlast] at hext
      exact mul_left_cancel hext
    rw [hsymm_eq]
    exact isUniqueCNMPerm_symm (hfalse σ'.symm (isUniqueCNMPerm_symm h'))

/-- For `2 ≤ n`, the number of permutations on `Fin n` realized by a unique `CNM n` equals
`2 ^ (n - 2)`. -/
theorem card_perm_existsUnique_cnm {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∃! M : CNM n, M.perm = σ).card =
      2 ^ (n - 2) := by
  have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∃! M : CNM n, M.perm = σ) =
      Finset.univ.filter (isUniqueCNMPerm (n := n)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact existsUnique_cnm_iff_lSubset_and_no_diag hn σ
  rw [hfilt]
  clear hfilt
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hn with hm1 | hm2
    · have hm : m = 1 := by omega
      subst hm
      have hset : Finset.univ.filter (isUniqueCNMPerm (n := 2)) = {Equiv.swap 0 1} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ eq_swap_zero_one_of_ne_self h.2,
          fun h ↦ h ▸ ⟨fun k hk₁ hk₂ ↦ by omega, fun i ↦ by fin_cases i <;> decide⟩⟩
      rw [hset, Finset.card_singleton]
      rfl
    · have hm : 2 ≤ m := by omega
      have hbij : ((Finset.univ.filter (isUniqueCNMPerm (n := m))) ×ˢ
          (Finset.univ : Finset Bool)).card =
          (Finset.univ.filter (isUniqueCNMPerm (n := m + 1))).card := by
        refine Finset.card_bij (fun p _ ↦ extendPermLast hm p.1 p.2)
          (fun ⟨σ', b⟩ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            isUniqueCNMPerm_extendPermLast hm
              (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 b⟩)
          (fun ⟨σ₁', b₁⟩ hp₁ ⟨σ₂', b₂⟩ _ heq ↦ ?_) (fun σ hσ ↦ ?_)
        · have hσ : σ₁' = σ₂' := by
            have := congrArg reducePermLast heq
            rwa [reducePermLast_extendPermLast, reducePermLast_extendPermLast] at this
          subst hσ
          have hlast := congrArg (fun f : Equiv.Perm (Fin (m + 1)) ↦ f (Fin.last m)) heq
          rw [extendPermLast_last, extendPermLast_last] at hlast
          cases b₁ <;> cases b₂
          · rfl
          · exact absurd (Fin.castSucc_injective _ hlast)
              ((Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2.2 ⟨m - 1, by omega⟩)
          · exact absurd (Fin.castSucc_injective _ hlast.symm)
              ((Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2.2 ⟨m - 1, by omega⟩)
          · rfl
        · have hσ' := (Finset.mem_filter.mp hσ).2
          let b := decide (σ (Fin.last m) = (⟨m - 1, by omega⟩ : Fin m).castSucc)
          refine ⟨(reducePermLast σ, b),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              isUniqueCNMPerm_reducePermLast hm hσ'⟩, Finset.mem_univ b⟩, ?_⟩
          have hred := extendPermFixLast_reducePermLast σ
          rcases last_case_of_isUniqueCNMPerm hm hσ' with ⟨hr₀, hc₀⟩ | ⟨hc₀, _⟩
          · have hb : b = false := decide_eq_false (ne_of_lt hc₀)
            have hrk : (reducePermLast σ ⟨m - 1, by omega⟩).castSucc = σ (Fin.last m) := by
              rw [reducePermLast_castSucc]
              change Equiv.swap _ _ (σ ⟨m - 1, by omega⟩) = _
              rw [hr₀, Equiv.swap_apply_right]
            simp only [extendPermLast, hb, Bool.false_eq_true, ↓reduceIte, hrk, hred]
            rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
          · have hb : b = true := decide_eq_true hc₀
            simp only [extendPermLast, hb, ↓reduceIte, hred]
            change Equiv.swap (⟨m - 1, by omega⟩ : Fin (m + 1)) (Fin.last m) *
              (Equiv.swap (σ (Fin.last m)) (Fin.last m) * σ) = σ
            rw [hc₀, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, ih hm]
      have hexp : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [hexp, pow_succ]

/-- Boundary count at `n = 1`: there is exactly `1` permutation on `Fin 1` realized by a unique
`CNM 1`. -/
theorem card_perm_existsUnique_cnm_one :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) ↦ ∃! M : CNM 1, M.perm = σ).card = 1 := by
  have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) ↦ ∃! M : CNM 1, M.perm = σ) =
      Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [Subsingleton.elim σ 1]
    exact existsUnique_cnm_one_fixedPoint.1
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117

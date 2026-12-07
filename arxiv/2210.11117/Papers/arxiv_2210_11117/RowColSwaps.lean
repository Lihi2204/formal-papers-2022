module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v6,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.RowColSwapDefs
public import Papers.arxiv_2210_11117.Col0Decomposition

/-!
# Column-0 Leaf Descent and Sub-Block Swap Lifting on CNMs

This module develops the two core row/column swap primitives used to reduce any complete
non-ambiguous matrix (`CNM n`) to upper-diagonal form inside `Papers.arxiv_2210_11117`:

1. Moving the unique leaf in column `0` down to the bottom-left corner `(n - 1, 0)` via a
   sequence of adjacent inner row swaps (`exists_innerSwap_col0_leaf_last`).
2. Extracting the independent row/column sub-blocks (`Col0SubBlock`) attached to the internal
   vertices of column `0`, replacing a sub-block by another CNM (`replaceBlockCNM`), and lifting
   inner swap sequences from a flattened column-`0` sub-block (`flattenSubBlock` and
   `flattenCol0Block`) to the ambient `CNM n` (`lift_reflTransGen_innerSwap_col0SubBlock` and
   `lift_reflTransGen_innerSwap_flattenCol0Block`).

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.exists_innerSwap_col0_leaf_last`: moves the
  column-`0` leaf to `(n - 1, 0)` via inner row swaps.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.col0SubBlock_of_mem_col0Ints`: packages the
  row/column block `(col0Rows M i, col0Cols M i)` as a `Col0SubBlock`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.flattenSubBlock`, `replaceBlockCNM`,
  `mem_replaceBlockCNM_agree`, `mem_replaceBlockCNM_match`, `replaceBlockCNM_col0SubBlock`:
  flattening and replacement of a `Col0SubBlock`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.lift_innerSwap_col0SubBlock`,
  `lift_reflTransGen_innerSwap_col0SubBlock`, `lift_reflTransGen_innerSwap_flattenCol0Block`:
  lifting inner swap sequences from a sub-block to the ambient CNM.

## Source correspondence

Corresponds to the first two stages of the proof of Theorem 4.29 (Section 4.2,
lines 915–920) of Chen and Ohlig, `arXiv:2210.11117v6`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

namespace CNM

/-! ### Moving the column-`0` leaf to row `n - 1` -/

private lemma col0_leaf_step {n : ℕ} (M : CNM n) (r : Fin n) (hr0 : 0 < r.val)
    (hrn : r.val + 1 < n) (hleaf : M.perm.symm ⟨0, M.pos⟩ = r) :
    ∃ M' : CNM n, M.IsInnerSwap M' ∧ M'.perm.symm ⟨0, M'.pos⟩ = ⟨r.val + 1, hrn⟩ := by
  let r' : Fin n := ⟨r.val + 1, hrn⟩
  have hrleaf : M.isLeaf (r, ⟨0, M.pos⟩) := by
    rw [isLeaf_iff_perm_eq, ← hleaf, M.perm.apply_symm_apply]
  have hdisj : ∀ j : Fin n, ¬ ((r, j) ∈ M.vertices ∧ (r', j) ∈ M.vertices) := by
    rintro j ⟨hj1, hj2⟩
    have hj0 : j = ⟨0, M.pos⟩ :=
      Fin.ext (Nat.le_zero.mp (((isLeaf_def M _).mp hrleaf).2.1 (r, j) hj1 rfl))
    have hle := ((isLeaf_def M _).mp hrleaf).2.2 (r', j) hj2 hj0
    rw [Fin.le_def] at hle
    simp only [r'] at hle
    omega
  let M' := adjRowSwapCNM M r r' hr0 rfl hdisj
  have hleaf' : M'.isLeaf (r', ⟨0, M'.pos⟩) := by
    have hmem' : (r', ⟨0, M'.pos⟩) ∈ M'.vertices := by
      dsimp only [M']
      rw [mem_adjRowSwapCNM_iff, Equiv.swap_apply_right]
      exact hrleaf.1
    rw [M'.isLeaf_iff_bottommost hmem']
    intro q hq hq2
    dsimp only at hq2
    have hqM : (Equiv.swap r r' q.1, ⟨0, M.pos⟩) ∈ M.vertices := by
      rw [← hq2]
      exact (mem_adjRowSwapCNM_iff M r r' hr0 rfl hdisj q.1 q.2).mp hq
    have hleM : Equiv.swap r r' q.1 ≤ r := ((isLeaf_def M _).mp hrleaf).2.2 _ hqM rfl
    by_contra hgt
    have hlt : r' < q.1 := lt_of_not_ge hgt
    have hne1 : q.1 ≠ r := fun h ↦ by
      rw [h, Fin.lt_def] at hlt
      simp only [r'] at hlt
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 (ne_of_gt hlt)] at hleM
    rw [Fin.lt_def] at hlt
    rw [Fin.le_def] at hleM
    simp only [r'] at hlt
    omega
  refine ⟨M', ?_, ?_⟩
  · rw [isInnerSwap_def, isInnerRowSwap_def]
    exact Or.inl ⟨r, r', hr0, by dsimp [r']; omega, fun i j ↦
      mem_adjRowSwapCNM_iff M r r' hr0 rfl hdisj i j⟩
  · rw [isLeaf_iff_perm_eq] at hleaf'
    rw [← hleaf', M'.perm.symm_apply_apply]

/-- For `2 ≤ n`, any `n × n` CNM `M₀` can be transformed by a sequence of inner row swaps into a
CNM `M` whose column-`0` leaf lies in the bottom row `(n - 1, 0)`. -/
theorem exists_innerSwap_col0_leaf_last {n : ℕ} (hn : 2 ≤ n) (M₀ : CNM n) :
    ∃ M : CNM n, Relation.ReflTransGen CNM.IsInnerSwap M₀ M ∧
      M.perm.symm ⟨0, M.pos⟩ = ⟨n - 1, by omega⟩ := by
  suffices h : ∀ d : ℕ, ∀ M : CNM n, n - 1 - (M.perm.symm ⟨0, M.pos⟩).val = d →
      ∃ M' : CNM n, Relation.ReflTransGen CNM.IsInnerSwap M M' ∧
        M'.perm.symm ⟨0, M'.pos⟩ = ⟨n - 1, by omega⟩ from
    h (n - 1 - (M₀.perm.symm ⟨0, M₀.pos⟩).val) M₀ rfl
  intro d
  induction d with
  | zero =>
    intro M hd
    exact ⟨M, .refl, Fin.ext (by have := (M.perm.symm ⟨0, M.pos⟩).isLt; dsimp; omega)⟩
  | succ d ih =>
    intro M hd
    let r := M.perm.symm ⟨0, M.pos⟩
    have hrn : r.val + 1 < n := by
      have := r.isLt
      change n - 1 - r.val = d + 1 at hd
      omega
    obtain ⟨M₁, hstep, hperm₁⟩ := col0_leaf_step M r (col0_leaf_pos hn M) hrn rfl
    obtain ⟨M', hrest, hperm'⟩ :=
      ih M₁ (by rw [hperm₁]; dsimp; change n - 1 - r.val = d + 1 at hd; omega)
    exact ⟨M', Relation.ReflTransGen.head hstep hrest, hperm'⟩

/-! ### Column-`0` sub-blocks (`Col0SubBlock`) -/

/-- Every internal vertex `(i, 0)` in column `0` induces a `Col0SubBlock` on
`(col0Rows M i, col0Cols M i)` rooted at `M.rightChild (i, 0) _`. -/
theorem col0SubBlock_of_mem_col0Ints {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ col0Ints M) :
    Col0SubBlock M i (M.rightChild (i, ⟨0, M.pos⟩) (mem_col0Ints.mp hi)).2
      (col0Rows M i) (col0Cols M i) :=
  let rc := M.rightChild (i, ⟨0, M.pos⟩) (mem_col0Ints.mp hi)
  { rootRow_mem := mem_col0Rows_self hi
    rootRow_min := fun _ hr ↦ min_col0Rows hi hr
    rootCol_mem := (mem_col0Cols_iff hi).mpr ⟨rc, M.rightChild_mem _ _, rfl, .refl⟩
    rootCol_min := fun c hc ↦ by
      obtain ⟨q, _, hq2, hqp⟩ := (mem_col0Cols_iff hi).mp hc
      exact hq2 ▸ (reflTransGen_isParent_le hqp).2
    rootCol_pos := M.lt_rightChild_snd _ (mem_col0Ints.mp hi)
    root_mem := by
      have hrc1 : rc.1 = i := M.rightChild_fst (i, ⟨0, M.pos⟩) (mem_col0Ints.mp hi)
      exact (Prod.ext hrc1 rfl : rc = (i, rc.2)) ▸ M.rightChild_mem _ _
    col0_mem := (mem_internals.mp (mem_col0Ints.mp hi)).1
    row_outside := fun r hr j hj hjC ↦
      (mem_col0Cols_or_col0 hi hr hj).resolve_left hjC
    col_inside := fun c hc r hr ↦ mem_col0Rows_of_mem_col0Cols hi hc hr
    row_nonempty_in := fun r hr ↦ by
      obtain ⟨q, hqM, hq1, hqp⟩ := (mem_col0Rows_iff hi).mp hr
      exact ⟨q.2, (mem_col0Cols_iff hi).mpr ⟨q, hqM, rfl, hqp⟩, hq1 ▸ hqM⟩ }

/-! ### Flattening and replacing a `Col0SubBlock` -/

private lemma exists_mem_iff_of_agree {α : Type*} {V₁ V₂ : Finset α} {P : α → Prop}
    (h : ∀ q : α, P q → (q ∈ V₁ ↔ q ∈ V₂)) : (∃ q ∈ V₁, P q) ↔ (∃ q ∈ V₂, P q) :=
  ⟨fun ⟨q, hq, hP⟩ ↦ ⟨q, (h q hP).mp hq, hP⟩, fun ⟨q, hq, hP⟩ ↦ ⟨q, (h q hP).mpr hq, hP⟩⟩

private lemma swap_mem_finset_iff {α : Type*} [DecidableEq α] {S : Finset α} {a b x : α}
    (ha : a ∈ S) (hb : b ∈ S) : x ∈ S ↔ Equiv.swap a b x ∈ S := by
  by_cases hxa : x = a
  · subst hxa; simp [ha, hb]
  · by_cases hxb : x = b
    · subst hxb; simp [ha, hb]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma swap_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (x y z : α) :
    Equiv.swap (f x) (f y) (f z) = f (Equiv.swap x y z) := by
  by_cases hzx : z = x
  · subst hzx; simp
  · by_cases hzy : z = y
    · subst hzy; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (hf.ne hzx) (hf.ne hzy),
        Equiv.swap_apply_of_ne_of_ne hzx hzy]

private def flattenVerts {n : ℕ} (M : CNM n) {R C : Finset (Fin n)} (hcard : R.card = C.card) :
    Finset (Fin R.card × Fin R.card) :=
  Finset.univ.filter fun p : Fin R.card × Fin R.card ↦
    ((R.orderIsoOfFin rfl p.1 : R).1, (C.orderIsoOfFin hcard.symm p.2 : C).1) ∈ M.vertices

private lemma mem_flattenVerts_iff {n : ℕ} (M : CNM n) {R C : Finset (Fin n)}
    (hcard : R.card = C.card) (a b : Fin R.card) :
    (a, b) ∈ flattenVerts M hcard ↔
      ((R.orderIsoOfFin rfl a : R).1, (C.orderIsoOfFin hcard.symm b : C).1) ∈ M.vertices := by
  dsimp only [flattenVerts]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma subBlock_col_rel_iff {n d : ℕ} {verts : Finset (Fin n × Fin n)}
    {Fverts : Finset (Fin d × Fin d)} {R C : Finset (Fin n)} (eR : Fin d ≃o R) (eC : Fin d ≃o C)
    (hmatch : ∀ a b : Fin d, ((eR a).1, (eC b).1) ∈ verts ↔ (a, b) ∈ Fverts)
    (hcol_in : ∀ j ∈ C, ∀ i : Fin n, (i, j) ∈ verts → i ∈ R)
    (P : Fin n → Fin n → Prop) (Q : Fin d → Fin d → Prop)
    (hPQ : ∀ a₁ a₂ : Fin d, P (eR a₁).1 (eR a₂).1 ↔ Q a₁ a₂) {a b : Fin d} :
    (∃ q ∈ verts, q.2 = (eC b).1 ∧ P q.1 (eR a).1) ↔ (∃ q ∈ Fverts, q.2 = b ∧ Q q.1 a) :=
  ⟨fun ⟨q, hq, hq2, hq1⟩ ↦ by
    obtain ⟨a', ha'⟩ := eR.surjective ⟨q.1, hcol_in _ (eC b).2 q.1 (hq2 ▸ hq)⟩
    have ha'_val : (eR a').1 = q.1 := congrArg Subtype.val ha'
    exact ⟨(a', b), (hmatch a' b).mp (ha'_val ▸ hq2 ▸ hq), rfl, (hPQ a' a).mp (ha'_val.symm ▸ hq1)⟩,
   fun ⟨q, hq, hq2, hq1⟩ ↦
    ⟨((eR q.1).1, (eC b).1), (hmatch q.1 b).mpr (hq2 ▸ hq), rfl, (hPQ q.1 a).mpr hq1⟩⟩

private lemma subBlock_row_rel_iff {n d : ℕ} {verts : Finset (Fin n × Fin n)}
    {Fverts : Finset (Fin d × Fin d)} {R C : Finset (Fin n)} (eR : Fin d ≃o R) (eC : Fin d ≃o C)
    (hmatch : ∀ a b : Fin d, ((eR a).1, (eC b).1) ∈ verts ↔ (a, b) ∈ Fverts)
    (P : Fin n → Fin n → Prop) (Q : Fin d → Fin d → Prop)
    (hPQ : ∀ b₁ b₂ : Fin d, P (eC b₁).1 (eC b₂).1 ↔ Q b₁ b₂) {a b : Fin d}
    (hC : ∀ q ∈ verts, q.1 = (eR a).1 → P q.2 (eC b).1 → q.2 ∈ C) :
    (∃ q ∈ verts, q.1 = (eR a).1 ∧ P q.2 (eC b).1) ↔ (∃ q ∈ Fverts, q.1 = a ∧ Q q.2 b) :=
  ⟨fun ⟨q, hq, hq1, hq2⟩ ↦ by
    obtain ⟨b', hb'⟩ := eC.surjective ⟨q.2, hC q hq hq1 hq2⟩
    have hb'_val : (eC b').1 = q.2 := congrArg Subtype.val hb'
    exact ⟨(a, b'), (hmatch a b').mp (hb'_val ▸ hq1 ▸ hq), rfl, (hPQ b' b).mp (hb'_val.symm ▸ hq2)⟩,
   fun ⟨q, hq, hq1, hq2⟩ ↦
    ⟨((eR a).1, (eC q.2).1), (hmatch a q.2).mpr (hq1 ▸ hq), rfl, (hPQ q.2 b).mpr hq2⟩⟩

private lemma subBlock_right_iff {n d : ℕ} {verts : Finset (Fin n × Fin n)}
    {Fverts : Finset (Fin d × Fin d)} {R C : Finset (Fin n)} {r c : Fin n}
    (eR : Fin d ≃o R) (eC : Fin d ≃o C)
    (hmatch : ∀ a b : Fin d, ((eR a).1, (eC b).1) ∈ verts ↔ (a, b) ∈ Fverts)
    (hc_min : ∀ j ∈ C, c ≤ j) (hc_pos : 0 < c.val)
    (hrow_out : ∀ i ∈ R, ∀ j : Fin n, (i, j) ∈ verts → j ∉ C →
      i = r ∧ j = ⟨0, hc_pos.trans_le (Nat.le_of_lt c.isLt)⟩) {a b : Fin d} :
    (∃ q ∈ verts, q.1 = (eR a).1 ∧ (eC b).1 < q.2) ↔ (∃ q ∈ Fverts, q.1 = a ∧ b < q.2) :=
  subBlock_row_rel_iff eR eC hmatch (fun x y ↦ y < x) (fun x y ↦ y < x)
    (fun _ _ ↦ eC.lt_iff_lt) fun q hq hq1 hq2 ↦ by
      by_contra hnot
      obtain ⟨_, hq0⟩ := hrow_out _ (eR a).2 q.2 (hq1 ▸ hq) hnot
      have hle := hc_min _ (eC b).2
      rw [hq0, Fin.lt_def] at hq2
      rw [Fin.le_def] at hle
      dsimp at hq2
      omega

/-- The flattened `R.card × R.card` CNM obtained by restricting `M` to a `Col0SubBlock`. -/
def flattenSubBlock {n : ℕ} (M : CNM n) {r c : Fin n} {R C : Finset (Fin n)}
    (hcard : R.card = C.card) (hsb : Col0SubBlock M r c R C) : CNM R.card :=
  let d := R.card
  let hpos : 0 < d := Finset.card_pos.mpr ⟨r, hsb.rootRow_mem⟩
  let eR := R.orderIsoOfFin rfl
  let eC := C.orderIsoOfFin hcard.symm
  let verts := flattenVerts M hcard
  have hmem := mem_flattenVerts_iff M hcard
  have hmatch : ∀ a b : Fin d, ((eR a).1, (eC b).1) ∈ M.vertices ↔ (a, b) ∈ verts :=
    fun a b ↦ (hmem a b).symm
  have heR0 : (eR ⟨0, hpos⟩).1 = r := iso_zero_eq_of_min rfl hsb.rootRow_mem hsb.rootRow_min hpos
  have heC0 : (eC ⟨0, hpos⟩).1 = c :=
    iso_zero_eq_of_min hcard.symm hsb.rootCol_mem hsb.rootCol_min hpos
  { pos := hpos
    vertices := verts
    root_mem := (hmem _ _).mpr (by rw [heR0, heC0]; exact hsb.root_mem)
    nonAmbiguous := fun ⟨a, b⟩ hp hne ↦ by
      have hpM := (hmem a b).mp hp
      have hneM : ((eR a).1, (eC b).1) ≠ (⟨0, M.pos⟩, ⟨0, M.pos⟩) := fun heq ↦ by
        have h0 : (eC b).1.val = 0 := congrArg (fun q : Fin n × Fin n ↦ q.2.val) heq
        have hle := hsb.rootCol_min _ (eC b).2
        have hposc := hsb.rootCol_pos
        rw [Fin.le_def] at hle
        omega
      have hL : (∃ q ∈ verts, q.1 = a ∧ q.2 < b) ↔
          (∃ q ∈ M.vertices, q.1 = (eR a).1 ∧ q.2 < (eC b).1) :=
        ⟨fun ⟨q, hq, h1, h2⟩ ↦ ⟨((eR q.1).1, (eC q.2).1), (hmem q.1 q.2).mp hq,
            congrArg (fun x ↦ (eR x).1) h1, eC.strictMono h2⟩,
         fun ⟨q, hqM, h1, h2⟩ ↦ by
          by_cases hqC : q.2 ∈ C
          · obtain ⟨b', hb'⟩ := eC.surjective ⟨q.2, hqC⟩
            have hb'v : (eC b').1 = q.2 := congrArg Subtype.val hb'
            refine ⟨(a, b'), (hmem a b').mpr (h1 ▸ hb'v ▸ hqM), rfl, ?_⟩
            rw [← eC.lt_iff_lt]
            change (eC b').1 < (eC b).1
            rw [hb'v]
            exact h2
          · obtain ⟨hr1, _⟩ := hsb.row_outside _ (eR a).2 q.2 (h1 ▸ hqM) hqC
            have ha0 : a = ⟨0, hpos⟩ := eR.injective (Subtype.ext (heR0.symm ▸ hr1))
            have hne_b : b ≠ ⟨0, hpos⟩ := fun hb0 ↦ hne (Prod.ext ha0 hb0)
            have hb_lt : (⟨0, hpos⟩ : Fin d) < b := by
              rw [Fin.lt_def]
              dsimp
              exact Nat.pos_of_ne_zero (fun hv ↦ hne_b (Fin.ext hv))
            refine ⟨(a, ⟨0, hpos⟩), (hmem a ⟨0, hpos⟩).mpr ?_, rfl, hb_lt⟩
            rw [ha0, heR0, heC0]
            exact hsb.root_mem⟩
      rw [hL, ← subBlock_col_rel_iff eR eC hmatch hsb.col_inside (· < ·) (· < ·)
        (fun _ _ ↦ eR.lt_iff_lt)]
      exact M.nonAmbiguous ((eR a).1, (eC b).1) hpM hneM
    complete := fun ⟨a, b⟩ hp ↦ by
      have hR := subBlock_right_iff eR eC hmatch hsb.rootCol_min hsb.rootCol_pos
        (fun i hi j hj hjC ↦ by
          obtain ⟨h1, h2⟩ := hsb.row_outside i hi j hj hjC
          exact ⟨h1, Fin.ext (congrArg Fin.val h2)⟩) (a := a) (b := b)
      rw [← hR, ← subBlock_col_rel_iff eR eC hmatch hsb.col_inside (fun x y ↦ y < x)
        (fun x y ↦ y < x) (fun _ _ ↦ eR.lt_iff_lt)]
      exact M.complete ((eR a).1, (eC b).1) ((hmem a b).mp hp)
    row_nonempty := fun a ↦ by
      obtain ⟨j, hjC, hjM⟩ := hsb.row_nonempty_in _ (eR a).2
      obtain ⟨b, hb⟩ := eC.surjective ⟨j, hjC⟩
      exact ⟨b, (hmem a b).mpr (congrArg Subtype.val hb ▸ hjM)⟩
    col_nonempty := fun b ↦ by
      obtain ⟨i, hiM⟩ := M.col_nonempty (eC b).1
      obtain ⟨a, ha⟩ := eR.surjective ⟨i, hsb.col_inside _ (eC b).2 i hiM⟩
      exact ⟨a, (hmem a b).mpr (congrArg Subtype.val ha ▸ hiM)⟩ }

theorem mem_flattenSubBlock_iff {n : ℕ} (M : CNM n) {r c : Fin n} {R C : Finset (Fin n)}
    (hcard : R.card = C.card) (hsb : Col0SubBlock M r c R C) (a b : Fin R.card) :
    (a, b) ∈ (flattenSubBlock M hcard hsb).vertices ↔
      ((R.orderIsoOfFin rfl a : R).1, (C.orderIsoOfFin hcard.symm b : C).1) ∈ M.vertices := by
  let _ := hsb.root_mem
  rw [flattenSubBlock]
  exact mem_flattenVerts_iff M hcard a b

theorem flattenSubBlock_perm_eq {n : ℕ} (M : CNM n) {r c : Fin n} {R C : Finset (Fin n)}
    (hcard : R.card = C.card) (hsb : Col0SubBlock M r c R C) (a : Fin R.card) :
    M.perm (R.orderIsoOfFin rfl a).1 =
      (C.orderIsoOfFin hcard.symm ((flattenSubBlock M hcard hsb).perm a)).1 := by
  let eR := R.orderIsoOfFin rfl
  let eC := C.orderIsoOfFin hcard.symm
  let F := flattenSubBlock M hcard hsb
  change M.perm (eR a).1 = (eC (F.perm a)).1
  rw [← M.isLeaf_iff_perm_eq]
  have hmem := (mem_flattenSubBlock_iff M hcard hsb a (F.perm a)).mp (F.perm_mem_vertices a)
  rw [M.isLeaf_iff_rightmost hmem]
  intro q hqM hq1
  dsimp only at hq1
  by_cases hqC : q.2 ∈ C
  · obtain ⟨b, hb⟩ := eC.surjective ⟨q.2, hqC⟩
    have hbval : (eC b).1 = q.2 := congrArg Subtype.val hb
    rw [← hbval]
    exact eC.monotone (F.le_perm_of_mem ((mem_flattenSubBlock_iff M hcard hsb a b).mpr
      (hq1 ▸ hbval ▸ hqM)))
  · obtain ⟨_, hq0⟩ := hsb.row_outside _ (eR a).2 q.2 (hq1 ▸ hqM) hqC
    have hlt0 : (⟨0, M.pos⟩ : Fin n) < c := by
      rw [Fin.lt_def]
      exact hsb.rootCol_pos
    rw [hq0]
    exact le_of_lt (lt_of_lt_of_le hlt0 (hsb.rootCol_min _ (eC (F.perm a)).2))

private def replaceBlockVerts {n : ℕ} (M : CNM n) {R C : Finset (Fin n)}
    (hcard : R.card = C.card) (F' : CNM R.card) : Finset (Fin n × Fin n) :=
  let eR := R.orderIsoOfFin rfl
  let eC := C.orderIsoOfFin hcard.symm
  let emb : Fin R.card × Fin R.card ↪ Fin n × Fin n :=
    ⟨fun q ↦ ((eR q.1).1, (eC q.2).1), fun _ _ h ↦ Prod.ext
      (eR.injective (Subtype.ext (Prod.mk.inj h).1)) (eC.injective (Subtype.ext (Prod.mk.inj h).2))⟩
  (M.vertices.filter (fun p ↦ p.1 ∉ R ∨ p.2 ∉ C)) ∪ (F'.vertices.map emb)

private lemma mem_replaceBlockVerts_agree {n : ℕ} (M : CNM n) {R C : Finset (Fin n)}
    (hcard : R.card = C.card) (F' : CNM R.card) (p : Fin n × Fin n)
    (hp : p.1 ∉ R ∨ p.2 ∉ C) : p ∈ replaceBlockVerts M hcard F' ↔ p ∈ M.vertices := by
  dsimp only [replaceBlockVerts]
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_map]
  refine ⟨?_, fun hpM ↦ Or.inl ⟨hpM, hp⟩⟩
  rintro (⟨h1, _⟩ | ⟨q, _, hq⟩)
  · exact h1
  · exfalso
    exact hp.elim (fun hR ↦ hR (hq ▸ (R.orderIsoOfFin rfl q.1).2))
      (fun hC ↦ hC (hq ▸ (C.orderIsoOfFin hcard.symm q.2).2))

private lemma mem_replaceBlockVerts_match {n : ℕ} (M : CNM n) {R C : Finset (Fin n)}
    (hcard : R.card = C.card) (F' : CNM R.card) (a b : Fin R.card) :
    ((R.orderIsoOfFin rfl a : R).1, (C.orderIsoOfFin hcard.symm b : C).1) ∈
        replaceBlockVerts M hcard F' ↔ (a, b) ∈ F'.vertices := by
  dsimp only [replaceBlockVerts]
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_map]
  refine ⟨?_, fun hab ↦ Or.inr ⟨(a, b), hab, rfl⟩⟩
  rintro (⟨_, hnot⟩ | ⟨⟨q1, q2⟩, hq, hqe⟩)
  · exfalso
    exact hnot.elim (fun h1 ↦ h1 (R.orderIsoOfFin rfl a).2)
      (fun h2 ↦ h2 (C.orderIsoOfFin hcard.symm b).2)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hqe
    obtain rfl := (R.orderIsoOfFin rfl).injective (Subtype.ext h1)
    obtain rfl := (C.orderIsoOfFin hcard.symm).injective (Subtype.ext h2)
    exact hq

/-- Replace the sub-block `R × C` inside a `Col0SubBlock` of `M` with an arbitrary CNM `F'` of
size `R.card`, keeping all vertices outside `R × C` unchanged. -/
def replaceBlockCNM {n : ℕ} (M : CNM n) {r c : Fin n}
    {R C : Finset (Fin n)} (hcard : R.card = C.card) (hsb : Col0SubBlock M r c R C)
    (F' : CNM R.card) : CNM n :=
  let eR := R.orderIsoOfFin rfl
  let eC := C.orderIsoOfFin hcard.symm
  let verts := replaceBlockVerts M hcard F'
  have hagree := mem_replaceBlockVerts_agree M hcard F'
  have hmatch := mem_replaceBlockVerts_match M hcard F'
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨r, hsb.rootRow_mem⟩
  have heR0 : (eR ⟨0, hpos⟩).1 = r := iso_zero_eq_of_min rfl hsb.rootRow_mem hsb.rootRow_min hpos
  have heC0 : (eC ⟨0, hpos⟩).1 = c :=
    iso_zero_eq_of_min hcard.symm hsb.rootCol_mem hsb.rootCol_min hpos
  have hrow_out : ∀ i ∈ R, ∀ j : Fin n, (i, j) ∈ verts → j ∉ C → i = r ∧ j = ⟨0, M.pos⟩ :=
    fun i hi j hj hjC ↦ hsb.row_outside i hi j ((hagree (i, j) (Or.inr hjC)).mp hj) hjC
  have hcol_in : ∀ j ∈ C, ∀ i : Fin n, (i, j) ∈ verts → i ∈ R := fun j hj i hi ↦ by
    by_contra hiR
    exact hiR (hsb.col_inside j hj i ((hagree (i, j) (Or.inl hiR)).mp hi))
  have hc0 : (⟨0, M.pos⟩ : Fin n) ∉ C := fun h ↦ by
    have hle := hsb.rootCol_min _ h
    have hposc := hsb.rootCol_pos
    rw [Fin.le_def] at hle
    dsimp at hle
    omega
  have hcol0 : (r, ⟨0, M.pos⟩) ∈ verts := (hagree _ (Or.inr hc0)).mpr hsb.col0_mem
  have hroot_mem : (r, c) ∈ verts := by
    have h00 := (hmatch ⟨0, hpos⟩ ⟨0, hpos⟩).mpr F'.root_mem
    change ((eR ⟨0, hpos⟩).1, (eC ⟨0, hpos⟩).1) ∈ verts at h00
    rw [heR0, heC0] at h00
    exact h00
  { pos := M.pos
    vertices := verts
    root_mem := (hagree _ (Or.inr hc0)).mpr M.root_mem
    nonAmbiguous := fun ⟨i, j⟩ hp hne ↦ by
      by_cases hjC : j ∈ C
      · obtain ⟨a, ha⟩ := eR.surjective ⟨i, hcol_in j hjC i hp⟩
        obtain ⟨b, hb⟩ := eC.surjective ⟨j, hjC⟩
        have ha_val : (eR a).1 = i := congrArg Subtype.val ha
        have hb_val : (eC b).1 = j := congrArg Subtype.val hb
        have habF' : (a, b) ∈ F'.vertices := (hmatch a b).mp (ha_val ▸ hb_val ▸ hp)
        have hU_eq := subBlock_col_rel_iff eR eC hmatch hcol_in (· < ·) (· < ·)
          (fun _ _ ↦ eR.lt_iff_lt) (a := a) (b := b)
        rw [ha_val, hb_val] at hU_eq
        by_cases ha0 : a = ⟨0, hpos⟩
        · have hi_eq : i = r := by rw [← ha_val, ha0, heR0]
          have hnoU : ¬ ∃ q ∈ verts, q.2 = j ∧ q.1 < i := by
            rw [hU_eq]
            rintro ⟨q, _, _, hq1⟩
            rw [ha0, Fin.lt_def] at hq1
            simp at hq1
          have hL_ex : ∃ q ∈ verts, q.1 = i ∧ q.2 < j := by
            refine ⟨(r, ⟨0, M.pos⟩), hcol0, hi_eq.symm, ?_⟩
            have hle := hsb.rootCol_min j hjC
            have hposc := hsb.rootCol_pos
            rw [Fin.le_def] at hle
            rw [Fin.lt_def]
            dsimp
            omega
          exact Or.inl ⟨hL_ex, hnoU⟩
        · have hi_ne_r : i ≠ r := fun h ↦ ha0 (eR.injective (Subtype.ext (by rw [ha_val, h, heR0])))
          have hneF' : (a, b) ≠ (⟨0, F'.pos⟩, ⟨0, F'.pos⟩) := fun h ↦
            ha0 (congrArg (fun x : Fin R.card × Fin R.card ↦ x.1) h)
          have hL_eq := subBlock_row_rel_iff eR eC hmatch (· < ·) (· < ·)
            (fun _ _ ↦ eC.lt_iff_lt) (a := a) (b := b) fun q hq hq1 _ ↦ by
              by_contra hnot
              exact hi_ne_r (hrow_out i (hcol_in j hjC i hp) q.2 ((ha_val ▸ hq1) ▸ hq) hnot).1
          rw [ha_val, hb_val] at hL_eq
          rw [hL_eq, hU_eq]
          exact F'.nonAmbiguous (a, b) habF' hneF'
      · have hpM := (hagree (i, j) (Or.inr hjC)).mp hp
        have hU_eq := exists_mem_iff_of_agree (P := fun q ↦ q.2 = j ∧ q.1 < i)
          (fun q hq ↦ hagree q (Or.inr (hq.1 ▸ hjC)))
        have hL_eq : (∃ q ∈ verts, q.1 = i ∧ q.2 < j) ↔
            (∃ q ∈ M.vertices, q.1 = i ∧ q.2 < j) := by
          by_cases hiR : i ∈ R
          · obtain ⟨_, hj0⟩ := hsb.row_outside i hiR j hpM hjC
            have hj0_le : ∀ q : Fin n × Fin n, ¬ q.2 < j := fun q hq ↦ by
              rw [hj0, Fin.lt_def] at hq
              simp at hq
            exact ⟨fun ⟨q, _, _, hq2⟩ ↦ False.elim (hj0_le q hq2),
              fun ⟨q, _, _, hq2⟩ ↦ False.elim (hj0_le q hq2)⟩
          · exact exists_mem_iff_of_agree (P := fun q ↦ q.1 = i ∧ q.2 < j)
              (fun q hq ↦ hagree q (Or.inl (hq.1 ▸ hiR)))
        rw [hL_eq, hU_eq]
        exact M.nonAmbiguous (i, j) hpM hne
    complete := fun ⟨i, j⟩ hp ↦ by
      by_cases hjC : j ∈ C
      · obtain ⟨a, ha⟩ := eR.surjective ⟨i, hcol_in j hjC i hp⟩
        obtain ⟨b, hb⟩ := eC.surjective ⟨j, hjC⟩
        have ha_val : (eR a).1 = i := congrArg Subtype.val ha
        have hb_val : (eC b).1 = j := congrArg Subtype.val hb
        have hR_eq := subBlock_right_iff eR eC hmatch hsb.rootCol_min hsb.rootCol_pos
          (fun i' hi' j' hj' hj'C ↦ by
            obtain ⟨h1, h2⟩ := hrow_out i' hi' j' hj' hj'C
            exact ⟨h1, Fin.ext (congrArg Fin.val h2)⟩) (a := a) (b := b)
        have hD_eq := subBlock_col_rel_iff eR eC hmatch hcol_in (fun x y ↦ y < x)
          (fun x y ↦ y < x) (fun _ _ ↦ eR.lt_iff_lt) (a := a) (b := b)
        rw [ha_val, hb_val] at hR_eq hD_eq
        rw [hR_eq, hD_eq]
        exact F'.complete (a, b) ((hmatch a b).mp (ha_val ▸ hb_val ▸ hp))
      · have hpM := (hagree (i, j) (Or.inr hjC)).mp hp
        have hD_eq := exists_mem_iff_of_agree (P := fun q ↦ q.2 = j ∧ i < q.1)
          (fun q hq ↦ hagree q (Or.inr (hq.1 ▸ hjC)))
        by_cases hiR : i ∈ R
        · obtain ⟨hir, hj0⟩ := hsb.row_outside i hiR j hpM hjC
          rw [hD_eq]
          refine ⟨fun _ ↦ (M.complete (i, j) hpM).mp
            ⟨(r, c), hsb.root_mem, hir.symm, by rw [hj0, Fin.lt_def]; exact hsb.rootCol_pos⟩,
            fun _ ↦ ⟨(r, c), hroot_mem, hir.symm, by rw [hj0, Fin.lt_def]; exact hsb.rootCol_pos⟩⟩
        · have hR_eq := exists_mem_iff_of_agree (P := fun q ↦ q.1 = i ∧ j < q.2)
            (fun q hq ↦ hagree q (Or.inl (hq.1 ▸ hiR)))
          rw [hR_eq, hD_eq]
          exact M.complete (i, j) hpM
    row_nonempty := fun i ↦ by
      by_cases hiR : i ∈ R
      · obtain ⟨a, ha⟩ := eR.surjective ⟨i, hiR⟩
        obtain ⟨b, hb⟩ := F'.row_nonempty a
        have ha_val : (eR a).1 = i := congrArg Subtype.val ha
        exact ⟨(eC b).1, ha_val ▸ (hmatch a b).mpr hb⟩
      · obtain ⟨j, hj⟩ := M.row_nonempty i
        exact ⟨j, (hagree (i, j) (Or.inl hiR)).mpr hj⟩
    col_nonempty := fun j ↦ by
      by_cases hjC : j ∈ C
      · obtain ⟨b, hb⟩ := eC.surjective ⟨j, hjC⟩
        obtain ⟨a, ha⟩ := F'.col_nonempty b
        have hb_val : (eC b).1 = j := congrArg Subtype.val hb
        exact ⟨(eR a).1, hb_val ▸ (hmatch a b).mpr ha⟩
      · obtain ⟨i, hi⟩ := M.col_nonempty j
        exact ⟨i, (hagree (i, j) (Or.inr hjC)).mpr hi⟩ }

theorem mem_replaceBlockCNM_agree {n : ℕ} (M : CNM n) {r c : Fin n}
    {R C : Finset (Fin n)} (hcard : R.card = C.card) (hsb : Col0SubBlock M r c R C)
    (F : CNM R.card) (p : Fin n × Fin n) (hp : p.1 ∉ R ∨ p.2 ∉ C) :
    p ∈ (replaceBlockCNM M hcard hsb F).vertices ↔ p ∈ M.vertices := by
  let _ := hsb.root_mem
  rw [replaceBlockCNM]
  exact mem_replaceBlockVerts_agree M hcard F p hp

theorem mem_replaceBlockCNM_match {n : ℕ} (M : CNM n) {r c : Fin n}
    {R C : Finset (Fin n)} (hcard : R.card = C.card) (hsb : Col0SubBlock M r c R C)
    (F : CNM R.card) (a b : Fin R.card) :
    ((R.orderIsoOfFin rfl a : R).1, (C.orderIsoOfFin hcard.symm b : C).1) ∈
        (replaceBlockCNM M hcard hsb F).vertices ↔ (a, b) ∈ F.vertices := by
  let _ := hsb.root_mem
  rw [replaceBlockCNM]
  exact mem_replaceBlockVerts_match M hcard F a b

theorem replaceBlockCNM_col0SubBlock {n : ℕ} (M : CNM n) {r c : Fin n}
    {R C : Finset (Fin n)} (hcard : R.card = C.card) (hsb : Col0SubBlock M r c R C)
    (F' : CNM R.card) : Col0SubBlock (replaceBlockCNM M hcard hsb F') r c R C := by
  let eR := R.orderIsoOfFin rfl
  let eC := C.orderIsoOfFin hcard.symm
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨r, hsb.rootRow_mem⟩
  have heR0 := iso_zero_eq_of_min rfl hsb.rootRow_mem hsb.rootRow_min hpos
  have heC0 := iso_zero_eq_of_min hcard.symm hsb.rootCol_mem hsb.rootCol_min hpos
  have hc0 : (⟨0, M.pos⟩ : Fin n) ∉ C := fun h ↦ by
    have hle := hsb.rootCol_min _ h
    have hposc := hsb.rootCol_pos
    rw [Fin.le_def] at hle
    dsimp at hle
    omega
  have hagree := mem_replaceBlockCNM_agree M hcard hsb F'
  have hmatch := mem_replaceBlockCNM_match M hcard hsb F'
  exact
    { rootRow_mem := hsb.rootRow_mem
      rootRow_min := hsb.rootRow_min
      rootCol_mem := hsb.rootCol_mem
      rootCol_min := hsb.rootCol_min
      rootCol_pos := hsb.rootCol_pos
      root_mem := by
        have h00 := (hmatch ⟨0, hpos⟩ ⟨0, hpos⟩).mpr F'.root_mem
        change ((eR ⟨0, hpos⟩).1, (eC ⟨0, hpos⟩).1) ∈
          (replaceBlockCNM M hcard hsb F').vertices at h00
        rw [heR0, heC0] at h00
        exact h00
      col0_mem := (hagree _ (Or.inr hc0)).mpr hsb.col0_mem
      row_outside := fun i hi j hj hjC ↦
        hsb.row_outside i hi j ((hagree (i, j) (Or.inr hjC)).mp hj) hjC
      col_inside := fun j hj i hi ↦ by
        by_contra hiR
        exact hiR (hsb.col_inside j hj i ((hagree (i, j) (Or.inl hiR)).mp hi))
      row_nonempty_in := fun i hi ↦ by
        obtain ⟨a, ha⟩ := eR.surjective ⟨i, hi⟩
        obtain ⟨b, hb⟩ := F'.row_nonempty a
        have ha_val : (eR a).1 = i := congrArg Subtype.val ha
        exact ⟨(eC b).1, (eC b).2, ha_val ▸ (hmatch a b).mpr hb⟩ }

/-! ### Lifting inner swaps from a `Col0SubBlock` to the ambient CNM -/

/-- Lifting a single inner swap on `flattenSubBlock M hcard hsb` to an inner swap on `M`. -/
theorem lift_innerSwap_col0SubBlock {n : ℕ} (M : CNM n) {r c : Fin n}
    {R C : Finset (Fin n)} (hcard : R.card = C.card) (hsb : Col0SubBlock M r c R C)
    (F' : CNM R.card) (hswap : (flattenSubBlock M hcard hsb).IsInnerSwap F') :
    M.IsInnerSwap (replaceBlockCNM M hcard hsb F') := by
  let eR := R.orderIsoOfFin rfl
  let eC := C.orderIsoOfFin hcard.symm
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨r, hsb.rootRow_mem⟩
  have heR0 : (eR ⟨0, hpos⟩).1 = r := iso_zero_eq_of_min rfl hsb.rootRow_mem hsb.rootRow_min hpos
  have heC0 : (eC ⟨0, hpos⟩).1 = c :=
    iso_zero_eq_of_min hcard.symm hsb.rootCol_mem hsb.rootCol_min hpos
  have hagree := mem_replaceBlockCNM_agree M hcard hsb F'
  have hmatch := mem_replaceBlockCNM_match M hcard hsb F'
  rw [isInnerSwap_def, isInnerRowSwap_def, isInnerColSwap_def] at hswap ⊢
  rcases hswap with ⟨a₁, a₂, ha₁, ha₂, hmemF'⟩ | ⟨b₁, b₂, hb₁, hb₂, hmemF'⟩
  · have hr₁ : r < (eR a₁).1 := heR0 ▸ eR.strictMono (by simpa [Fin.lt_def] using ha₁)
    have hr₂ : r < (eR a₂).1 := heR0 ▸ eR.strictMono (by simpa [Fin.lt_def] using ha₂)
    refine Or.inl ⟨(eR a₁).1, (eR a₂).1, lt_of_le_of_lt (Nat.zero_le r.val) hr₁,
      lt_of_le_of_lt (Nat.zero_le r.val) hr₂, fun i j ↦ ?_⟩
    let σ := Equiv.swap (eR a₁).1 (eR a₂).1
    have hσ_r : σ r = r := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hr₁).symm (ne_of_gt hr₂).symm
    have hσ_R : i ∈ R ↔ σ i ∈ R := swap_mem_finset_iff (eR a₁).2 (eR a₂).2
    simp only [mem_iff]
    by_cases hij : i ∈ R ∧ j ∈ C
    · obtain ⟨a, ha⟩ := eR.surjective ⟨i, hij.1⟩
      obtain ⟨b, hb⟩ := eC.surjective ⟨j, hij.2⟩
      have ha_val : (eR a).1 = i := congrArg Subtype.val ha
      have hb_val : (eC b).1 = j := congrArg Subtype.val hb
      have hσ_eR : σ (eR a).1 = (eR (Equiv.swap a₁ a₂ a)).1 :=
        swap_map_apply (fun _ _ h ↦ eR.injective (Subtype.ext h)) a₁ a₂ a
      rw [← ha_val, ← hb_val, hmatch a b, ← mem_iff, hmemF' a b, mem_iff,
        mem_flattenSubBlock_iff, hσ_eR]
    · rw [hagree (i, j) (not_and_or.mp hij)]
      by_cases hiR : i ∈ R
      · have hjC : j ∉ C := fun h ↦ hij ⟨hiR, h⟩
        refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
        · obtain ⟨hir, _⟩ := hsb.row_outside i hiR j hM hjC
          rw [hir, hσ_r]
          exact hir ▸ hM
        · obtain ⟨hσr, _⟩ := hsb.row_outside (σ i) (hσ_R.mp hiR) j hM hjC
          have hir : i = r := by simpa only [σ, Equiv.swap_apply_self, hσ_r] using congrArg σ hσr
          rw [hir, hσ_r] at hM
          exact hir.symm ▸ hM
      · rw [Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hiR (by rw [h]; exact (eR a₁).2)) (fun h ↦ hiR (by rw [h]; exact (eR a₂).2))]
  · have hc₁ : c < (eC b₁).1 := heC0 ▸ eC.strictMono (by simpa [Fin.lt_def] using hb₁)
    have hc₂ : c < (eC b₂).1 := heC0 ▸ eC.strictMono (by simpa [Fin.lt_def] using hb₂)
    refine Or.inr ⟨(eC b₁).1, (eC b₂).1, lt_trans hsb.rootCol_pos hc₁,
      lt_trans hsb.rootCol_pos hc₂, fun i j ↦ ?_⟩
    let τ := Equiv.swap (eC b₁).1 (eC b₂).1
    have hτ_C : j ∈ C ↔ τ j ∈ C := swap_mem_finset_iff (eC b₁).2 (eC b₂).2
    simp only [mem_iff]
    by_cases hij : i ∈ R ∧ j ∈ C
    · obtain ⟨a, ha⟩ := eR.surjective ⟨i, hij.1⟩
      obtain ⟨b, hb⟩ := eC.surjective ⟨j, hij.2⟩
      have ha_val : (eR a).1 = i := congrArg Subtype.val ha
      have hb_val : (eC b).1 = j := congrArg Subtype.val hb
      have hτ_eC : τ (eC b).1 = (eC (Equiv.swap b₁ b₂ b)).1 :=
        swap_map_apply (fun _ _ h ↦ eC.injective (Subtype.ext h)) b₁ b₂ b
      rw [← ha_val, ← hb_val, hmatch a b, ← mem_iff, hmemF' a b, mem_iff,
        mem_flattenSubBlock_iff, hτ_eC]
    · rw [hagree (i, j) (not_and_or.mp hij)]
      by_cases hjC : j ∈ C
      · have hiR : i ∉ R := fun h ↦ hij ⟨h, hjC⟩
        exact ⟨fun hM ↦ False.elim (hiR (hsb.col_inside j hjC i hM)),
          fun hM ↦ False.elim (hiR (hsb.col_inside (τ j) (hτ_C.mp hjC) i hM))⟩
      · rw [Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hjC (by rw [h]; exact (eC b₁).2)) (fun h ↦ hjC (by rw [h]; exact (eC b₂).2))]

/-- Lifting a finite sequence of inner swaps on `flattenSubBlock M₀ hcard hsb₀` to `M₀`. -/
theorem lift_reflTransGen_innerSwap_col0SubBlock {n : ℕ} (M₀ : CNM n) {r c : Fin n}
    {R C : Finset (Fin n)} (hcard : R.card = C.card) (hsb₀ : Col0SubBlock M₀ r c R C)
    {F' : CNM R.card}
    (h : Relation.ReflTransGen CNM.IsInnerSwap (flattenSubBlock M₀ hcard hsb₀) F') :
    ∃ M : CNM n, Relation.ReflTransGen CNM.IsInnerSwap M₀ M ∧
      (∀ p : Fin n × Fin n, p.1 ∉ R ∨ p.2 ∉ C → (p ∈ M.vertices ↔ p ∈ M₀.vertices)) ∧
      ∃ _ : Col0SubBlock M r c R C, ∀ a b : Fin R.card,
        ((R.orderIsoOfFin rfl a : R).1, (C.orderIsoOfFin hcard.symm b : C).1) ∈ M.vertices ↔
          (a, b) ∈ F'.vertices := by
  induction h with
  | refl =>
    exact ⟨M₀, .refl, fun _ _ ↦ Iff.rfl, hsb₀,
      fun a b ↦ (mem_flattenSubBlock_iff M₀ hcard hsb₀ a b).symm⟩
  | @tail F₁ F₂ _ hstep ih =>
    rcases ih with ⟨M₁, hpath₁, hagree₁, hsb₁, hmatch₁⟩
    have heq₁ : flattenSubBlock M₁ hcard hsb₁ = F₁ := by
      ext ⟨a, b⟩
      exact (mem_flattenSubBlock_iff M₁ hcard hsb₁ a b).trans (hmatch₁ a b)
    exact ⟨replaceBlockCNM M₁ hcard hsb₁ F₂,
      Relation.ReflTransGen.tail hpath₁
        (lift_innerSwap_col0SubBlock M₁ hcard hsb₁ F₂ (heq₁ ▸ hstep)),
      fun p hp ↦ (mem_replaceBlockCNM_agree M₁ hcard hsb₁ F₂ p hp).trans (hagree₁ p hp),
      replaceBlockCNM_col0SubBlock M₁ hcard hsb₁ F₂, mem_replaceBlockCNM_match M₁ hcard hsb₁ F₂⟩

/-- Lifting a finite sequence of inner swaps directly from `flattenCol0Block M₀ hi` to `M₀`. -/
theorem lift_reflTransGen_innerSwap_flattenCol0Block {n : ℕ} (M₀ : CNM n) {i : Fin n}
    (hi : i ∈ col0Ints M₀) {F' : CNM (col0Cols M₀ i).card}
    (h : Relation.ReflTransGen CNM.IsInnerSwap (flattenCol0Block M₀ hi) F') :
    ∃ M : CNM n, Relation.ReflTransGen CNM.IsInnerSwap M₀ M ∧
      (∀ p : Fin n × Fin n,
        p.1 ∉ col0Rows M₀ i ∨ p.2 ∉ col0Cols M₀ i → (p ∈ M.vertices ↔ p ∈ M₀.vertices)) ∧
      ∀ a b : Fin (col0Cols M₀ i).card,
        (((col0Rows M₀ i).orderIsoOfFin (card_col0Rows_eq hi) a).1,
          ((col0Cols M₀ i).orderIsoOfFin rfl b).1) ∈ M.vertices ↔
          (a, b) ∈ F'.vertices := by
  have hcard : (col0Rows M₀ i).card = (col0Cols M₀ i).card := card_col0Rows_eq hi
  suffices ∀ (d : ℕ) (hCd : (col0Cols M₀ i).card = d) (hRd : (col0Rows M₀ i).card = d)
      {F₀ F' : CNM d},
      (∀ a b : Fin d,
        (a, b) ∈ F₀.vertices ↔
          (((col0Rows M₀ i).orderIsoOfFin hRd a).1,
            ((col0Cols M₀ i).orderIsoOfFin hCd b).1) ∈ M₀.vertices) →
      Relation.ReflTransGen CNM.IsInnerSwap F₀ F' →
      ∃ M : CNM n, Relation.ReflTransGen CNM.IsInnerSwap M₀ M ∧
        (∀ p : Fin n × Fin n,
          p.1 ∉ col0Rows M₀ i ∨ p.2 ∉ col0Cols M₀ i → (p ∈ M.vertices ↔ p ∈ M₀.vertices)) ∧
        ∀ a b : Fin d,
          (((col0Rows M₀ i).orderIsoOfFin hRd a).1,
            ((col0Cols M₀ i).orderIsoOfFin hCd b).1) ∈ M.vertices ↔
            (a, b) ∈ F'.vertices from
    this (col0Cols M₀ i).card rfl hcard
      (fun a b ↦ mem_flattenCol0Block_iff M₀ hi a b) h
  rintro d hCd rfl F₀ F' hF₀ h'
  have hsub : flattenSubBlock M₀ hCd.symm (col0SubBlock_of_mem_col0Ints M₀ hi) = F₀ := by
    ext ⟨a, b⟩
    exact (mem_flattenSubBlock_iff M₀ hCd.symm (col0SubBlock_of_mem_col0Ints M₀ hi) a b).trans
      (hF₀ a b).symm
  obtain ⟨M, hpath, hagree, _, hmatch⟩ :=
    lift_reflTransGen_innerSwap_col0SubBlock M₀ hCd.symm (col0SubBlock_of_mem_col0Ints M₀ hi)
      (hsub.symm ▸ h')
  exact ⟨M, hpath, hagree, hmatch⟩

end CNM

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Fittouhi, Anthony Joseph, "The
   composition tableau and reconstruction of the canonical Weierstrass section for parabolic
   adjoint action in type A", arXiv:2211.06851, https://arxiv.org/abs/2211.06851, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_06851.LinesAndTableau

/-!
# Prefix Diagrams, Stabilisation, and Column Staircases

Formalizes prefix restriction of composition diagrams and line families, column replacement and
the composition map $t \mapsto r_t$, stabilisation of lines entering $C_k(s)$, and core definitions
for right-extremal columns, boxes, and column staircases.

## Main declarations

- **Prefix diagrams & Lemma 5.2**: `prefixComp`, `prefixBox`, `compTableauInf_prefixComp`,
  `starLine_prefixComp_iff`, `oneLine_prefixComp_iff`, `dropLastComp`, `lines_dropLast_partition`.
- **Replacement & `compMap`**: `replaceLastColComp`, `replaceLastColBox`,
  `replaceLastColComp_prefixBox`, `compMap`, `compMap_eq_none_of_prefixMaxHeight_lt`,
  `compMap_isSome_of_lt_prefixMaxHeight`, `compMap_injective`, `oneLine_replaceLastColComp_of_tall`.
- **Stabilisation & $\ell(\mathscr{D}^k, C_k)$**: `stabilisation_above_lowest_row`,
  `lowest_row_lines_mem_heightSet`, `lowest_row_lines_not_mem_heightSet`,
  `lowest_row_no_other_lines`, `ell_lastCol_summary`.
- **Right-extremal & staircases**: `rightMaxHeightAfter`, `IsRightExtremalCol`,
  `IsRightExtremalBox`, `IsColumnStaircase`, `staircaseLeftCol`, `staircaseLeftBox`,
  `IsRightExtremalStaircase`, `IsMaximalStaircaseCol`,
  `existsUnique_columnStaircase_of_hasLeftNeighbour`, `isMaximalStaircaseCol_iff_hasLeftNeighbour`.
- **Witnesses**: `example121_stabilisation_and_staircase_witnesses`,
  `example21_stabilisation_and_staircase_witnesses`.

## Source correspondence (`main.tex`, `arXiv:2211.06851`)

- §§2.3–2.4 (L240–264), §5.2 (L721–739): prefix diagrams, Lemma 5.2, column replacement, `compMap`.
- §§3.1–3.2, §3.5.1 (L267–310, L355): `rightMaxHeightAfter`, `IsRightExtremalCol`,
  `IsRightExtremalBox`, `IsColumnStaircase`, `staircaseLeftCol`, `staircaseLeftBox`,
  `IsRightExtremalStaircase`.
- §§5.3–5.4 (L745–839): `stabilisation_above_lowest_row`, Lemma 5.3.2(i)–(iii),
  `ell_lastCol_summary` (§5.4(i)–(iii)).

## Source notes

- §5.3.2 (L764) and §5.6.2 (L919) use §2.1 (L224), where larger row index is "down": left
  up-going means `rowOf a ≤ rowOf b`, and down-going by at most one row means
  `rowOf a ≤ rowOf b + 1`. In §5.3.2(ii) (L780), $r_t$ may be zero (`none`) when
  $t > |\mathscr{D}^k|$.
-/

@[expose] public section

namespace Papers.arxiv_2211_06851

/-! ### Section 1: Prefix Diagrams and Prefix Invariance -/

section PrefixDiagrams
variable {n : ℕ}

private lemma blocksFun_eq_of_blocks_take {n₁ n₂ : ℕ} (c₁ : Composition n₁) (c₂ : Composition n₂)
    {m : ℕ} (hm₁ : c₁.length = m) (hm₂ : m ≤ c₂.length) (hblk : c₁.blocks = c₂.blocks.take m)
    (i : Fin c₁.length) :
    c₁.blocksFun i = c₂.blocksFun ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt hm₁) hm₂⟩ :=
  (Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hblk] :
    some (c₁.blocks[i.val]'i.isLt) =
      some ((c₂.blocks.take m)[i.val]'(by rw [← hblk]; exact i.isLt)))).trans List.getElem_take

private lemma compTableauInf_of_blocks_take {n₁ n₂ : ℕ} (c₁ : Composition n₁) (c₂ : Composition n₂)
    {m : ℕ} (hm₁ : c₁.length = m) (hm₂ : m ≤ c₂.length) (hblk : c₁.blocks = c₂.blocks.take m)
    (f : Fin n₁ → Fin n₂) (hf : ∀ x : Fin n₁, (f x).val = x.val) :
    (∀ (i : Fin c₁.length) (r : Fin (c₁.blocksFun i)), f (c₁.embedding i r) =
      c₂.embedding ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt hm₁) hm₂⟩
        ⟨r.val, by rw [← blocksFun_eq_of_blocks_take c₁ c₂ hm₁ hm₂ hblk i]; exact r.isLt⟩) ∧
    (∀ (i : Fin c₁.length) (r : ℕ), (boxAt c₁ i r).map f =
      boxAt c₂ ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt hm₁) hm₂⟩ r) ∧
    (∀ i : Fin c₁.length, HasLeftNeighbour c₁ i ↔
      HasLeftNeighbour c₂ ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt hm₁) hm₂⟩) ∧
    (∀ (j : Fin c₁.length) (r : ℕ), (compTableauInf c₁ j r).map f =
      compTableauInf c₂ ⟨j.val, lt_of_lt_of_le (lt_of_lt_of_eq j.isLt hm₁) hm₂⟩ r) := by
  have hemb : ∀ (i : Fin c₁.length) r, f (c₁.embedding i r) =
      c₂.embedding ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt hm₁) hm₂⟩
        ⟨r.val, by rw [← blocksFun_eq_of_blocks_take c₁ c₂ hm₁ hm₂ hblk i]; exact r.isLt⟩ :=
    fun i r ↦ Fin.ext (by
      rw [hf, Composition.coe_embedding, Composition.coe_embedding]
      simp only [Composition.sizeUpTo, hblk, List.take_take,
        Nat.min_eq_left (le_of_lt (lt_of_lt_of_eq i.isLt hm₁))])
  have hbox : ∀ (i : Fin c₁.length) r, (boxAt c₁ i r).map f =
      boxAt c₂ ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt hm₁) hm₂⟩ r := fun i r ↦ by
    have hb := blocksFun_eq_of_blocks_take c₁ c₂ hm₁ hm₂ hblk i
    by_cases hr : r < c₁.blocksFun i
    · rw [boxAt_of_lt _ i hr, Option.map_some, boxAt_of_lt _ _ (hb ▸ hr), hemb]
    · rw [boxAt_of_ge _ i (not_lt.mp hr), Option.map_none, boxAt_of_ge _ _ (hb ▸ not_lt.mp hr)]
  have hln : ∀ i : Fin c₁.length, HasLeftNeighbour c₁ i ↔
      HasLeftNeighbour c₂ ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt hm₁) hm₂⟩ := fun i ↦ by
    simp only [hasLeftNeighbour_iff]; have hi := lt_of_lt_of_eq i.isLt hm₁
    refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k.val, lt_of_lt_of_le (lt_of_lt_of_eq k.isLt hm₁) hm₂⟩, hk, by
      rw [← blocksFun_eq_of_blocks_take c₁ c₂ hm₁ hm₂ hblk k, h,
        blocksFun_eq_of_blocks_take c₁ c₂ hm₁ hm₂ hblk i]⟩, fun ⟨k, hk, h⟩ ↦ ?_⟩
    have hlt : k.val < c₁.length := by rw [hm₁]; have : k.val < i.val := hk; omega
    exact ⟨⟨k.val, hlt⟩, hk, by rw [blocksFun_eq_of_blocks_take c₁ c₂ hm₁ hm₂ hblk ⟨k.val, hlt⟩,
      blocksFun_eq_of_blocks_take c₁ c₂ hm₁ hm₂ hblk i]; exact h⟩
  refine ⟨hemb, hbox, hln, fun ⟨k, hk⟩ r ↦ ?_⟩; induction k generalizing r with
  | zero => rw [compTableauInf_zero_col, compTableauInf_zero_col, hbox]
  | succ k ih =>
    have ih' := fun r' ↦ ih r' (Nat.lt_of_succ_lt hk)
    rw [compTableauInf_succ_col c₁ hk r,
      compTableauInf_succ_col c₂ (lt_of_lt_of_le (lt_of_lt_of_eq hk hm₁) hm₂) r,
      blocksFun_eq_of_blocks_take c₁ c₂ hm₁ hm₂ hblk ⟨k + 1, hk⟩]
    simp only [hln ⟨k + 1, hk⟩]; split_ifs; exacts [hbox ⟨k + 1, hk⟩ r, ih' _, ih' _, ih' r]

/-- The prefix composition obtained by keeping the first `m` columns of `c`. -/
def prefixComp (c : Composition n) (m : ℕ) (_hm : m ≤ c.length) : Composition (c.sizeUpTo m) where
  blocks := c.blocks.take m
  blocks_pos h := c.blocks_pos (List.mem_of_mem_take h)
  blocks_sum := rfl

@[simp] lemma prefixComp_blocks (c : Composition n) (m : ℕ) (hm : m ≤ c.length) :
    (prefixComp c m hm).blocks = c.blocks.take m := rfl
@[simp] lemma prefixComp_length (c : Composition n) (m : ℕ) (hm : m ≤ c.length) :
    (prefixComp c m hm).length = m := List.length_take.trans (Nat.min_eq_left hm)
@[simp] lemma prefixComp_blocksFun (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (i : Fin (prefixComp c m hm).length) : (prefixComp c m hm).blocksFun i = c.blocksFun
      ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt (prefixComp_length c m hm)) hm⟩ :=
  List.getElem_take

/-- Inclusion of boxes from the prefix diagram of `m` columns into `Fin n`. -/
def prefixBox (c : Composition n) (m : ℕ) (_hm : m ≤ c.length) (x : Fin (c.sizeUpTo m)) : Fin n :=
  ⟨x.val, lt_of_lt_of_le x.isLt (c.sizeUpTo_le m)⟩

@[simp] lemma prefixBox_val (c : Composition n) (m : ℕ) (hm : m ≤ c.length)
    (x : Fin (c.sizeUpTo m)) : (prefixBox c m hm x).val = x.val := rfl
lemma prefixBox_injective (c : Composition n) (m : ℕ) (hm : m ≤ c.length) :
    Function.Injective (prefixBox c m hm) :=
  fun _ _ h ↦ Fin.ext (by simpa [prefixBox_val] using congrArg Fin.val h)

private lemma prefixBox_eq_embedding (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (x : Fin (c.sizeUpTo m)) : prefixBox c m hm x =
      c.embedding ⟨(colOf (prefixComp c m hm) x).val, lt_of_lt_of_le
        (lt_of_lt_of_eq (colOf (prefixComp c m hm) x).isLt (prefixComp_length c m hm)) hm⟩
        ⟨((prefixComp c m hm).invEmbedding x).val, by
          rw [← prefixComp_blocksFun c hm]; exact ((prefixComp c m hm).invEmbedding x).isLt⟩ := by
  have hx := (compTableauInf_of_blocks_take (prefixComp c m hm) c (prefixComp_length c m hm) hm rfl
    (prefixBox c m hm) (fun _ ↦ rfl)).1 ((prefixComp c m hm).index x)
    ((prefixComp c m hm).invEmbedding x)
  rwa [(prefixComp c m hm).embedding_comp_inv x] at hx

@[simp] lemma colOf_prefixBox (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (x : Fin (c.sizeUpTo m)) : colOf c (prefixBox c m hm x) = ⟨(colOf (prefixComp c m hm) x).val,
      lt_of_lt_of_le (lt_of_lt_of_eq (colOf (prefixComp c m hm) x).isLt
        (prefixComp_length c m hm)) hm⟩ := by rw [prefixBox_eq_embedding, colOf_embedding]
@[simp] lemma rowOf_prefixBox (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (x : Fin (c.sizeUpTo m)) : rowOf c (prefixBox c m hm x) = rowOf (prefixComp c m hm) x := by
  rw [prefixBox_eq_embedding, rowOf_embedding, rowOf_def, Composition.coe_invEmbedding]
lemma colOf_prefixBox_lt (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (x : Fin (c.sizeUpTo m)) : (colOf c (prefixBox c m hm x)).val < m := by
  rw [colOf_prefixBox]
  exact lt_of_lt_of_eq (colOf (prefixComp c m hm) x).isLt (prefixComp_length c m hm)
lemma exists_prefixBox_of_colOf_lt (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    {y : Fin n} (hy : (colOf c y).val < m) : ∃ a : Fin (c.sizeUpTo m), prefixBox c m hm a = y :=
  ⟨⟨y.val, lt_of_lt_of_le (c.lt_sizeUpTo_index_succ y) (c.monotone_sizeUpTo hy)⟩, Fin.ext rfl⟩
lemma boxAt_prefixBox (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (i : Fin (prefixComp c m hm).length) (r : ℕ) :
    (boxAt (prefixComp c m hm) i r).map (prefixBox c m hm) =
      boxAt c ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt (prefixComp_length c m hm)) hm⟩ r :=
  (compTableauInf_of_blocks_take (prefixComp c m hm) c (prefixComp_length c m hm) hm rfl
    (prefixBox c m hm) (fun _ ↦ rfl)).2.1 i r
lemma hasLeftNeighbour_prefixComp_iff (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (i : Fin (prefixComp c m hm).length) : HasLeftNeighbour (prefixComp c m hm) i ↔
      HasLeftNeighbour c
        ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt (prefixComp_length c m hm)) hm⟩ :=
  (compTableauInf_of_blocks_take (prefixComp c m hm) c (prefixComp_length c m hm) hm rfl
    (prefixBox c m hm) (fun _ ↦ rfl)).2.2.1 i
lemma prefixMaxHeight_prefixComp (c : Composition n) {m k : ℕ} (hm : m ≤ c.length) (hk : k < m) :
    prefixMaxHeight (prefixComp c m hm) k = prefixMaxHeight c k := by
  simp only [prefixMaxHeight_def]
  refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
  · rw [prefixComp_blocksFun c hm i]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
  · have hi' := (Finset.mem_filter.mp hi).2
    have hlt : i.val < (prefixComp c m hm).length := by rw [prefixComp_length]; omega
    rw [← prefixComp_blocksFun c hm ⟨i.val, hlt⟩]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
lemma preceqLt_prefixBox_iff (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (a b : Fin (c.sizeUpTo m)) : PreceqLt (prefixComp c m hm) a b ↔
      PreceqLt c (prefixBox c m hm a) (prefixBox c m hm b) := by
  simp only [preceqLt_iff, colOf_prefixBox, rowOf_prefixBox, Fin.lt_def, Fin.ext_iff]

/-- Prefix invariance of $\mathscr{T}(\infty)$ under restriction to the first `m` columns. -/
theorem compTableauInf_prefixComp (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (j : Fin (prefixComp c m hm).length) (r : ℕ) :
    (compTableauInf (prefixComp c m hm) j r).map (prefixBox c m hm) = compTableauInf c
      ⟨j.val, lt_of_lt_of_le (lt_of_lt_of_eq j.isLt (prefixComp_length c m hm)) hm⟩ r :=
  (compTableauInf_of_blocks_take (prefixComp c m hm) c (prefixComp_length c m hm) hm rfl
    (prefixBox c m hm) (fun _ ↦ rfl)).2.2.2 j r

private lemma option_map_eq_some_iff_of_inj {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {o : Option α} {a : α} : o.map f = some (f a) ↔ o = some a := by
  cases o with | none => simp | some x => simp [hf.eq_iff]

/-- Prefix invariance of $\ast$-lines. -/
theorem starLine_prefixComp_iff (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (a b : Fin (c.sizeUpTo m)) :
    starLine (prefixComp c m hm) a b ↔ starLine c (prefixBox c m hm a) (prefixBox c m hm b) := by
  have hinj := prefixBox_injective c m hm
  have hst : ∀ (s : StarIdx (prefixComp c m hm)),
      let s' : StarIdx c := ⟨⟨s.1.val, lt_of_lt_of_le (lt_of_lt_of_eq s.1.isLt
        (prefixComp_length c m hm)) hm⟩, (hasLeftNeighbour_prefixComp_iff c hm s.1).mp s.2⟩
      prefixBox c m hm (starSource (prefixComp c m hm) s) = starSource c s' ∧
      prefixBox c m hm (starTarget (prefixComp c m hm) s) = starTarget c s' := fun s ↦ by
    intro s'; have hpos := starIdxPos c s'
    have ht := congrArg (Option.map (prefixBox c m hm)) (compTableauInf_starTarget _ s)
    have hs := congrArg (Option.map (prefixBox c m hm)) (compTableauInf_prev_starSource _ s)
    rw [compTableauInf_prefixComp, prefixComp_blocksFun,
      show (⟨s.1.val, _⟩ : Fin c.length) = s'.1 from Fin.ext rfl, compTableauInf_starTarget] at ht
    rw [compTableauInf_prefixComp, prefixComp_blocksFun,
      show (⟨s.1.val - 1, _⟩ : Fin c.length) = ⟨s'.1.val - 1, by omega⟩ from Fin.ext rfl,
      show (⟨s.1.val, _⟩ : Fin c.length) = s'.1 from Fin.ext rfl,
      compTableauInf_prev_starSource] at hs
    exact ⟨Option.some.inj hs.symm, Option.some.inj ht.symm⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (starLine_iff _ _ _).mp h with ⟨s, rfl, rfl⟩
    exact ⟨_, (hst s).1.symm, (hst s).2.symm⟩
  · rcases (starLine_iff _ _ _).mp h with ⟨s', ha, hb⟩
    have hp : s'.1.val < (prefixComp c m hm).length := by
      rw [prefixComp_length]; have := colOf_starTarget c s'; rw [hb] at this
      simpa [this] using colOf_prefixBox_lt c hm b
    let s : StarIdx (prefixComp c m hm) :=
      ⟨⟨s'.1.val, hp⟩, (hasLeftNeighbour_prefixComp_iff c hm ⟨s'.1.val, hp⟩).mpr s'.2⟩
    have hs' : (⟨⟨s.1.val, _⟩, _⟩ : StarIdx c) = s' := Subtype.ext (Fin.ext rfl)
    exact ⟨s, hinj (by rw [(hst s).1, hs', ha]), hinj (by rw [(hst s).2, hs', hb])⟩

/-- Prefix invariance of $1$-lines. -/
theorem oneLine_prefixComp_iff (c : Composition n) {m : ℕ} (hm : m ≤ c.length)
    (a b : Fin (c.sizeUpTo m)) :
    oneLine (prefixComp c m hm) a b ↔ oneLine c (prefixBox c m hm a) (prefixBox c m hm b) := by
  rw [oneLine_to_iff_cases, oneLine_to_iff_cases]; have hinj := prefixBox_injective c m hm
  have hcb := colOf_prefixBox c hm b; have hrow := rowOf_prefixBox c hm b
  have hcol : (colOf c (prefixBox c m hm b)).val = (colOf (prefixComp c m hm) b).val :=
    congrArg Fin.val hcb
  have hj : ∀ (hp₁ : 0 < (colOf c (prefixBox c m hm b)).val)
      (hp₂ : 0 < (colOf (prefixComp c m hm) b).val),
      (⟨(colOf c (prefixBox c m hm b)).val - 1, by omega⟩ : Fin c.length) =
        ⟨(⟨(colOf (prefixComp c m hm) b).val - 1, by omega⟩ : Fin (prefixComp c m hm).length).val,
          lt_of_lt_of_le (lt_of_lt_of_eq (by dsimp; omega) (prefixComp_length c m hm)) hm⟩ :=
    fun _ _ ↦ Fin.ext (by dsimp only; rw [hcol])
  refine ⟨fun ⟨hbpos, hc⟩ ↦ ⟨hcol ▸ hbpos, ?_⟩, fun ⟨hbpos, hc⟩ ↦ ⟨hcol ▸ hbpos, ?_⟩⟩
  · rcases hc with ⟨hju, hne⟩ | ⟨s, hjs, hj's, hja⟩
    · exact Or.inl ⟨by rw [hj (hcol ▸ hbpos) hbpos, hrow, ← compTableauInf_prefixComp, hju]; rfl,
        fun hc ↦ hne ((option_map_eq_some_iff_of_inj hinj).mp
          (by rwa [hcb, hrow, ← compTableauInf_prefixComp] at hc))⟩
    · exact Or.inr ⟨prefixBox c m hm s,
        by rw [hj (hcol ▸ hbpos) hbpos, hrow, ← compTableauInf_prefixComp, hjs]; rfl,
        by rw [hcb, hrow, ← compTableauInf_prefixComp, hj's]; rfl,
        by rw [hj (hcol ▸ hbpos) hbpos, hrow, ← compTableauInf_prefixComp, hja]; rfl⟩
  · rcases hc with ⟨hju, hne⟩ | ⟨s', hjs', hj's', hja'⟩
    · rw [hj hbpos (hcol ▸ hbpos), hrow, ← compTableauInf_prefixComp] at hju
      rw [hcb, hrow, ← compTableauInf_prefixComp] at hne
      exact Or.inl ⟨(option_map_eq_some_iff_of_inj hinj).mp hju,
        fun hc ↦ hne (by rw [hc, Option.map_some])⟩
    · rw [hj hbpos (hcol ▸ hbpos), hrow, ← compTableauInf_prefixComp] at hjs' hja'
      rw [hcb, hrow, ← compTableauInf_prefixComp] at hj's'
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hjs'
      exact Or.inr ⟨s, hs, (option_map_eq_some_iff_of_inj hinj).mp hj's',
        (option_map_eq_some_iff_of_inj hinj).mp hja'⟩

/-- The prefix composition obtained by deleting the rightmost column of `c`. -/
def dropLastComp (c : Composition n) (_h : 0 < c.length) :
    Composition (c.sizeUpTo (c.length - 1)) := prefixComp c (c.length - 1) (Nat.sub_le _ _)

lemma dropLastComp_def (c : Composition n) (h : 0 < c.length) :
    dropLastComp c h = prefixComp c (c.length - 1) (Nat.sub_le _ _) := rfl
@[simp] lemma dropLastComp_length (c : Composition n) (h : 0 < c.length) :
    (dropLastComp c h).length = c.length - 1 := prefixComp_length c (c.length - 1) (Nat.sub_le _ _)
@[simp] lemma dropLastComp_blocksFun (c : Composition n) (h : 0 < c.length)
    (i : Fin (dropLastComp c h).length) : (dropLastComp c h).blocksFun i = c.blocksFun ⟨i.val,
      lt_of_lt_of_le (lt_of_lt_of_eq i.isLt (dropLastComp_length c h)) (Nat.sub_le _ _)⟩ :=
  prefixComp_blocksFun c (Nat.sub_le _ _) i

/-- Disjoint partition of $\ast$-lines and $1$-lines of `c` into those inside `dropLastComp c h`
and those joining `dropLastComp c h` to the rightmost column. -/
theorem lines_dropLast_partition (c : Composition n) (h : 0 < c.length) (x y : Fin n) :
    (starLine c x y ↔
      (∃ a b : Fin (c.sizeUpTo (c.length - 1)),
        prefixBox c (c.length - 1) (Nat.sub_le _ _) a = x ∧
        prefixBox c (c.length - 1) (Nat.sub_le _ _) b = y ∧ starLine (dropLastComp c h) a b) ∨
      (starLine c x y ∧ (colOf c y).val = c.length - 1 ∧
        ∃ a : Fin (c.sizeUpTo (c.length - 1)),
          prefixBox c (c.length - 1) (Nat.sub_le _ _) a = x)) ∧
    (oneLine c x y ↔
      (∃ a b : Fin (c.sizeUpTo (c.length - 1)),
        prefixBox c (c.length - 1) (Nat.sub_le _ _) a = x ∧
        prefixBox c (c.length - 1) (Nat.sub_le _ _) b = y ∧ oneLine (dropLastComp c h) a b) ∨
      (oneLine c x y ∧ (colOf c y).val = c.length - 1 ∧
        ∃ a : Fin (c.sizeUpTo (c.length - 1)),
          prefixBox c (c.length - 1) (Nat.sub_le _ _) a = x)) ∧
    ¬ ((∃ b : Fin (c.sizeUpTo (c.length - 1)),
        prefixBox c (c.length - 1) (Nat.sub_le _ _) b = y) ∧ (colOf c y).val = c.length - 1) := by
  have hpart : ∀ (R : ∀ {m : ℕ}, Composition m → Fin m → Fin m → Prop),
      (∀ {a b}, R c (prefixBox c (c.length - 1) (Nat.sub_le _ _) a)
        (prefixBox c (c.length - 1) (Nat.sub_le _ _) b) ↔ R (dropLastComp c h) a b) →
      (∀ {u v}, R c u v → colOf c u < colOf c v) → (R c x y ↔
        (∃ a b : Fin (c.sizeUpTo (c.length - 1)),
          prefixBox c (c.length - 1) (Nat.sub_le _ _) a = x ∧
          prefixBox c (c.length - 1) (Nat.sub_le _ _) b = y ∧ R (dropLastComp c h) a b) ∨
        (R c x y ∧ (colOf c y).val = c.length - 1 ∧ ∃ a : Fin (c.sizeUpTo (c.length - 1)),
          prefixBox c (c.length - 1) (Nat.sub_le _ _) a = x)) := fun R hiff hcol ↦
    ⟨fun hr ↦ by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt (colOf c y).isLt) with hlt | heq
      · obtain ⟨a, rfl⟩ := exists_prefixBox_of_colOf_lt c (Nat.sub_le _ _) (lt_trans (hcol hr) hlt)
        obtain ⟨b, rfl⟩ := exists_prefixBox_of_colOf_lt c (Nat.sub_le _ _) hlt
        exact Or.inl ⟨a, b, rfl, rfl, hiff.mp hr⟩
      · have hx : (colOf c x).val < c.length - 1 := heq ▸ hcol hr
        obtain ⟨a, ha⟩ := exists_prefixBox_of_colOf_lt c (Nat.sub_le _ _) hx
        exact Or.inr ⟨hr, heq, a, ha⟩,
    fun h1 ↦ by rcases h1 with ⟨a, b, rfl, rfl, hr⟩ | ⟨hr, _, _⟩; exacts [hiff.mpr hr, hr]⟩
  exact ⟨hpart (fun d ↦ starLine d) (starLine_prefixComp_iff c _ _ _).symm
      (fun hr ↦ starLine_col_lt hr),
    hpart (fun d ↦ oneLine d) (oneLine_prefixComp_iff c _ _ _).symm (fun hr ↦ oneLine_col_lt hr),
    fun ⟨⟨b, hb⟩, heq⟩ ↦ by have := colOf_prefixBox_lt c (Nat.sub_le _ _) b; rw [hb] at this; omega⟩

end PrefixDiagrams

/-! ### Section 2: Column Replacement, Composition Map, $\mathscr{T}'$, and Stabilisation -/

section ReplacementAndStabilisation
variable {n : ℕ}

/-- The composition obtained by replacing the rightmost column of `c` with height `s`. -/
def replaceLastColComp (c : Composition n) (_h : 0 < c.length) (s : ℕ) (hs : 0 < s) :
    Composition (c.sizeUpTo (c.length - 1) + s) where
  blocks := c.blocks.take (c.length - 1) ++ [s]
  blocks_pos hi := (List.mem_append.mp hi).elim (fun h₁ ↦ c.blocks_pos (List.mem_of_mem_take h₁))
    (fun h₂ ↦ List.mem_singleton.mp h₂ ▸ hs)
  blocks_sum := by simp [Composition.sizeUpTo]

@[simp] lemma replaceLastColComp_blocks (c : Composition n) (h : 0 < c.length) (s : ℕ)
    (hs : 0 < s) : (replaceLastColComp c h s hs).blocks = c.blocks.take (c.length - 1) ++ [s] :=
  rfl
private lemma take_pred_length (c : Composition n) :
    (c.blocks.take (c.length - 1)).length = c.length - 1 :=
  List.length_take.trans (Nat.min_eq_left (Nat.sub_le _ _))
@[simp] lemma replaceLastColComp_length (c : Composition n) (h : 0 < c.length) (s : ℕ)
    (hs : 0 < s) : (replaceLastColComp c h s hs).length = c.length := by
  rw [Composition.length, replaceLastColComp_blocks, List.length_append, take_pred_length,
    List.length_singleton]; omega
@[simp] lemma replaceLastColComp_blocksFun_lt (c : Composition n) (h : 0 < c.length) (s : ℕ)
    (hs : 0 < s) (i : Fin (replaceLastColComp c h s hs).length) (hi : i.val < c.length - 1) :
    (replaceLastColComp c h s hs).blocksFun i =
      c.blocksFun ⟨i.val, lt_trans hi (Nat.sub_lt h zero_lt_one)⟩ := by
  change (c.blocks.take (c.length - 1) ++ [s])[i.val] = c.blocks[i.val]
  rw [List.getElem_append_left (by rw [take_pred_length]; exact hi), List.getElem_take]
@[simp] lemma replaceLastColComp_blocksFun_last (c : Composition n) (h : 0 < c.length) (s : ℕ)
    (hs : 0 < s) : (replaceLastColComp c h s hs).blocksFun
      ⟨c.length - 1, by rw [replaceLastColComp_length]; omega⟩ = s := by
  change (c.blocks.take (c.length - 1) ++ [s])[c.length - 1] = s
  simp [List.getElem_append_right]
lemma replaceLastColComp_sizeUpTo_le (c : Composition n) (h : 0 < c.length) (s : ℕ) (hs : 0 < s)
    {k : ℕ} (hk : k ≤ c.length - 1) : (replaceLastColComp c h s hs).sizeUpTo k = c.sizeUpTo k := by
  dsimp only [Composition.sizeUpTo]
  rw [replaceLastColComp_blocks, List.take_append_of_le_length (by rw [take_pred_length]; exact hk),
    List.take_take, Nat.min_eq_left hk]

/-- Embedding of boxes from `dropLastComp c h` into `replaceLastColComp c h s hs`. -/
def replaceLastColBox (c : Composition n) (_h : 0 < c.length) (s : ℕ)
    (x : Fin (c.sizeUpTo (c.length - 1))) : Fin (c.sizeUpTo (c.length - 1) + s) :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩

@[simp] lemma replaceLastColBox_val (c : Composition n) (h : 0 < c.length) (s : ℕ)
    (x : Fin (c.sizeUpTo (c.length - 1))) : (replaceLastColBox c h s x).val = x.val := rfl
lemma replaceLastColBox_injective (c : Composition n) (h : 0 < c.length) (s : ℕ) :
    Function.Injective (replaceLastColBox c h s) :=
  fun _ _ hx ↦ Fin.ext (by simpa [replaceLastColBox_val] using congrArg Fin.val hx)
lemma replaceLastColComp_prefixBox (c : Composition n) (h : 0 < c.length) (s : ℕ) (hs : 0 < s)
    (x : Fin ((replaceLastColComp c h s hs).sizeUpTo (c.length - 1))) :
    prefixBox (replaceLastColComp c h s hs) (c.length - 1)
        (by rw [replaceLastColComp_length]; exact Nat.sub_le _ _) x = replaceLastColBox c h s
      (Fin.cast (replaceLastColComp_sizeUpTo_le c h s hs (k := c.length - 1) le_rfl) x) :=
  Fin.ext rfl

private lemma dropLastComp_blocks_eq_take (c : Composition n) (h : 0 < c.length) (s : ℕ)
    (hs : 0 < s) :
    (dropLastComp c h).blocks = (replaceLastColComp c h s hs).blocks.take (c.length - 1) := by
  rw [dropLastComp_def, prefixComp_blocks, replaceLastColComp_blocks,
    List.take_append_of_le_length (by rw [take_pred_length]), List.take_take, min_self]

lemma compTableauInf_replaceLastColComp_lt (c : Composition n) (h : 0 < c.length) (s : ℕ)
    (hs : 0 < s) (j : Fin (dropLastComp c h).length) (r : ℕ) :
    (compTableauInf (dropLastComp c h) j r).map (replaceLastColBox c h s) =
      compTableauInf (replaceLastColComp c h s hs) ⟨j.val, by
        have := lt_of_lt_of_eq j.isLt (dropLastComp_length c h)
        rw [replaceLastColComp_length]; omega⟩ r :=
  (compTableauInf_of_blocks_take (dropLastComp c h) (replaceLastColComp c h s hs)
    (dropLastComp_length c h) (by rw [replaceLastColComp_length]; exact Nat.sub_le _ _)
    (dropLastComp_blocks_eq_take c h s hs) (replaceLastColBox c h s) (fun _ ↦ rfl)).2.2.2 j r

lemma hasLeftNeighbour_replaceLastColComp_last_iff (c : Composition n) (h : 0 < c.length)
    (s : ℕ) (hs : 0 < s) : HasLeftNeighbour (replaceLastColComp c h s hs)
      ⟨c.length - 1, by rw [replaceLastColComp_length]; omega⟩ ↔
      s ∈ heightSet (dropLastComp c h) := by
  simp only [hasLeftNeighbour_iff, mem_heightSet_iff, replaceLastColComp_blocksFun_last]
  refine ⟨fun ⟨i, hilt, hblk⟩ ↦ ⟨⟨i.val, by rw [dropLastComp_length]; exact hilt⟩, by
    rw [dropLastComp_blocksFun, ← replaceLastColComp_blocksFun_lt c h s hs i hilt]; exact hblk⟩,
    fun ⟨i, hblk⟩ ↦ ?_⟩
  have hi := lt_of_lt_of_eq i.isLt (dropLastComp_length c h)
  exact ⟨⟨i.val, by rw [replaceLastColComp_length]; omega⟩, hi, by
    rw [replaceLastColComp_blocksFun_lt c h s hs _ hi, ← dropLastComp_blocksFun c h i, hblk]⟩

lemma prefixMaxHeight_dropLastComp_eq (c : Composition n) (h : 1 < c.length) :
    prefixMaxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) (c.length - 2) =
      prefixMaxHeight c (c.length - 2) := prefixMaxHeight_prefixComp c (Nat.sub_le _ _) (by omega)

/-- The composition map `r_{r+1}` of the first `m` columns of `c`. -/
def compMap (c : Composition n) {m : ℕ} (_hm : 0 < m) (hm_le : m ≤ c.length) (r : ℕ) :
    Option (Fin (c.sizeUpTo m)) :=
  compTableauInf (prefixComp c m hm_le) ⟨m - 1, by rw [prefixComp_length]; omega⟩ r

lemma compMap_def (c : Composition n) {m : ℕ} (hm : 0 < m) (hm_le : m ≤ c.length) (r : ℕ) :
    compMap c hm hm_le r =
      compTableauInf (prefixComp c m hm_le) ⟨m - 1, by rw [prefixComp_length]; omega⟩ r := rfl
lemma compMap_prefixBox (c : Composition n) {m : ℕ} (hm : 0 < m) (hm_le : m ≤ c.length) (r : ℕ) :
    (compMap c hm hm_le r).map (prefixBox c m hm_le) = compTableauInf c ⟨m - 1, by omega⟩ r :=
  compTableauInf_prefixComp c hm_le ⟨m - 1, by rw [prefixComp_length]; omega⟩ r
lemma compMap_eq_none_of_prefixMaxHeight_lt (c : Composition n) {m : ℕ} (hm : 0 < m)
    (hm_le : m ≤ c.length) {r : ℕ} (hr : prefixMaxHeight c (m - 1) < r) :
    compMap c hm hm_le r = none := by
  rw [compMap_def]; apply compTableauInf_eq_none_of_prefixMaxHeight_lt
  change prefixMaxHeight (prefixComp c m hm_le) (m - 1) < r
  rwa [prefixMaxHeight_prefixComp c hm_le (by omega)]
lemma compMap_isSome_of_lt_prefixMaxHeight (c : Composition n) {m : ℕ} (hm : 0 < m)
    (hm_le : m ≤ c.length) {r : ℕ} (hr : r < prefixMaxHeight c (m - 1)) :
    (compMap c hm hm_le r).isSome := by
  rw [compMap_def]; apply compTableauInf_isSome_of_lt_prefixMaxHeight
  change r < prefixMaxHeight (prefixComp c m hm_le) (m - 1)
  rwa [prefixMaxHeight_prefixComp c hm_le (by omega)]
lemma compMap_injective (c : Composition n) {m : ℕ} (hm : 0 < m) (hm_le : m ≤ c.length)
    {r₁ r₂ : ℕ} {u : Fin (c.sizeUpTo m)} (h₁ : compMap c hm hm_le r₁ = some u)
    (h₂ : compMap c hm hm_le r₂ = some u) : r₁ = r₂ :=
  compTableauInf_col_injective (prefixComp c m hm_le) ⟨m - 1, by rw [prefixComp_length]; omega⟩
    h₁ h₂
lemma compMap_replaceLastColComp (c : Composition n) (h : 1 < c.length) (s : ℕ) (hs : 0 < s)
    (r : ℕ) : (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r).map
        (replaceLastColBox c (Nat.lt_trans zero_lt_one h) s) =
      compTableauInf (replaceLastColComp c (Nat.lt_trans zero_lt_one h) s hs)
        ⟨c.length - 2, by rw [replaceLastColComp_length]; omega⟩ r :=
  compTableauInf_replaceLastColComp_lt c (Nat.lt_trans zero_lt_one h) s hs
    ⟨c.length - 2, by rw [dropLastComp_length]; omega⟩ r

private lemma mem_heightSet_dropLast_le (c : Composition n) (h : 1 < c.length) {m : ℕ}
    (hm : m ∈ heightSet (dropLastComp c (Nat.lt_trans zero_lt_one h))) :
    m ≤ prefixMaxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) (c.length - 2) := by
  obtain ⟨j, hj⟩ := (mem_heightSet_iff _ _).mp hm
  have hj_le : j.val ≤ c.length - 2 := by
    have := lt_of_lt_of_eq j.isLt (dropLastComp_length c (Nat.lt_trans zero_lt_one h)); omega
  exact hj ▸ blocksFun_le_prefixMaxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) hj_le

private lemma hasLeftNeighbour_last_iff_mem_heightSet (c : Composition n) (h : 0 < c.length) :
    HasLeftNeighbour c ⟨c.length - 1, Nat.sub_lt h zero_lt_one⟩ ↔
      c.blocksFun ⟨c.length - 1, Nat.sub_lt h zero_lt_one⟩ ∈ heightSet (dropLastComp c h) := by
  simp only [hasLeftNeighbour_iff, mem_heightSet_iff]
  refine ⟨fun ⟨i, hilt, hblk⟩ ↦ ⟨⟨i.val, by rw [dropLastComp_length]; exact hilt⟩, by
    rw [dropLastComp_blocksFun]; exact hblk⟩, fun ⟨i, hblk⟩ ↦ ?_⟩
  have hi := lt_of_lt_of_eq i.isLt (dropLastComp_length c h)
  exact ⟨⟨i.val, by omega⟩, hi, by rw [← dropLastComp_blocksFun c h i, hblk]⟩

private lemma starLine_last_iff (c : Composition n) (h : 1 < c.length) (a b : Fin n)
    (hb : colOf c b = ⟨c.length - 1, by omega⟩) :
    starLine c a b ↔ HasLeftNeighbour c ⟨c.length - 1, by omega⟩ ∧
      rowOf c b + 1 = c.blocksFun ⟨c.length - 1, by omega⟩ ∧
      compTableauInf c ⟨c.length - 2, by omega⟩ (rowOf c b) = some a := by
  have hpos := c.one_le_blocksFun ⟨c.length - 1, by omega⟩
  refine ⟨fun hs ↦ ?_, fun ⟨hln, hr, ha⟩ ↦ ?_⟩
  · rcases (starLine_iff c a b).mp hs with ⟨s, rfl, htb⟩
    have hs_eq : s.1 = ⟨c.length - 1, by omega⟩ := by rw [← colOf_starTarget c s, htb, hb]
    have hsrc := compTableauInf_prev_starSource c s; have := starIdxPos c s
    have hprev : (⟨s.1.val - 1, by omega⟩ : Fin c.length) = ⟨c.length - 2, by omega⟩ :=
      Fin.ext (by dsimp only; rw [hs_eq]; rfl)
    have hrow : rowOf c b + 1 = c.blocksFun ⟨c.length - 1, by omega⟩ := by
      have := rowOf_starTarget c s; rw [htb, hs_eq] at this; omega
    rw [hprev, hs_eq, show c.blocksFun ⟨c.length - 1, by omega⟩ - 1 = rowOf c b by omega] at hsrc
    exact ⟨hs_eq ▸ s.2, hrow, hsrc⟩
  · let s : StarIdx c := ⟨⟨c.length - 1, by omega⟩, hln⟩
    have hsrc := compTableauInf_prev_starSource c s; have := starIdxPos c s
    have hprev : (⟨s.1.val - 1, by omega⟩ : Fin c.length) = ⟨c.length - 2, by omega⟩ :=
      Fin.ext (by change c.length - 1 - 1 = c.length - 2; omega)
    rw [hprev, show s.1 = ⟨c.length - 1, by omega⟩ from rfl,
      show c.blocksFun ⟨c.length - 1, by omega⟩ - 1 = rowOf c b by omega] at hsrc
    exact ⟨s, Option.some.inj (hsrc.symm.trans ha), eq_of_colOf_eq_of_rowOf_eq c
      (by rw [colOf_starTarget, hb]) (by rw [rowOf_starTarget]; dsimp [s]; omega)⟩

private lemma oneLine_last_col_cases (c : Composition n) (h : 1 < c.length) (a b : Fin n)
    (hb : colOf c b = ⟨c.length - 1, by omega⟩) :
    (rowOf c b + 1 < c.blocksFun ⟨c.length - 1, by omega⟩ →
      (oneLine c a b ↔ compTableauInf c ⟨c.length - 2, by omega⟩ (rowOf c b) = some a)) ∧
    (rowOf c b + 1 = c.blocksFun ⟨c.length - 1, by omega⟩ →
      ¬ HasLeftNeighbour c ⟨c.length - 1, by omega⟩ →
      (oneLine c a b ↔ compTableauInf c ⟨c.length - 2, by omega⟩ (rowOf c b) = some a)) ∧
    (rowOf c b + 1 = c.blocksFun ⟨c.length - 1, by omega⟩ →
      HasLeftNeighbour c ⟨c.length - 1, by omega⟩ →
      (oneLine c a b ↔ compTableauInf c ⟨c.length - 2, by omega⟩ (rowOf c b + 1) = some a)) := by
  have hb_val : (colOf c b).val = c.length - 1 := congrArg Fin.val hb
  have hbpos : 0 < (colOf c b).val := by omega
  have hprev : (⟨(colOf c b).val - 1, by omega⟩ : Fin c.length) = ⟨c.length - 2, by omega⟩ :=
    Fin.ext (by change (colOf c b).val - 1 = c.length - 2; omega)
  have hcb : colOf c b = ⟨c.length - 2 + 1, by omega⟩ :=
    hb.trans (Fin.ext (by change c.length - 1 = c.length - 2 + 1; omega))
  have hblk : c.blocksFun ⟨c.length - 2 + 1, by omega⟩ = c.blocksFun ⟨c.length - 1, by omega⟩ :=
    congrArg c.blocksFun (Fin.ext (by change c.length - 2 + 1 = c.length - 1; omega))
  have hne_iff : (∀ s', compTableauInf c ⟨c.length - 2, by omega⟩ (rowOf c b) = some s' →
      compTableauInf c (colOf c b) (rowOf c b + 1) ≠ some s') →
      (oneLine c a b ↔ compTableauInf c ⟨c.length - 2, by omega⟩ (rowOf c b) = some a) :=
    fun hne ↦ by
      rw [oneLine_to_iff_cases]
      refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun ha ↦ ⟨hbpos, Or.inl ⟨hprev ▸ ha, hne a ha⟩⟩⟩
      rcases hc with ⟨h1, _⟩ | ⟨s', hs', hs'', _⟩
      exacts [by rwa [hprev] at h1, absurd hs'' (hne s' (hprev ▸ hs'))]
  refine ⟨fun hlt ↦ hne_iff fun s' hs' hc ↦ ?_, fun heq hnln ↦ hne_iff fun s' hs' hc ↦ ?_,
    fun heq hln ↦ ?_⟩
  · rw [hb, compTableauInf_subtableau c ⟨c.length - 1, by omega⟩ hlt, boxAt_of_lt _ _ hlt] at hc
    have h1 : (colOf c s').val ≤ c.length - 2 := (compTableauInf_mem_implies_colOf_le c hs').1
    have h2 := congrArg (fun x ↦ (colOf c x).val) (Option.some.inj hc)
    rw [colOf_embedding] at h2; change c.length - 1 = (colOf c s').val at h2; omega
  · have hnln' : ¬ HasLeftNeighbour c ⟨c.length - 2 + 1, by omega⟩ := fun hx ↦ hnln (hb ▸ hcb ▸ hx)
    rw [hcb, heq, ← hblk, compTableauInf_succ_col] at hc
    simp only [lt_irrefl, hnln', ↓reduceIte, hblk, ← heq] at hc
    have := compTableauInf_col_injective c ⟨c.length - 2, by omega⟩ hs' hc; omega
  · have hpos := c.one_le_blocksFun ⟨c.length - 1, by omega⟩; rw [oneLine_to_iff_cases]
    have hln' : HasLeftNeighbour c ⟨c.length - 2 + 1, by omega⟩ := hcb ▸ hb ▸ hln
    have hlast_succ : compTableauInf c (colOf c b) (rowOf c b + 1) =
        compTableauInf c ⟨c.length - 2, by omega⟩ (rowOf c b) := by
      rw [hcb, heq, ← hblk, compTableauInf_succ_col]; simp only [lt_irrefl, hln', ↓reduceIte, hblk]
      exact congrArg (compTableauInf c ⟨c.length - 2, by omega⟩) (by omega)
    have his : (compTableauInf c ⟨c.length - 2, by omega⟩ (rowOf c b)).isSome := by
      obtain ⟨i, hilt, hbi⟩ := hln
      have hle := hbi ▸ blocksFun_le_prefixMaxHeight c (j := c.length - 2)
        (by have : i.val < c.length - 1 := hilt; omega)
      exact compTableauInf_isSome_of_lt_prefixMaxHeight c ⟨c.length - 2, by omega⟩
        (by dsimp only; omega)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp his
    refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun ha ↦ ⟨hbpos, Or.inr ⟨u, hprev ▸ hu, hlast_succ ▸ hu, hprev ▸ ha⟩⟩⟩
    rcases hc with ⟨h1, hne⟩ | ⟨_, _, _, ha⟩
    · rw [hprev] at h1; rw [hlast_succ] at hne; exact absurd h1 hne
    · rwa [hprev] at ha

private lemma last_col_uniq_up (c : Composition n) {j : Fin c.length} {b x : Fin n} {k : ℕ}
    (hk : k ≤ rowOf c b) (hx : compTableauInf c j k = some x)
    (hone : ∀ a, oneLine c a b ↔ compTableauInf c j k = some a) :
    (∃! a, oneLine c a b) ∧ oneLine c x b ∧ IsLeftUpGoing c b x :=
  have ha : oneLine c x b := (hone x).mpr hx
  ⟨⟨x, ha, fun _ hy ↦ oneLine_inj_left c hy ha⟩, ha, oneLine_col_lt ha,
    le_trans (compTableauInf_mem_implies_colOf_le c hx).2 hk⟩

private lemma replaceLastColComp_last_lines_iff (c : Composition n) (h : 1 < c.length) (s : ℕ)
    (hs : 0 < s) {r : ℕ} (hr : r < s) (a : Fin (c.sizeUpTo (c.length - 1) + s)) :
    let h0 := Nat.lt_trans zero_lt_one h; let c' := replaceLastColComp c h0 s hs
    let last : Fin c'.length := ⟨c.length - 1, by rw [replaceLastColComp_length]; omega⟩
    let b := c'.embedding last ⟨r, by rw [replaceLastColComp_blocksFun_last]; exact hr⟩
    (starLine c' a b ↔ s ∈ heightSet (dropLastComp c h0) ∧ r + 1 = s ∧
      (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r).map
        (replaceLastColBox c h0 s) = some a) ∧
    (r + 1 < s → (oneLine c' a b ↔
      (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r).map
        (replaceLastColBox c h0 s) = some a)) ∧
    (r + 1 = s → s ∈ heightSet (dropLastComp c h0) → (oneLine c' a b ↔
      (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) s).map
        (replaceLastColBox c h0 s) = some a)) ∧
    (r + 1 = s → s ∉ heightSet (dropLastComp c h0) → (oneLine c' a b ↔
      (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r).map
        (replaceLastColBox c h0 s) = some a)) := by
  intro h0 c' last b; have hlen' : 1 < c'.length := by rw [replaceLastColComp_length]; exact h
  have hlast' : last = ⟨c'.length - 1, by omega⟩ :=
    Fin.ext (by dsimp [last]; rw [replaceLastColComp_length])
  have hcol : colOf c' b = ⟨c'.length - 1, by omega⟩ := (colOf_embedding c' last _).trans hlast'
  have hrow : rowOf c' b = r := rowOf_embedding c' last _
  have hblk_last : c'.blocksFun ⟨c'.length - 1, by omega⟩ = s := by
    rw [← hlast', replaceLastColComp_blocksFun_last]
  have hprev : (⟨c'.length - 2, by omega⟩ : Fin c'.length) =
      ⟨c.length - 2, by rw [replaceLastColComp_length]; omega⟩ :=
    Fin.ext (by change c'.length - 2 = c.length - 2; rw [replaceLastColComp_length])
  have hcases := oneLine_last_col_cases c' hlen' a b hcol
  refine ⟨?_, fun hlt ↦ ?_, fun heq hmem ↦ ?_, fun heq hnot ↦ ?_⟩
  · rw [starLine_last_iff c' hlen' a b hcol, hrow, hblk_last, ← hlast',
      hasLeftNeighbour_replaceLastColComp_last_iff, hprev, compMap_replaceLastColComp c h s hs r]
  · have h1 := hcases.1 (by rw [hrow, hblk_last]; exact hlt)
    rwa [hrow, hprev, ← compMap_replaceLastColComp c h s hs r] at h1
  · have hln := (hasLeftNeighbour_replaceLastColComp_last_iff c h0 s hs).mpr hmem
    have h1 := hcases.2.2 (by rw [hrow, hblk_last]; exact heq) (hlast' ▸ hln)
    rwa [hrow, heq, hprev, ← compMap_replaceLastColComp c h s hs s] at h1
  · have hnln := (hasLeftNeighbour_replaceLastColComp_last_iff c h0 s hs).not.mpr hnot
    have h1 := hcases.2.1 (by rw [hrow, hblk_last]; exact heq) (hlast' ▸ hnln)
    rwa [hrow, hprev, ← compMap_replaceLastColComp c h s hs r] at h1

/-- Tall last column characterisation: when `s > |\mathscr{D}^k|`, no $\ast$-lines enter the
last column and every left-going $1$-line to row `r` comes uniquely from `compMap` at `r`. -/
theorem oneLine_replaceLastColComp_of_tall (c : Composition n) (h : 1 < c.length) (s : ℕ)
    (hs : 0 < s)
    (htall : prefixMaxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) (c.length - 2) < s) :
    let h0 := Nat.lt_trans zero_lt_one h; let c' := replaceLastColComp c h0 s hs
    let last : Fin c'.length := ⟨c.length - 1, by rw [replaceLastColComp_length]; omega⟩
    (∀ a b, colOf c' b = last → ¬ starLine c' a b) ∧
    (∀ a r (hr : r < s),
      let b := c'.embedding last ⟨r, by rw [replaceLastColComp_blocksFun_last]; exact hr⟩
      oneLine c' a b ↔ (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r).map
        (replaceLastColBox c h0 s) = some a) ∧
    (∀ r (hr : r < s), (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r).isSome →
        let b := c'.embedding last ⟨r, by rw [replaceLastColComp_blocksFun_last]; exact hr⟩
        (∃! a, oneLine c' a b) ∧ ∀ a, oneLine c' a b → IsLeftUpGoing c' b a) := by
  intro h0 c' last
  have hnot_mem : s ∉ heightSet (dropLastComp c h0) :=
    fun hm ↦ by have := mem_heightSet_dropLast_le c h hm; omega
  have hone : ∀ a r (hr : r < s),
      let b := c'.embedding last ⟨r, by rw [replaceLastColComp_blocksFun_last]; exact hr⟩
      oneLine c' a b ↔ (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r).map
        (replaceLastColBox c h0 s) = some a := fun a r hr ↦ by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr) with hlt | heq
    exacts [(replaceLastColComp_last_lines_iff c h s hs hr a).2.1 hlt,
      (replaceLastColComp_last_lines_iff c h s hs hr a).2.2.2 heq hnot_mem]
  refine ⟨fun a b hb hs' ↦ ?_, hone, fun r hr hsome ↦ ?_⟩
  · have hr_lt : rowOf c' b < s := by
      have := rowOf_lt_blocksFun c' b; rwa [hb, replaceLastColComp_blocksFun_last] at this
    let ridx : Fin (c'.blocksFun last) := ⟨rowOf c' b, by
      rw [replaceLastColComp_blocksFun_last]; exact hr_lt⟩
    have hb_eq : b = c'.embedding last ridx := eq_of_colOf_eq_of_rowOf_eq c'
      (hb.trans (colOf_embedding c' last ridx).symm) (rowOf_embedding c' last ridx).symm
    exact hnot_mem ((replaceLastColComp_last_lines_iff c h s hs hr_lt a).1.mp (hb_eq ▸ hs')).1
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
    have hr := last_col_uniq_up c' (le_of_eq (rowOf_embedding c' last _).symm)
      (by rw [← compMap_replaceLastColComp c h s hs r, hu]; rfl)
      (fun a ↦ (hone a r hr).trans (by rw [compMap_replaceLastColComp c h s hs r]))
    exact ⟨hr.1, fun x hx ↦ (oneLine_inj_left c' hx hr.2.1).symm ▸ hr.2.2⟩

/-- Stabilisation above the lowest row (`§5.3.1`). -/
theorem stabilisation_above_lowest_row (c : Composition n) (h : 1 < c.length) (s : ℕ)
    (hs : 0 < s) {r : ℕ} (hr : r + 1 < s) :
    let h0 := Nat.lt_trans zero_lt_one h; let c' := replaceLastColComp c h0 s hs
    let last : Fin c'.length := ⟨c.length - 1, by rw [replaceLastColComp_length]; omega⟩
    let b := c'.embedding last ⟨r, by rw [replaceLastColComp_blocksFun_last]; omega⟩
    (∀ a, ¬ starLine c' a b) ∧
    (∀ a, oneLine c' a b ↔ (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r).map
      (replaceLastColBox c h0 s) = some a) ∧
    (∀ u, compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r = some u →
      (∃! a, oneLine c' a b) ∧ oneLine c' (replaceLastColBox c h0 s u) b ∧
      IsLeftUpGoing c' b (replaceLastColBox c h0 s u)) := by
  intro h0 c' last b; have hr_lt : r < s := Nat.lt_trans (Nat.lt_succ_self r) hr
  have hone := fun a ↦ (replaceLastColComp_last_lines_iff c h s hs hr_lt a).2.1 hr
  refine ⟨fun a hs' ↦ by
      have := ((replaceLastColComp_last_lines_iff c h s hs hr_lt a).1.mp hs').2.1; omega,
    hone, fun u hu ↦ last_col_uniq_up c' (le_of_eq (rowOf_embedding c' last _).symm)
      (by rw [← compMap_replaceLastColComp c h s hs r, hu]; rfl)
      (fun a ↦ (hone a).trans (by rw [compMap_replaceLastColComp c h s hs r]))⟩

/-- Lowest row when $s \in [\mathscr{D}^k]$ (Lemma 5.3.2(i)). -/
theorem lowest_row_lines_mem_heightSet (c : Composition n) (h : 1 < c.length) (s : ℕ)
    (hs : 0 < s) (hmem : s ∈ heightSet (dropLastComp c (Nat.lt_trans zero_lt_one h))) :
    let h0 := Nat.lt_trans zero_lt_one h; let c' := replaceLastColComp c h0 s hs
    let last : Fin c'.length := ⟨c.length - 1, by rw [replaceLastColComp_length]; omega⟩
    let b := c'.embedding last ⟨s - 1, by rw [replaceLastColComp_blocksFun_last]; omega⟩
    (∃ u, compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) (s - 1) = some u ∧
      (∃! a, starLine c' a b) ∧ starLine c' (replaceLastColBox c h0 s u) b ∧
      IsLeftUpGoing c' b (replaceLastColBox c h0 s u)) ∧
    (∀ a, oneLine c' a b ↔ (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) s).map
      (replaceLastColBox c h0 s) = some a) ∧
    (∀ v, compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) s = some v →
      (∃! a, oneLine c' a b) ∧ oneLine c' (replaceLastColBox c h0 s v) b ∧
      colOf c' (replaceLastColBox c h0 s v) < colOf c' b ∧
      rowOf c' (replaceLastColBox c h0 s v) ≤ rowOf c' b + 1) := by
  intro h0 c' last b
  have hlt_pm : s - 1 < prefixMaxHeight c (c.length - 2) := by
    have := mem_heightSet_dropLast_le c h hmem; rw [prefixMaxHeight_dropLastComp_eq c h] at this
    omega
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
    (compMap_isSome_of_lt_prefixMaxHeight c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) hlt_pm)
  have hstar_au : starLine c' (replaceLastColBox c h0 s u) b :=
    (replaceLastColComp_last_lines_iff c h s hs (Nat.sub_lt hs zero_lt_one) _).1.mpr
      ⟨hmem, Nat.sub_add_cancel hs, by rw [hu]; rfl⟩
  have hone := fun a ↦ (replaceLastColComp_last_lines_iff c h s hs
    (Nat.sub_lt hs zero_lt_one) a).2.2.1 (Nat.sub_add_cancel hs) hmem
  refine ⟨⟨u, hu, ⟨_, hstar_au, fun _ hx ↦ starLine_injective_source c' hx hstar_au⟩,
      hstar_au, starLine_isLeftUpGoing hstar_au⟩, hone, fun v hv ↦ ?_⟩
  have ha1 : oneLine c' (replaceLastColBox c h0 s v) b := (hone _).mpr (by rw [hv]; rfl)
  have htab := (hone _).mp ha1; rw [compMap_replaceLastColComp c h s hs s] at htab
  have hle_row := (compTableauInf_mem_implies_colOf_le c' htab).2
  have hrow_b : rowOf c' b = s - 1 := rowOf_embedding c' last _
  exact ⟨⟨_, ha1, fun _ hx ↦ oneLine_inj_left c' hx ha1⟩, ha1, oneLine_col_lt ha1, by omega⟩

/-- Lowest row when $s \notin [\mathscr{D}^k]$ (Lemma 5.3.2(ii)). -/
theorem lowest_row_lines_not_mem_heightSet (c : Composition n) (h : 1 < c.length) (s : ℕ)
    (hs : 0 < s) (hnot : s ∉ heightSet (dropLastComp c (Nat.lt_trans zero_lt_one h))) :
    let h0 := Nat.lt_trans zero_lt_one h; let c' := replaceLastColComp c h0 s hs
    let last : Fin c'.length := ⟨c.length - 1, by rw [replaceLastColComp_length]; omega⟩
    let b := c'.embedding last ⟨s - 1, by rw [replaceLastColComp_blocksFun_last]; omega⟩
    (∀ a, ¬ starLine c' a b) ∧
    (∀ a, oneLine c' a b ↔ (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) (s - 1)).map
      (replaceLastColBox c h0 s) = some a) ∧
    (∀ u, compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) (s - 1) = some u →
      (∃! a, oneLine c' a b) ∧ oneLine c' (replaceLastColBox c h0 s u) b ∧
      IsLeftUpGoing c' b (replaceLastColBox c h0 s u)) := by
  intro h0 c' last b; have hlt := Nat.sub_lt hs zero_lt_one
  have hone := fun a ↦ (replaceLastColComp_last_lines_iff c h s hs hlt a).2.2.2
    (Nat.sub_add_cancel hs) hnot
  refine ⟨fun a hs' ↦ hnot ((replaceLastColComp_last_lines_iff c h s hs hlt a).1.mp hs').1,
    hone, fun u hu ↦ last_col_uniq_up c' (le_of_eq (rowOf_embedding c' last _).symm)
      (by rw [← compMap_replaceLastColComp c h s hs (s - 1), hu]; rfl)
      (fun a ↦ (hone a).trans (by rw [compMap_replaceLastColComp c h s hs (s - 1)]))⟩

/-- Exhaustiveness at the lowest row of `C_k(s)` (Lemma 5.3.2(iii)). -/
theorem lowest_row_no_other_lines (c : Composition n) (h : 1 < c.length) (s : ℕ) (hs : 0 < s) :
    let h0 := Nat.lt_trans zero_lt_one h; let c' := replaceLastColComp c h0 s hs
    let last : Fin c'.length := ⟨c.length - 1, by rw [replaceLastColComp_length]; omega⟩
    let b := c'.embedding last ⟨s - 1, by rw [replaceLastColComp_blocksFun_last]; omega⟩
    (∀ a, starLine c' a b → s ∈ heightSet (dropLastComp c h0) ∧
      (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) (s - 1)).map
        (replaceLastColBox c h0 s) = some a) ∧
    (∀ a, oneLine c' a b →
      (s ∈ heightSet (dropLastComp c h0) ∧
        (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) s).map
          (replaceLastColBox c h0 s) = some a) ∨
      (s ∉ heightSet (dropLastComp c h0) ∧
        (compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) (s - 1)).map
          (replaceLastColBox c h0 s) = some a)) := by
  intro h0 c' last b; refine ⟨fun a hstar ↦ ?_, fun a hone ↦ ?_⟩
  · have hm := (replaceLastColComp_last_lines_iff c h s hs (Nat.sub_lt hs zero_lt_one) a).1.mp hstar
    exact ⟨hm.1, hm.2.2⟩
  · by_cases hmem : s ∈ heightSet (dropLastComp c h0)
    · exact Or.inl ⟨hmem, ((lowest_row_lines_mem_heightSet c h s hs hmem).2.1 a).mp hone⟩
    · exact Or.inr ⟨hmem, ((lowest_row_lines_not_mem_heightSet c h s hs hmem).2.1 a).mp hone⟩

/-- Summary of all left-going lines entering the rightmost column `C_k` of `c` in terms of
$s = |\mathscr{D}^k|$ and $t = c_k$. -/
theorem ell_lastCol_summary (c : Composition n) (h : 1 < c.length) :
    let h0 := Nat.lt_trans zero_lt_one h
    let s := prefixMaxHeight (dropLastComp c h0) (c.length - 2)
    let last : Fin c.length := ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩
    let t := c.blocksFun last
    let pb := prefixBox c (c.length - 1) (Nat.sub_le _ _)
    let cm := compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _)
    (s < t →
      (∀ a b, colOf c b = last → ¬ starLine c a b) ∧
      (∀ i (hi : i < t),
        let b := c.embedding last ⟨i, hi⟩
        (i < s → (∃! a, oneLine c a b) ∧ ∀ a, oneLine c a b → IsLeftUpGoing c b a) ∧
        (i = s → ∀ a, oneLine c a b ↔ (cm s).map pb = some a) ∧
        (s < i → ∀ a, ¬ oneLine c a b))) ∧
    (t < s →
      (t ∈ heightSet (dropLastComp c h0) →
        (∀ i (hi : i + 1 < t),
          let b := c.embedding last ⟨i, by omega⟩
          (∀ a, ¬ starLine c a b) ∧
          (∃! a, oneLine c a b) ∧ ∀ a, oneLine c a b → IsLeftUpGoing c b a) ∧
        (let b := c.embedding last ⟨t - 1, Nat.sub_lt (c.one_le_blocksFun last) zero_lt_one⟩
         (∃! a, starLine c a b) ∧ (∀ a, starLine c a b → IsLeftUpGoing c b a) ∧
         (∃! a, oneLine c a b) ∧
         (∀ a, oneLine c a b → colOf c a < colOf c b ∧ rowOf c a ≤ rowOf c b + 1))) ∧
      (t ∉ heightSet (dropLastComp c h0) →
        ∀ i (hi : i < t),
          let b := c.embedding last ⟨i, hi⟩
          (∀ a, ¬ starLine c a b) ∧
          (∃! a, oneLine c a b) ∧ ∀ a, oneLine c a b → IsLeftUpGoing c b a)) ∧
    (s = t →
      t ∈ heightSet (dropLastComp c h0) ∧
      (∀ i (hi : i + 1 < t),
        let b := c.embedding last ⟨i, by omega⟩
        (∀ a, ¬ starLine c a b) ∧
        (∃! a, oneLine c a b) ∧ ∀ a, oneLine c a b → IsLeftUpGoing c b a) ∧
      (let b := c.embedding last ⟨t - 1, Nat.sub_lt (c.one_le_blocksFun last) zero_lt_one⟩
       (∃! a, starLine c a b) ∧ (∀ a, starLine c a b → IsLeftUpGoing c b a) ∧
       (∀ a, oneLine c a b ↔ (cm t).map pb = some a) ∧
       (∀ a, oneLine c a b → IsLeftUpGoing c b a))) := by
  intro h0 s last t pb cm
  have hdl_len : (dropLastComp c h0).length = c.length - 1 := dropLastComp_length c h0
  have hs_eq : s = prefixMaxHeight c (c.length - 2) := prefixMaxHeight_dropLastComp_eq c h
  have hcm : ∀ r, (cm r).map pb = compTableauInf c ⟨c.length - 2, by omega⟩ r :=
    fun r ↦ compMap_prefixBox c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r
  have hs_mem : s ∈ heightSet (dropLastComp c h0) := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (dropLastComp c h0).blocksFun
    refine (mem_heightSet_iff _ _).mpr ⟨j, ?_⟩
    have hS : Finset.univ = Finset.univ.filter fun i : Fin (dropLastComp c h0).length ↦
        i.val ≤ c.length - 2 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      have := lt_of_lt_of_eq i.isLt hdl_len; omega
    dsimp [s]; rw [prefixMaxHeight_def, ← hS, hj]
  have hnot_iff : ¬ HasLeftNeighbour c last → ∀ {i} (hi : i < t) a,
      oneLine c a (c.embedding last ⟨i, hi⟩) ↔ (cm i).map pb = some a := fun hnln {i} hi a ↦ by
    set b := c.embedding last ⟨i, hi⟩
    have hcol : colOf c b = last := colOf_embedding c last _
    have hrow : rowOf c b = i := rowOf_embedding c last _
    dsimp only [cm]; rw [hcm i, ← hrow]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt' | heq'
    exacts [(oneLine_last_col_cases c h a b hcol).1 (by rw [hrow]; exact hlt'),
      (oneLine_last_col_cases c h a b hcol).2.1 (by rw [hrow]; exact heq') hnln]
  have huniq : ∀ {i} (hi : i < t) (his : i < s)
      (hiff : ∀ a, oneLine c a (c.embedding last ⟨i, hi⟩) ↔ (cm i).map pb = some a),
      let b := c.embedding last ⟨i, hi⟩
      (∃! a, oneLine c a b) ∧ ∀ a, oneLine c a b → IsLeftUpGoing c b a := fun {i} hi his hiff ↦ by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
      (compMap_isSome_of_lt_prefixMaxHeight c (by omega : 0 < c.length - 1) (Nat.sub_le _ _)
        (hs_eq ▸ his))
    have hr := last_col_uniq_up c (le_of_eq (rowOf_embedding c last ⟨i, hi⟩).symm)
      (by rw [← hcm i]; dsimp only [cm]; rw [hu]; rfl)
      (fun a ↦ (hiff a).trans (by dsimp only [cm]; rw [hcm]))
    exact ⟨hr.1, fun a ha ↦ (oneLine_inj_left c ha hr.2.1).symm ▸ hr.2.2⟩
  have hmem_base : t ∈ heightSet (dropLastComp c h0) → t ≤ s →
      (∀ i (hi : i + 1 < t), let b := c.embedding last ⟨i, by omega⟩
        (∀ a, ¬ starLine c a b) ∧ (∃! a, oneLine c a b) ∧
        ∀ a, oneLine c a b → IsLeftUpGoing c b a) ∧
      (let b := c.embedding last ⟨t - 1, Nat.sub_lt (c.one_le_blocksFun last) zero_lt_one⟩
       (∃! a, starLine c a b) ∧ (∀ a, starLine c a b → IsLeftUpGoing c b a) ∧
       ∀ a, oneLine c a b ↔ (cm t).map pb = some a) := fun hmem hle ↦ by
    have hln := (hasLeftNeighbour_last_iff_mem_heightSet c h0).mpr hmem
    have hpos := c.one_le_blocksFun last; refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hcol : colOf c (c.embedding last ⟨i, by omega⟩) = last := colOf_embedding c last _
      have hrow : rowOf c (c.embedding last ⟨i, by omega⟩) = i := rowOf_embedding c last _
      have hiff : ∀ a, oneLine c a (c.embedding last ⟨i, by omega⟩) ↔ (cm i).map pb = some a :=
        fun a ↦ ((oneLine_last_col_cases c h a _ hcol).1 (by rw [hrow]; exact hi)).trans
          (by dsimp only [cm]; rw [hrow, hcm])
      exact ⟨fun a hs' ↦ by
          have := ((starLine_last_iff c h a _ hcol).mp hs').2.1
          rw [hrow] at this; exact absurd this (ne_of_lt hi),
        huniq (by omega) (lt_of_lt_of_le (Nat.lt_of_succ_lt hi) hle) hiff⟩
    · dsimp only; set b := c.embedding last ⟨t - 1, Nat.sub_lt hpos zero_lt_one⟩
      have hcol : colOf c b = last := colOf_embedding c last _
      have hrow : rowOf c b = t - 1 := rowOf_embedding c last _
      have hts1 : t - 1 < prefixMaxHeight c (c.length - 2) :=
        hs_eq ▸ lt_of_lt_of_le (Nat.sub_lt hpos zero_lt_one) hle
      obtain ⟨a0, ha0⟩ := Option.isSome_iff_exists.mp
        (compTableauInf_isSome_of_lt_prefixMaxHeight c ⟨c.length - 2, by omega⟩ hts1)
      have hstar0 : starLine c a0 b := (starLine_last_iff c h a0 b hcol).mpr
        ⟨hln, by rw [hrow]; exact Nat.sub_add_cancel hpos, by rw [hrow]; exact ha0⟩
      exact ⟨⟨a0, hstar0, fun _ hx ↦ starLine_injective_source c hx hstar0⟩,
        fun _ ↦ starLine_isLeftUpGoing, fun a ↦ ((oneLine_last_col_cases c h a b hcol).2.2
          (by rw [hrow]; exact Nat.sub_add_cancel hpos) hln).trans
        (by dsimp only [cm]; rw [hcm t, hrow, Nat.sub_add_cancel hpos])⟩
  refine ⟨fun hst ↦ ?_, fun hts ↦ ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩, fun hst ↦ ?_⟩
  · have hnot : t ∉ heightSet (dropLastComp c h0) :=
      fun hm ↦ by have := mem_heightSet_dropLast_le c h hm; omega
    have hnln := (hasLeftNeighbour_last_iff_mem_heightSet c h0).not.mpr hnot
    refine ⟨fun a b hb hs' ↦ hnln ((starLine_last_iff c h a b hb).mp hs').1, fun i hi ↦
      ⟨fun his ↦ huniq hi his (hnot_iff hnln hi), fun his a ↦ his ▸ hnot_iff hnln hi a,
        fun hsi a ha ↦ ?_⟩⟩
    have hm := (hnot_iff hnln hi a).mp ha
    have hnone : cm i = none := compMap_eq_none_of_prefixMaxHeight_lt c
      (by omega : 0 < c.length - 1) (Nat.sub_le _ _) (hs_eq ▸ hsi)
    rw [hnone, Option.map_none] at hm; exact absurd hm (by simp)
  · obtain ⟨habv, hst1, hst2, hiff⟩ := hmem_base hmem (le_of_lt hts)
    refine ⟨habv, hst1, hst2, ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      (compMap_isSome_of_lt_prefixMaxHeight c (by omega : 0 < c.length - 1) (Nat.sub_le _ _)
        (hs_eq ▸ hts))
    have hv1 : oneLine c (pb v) (c.embedding last ⟨t - 1, _⟩) :=
      (hiff _).mpr (by dsimp only [cm]; rw [hv]; rfl)
    refine ⟨⟨_, hv1, fun _ hx ↦ oneLine_inj_left c hx hv1⟩, fun a ha ↦ ⟨oneLine_col_lt ha, ?_⟩⟩
    have htab := (hiff a).mp ha; dsimp only [cm] at htab; rw [hcm t] at htab
    have hle := (compTableauInf_mem_implies_colOf_le c htab).2
    rw [rowOf_embedding]; dsimp only; omega
  · intro i hi; have hnln := (hasLeftNeighbour_last_iff_mem_heightSet c h0).not.mpr hnot
    exact ⟨fun a hs' ↦ hnln ((starLine_last_iff c h a _ (colOf_embedding c last _)).mp hs').1,
      huniq hi (lt_trans hi hts) (hnot_iff hnln hi)⟩
  · have hmem : t ∈ heightSet (dropLastComp c h0) := hst ▸ hs_mem
    obtain ⟨habv, hst1, hst2, hiff⟩ := hmem_base hmem (le_of_eq hst.symm)
    refine ⟨hmem, habv, hst1, hst2, hiff, fun a ha ↦ ⟨oneLine_col_lt ha, ?_⟩⟩
    have htab := (hiff a).mp ha; dsimp only [cm] at htab; rw [hcm t] at htab
    have hle_col : (colOf c a).val ≤ c.length - 2 := (compTableauInf_mem_implies_colOf_le c htab).1
    have hblk_le : c.blocksFun (colOf c a) ≤ s := by
      have := blocksFun_le_prefixMaxHeight (dropLastComp c h0)
        (i := ⟨(colOf c a).val, by omega⟩) hle_col
      rwa [dropLastComp_blocksFun] at this
    have := rowOf_lt_blocksFun c a; rw [rowOf_embedding]; dsimp only; omega

end ReplacementAndStabilisation

/-! ### Section 3: Right-Extremal Columns, Extremal Boxes, and Column Staircases -/

section RightExtremalAndStaircases
variable {n : ℕ}

/-- The maximum height among all columns strictly to the right of column `i`. -/
def rightMaxHeightAfter (c : Composition n) (i : Fin c.length) : ℕ :=
  (Finset.univ.filter fun j : Fin c.length ↦ i < j).sup c.blocksFun
lemma rightMaxHeightAfter_def (c : Composition n) (i : Fin c.length) :
    rightMaxHeightAfter c i =
      (Finset.univ.filter fun j : Fin c.length ↦ i < j).sup c.blocksFun := rfl
lemma blocksFun_le_rightMaxHeightAfter (c : Composition n) {i j : Fin c.length} (hij : i < j) :
    c.blocksFun j ≤ rightMaxHeightAfter c i :=
  Finset.le_sup (f := c.blocksFun) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)

/-- Column `i` is right-extremal if every column strictly to its right is strictly shorter. -/
def IsRightExtremalCol (c : Composition n) (i : Fin c.length) : Prop :=
  ∀ j : Fin c.length, i < j → c.blocksFun j < c.blocksFun i
instance instDecidableIsRightExtremalCol (c : Composition n) (i : Fin c.length) :
    Decidable (IsRightExtremalCol c i) := Fintype.decidableForallFintype
@[simp] lemma isRightExtremalCol_iff (c : Composition n) (i : Fin c.length) :
    IsRightExtremalCol c i ↔ ∀ j : Fin c.length, i < j → c.blocksFun j < c.blocksFun i := Iff.rfl
lemma rightMaxHeightAfter_lt_iff_isRightExtremalCol (c : Composition n) (i : Fin c.length) :
    rightMaxHeightAfter c i < c.blocksFun i ↔ IsRightExtremalCol c i := by
  rw [rightMaxHeightAfter_def, Finset.sup_lt_iff (c.one_le_blocksFun i)]
  simp [isRightExtremalCol_iff]

/-- Box `b` is right-extremal if no right-going $1$-line leaves `b`. -/
def IsRightExtremalBox (c : Composition n) (b : Fin n) : Prop := ¬ ∃ b' : Fin n, oneLine c b b'
instance instDecidableIsRightExtremalBox (c : Composition n) (b : Fin n) :
    Decidable (IsRightExtremalBox c b) := instDecidableNot
@[simp] lemma isRightExtremalBox_iff (c : Composition n) (b : Fin n) :
    IsRightExtremalBox c b ↔ ¬ ∃ b' : Fin n, oneLine c b b' := Iff.rfl
lemma isRightExtremalBox_iff_finColOf (c : Composition n) (b : Fin n) :
    IsRightExtremalBox c b ↔ (finColOf c b).val + 1 = c.length := by
  refine ⟨fun h ↦ ?_,
    fun h ⟨b', hb'⟩ ↦ not_oneLine_of_length_le_finColOf_add_one c (by omega) b' hb'⟩
  by_contra hne
  have hlt : (finColOf c b).val + 1 < c.length := by have := (finColOf c b).isLt; omega
  obtain ⟨b', hb', _⟩ := existsUnique_oneLine_of_finColOf_add_one_lt c hlt; exact h ⟨b', hb'⟩
lemma isRightExtremalBox_of_colOf_last (c : Composition n) {b : Fin n}
    (hb : (colOf c b).val + 1 = c.length) : IsRightExtremalBox c b := by
  rw [isRightExtremalBox_iff_finColOf]; have := colOf_le_finColOf c b
  have := (finColOf c b).isLt; omega

/-- A sequence of columns `cols : Fin (d - u + 1) → Fin c.length` forms a maximal column
staircase $\mathscr{S}_u^d$ of height `u` and depth `d`. -/
def IsColumnStaircase (c : Composition n) (u d : ℕ)
    (cols : Fin (d - u + 1) → Fin c.length) : Prop :=
  1 ≤ u ∧ u ≤ d ∧ StrictMono cols ∧
  (∀ t : Fin (d - u + 1), c.blocksFun (cols t) = u + t.val ∧ HasLeftNeighbour c (cols t)) ∧
  (∀ t : Fin (d - u), ∀ m : Fin c.length,
    cols ⟨t.val, by omega⟩ < m → m < cols ⟨t.val + 1, by omega⟩ → c.blocksFun m < u + t.val) ∧
  (2 ≤ u → ¬ ∃ i' : Fin c.length, i' < cols ⟨0, Nat.zero_lt_succ _⟩ ∧
    c.blocksFun i' = u - 1 ∧ HasLeftNeighbour c i' ∧
    ∀ m : Fin c.length, i' < m → m < cols ⟨0, Nat.zero_lt_succ _⟩ → c.blocksFun m < u - 1) ∧
  (¬ ∃ i' : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < i' ∧
    c.blocksFun i' = d + 1 ∧ HasLeftNeighbour c i' ∧
    ∀ m : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < m → m < i' → c.blocksFun m < d)
@[simp] lemma isColumnStaircase_iff (c : Composition n) (u d : ℕ)
    (cols : Fin (d - u + 1) → Fin c.length) : IsColumnStaircase c u d cols ↔
      1 ≤ u ∧ u ≤ d ∧ StrictMono cols ∧
      (∀ t : Fin (d - u + 1), c.blocksFun (cols t) = u + t.val ∧ HasLeftNeighbour c (cols t)) ∧
      (∀ t : Fin (d - u), ∀ m : Fin c.length, cols ⟨t.val, by omega⟩ < m →
        m < cols ⟨t.val + 1, by omega⟩ → c.blocksFun m < u + t.val) ∧
      (2 ≤ u → ¬ ∃ i' : Fin c.length, i' < cols ⟨0, Nat.zero_lt_succ _⟩ ∧
        c.blocksFun i' = u - 1 ∧ HasLeftNeighbour c i' ∧ ∀ m : Fin c.length,
          i' < m → m < cols ⟨0, Nat.zero_lt_succ _⟩ → c.blocksFun m < u - 1) ∧
      (¬ ∃ i' : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < i' ∧
        c.blocksFun i' = d + 1 ∧ HasLeftNeighbour c i' ∧ ∀ m : Fin c.length,
          cols ⟨d - u, Nat.lt_succ_self _⟩ < m → m < i' → c.blocksFun m < d) := Iff.rfl

/-- The rightmost column strictly to the left of `cols 0` of height at least `u`. -/
def staircaseLeftCol (c : Composition n) {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length}
    (hS : IsColumnStaircase c u d cols) : Fin c.length :=
  (Finset.univ.filter fun i : Fin c.length ↦
    i < cols ⟨0, Nat.zero_lt_succ _⟩ ∧ u ≤ c.blocksFun i).max' (by
      obtain ⟨i, hilt, hhi⟩ := (hS.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩).2
      have h0 := (hS.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩).1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt, by omega⟩⟩)
private lemma staircaseLeftCol_mem (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    staircaseLeftCol c hS < cols ⟨0, Nat.zero_lt_succ _⟩ ∧
      u ≤ c.blocksFun (staircaseLeftCol c hS) :=
  (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter fun i : Fin c.length ↦
    i < cols ⟨0, Nat.zero_lt_succ _⟩ ∧ u ≤ c.blocksFun i) (by
      obtain ⟨i, hilt, hhi⟩ := (hS.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩).2
      have h0 := (hS.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩).1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt, by omega⟩⟩))).2
lemma staircaseLeftCol_lt (c : Composition n) {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length}
    (hS : IsColumnStaircase c u d cols) :
    staircaseLeftCol c hS < cols ⟨0, Nat.zero_lt_succ _⟩ := (staircaseLeftCol_mem c hS).1
lemma le_blocksFun_staircaseLeftCol (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    u ≤ c.blocksFun (staircaseLeftCol c hS) := (staircaseLeftCol_mem c hS).2
lemma blocksFun_lt_of_between_staircaseLeftCol (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    {m : Fin c.length} (hm₁ : staircaseLeftCol c hS < m)
    (hm₂ : m < cols ⟨0, Nat.zero_lt_succ _⟩) : c.blocksFun m < u := by
  by_contra hge
  exact absurd (Finset.le_max' _ m (Finset.mem_filter.mpr
    ⟨Finset.mem_univ m, hm₂, not_lt.mp hge⟩)) (not_le.mpr hm₁)

/-- The box $b(\mathscr{S})$ left-adjacent to the lowest box of `cols 0`. -/
def staircaseLeftBox (c : Composition n) {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length}
    (hS : IsColumnStaircase c u d cols) : Fin n :=
  c.embedding (staircaseLeftCol c hS) ⟨u - 1, by
    have := hS.1; have := le_blocksFun_staircaseLeftCol c hS; omega⟩
lemma staircaseLeftBox_coords (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    colOf c (staircaseLeftBox c hS) = staircaseLeftCol c hS ∧
      rowOf c (staircaseLeftBox c hS) = u - 1 := ⟨colOf_embedding c _ _, rowOf_embedding c _ _⟩
lemma areAdjacent_staircaseLeftBox (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    AreAdjacent c (staircaseLeftBox c hS) (c.embedding (cols ⟨0, Nat.zero_lt_succ _⟩) ⟨u - 1, by
      have := hS.1; have := (hS.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩).1; omega⟩) := by
  refine ⟨by rw [(staircaseLeftBox_coords c hS).2, rowOf_embedding], Or.inl ⟨?_, ?_⟩⟩
  · rw [(staircaseLeftBox_coords c hS).1, colOf_embedding]; exact staircaseLeftCol_lt c hS
  · intro m hm₁ hm₂; rw [(staircaseLeftBox_coords c hS).1] at hm₁; rw [colOf_embedding] at hm₂
    rw [(staircaseLeftBox_coords c hS).2]
    have := blocksFun_lt_of_between_staircaseLeftCol c hS hm₁ hm₂; have := hS.1; omega

/-- A column staircase $\mathscr{S}_u^d$ is right-extremal if no column strictly to the right
of its last column has height at least `d`. -/
def IsRightExtremalStaircase (c : Composition n) (u d : ℕ)
    (cols : Fin (d - u + 1) → Fin c.length) : Prop :=
  IsColumnStaircase c u d cols ∧
    ∀ j : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < j → c.blocksFun j < d
@[simp] lemma isRightExtremalStaircase_iff (c : Composition n) (u d : ℕ)
    (cols : Fin (d - u + 1) → Fin c.length) : IsRightExtremalStaircase c u d cols ↔
      IsColumnStaircase c u d cols ∧
        ∀ j : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < j → c.blocksFun j < d := Iff.rfl

/-- Column `j` belongs to a maximal column staircase of `c`. -/
def IsMaximalStaircaseCol (c : Composition n) (j : Fin c.length) : Prop :=
  ∃ (u d : ℕ) (cols : Fin (d - u + 1) → Fin c.length),
    IsColumnStaircase c u d cols ∧ ∃ t : Fin (d - u + 1), cols t = j

private def IsStaircaseLink (c : Composition n) (i j : Fin c.length) : Prop :=
  i < j ∧ HasLeftNeighbour c i ∧ HasLeftNeighbour c j ∧ c.blocksFun j = c.blocksFun i + 1 ∧
    ∀ m : Fin c.length, i < m → m < j → c.blocksFun m < c.blocksFun i
private lemma isStaircaseLink_inj_left {c : Composition n} {i₁ i₂ j : Fin c.length}
    (h₁ : IsStaircaseLink c i₁ j) (h₂ : IsStaircaseLink c i₂ j) : i₁ = i₂ := by
  have := h₁.2.2.2.1; have := h₂.2.2.2.1
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  exacts [absurd (h₁.2.2.2.2 i₂ h h₂.1) (by omega), rfl, absurd (h₂.2.2.2.2 i₁ h h₁.1) (by omega)]
private lemma isStaircaseLink_inj_right {c : Composition n} {i j₁ j₂ : Fin c.length}
    (h₁ : IsStaircaseLink c i j₁) (h₂ : IsStaircaseLink c i j₂) : j₁ = j₂ := by
  have := h₁.2.2.2.1; have := h₂.2.2.2.1
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  exacts [absurd (h₂.2.2.2.2 j₁ h₁.1 h) (by omega), rfl, absurd (h₁.2.2.2.2 j₂ h₂.1 h) (by omega)]
private lemma isStaircaseLink_of_step {c : Composition n} {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) (t : Fin (d - u)) :
    IsStaircaseLink c (cols ⟨t.val, by omega⟩) (cols ⟨t.val + 1, by omega⟩) := by
  have h1 := (hS.2.2.2.1 ⟨t.val, by omega⟩).1; have h2 := (hS.2.2.2.1 ⟨t.val + 1, by omega⟩).1
  dsimp only at h1 h2
  exact ⟨hS.2.2.1 (Fin.lt_def.mpr (by dsimp; omega)), (hS.2.2.2.1 _).2, (hS.2.2.2.1 _).2,
    by omega, fun m hm₁ hm₂ ↦ by have := hS.2.2.2.2.1 t m hm₁ hm₂; omega⟩
private lemma columnStaircase_backward_eq {c : Composition n} {u₁ d₁ u₂ d₂ : ℕ}
    {cols₁ : Fin (d₁ - u₁ + 1) → Fin c.length} {cols₂ : Fin (d₂ - u₂ + 1) → Fin c.length}
    (hS₁ : IsColumnStaircase c u₁ d₁ cols₁) (hS₂ : IsColumnStaircase c u₂ d₂ cols₂)
    {t₁ : Fin (d₁ - u₁ + 1)} {t₂ : Fin (d₂ - u₂ + 1)} (heq : cols₁ t₁ = cols₂ t₂) :
    ∀ k ≤ min t₁.val t₂.val, cols₁ ⟨t₁.val - k, by omega⟩ = cols₂ ⟨t₂.val - k, by omega⟩
  | 0, _ => by simpa using heq
  | k + 1, hk => by
    have hk1 := le_trans hk (min_le_left _ _); have hk2 := le_trans hk (min_le_right _ _)
    have ht1 := t₁.isLt; have ht2 := t₂.isLt
    have ih := columnStaircase_backward_eq hS₁ hS₂ heq k (by omega)
    have hL₁ := isStaircaseLink_of_step hS₁ ⟨t₁.val - (k + 1), by omega⟩
    have hL₂ := isStaircaseLink_of_step hS₂ ⟨t₂.val - (k + 1), by omega⟩
    rw [show (⟨t₁.val - (k + 1) + 1, by omega⟩ : Fin (d₁ - u₁ + 1)) =
      ⟨t₁.val - k, by omega⟩ from Fin.ext (by dsimp; omega)] at hL₁
    rw [show (⟨t₂.val - (k + 1) + 1, by omega⟩ : Fin (d₂ - u₂ + 1)) =
      ⟨t₂.val - k, by omega⟩ from Fin.ext (by dsimp; omega), ← ih] at hL₂
    exact isStaircaseLink_inj_left hL₁ hL₂
private lemma columnStaircase_forward_eq {c : Composition n} {u₁ d₁ u₂ d₂ : ℕ}
    {cols₁ : Fin (d₁ - u₁ + 1) → Fin c.length} {cols₂ : Fin (d₂ - u₂ + 1) → Fin c.length}
    (hS₁ : IsColumnStaircase c u₁ d₁ cols₁) (hS₂ : IsColumnStaircase c u₂ d₂ cols₂)
    {t₁ : Fin (d₁ - u₁ + 1)} {t₂ : Fin (d₂ - u₂ + 1)} (heq : cols₁ t₁ = cols₂ t₂) :
    ∀ k (hk₁ : t₁.val + k ≤ d₁ - u₁) (hk₂ : t₂.val + k ≤ d₂ - u₂),
      cols₁ ⟨t₁.val + k, by omega⟩ = cols₂ ⟨t₂.val + k, by omega⟩
  | 0, _, _ => by simpa using heq
  | k + 1, hk₁, hk₂ => by
    have ih := columnStaircase_forward_eq hS₁ hS₂ heq k (by omega) (by omega)
    have hL₁ := isStaircaseLink_of_step hS₁ ⟨t₁.val + k, by omega⟩
    have hL₂ := isStaircaseLink_of_step hS₂ ⟨t₂.val + k, by omega⟩
    rw [ih] at hL₁; exact isStaircaseLink_inj_right hL₁ hL₂

private def IsLeftStaircase (c : Composition n) (u d : ℕ)
    (cols : Fin (d - u + 1) → Fin c.length) : Prop :=
  1 ≤ u ∧ u ≤ d ∧ StrictMono cols ∧
  (∀ t : Fin (d - u + 1), c.blocksFun (cols t) = u + t.val ∧ HasLeftNeighbour c (cols t)) ∧
  (∀ t : Fin (d - u), ∀ m : Fin c.length,
    cols ⟨t.val, by omega⟩ < m → m < cols ⟨t.val + 1, by omega⟩ → c.blocksFun m < u + t.val) ∧
  (2 ≤ u → ¬ ∃ i' : Fin c.length, i' < cols ⟨0, Nat.zero_lt_succ _⟩ ∧
    c.blocksFun i' = u - 1 ∧ HasLeftNeighbour c i' ∧
    ∀ m : Fin c.length, i' < m → m < cols ⟨0, Nat.zero_lt_succ _⟩ → c.blocksFun m < u - 1)
private lemma isLeftStaircase_snoc {c : Composition n} {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hL : IsLeftStaircase c u d cols)
    {i' : Fin c.length} (hi'gt : cols ⟨d - u, Nat.lt_succ_self _⟩ < i')
    (hi'blk : c.blocksFun i' = d + 1) (hi'ln : HasLeftNeighbour c i')
    (hi'mid : ∀ m : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < m → m < i' →
      c.blocksFun m < d) :
    let cols' : Fin (d + 1 - u + 1) → Fin c.length := fun t ↦
      if ht : t.val ≤ d - u then cols ⟨t.val, by omega⟩ else i'
    IsLeftStaircase c u (d + 1) cols' ∧ cols' ⟨d + 1 - u, Nat.lt_succ_self _⟩ = i' ∧
      ∀ t : Fin (d - u + 1), cols' ⟨t.val, by omega⟩ = cols t := by
  intro cols'; have hu := hL.1; have hud := hL.2.1
  refine ⟨⟨hu, by omega, fun t₁ t₂ ht ↦ ?_, fun t ↦ ?_, fun t m hm₁ hm₂ ↦ ?_, ?_⟩,
    by simp [cols', show ¬ d + 1 - u ≤ d - u by omega], fun t ↦ by
      dsimp only [cols']; split_ifs with ht
      exacts [congrArg cols (Fin.ext rfl), absurd (Nat.le_of_lt_succ t.isLt) ht]⟩
  · dsimp only [cols']; split_ifs with h₁ h₂ h₂
    · exact hL.2.2.1 (Fin.lt_def.mpr ht)
    · exact lt_of_le_of_lt (hL.2.2.1.monotone (Fin.le_def.mpr (by dsimp; omega))) hi'gt
    all_goals (exfalso; have : t₁.val < t₂.val := ht; have := t₂.isLt; omega)
  · dsimp only [cols']; split_ifs with ht
    · exact hL.2.2.2.1 ⟨t.val, by omega⟩
    · have ht_eq : t.val = d + 1 - u := by have := t.isLt; omega
      exact ⟨by rw [ht_eq, hi'blk]; omega, hi'ln⟩
  · dsimp only [cols'] at hm₁ hm₂; by_cases ht : t.val + 1 ≤ d - u
    · simp only [show t.val ≤ d - u by omega, ↓reduceDIte, ht] at hm₁ hm₂
      exact hL.2.2.2.2.1 ⟨t.val, by omega⟩ m hm₁ hm₂
    · have ht_eq : t.val = d - u := by have := t.isLt; omega
      simp only [show t.val ≤ d - u by omega, ↓reduceDIte, ht] at hm₁ hm₂
      rw [show (⟨t.val, by omega⟩ : Fin (d - u + 1)) =
        ⟨d - u, Nat.lt_succ_self _⟩ from Fin.ext ht_eq] at hm₁
      have := hi'mid m hm₁ hm₂; omega
  · have h0 : cols' ⟨0, Nat.zero_lt_succ _⟩ = cols ⟨0, Nat.zero_lt_succ _⟩ := by
      simp [cols', show 0 ≤ d - u by omega]
    rw [h0]; exact hL.2.2.2.2.2
private lemma exists_leftChain_of_hasLeftNeighbour (c : Composition n) :
    ∀ (h : ℕ) (j : Fin c.length), c.blocksFun j = h → HasLeftNeighbour c j →
      ∃ (u : ℕ) (cols : Fin (h - u + 1) → Fin c.length),
        IsLeftStaircase c u h cols ∧ cols ⟨h - u, Nat.lt_succ_self _⟩ = j
  | 0, j, _, _ => absurd (c.one_le_blocksFun j) (by omega)
  | h + 1, j, hj, hln => by
    classical
    by_cases hex : 1 ≤ h ∧ ∃ i' : Fin c.length, i' < j ∧ c.blocksFun i' = h ∧
        HasLeftNeighbour c i' ∧ ∀ m : Fin c.length, i' < m → m < j → c.blocksFun m < h
    · obtain ⟨_, i', hi'lt, hi'blk, hi'ln, hi'mid⟩ := hex
      obtain ⟨u, cols0, hL0, hlast⟩ := exists_leftChain_of_hasLeftNeighbour c h i' hi'blk hi'ln
      obtain ⟨hL', hlast', _⟩ := isLeftStaircase_snoc hL0 (hlast ▸ hi'lt) hj hln
        (fun m hm₁ hm₂ ↦ hi'mid m (hlast ▸ hm₁) hm₂)
      exact ⟨u, _, hL', hlast'⟩
    · refine ⟨h + 1, fun _ ↦ j, ⟨Nat.succ_pos h, le_rfl,
        fun t₁ t₂ ht ↦ absurd ht (by have := t₁.isLt; have := t₂.isLt; omega),
        fun t ↦ ⟨by rw [hj]; have := t.isLt; omega, hln⟩, fun t ↦ absurd t.isLt (by omega),
        fun hu2 ⟨i', hi'lt, hi'blk, hi'ln, hi'mid⟩ ↦ hex ⟨by omega, i', hi'lt, by omega, hi'ln,
          fun m hm₁ hm₂ ↦ by have := hi'mid m hm₁ hm₂; omega⟩⟩, rfl⟩
private lemma exists_rightExtend_of_leftChain (c : Composition n) :
    ∀ (k u d : ℕ) (cols : Fin (d - u + 1) → Fin c.length),
      c.length - (cols ⟨d - u, Nat.lt_succ_self _⟩).val ≤ k → IsLeftStaircase c u d cols →
      ∃ (d' : ℕ) (cols' : Fin (d' - u + 1) → Fin c.length) (hd : d ≤ d'),
        IsColumnStaircase c u d' cols' ∧
        ∀ t : Fin (d - u + 1), cols' ⟨t.val, by omega⟩ = cols t
  | 0, u, d, cols, hk, _ => absurd (cols ⟨d - u, Nat.lt_succ_self _⟩).isLt (by omega)
  | k + 1, u, d, cols, hk, hL => by
    classical
    have hu := hL.1; have hud := hL.2.1
    by_cases hex : ∃ i' : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < i' ∧
        c.blocksFun i' = d + 1 ∧ HasLeftNeighbour c i' ∧
        ∀ m : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < m → m < i' → c.blocksFun m < d
    · obtain ⟨i', hi'gt, hi'blk, hi'ln, hi'mid⟩ := hex
      let cols' : Fin (d + 1 - u + 1) → Fin c.length :=
        fun t ↦ if ht : t.val ≤ d - u then cols ⟨t.val, by omega⟩ else i'
      obtain ⟨hL', hlast', hagr1⟩ := isLeftStaircase_snoc hL hi'gt hi'blk hi'ln hi'mid
      have hk' : c.length - (cols' ⟨d + 1 - u, Nat.lt_succ_self _⟩).val ≤ k := by
        rw [show cols' ⟨d + 1 - u, Nat.lt_succ_self _⟩ = i' from hlast']
        have : (cols ⟨d - u, Nat.lt_succ_self _⟩).val < i'.val := hi'gt; omega
      obtain ⟨d', cols'', hd', hS', hagr2⟩ :=
        exists_rightExtend_of_leftChain c k u (d + 1) cols' hk' hL'
      exact ⟨d', cols'', by omega, hS', fun t ↦
        (hagr2 ⟨t.val, by have := t.isLt; omega⟩).trans (hagr1 t)⟩
    · exact ⟨d, cols, le_rfl, ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2, hex⟩,
        fun _ ↦ rfl⟩

/-- Every column `j` with a left neighbour belongs to a unique maximal column staircase. -/
theorem existsUnique_columnStaircase_of_hasLeftNeighbour (c : Composition n)
    {j : Fin c.length} (hln : HasLeftNeighbour c j) :
    ∃! p : Σ ud : ℕ × ℕ, Fin (ud.2 - ud.1 + 1) → Fin c.length,
      IsColumnStaircase c p.1.1 p.1.2 p.2 ∧ ∃ t : Fin (p.1.2 - p.1.1 + 1), p.2 t = j := by
  obtain ⟨u, cols0, hL0, hlast⟩ := exists_leftChain_of_hasLeftNeighbour c (c.blocksFun j) j rfl hln
  obtain ⟨d, cols, hd, hS, hagree⟩ :=
    exists_rightExtend_of_leftChain c c.length u (c.blocksFun j) cols0 (Nat.sub_le _ _) hL0
  have hu := hS.1; have huh := hL0.2.1
  let t0 : Fin (d - u + 1) := ⟨c.blocksFun j - u, by omega⟩
  have ht0 : cols t0 = j := by rw [hagree ⟨c.blocksFun j - u, by omega⟩, hlast]
  refine ⟨⟨(u, d), cols⟩, ⟨hS, t0, ht0⟩, ?_⟩
  rintro ⟨⟨u', d'⟩, cols'⟩ ⟨hS', t', ht'⟩; dsimp only at hS' t' ht'
  have heq : cols' t' = cols t0 := ht'.trans ht0.symm
  have hu' := hS'.1; have hud' := hS'.2.1; have hud := hS.2.1
  have htu_eq : u' + t'.val = u + t0.val := by
    have h1 := (hS'.2.2.2.1 t').1; have h2 := (hS.2.2.2.1 t0).1; rw [heq] at h1; omega
  have ht_val : t'.val = t0.val := by
    have hc : ∀ {ua da ub db : ℕ} {ca : Fin (da - ua + 1) → Fin c.length}
        {cb : Fin (db - ub + 1) → Fin c.length}, IsColumnStaircase c ua da ca →
        IsColumnStaircase c ub db cb → ∀ {ta : Fin (da - ua + 1)} {tb : Fin (db - ub + 1)},
        ca ta = cb tb → ua + ta.val = ub + tb.val → ta.val < tb.val → False := by
      intro ua da ub db ca cb ha hb ta tb hce hsum hlt
      have hua := ha.1; have hub := hb.1; have huda := ha.2.1; have hudb := hb.2.1
      have hta := ta.isLt; have htb := tb.isLt
      have hsub : tb.val - ta.val - 1 < db - ub := by omega
      have hbw := columnStaircase_backward_eq ha hb hce ta.val (le_min le_rfl (le_of_lt hlt))
      have hL := isStaircaseLink_of_step hb ⟨tb.val - ta.val - 1, hsub⟩; dsimp only at hL
      rw [show (⟨tb.val - ta.val - 1 + 1, by omega⟩ : Fin (db - ub + 1)) =
          ⟨tb.val - ta.val, by omega⟩ from Fin.ext (by dsimp; omega), ← hbw,
        show (⟨ta.val - ta.val, by omega⟩ : Fin (da - ua + 1)) =
          ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext (by dsimp; omega)] at hL
      have hmv := (hb.2.2.2.1 ⟨tb.val - ta.val - 1, Nat.lt_succ_of_lt hsub⟩).1; dsimp only at hmv
      exact ha.2.2.2.2.2.1 (by omega) ⟨cb ⟨tb.val - ta.val - 1, Nat.lt_succ_of_lt hsub⟩,
        hL.1, by omega, hL.2.1, fun m hm₁ hm₂ ↦ by have := hL.2.2.2.2 m hm₁ hm₂; omega⟩
    rcases lt_trichotomy t'.val t0.val with hlt | heqv | hgt
    exacts [absurd hlt (hc hS' hS heq htu_eq), heqv, absurd hgt (hc hS hS' heq.symm htu_eq.symm)]
  have hu_eq : u' = u := by omega
  have hd_eq : d' = d := by
    have hc : ∀ {ua da ub db : ℕ} {ca : Fin (da - ua + 1) → Fin c.length}
        {cb : Fin (db - ub + 1) → Fin c.length}, IsColumnStaircase c ua da ca →
        IsColumnStaircase c ub db cb → ∀ {ta : Fin (da - ua + 1)} {tb : Fin (db - ub + 1)},
        ca ta = cb tb → ua = ub → ta.val = tb.val → da < db → False := by
      intro ua da ub db ca cb ha hb ta tb hce huab htv hlt
      have hua := ha.1; have huda := ha.2.1; have hudb := hb.2.1; have hta := ta.isLt
      have hfw := columnStaircase_forward_eq ha hb hce (da - ua - ta.val) (by omega) (by omega)
      have hsub : da - ua < db - ub := by omega
      have hL := isStaircaseLink_of_step hb ⟨da - ua, hsub⟩; dsimp only at hL
      rw [show (⟨ta.val + (da - ua - ta.val), by omega⟩ : Fin (da - ua + 1)) =
          ⟨da - ua, Nat.lt_succ_self _⟩ from Fin.ext (by dsimp; omega),
        show (⟨tb.val + (da - ua - ta.val), by omega⟩ : Fin (db - ub + 1)) =
          ⟨da - ua, by omega⟩ from Fin.ext (by dsimp; omega)] at hfw
      rw [← hfw] at hL
      have hlast_b := (ha.2.2.2.1 ⟨da - ua, Nat.lt_succ_self _⟩).1
      have hnext_b := (hb.2.2.2.1 ⟨da - ua + 1, by omega⟩).1; dsimp only at hlast_b hnext_b
      exact ha.2.2.2.2.2.2 ⟨cb ⟨da - ua + 1, by omega⟩, hL.1, by omega, hL.2.2.1,
        fun m hm₁ hm₂ ↦ by have := hL.2.2.2.2 m hm₁ hm₂; omega⟩
    rcases lt_trichotomy d' d with hlt | heqd | hgt
    exacts [absurd hlt (hc hS' hS heq hu_eq ht_val), heqd,
      absurd hgt (hc hS hS' heq.symm hu_eq.symm ht_val.symm)]
  subst u'; subst d'; rw [Fin.ext ht_val] at heq; congr 1; funext k
  by_cases hk : k.val ≤ t0.val
  · have hbw := columnStaircase_backward_eq hS' hS heq (t0.val - k.val) (by omega)
    have e₁ : (⟨t0.val - (t0.val - k.val), by omega⟩ : Fin (d - u + 1)) = k :=
      Fin.ext (by dsimp; omega)
    rwa [congrArg cols' e₁, congrArg cols e₁] at hbw
  · have hk_lt := k.isLt
    have hfw := columnStaircase_forward_eq hS' hS heq (k.val - t0.val) (by omega) (by omega)
    have e₁ : (⟨t0.val + (k.val - t0.val), by omega⟩ : Fin (d - u + 1)) = k :=
      Fin.ext (by dsimp; omega)
    rwa [congrArg cols' e₁, congrArg cols e₁] at hfw
theorem isMaximalStaircaseCol_iff_hasLeftNeighbour (c : Composition n) (j : Fin c.length) :
    IsMaximalStaircaseCol c j ↔ HasLeftNeighbour c j := by
  refine ⟨fun ⟨u, d, cols, hS, t, ht⟩ ↦ ht ▸ (hS.2.2.2.1 t).2, fun hln ↦ ?_⟩
  obtain ⟨⟨⟨u, d⟩, cols⟩, h, _⟩ := existsUnique_columnStaircase_of_hasLeftNeighbour c hln
  exact ⟨u, d, cols, h⟩

end RightExtremalAndStaircases

/-! ### Section 4: Concrete Witnesses on $(1, 2, 1)$ and $(2, 1)$ -/

section Witnesses

/-- Positive and negative witnesses on $(1, 2, 1)$. -/
theorem example121_stabilisation_and_staircase_witnesses :
    rightMaxHeightAfter comp121 ⟨0, by decide⟩ = 2 ∧
    ¬ IsRightExtremalCol comp121 ⟨0, by decide⟩ ∧
    rightMaxHeightAfter comp121 ⟨1, by decide⟩ = 1 ∧
    IsRightExtremalCol comp121 ⟨1, by decide⟩ ∧
    IsRightExtremalBox comp121 1 ∧ IsRightExtremalBox comp121 3 ∧
    ¬ IsRightExtremalBox comp121 0 ∧ ¬ IsRightExtremalBox comp121 2 ∧
    (∃ hS : IsColumnStaircase comp121 1 1 (fun _ ↦ ⟨2, by decide⟩),
      IsRightExtremalStaircase comp121 1 1 (fun _ ↦ ⟨2, by decide⟩) ∧
      staircaseLeftCol comp121 hS = ⟨1, by decide⟩ ∧ staircaseLeftBox comp121 hS = 1) ∧
    IsMaximalStaircaseCol comp121 ⟨2, by decide⟩ ∧
    ¬ IsMaximalStaircaseCol comp121 ⟨1, by decide⟩ := by
  have hex := example121_lines_witnesses; have htab := example121_compTableauInf
  have hlen : comp121.length = 3 := by decide
  have hrm0 : rightMaxHeightAfter comp121 ⟨0, by decide⟩ = 2 := by
    rw [rightMaxHeightAfter_def]; decide
  have hrm1 : rightMaxHeightAfter comp121 ⟨1, by decide⟩ = 1 := by
    rw [rightMaxHeightAfter_def]; decide
  let cols : Fin 1 → Fin comp121.length := fun _ ↦ ⟨2, by decide⟩
  have hS : IsColumnStaircase comp121 1 1 cols :=
    ⟨le_rfl, le_rfl, fun t₁ t₂ ht ↦ absurd ht (by have := t₁.isLt; have := t₂.isLt; omega),
      fun t ↦ ⟨by simpa [cols] using (by decide : comp121.blocksFun ⟨2, by decide⟩ = 1),
        htab.2.2.2.1⟩, fun t ↦ absurd t.isLt (by omega), fun h2 ↦ by omega,
      fun ⟨i', hi', _⟩ ↦ by have : 2 < i'.val := hi'; have := lt_of_lt_of_eq i'.isLt hlen; omega⟩
  have hlc : staircaseLeftCol comp121 hS = ⟨1, by decide⟩ := le_antisymm (Finset.max'_le _ _ _
    fun i hi ↦ by have hlt : i.val < 2 := (Finset.mem_filter.mp hi).2.1; change i.val ≤ 1; omega)
    (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by decide⟩))
  have h1c := (boxAt_eq_some_iff comp121 ⟨1, by decide⟩ 0 1).mp (by decide)
  have hlb : staircaseLeftBox comp121 hS = 1 := eq_of_colOf_eq_of_rowOf_eq comp121
    (by rw [(staircaseLeftBox_coords comp121 hS).1, hlc, h1c.1])
    (by rw [(staircaseLeftBox_coords comp121 hS).2, h1c.2])
  refine ⟨hrm0, by rw [← rightMaxHeightAfter_lt_iff_isRightExtremalCol, hrm0]; decide,
    hrm1, by rw [← rightMaxHeightAfter_lt_iff_isRightExtremalCol, hrm1]; decide,
    (isRightExtremalBox_iff_finColOf comp121 1).mpr (by
      have h1 : 2 ≤ (finColOf comp121 1).val :=
        le_finColOf_of_compTableauInf_eq_some htab.2.2.2.2.2.2.1
      have h2 := lt_of_lt_of_eq (finColOf comp121 1).isLt hlen; omega),
    isRightExtremalBox_of_colOf_last comp121 (by
      have e : comp121.embedding ⟨2, by decide⟩ ⟨0, by decide⟩ = 3 := by decide
      rw [← e, colOf_embedding]; rfl),
    fun h ↦ h ⟨1, hex.2.2.2.2.2.1⟩, fun h ↦ h ⟨3, hex.2.2.2.2.2.2.1⟩,
    ⟨hS, ⟨hS, fun j hj ↦ by
      have : 2 < j.val := hj; have := lt_of_lt_of_eq j.isLt hlen; omega⟩, hlc, hlb⟩,
    (isMaximalStaircaseCol_iff_hasLeftNeighbour comp121 ⟨2, by decide⟩).mpr htab.2.2.2.1,
    fun h ↦ htab.2.2.2.2.1
      ((isMaximalStaircaseCol_iff_hasLeftNeighbour comp121 ⟨1, by decide⟩).mp h)⟩

/-- Positive and negative witnesses on $(2, 1)$. -/
theorem example21_stabilisation_and_staircase_witnesses :
    IsRightExtremalCol comp21 ⟨0, by decide⟩ ∧
    IsRightExtremalCol comp21 ⟨1, by decide⟩ ∧
    IsRightExtremalBox comp21 1 ∧ IsRightExtremalBox comp21 2 ∧
    ¬ IsRightExtremalBox comp21 0 ∧
    (∀ u d cols, ¬ IsColumnStaircase comp21 u d cols) ∧
    (∀ u d cols, ¬ IsRightExtremalStaircase comp21 u d cols) ∧
    (∀ j, ¬ IsMaximalStaircaseCol comp21 j) := by
  have hex := example21_lines_witnesses; have htab := example21_compTableauInf
  have hlen : comp21.length = 2 := by decide
  have hno_col : ∀ j, ¬ IsMaximalStaircaseCol comp21 j := fun j hj ↦ by
    have hln := (isMaximalStaircaseCol_iff_hasLeftNeighbour comp21 j).mp hj
    rcases j with ⟨k | k, hk⟩
    · obtain ⟨i, hilt, _⟩ := hln; exact Nat.not_lt_zero _ hilt
    · have hk_lt := lt_of_lt_of_eq hk hlen; have hk0 : k = 0 := by omega
      subst hk0; exact htab.1 hln
  exact ⟨by rw [← rightMaxHeightAfter_lt_iff_isRightExtremalCol, rightMaxHeightAfter_def]; decide,
    by rw [← rightMaxHeightAfter_lt_iff_isRightExtremalCol, rightMaxHeightAfter_def]; decide,
    (isRightExtremalBox_iff_finColOf comp21 1).mpr (by
      have h1 : 1 ≤ (finColOf comp21 1).val := le_finColOf_of_compTableauInf_eq_some htab.2.2.1
      have h2 := lt_of_lt_of_eq (finColOf comp21 1).isLt hlen; omega),
    isRightExtremalBox_of_colOf_last comp21 (by
      have e : comp21.embedding ⟨1, by decide⟩ ⟨0, by decide⟩ = 2 := by decide
      rw [← e, colOf_embedding]; rfl),
    fun h ↦ h ⟨2, hex.2.2.1⟩,
    fun u d cols hS ↦
      hno_col (cols ⟨0, Nat.zero_lt_succ _⟩) ⟨u, d, cols, hS, ⟨0, Nat.zero_lt_succ _⟩, rfl⟩,
    fun u d cols hext ↦
      hno_col (cols ⟨0, Nat.zero_lt_succ _⟩) ⟨u, d, cols, hext.1, ⟨0, Nat.zero_lt_succ _⟩, rfl⟩,
    hno_col⟩

end Witnesses

end Papers.arxiv_2211_06851

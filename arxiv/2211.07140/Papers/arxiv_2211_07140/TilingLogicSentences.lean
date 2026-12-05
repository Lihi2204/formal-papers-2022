module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.TilingLogicQuotient

import TauCeti.ModelTheory.Semantics

/-!
# Comprehension and Tiling Sentence Semantics for `tilingBaseTheory`

Proves first-order comprehension (`InternalZSet.comp`, `InternalGSet.comp`) and exact semantic
characterizations (`realize_tilingSentenceZ_iff`, `realize_tilingSentenceG_iff`) for the
syntactic tiling sentences in models $M' \models \mathrm{tilingBaseTheory}\,d\,\pi\,hD$.

## Main declarations

- `Papers.arxiv_2211_07140.realize_isZSetF_iff`,
  `Papers.arxiv_2211_07140.realize_memZSetF_iff`,
  `Papers.arxiv_2211_07140.realize_isGSetF_iff`,
  `Papers.arxiv_2211_07140.realize_memGSetF_iff`: sort and membership realization lemmas for
  internal subsets.
- `Papers.arxiv_2211_07140.InternalZSet.comp`, `Papers.arxiv_2211_07140.InternalGSet.comp`:
  first-order subset comprehension inside models of `tilingBaseTheory`.
- `Papers.arxiv_2211_07140.realize_finTileListSentence_iff`,
  `Papers.arxiv_2211_07140.realize_tilingSentenceZ_iff`,
  `Papers.arxiv_2211_07140.realize_tilingSentenceG_iff`: semantic equivalence between syntactic
  tiling sentences and internal `Tile` membership in `ZVec d M'` and `Grp d M'`.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 196–201, proof lines 444–446): first-order
    tiling sentences and subset comprehension in models of `tilingBaseTheory`.

## Formalization Notes

None.
-/

public section

open Function Set FirstOrder FirstOrder.Language
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### Internal Subset Predicates and Comprehension -/

section Comprehension

private lemma realize_base_mem {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {σ : (TilingLang d).Sentence} (hσ : σ ∈ tilingBaseTheory d π hD) :
    M' ⊨ σ :=
  @Theory.Model.realize_of_mem (TilingLang d) M' _ (tilingBaseTheory d π hD) hM σ hσ

private lemma realize_rel1 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M')
    (R : TilingRel 1) (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (@BoundedFormula.rel (TilingLang d) α n 1 R ![t]).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) R ![t.realize (Sum.elim v xs)] := by
  change Structure.RelMap (L := TilingLang d) R (fun i ↦ (![t] i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap (L := TilingLang d) R) (funext fun i ↦ ?_))
  fin_cases i; rfl

private lemma realize_rel2 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M')
    (R : TilingRel 2) (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) :
    (@BoundedFormula.rel (TilingLang d) α n 2 R ![t₁, t₂]).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) R
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  change Structure.RelMap (L := TilingLang d) R
      (fun i ↦ (![t₁, t₂] i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap (L := TilingLang d) R) (funext fun i ↦ ?_))
  fin_cases i <;> rfl

theorem realize_isZSetF_iff {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isZSetF t).Realize v xs ↔ ∃ S : InternalZSet d M', t.realize (Sum.elim v xs) = S.rep := by
  rw [isZSetF_def, realize_rel1]
  exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨S, hS⟩ ↦ hS ▸ S.mem_rep⟩

theorem realize_memZSetF_iff {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (w : α → M') (xs : Fin n → M')
    (tv ts : (TilingLang d).Term (α ⊕ Fin n)) (v : ZVec d M') (S : InternalZSet d M')
    (hv : tv.realize (Sum.elim w xs) = v.val) (hs : ts.realize (Sum.elim w xs) = S.rep) :
    (memZSetF tv ts).Realize w xs ↔ v ∈ S.carrier := by
  rw [memZSetF_def, realize_rel2, hv, hs]
  exact (S.mem_carrier v).symm

theorem realize_isGSetF_iff {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isGSetF t).Realize v xs ↔ ∃ A : InternalGSet d M', t.realize (Sum.elim v xs) = A.rep := by
  rw [isGSetF_def, realize_rel1]
  exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨A, hA⟩ ↦ hA ▸ A.mem_rep⟩

theorem realize_memGSetF_iff {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (w : α → M') (xs : Fin n → M')
    (tg ts : (TilingLang d).Term (α ⊕ Fin n)) (g : Grp d M') (A : InternalGSet d M')
    (hg : tg.realize (Sum.elim w xs) = g.val) (hs : ts.realize (Sum.elim w xs) = A.rep) :
    (memGSetF tg ts).Realize w xs ↔ g ∈ A.carrier := by
  rw [memGSetF_def, realize_rel2, hg, hs]
  exact (A.mem_carrier g).symm

/-- First-order comprehension for internal subsets of `ZVec d M'`. -/
theorem InternalZSet.comp {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {n : ℕ} (φ : (TilingLang d).BoundedFormula Empty (n + 1)) (xs : Fin n → M') :
    ∃ S : InternalZSet d M',
      ∀ v : ZVec d M', v ∈ S.carrier ↔ φ.Realize Empty.elim (Fin.snoc xs v.val) := by
  let sVar := bvTerm (d := d) (n := n + 1) (Fin.last n)
  let sVar2 := bvTerm (d := d) (n := n + 2) (Fin.castSucc (Fin.last n))
  let elVar := bvTerm (d := d) (n := n + 2) (Fin.last (n + 1))
  let θ : (TilingLang d).BoundedFormula Empty n :=
    ∃' (isZSetF sVar ⊓ ∀' (isZVecF elVar ⟹ (memZSetF elVar sVar2 ⇔ φ.liftAt 1 n)))
  have hmem : θ.alls ∈ tilingBaseTheory d π hD :=
    compAxioms_subset π hD (by rw [compAxioms_def]; exact Or.inl ⟨n, φ, rfl⟩)
  have h := (Sentence.realize_alls θ).mp (realize_base_mem hM hmem) xs
  dsimp only [θ] at h
  rw [BoundedFormula.realize_ex] at h
  obtain ⟨s, hs⟩ := h
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_all] at hs
  obtain ⟨hs_set, hs_iff⟩ := hs
  have hs_set' : Structure.RelMap (L := TilingLang d) .isZSet ![s] := by
    have hr := (realize_isZSetF_iff (d := d) Empty.elim (Fin.snoc xs s) sVar).mp hs_set
    obtain ⟨S, hS⟩ := hr
    have hbv : sVar.realize (Sum.elim Empty.elim (Fin.snoc xs s)) = s := by
      simp [sVar]
    exact (hbv ▸ hS) ▸ S.mem_rep
  refine ⟨⟨s, hs_set'⟩, fun v ↦ ?_⟩
  have hv := hs_iff v.val
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_iff] at hv
  have hel : (isZVecF elVar).Realize Empty.elim (Fin.snoc (Fin.snoc xs s) v.val) :=
    (realize_isZVecF_iff Empty.elim _ elVar).mpr ⟨v, by simp [elVar]⟩
  have hiff := hv hel
  have hmem_v : (memZSetF elVar sVar2).Realize Empty.elim (Fin.snoc (Fin.snoc xs s) v.val) ↔
      v ∈ (⟨s, hs_set'⟩ : InternalZSet d M').carrier :=
    realize_memZSetF_iff Empty.elim _ elVar sVar2 v ⟨s, hs_set'⟩
      (by simp [elVar]) (by simp [sVar2])
  rw [hmem_v, realize_liftAt_one_snoc_snoc] at hiff
  exact hiff

/-- First-order comprehension for internal subsets of `Grp d M'`. -/
theorem InternalGSet.comp {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {n : ℕ} (φ : (TilingLang d).BoundedFormula Empty (n + 1)) (xs : Fin n → M') :
    ∃ A : InternalGSet d M',
      ∀ g : Grp d M', g ∈ A.carrier ↔ φ.Realize Empty.elim (Fin.snoc xs g.val) := by
  let sVar := bvTerm (d := d) (n := n + 1) (Fin.last n)
  let sVar2 := bvTerm (d := d) (n := n + 2) (Fin.castSucc (Fin.last n))
  let elVar := bvTerm (d := d) (n := n + 2) (Fin.last (n + 1))
  let θ : (TilingLang d).BoundedFormula Empty n :=
    ∃' (isGSetF sVar ⊓ ∀' (isGrpF elVar ⟹ (memGSetF elVar sVar2 ⇔ φ.liftAt 1 n)))
  have hmem : θ.alls ∈ tilingBaseTheory d π hD :=
    compAxioms_subset π hD (by rw [compAxioms_def]; exact Or.inr ⟨n, φ, rfl⟩)
  have h := (Sentence.realize_alls θ).mp (realize_base_mem hM hmem) xs
  dsimp only [θ] at h
  rw [BoundedFormula.realize_ex] at h
  obtain ⟨s, hs⟩ := h
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_all] at hs
  obtain ⟨hs_set, hs_iff⟩ := hs
  have hs_set' : Structure.RelMap (L := TilingLang d) .isGSet ![s] := by
    have hr := (realize_isGSetF_iff (d := d) Empty.elim (Fin.snoc xs s) sVar).mp hs_set
    obtain ⟨A, hA⟩ := hr
    have hbv : sVar.realize (Sum.elim Empty.elim (Fin.snoc xs s)) = s := by
      simp [sVar]
    exact (hbv ▸ hA) ▸ A.mem_rep
  refine ⟨⟨s, hs_set'⟩, fun g ↦ ?_⟩
  have hg := hs_iff g.val
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_iff] at hg
  have hel : (isGrpF elVar).Realize Empty.elim (Fin.snoc (Fin.snoc xs s) g.val) :=
    (realize_isGrpF_iff Empty.elim _ elVar).mpr ⟨g, by simp [elVar]⟩
  have hiff := hg hel
  have hmem_g : (memGSetF elVar sVar2).Realize Empty.elim (Fin.snoc (Fin.snoc xs s) g.val) ↔
      g ∈ (⟨s, hs_set'⟩ : InternalGSet d M').carrier :=
    realize_memGSetF_iff Empty.elim _ elVar sVar2 g ⟨s, hs_set'⟩
      (by simp [elVar]) (by simp [sVar2])
  rw [hmem_g, realize_liftAt_one_snoc_snoc] at hiff
  exact hiff

end Comprehension

/-! ### Realization of `finTileListSentence`, `tilingSentenceZ`, and `tilingSentenceG` -/

section TilingSemantics

/-- Semantic characterization of `finTileListSentence` over any sorted pair `(E, S)` inside `M'`.
-/
theorem realize_finTileListSentence_iff {d k : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {E : Type*} [AddCommGroup E] (valE : E → M') (valE_inj : Injective valE)
    {S : Type*} (repS : S → M') (carrierS : S → Set E)
    (sortElem sortSet : TilingRel 1) (memPred : TilingRel 2)
    (addOp : ∀ {m : ℕ}, (TilingLang d).Term (Empty ⊕ Fin m) →
      (TilingLang d).Term (Empty ⊕ Fin m) → (TilingLang d).Term (Empty ⊕ Fin m))
    (tiles : Fin k → List ((TilingLang d).Term Empty))
    (hSortE : ∀ {m : ℕ} (w : Empty → M') (xs : Fin m → M')
      (t : (TilingLang d).Term (Empty ⊕ Fin m)),
      (@BoundedFormula.rel (TilingLang d) Empty m 1 sortElem ![t]).Realize w xs ↔
        ∃ e : E, t.realize (Sum.elim w xs) = valE e)
    (hSortS : ∀ {m : ℕ} (w : Empty → M') (xs : Fin m → M')
      (t : (TilingLang d).Term (Empty ⊕ Fin m)),
      (@BoundedFormula.rel (TilingLang d) Empty m 1 sortSet ![t]).Realize w xs ↔
        ∃ A : S, t.realize (Sum.elim w xs) = repS A)
    (hMem : ∀ {m : ℕ} (w : Empty → M') (xs : Fin m → M')
      (te ts : (TilingLang d).Term (Empty ⊕ Fin m)) (e : E) (A : S),
      te.realize (Sum.elim w xs) = valE e → ts.realize (Sum.elim w xs) = repS A →
      ((@BoundedFormula.rel (TilingLang d) Empty m 2 memPred ![te, ts]).Realize w xs ↔
        e ∈ carrierS A))
    (hAdd : ∀ {m : ℕ} (w : Empty ⊕ Fin m → M')
      (t₁ t₂ : (TilingLang d).Term (Empty ⊕ Fin m)) (e₁ e₂ : E),
      t₁.realize w = valE e₁ → t₂.realize w = valE e₂ →
      (addOp t₁ t₂).realize w = valE (e₁ + e₂))
    (hTiles : ∀ j t, t ∈ tiles j → ∃ e : E, t.realize Empty.elim = valE e) :
    M' ⊨ finTileListSentence (d := d) sortElem sortSet memPred addOp tiles ↔
      ∃ A : Fin k → S,
        (fun j ↦ carrierS (A j)) ∈
          Tile (fun j ↦ { e : E | ∃ t ∈ tiles j, t.realize Empty.elim = valE e }) Set.univ := by
  classical
  let F_eval : Fin k → Set E := fun j ↦ { e : E | ∃ t ∈ tiles j, t.realize Empty.elim = valE e }
  rw [finTileListSentence_def, realize_exs]
  simp only [BoundedFormula.realize_inf]
  constructor
  · rintro ⟨ys, ⟨⟨⟨hSets, hDS⟩, hDisj⟩, hCov⟩⟩
    have hS_exists : ∀ j : Fin k, ∃ A : S, ys j = repS A := by
      intro j
      rw [realize_listConj] at hSets
      have hj := hSets (BoundedFormula.rel sortSet ![bvTerm (d := d) j])
        (List.mem_ofFn.mpr ⟨j, rfl⟩)
      exact (hSortS Empty.elim ys (bvTerm j)).mp hj |>.imp fun A hA ↦ (by simpa using hA)
    let A : Fin k → S := fun j ↦ (hS_exists j).choose
    have hA_rep : ∀ j, ys j = repS (A j) := fun j ↦ (hS_exists j).choose_spec
    refine ⟨A, ?_⟩
    rw [mem_tile_iff]
    refine ⟨fun j ↦ isDirectSum_add_iff.mpr ?_, fun i j hij ↦ ?_, ?_⟩
    · rintro f₁ ⟨t₁, ht₁, hf₁⟩ a₁ ha₁ f₂ ⟨t₂, ht₂, hf₂⟩ a₂ ha₂ heq
      rw [realize_listConj] at hDS
      have hDj := hDS _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
      rw [realize_listConj] at hDj
      have h12 := hDj _ (List.mem_flatMap.mpr ⟨t₁, ht₁, List.mem_map.mpr ⟨t₂, ht₂, rfl⟩⟩)
      simp_rw [BoundedFormula.realize_all] at h12
      let w : Fin (k + 2) → M' := Fin.snoc (Fin.snoc ys (valE a₁)) (valE a₂)
      have ha1_val : (bvTerm (d := d) (n := k + 2) (Fin.castSucc (Fin.last k))).realize
          (Sum.elim Empty.elim w) = valE a₁ := by
        simp [w]
      have ha2_val : (bvTerm (d := d) (n := k + 2) (Fin.last (k + 1))).realize
          (Sum.elim Empty.elim w) = valE a₂ := by
        simp [w]
      have hyj_val : (bvTerm (d := d) (n := k + 2) j.castSucc.castSucc).realize
          (Sum.elim Empty.elim w) = repS (A j) := by
        simp [w, hA_rep j]
      have hinst := h12 (valE a₁) (valE a₂)
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEqual] at hinst
      have ht1_val : (liftEmptyTerm t₁).realize (Sum.elim Empty.elim w) = valE f₁ :=
        (realize_liftEmptyTerm t₁ w).trans hf₁
      have ht2_val : (liftEmptyTerm t₂).realize (Sum.elim Empty.elim w) = valE f₂ :=
        (realize_liftEmptyTerm t₂ w).trans hf₂
      have hsum_eq :
          (addOp (liftEmptyTerm t₁)
            (bvTerm (d := d) (n := k + 2) (Fin.castSucc (Fin.last k)))).realize
              (Sum.elim Empty.elim w) =
          (addOp (liftEmptyTerm t₂)
            (bvTerm (d := d) (n := k + 2) (Fin.last (k + 1)))).realize
              (Sum.elim Empty.elim w) := by
        rw [hAdd _ _ _ f₁ a₁ ht1_val ha1_val, hAdd _ _ _ f₂ a₂ ht2_val ha2_val, heq]
      obtain ⟨hfeq, haeq⟩ := hinst
        ((hSortE Empty.elim w _).mpr ⟨a₁, ha1_val⟩)
        ((hSortE Empty.elim w _).mpr ⟨a₂, ha2_val⟩)
        ((hMem Empty.elim w _ _ a₁ (A j) ha1_val hyj_val).mpr ha₁)
        ((hMem Empty.elim w _ _ a₂ (A j) ha2_val hyj_val).mpr ha₂)
        hsum_eq
      exact ⟨valE_inj (ht1_val ▸ ht2_val ▸ hfeq), valE_inj (ha1_val ▸ ha2_val ▸ haeq)⟩
    · rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨f₁, ⟨t₁, ht₁, hf₁⟩, a₁, ha₁, rfl⟩ ⟨f₂, ⟨t₂, ht₂, hf₂⟩, a₂, ha₂, heq⟩
      rw [realize_listConj] at hDisj
      have hDi := hDisj _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [realize_listConj] at hDi
      have hDij := hDi _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
      simp only [hij, ↓reduceDIte] at hDij
      rw [realize_listConj] at hDij
      have h12 := hDij _ (List.mem_flatMap.mpr ⟨t₁, ht₁, List.mem_map.mpr ⟨t₂, ht₂, rfl⟩⟩)
      simp_rw [BoundedFormula.realize_all] at h12
      let w : Fin (k + 2) → M' := Fin.snoc (Fin.snoc ys (valE a₁)) (valE a₂)
      have ha1_val : (bvTerm (d := d) (n := k + 2) (Fin.castSucc (Fin.last k))).realize
          (Sum.elim Empty.elim w) = valE a₁ := by
        simp [w]
      have ha2_val : (bvTerm (d := d) (n := k + 2) (Fin.last (k + 1))).realize
          (Sum.elim Empty.elim w) = valE a₂ := by
        simp [w]
      have hyi_val : (bvTerm (d := d) (n := k + 2) i.castSucc.castSucc).realize
          (Sum.elim Empty.elim w) = repS (A i) := by
        simp [w, hA_rep i]
      have hyj_val : (bvTerm (d := d) (n := k + 2) j.castSucc.castSucc).realize
          (Sum.elim Empty.elim w) = repS (A j) := by
        simp [w, hA_rep j]
      have ht1_val : (liftEmptyTerm t₁).realize (Sum.elim Empty.elim w) = valE f₁ :=
        (realize_liftEmptyTerm t₁ w).trans hf₁
      have ht2_val : (liftEmptyTerm t₂).realize (Sum.elim Empty.elim w) = valE f₂ :=
        (realize_liftEmptyTerm t₂ w).trans hf₂
      have hinst := h12 (valE a₁) (valE a₂)
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual] at hinst
      apply hinst
        ((hSortE Empty.elim w _).mpr ⟨a₁, ha1_val⟩)
        ((hSortE Empty.elim w _).mpr ⟨a₂, ha2_val⟩)
        ((hMem Empty.elim w _ _ a₁ (A i) ha1_val hyi_val).mpr ha₁)
        ((hMem Empty.elim w _ _ a₂ (A j) ha2_val hyj_val).mpr ha₂)
      rw [hAdd _ _ _ f₁ a₁ ht1_val ha1_val, hAdd _ _ _ f₂ a₂ ht2_val ha2_val]
      exact congrArg valE heq.symm
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rw [BoundedFormula.realize_all] at hCov
      have hx := hCov (valE x)
      rw [BoundedFormula.realize_imp, realize_listDisj] at hx
      have hx' := hx ((hSortE Empty.elim _ _).mpr ⟨x, by simp⟩)
      simp only [List.mem_ofFn] at hx'
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hx'
      rw [realize_listDisj] at hj
      simp only [List.mem_map] at hj
      obtain ⟨_, ⟨t, ht, rfl⟩, htx⟩ := hj
      rw [BoundedFormula.realize_ex] at htx
      obtain ⟨a, ha⟩ := htx
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual] at ha
      obtain ⟨⟨ha_sort, ha_mem⟩, ha_eq⟩ := ha
      obtain ⟨e_a, he_a⟩ := (hSortE Empty.elim _ _).mp ha_sort
      have ha_bv : (bvTerm (d := d) (n := k + 2) (Fin.last (k + 1))).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ys (valE x)) a)) = valE e_a :=
        he_a
      have hj_bv : (bvTerm (d := d) (n := k + 2) j.castSucc.castSucc).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ys (valE x)) a)) = repS (A j) := by
        simp [hA_rep j]
      have ha_car : e_a ∈ carrierS (A j) :=
        (hMem Empty.elim _ _ _ e_a (A j) ha_bv hj_bv).mp ha_mem
      obtain ⟨f, hf⟩ := hTiles j t ht
      have ht_val : (liftEmptyTerm t).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ys (valE x)) a)) = valE f :=
        (realize_liftEmptyTerm t _).trans hf
      have hx_bv : (bvTerm (d := d) (n := k + 2) (Fin.castSucc (Fin.last k))).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ys (valE x)) a)) = valE x := by
        simp
      rw [hAdd _ _ _ f e_a ht_val ha_bv, hx_bv] at ha_eq
      exact ⟨j, f, ⟨t, ht, hf⟩, e_a, ha_car, valE_inj ha_eq⟩
  · rintro ⟨A, hA⟩
    rw [mem_tile_iff] at hA
    obtain ⟨hds, hdisj, hunion⟩ := hA
    refine ⟨fun j ↦ repS (A j), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [realize_listConj]
      intro φ hφ
      simp only [List.mem_ofFn] at hφ
      obtain ⟨j, rfl⟩ := hφ
      exact (hSortS Empty.elim _ (bvTerm j)).mpr ⟨A j, by simp⟩
    · rw [realize_listConj]
      intro φ hφ
      simp only [List.mem_ofFn] at hφ
      obtain ⟨j, rfl⟩ := hφ
      rw [realize_listConj]
      intro ψ hψ
      simp only [List.mem_flatMap, List.mem_map] at hψ
      obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hψ
      simp_rw [BoundedFormula.realize_all]
      intro x₁ x₂
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEqual]
      intro hx1 hx2 hm1 hm2 hsum
      obtain ⟨e₁, he₁⟩ := (hSortE Empty.elim _ _).mp hx1
      obtain ⟨e₂, he₂⟩ := (hSortE Empty.elim _ _).mp hx2
      have he1' : x₁ = valE e₁ := by simpa using he₁
      have he2' : x₂ = valE e₂ := by simpa using he₂
      have hm1' : e₁ ∈ carrierS (A j) :=
        (hMem Empty.elim _ _ _ e₁ (A j) he₁ (by simp)).mp hm1
      have hm2' : e₂ ∈ carrierS (A j) :=
        (hMem Empty.elim _ _ _ e₂ (A j) he₂ (by simp)).mp hm2
      obtain ⟨f₁, hf₁⟩ := hTiles j t₁ ht₁
      obtain ⟨f₂, hf₂⟩ := hTiles j t₂ ht₂
      have ht1_val : (liftEmptyTerm t₁).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (fun j ↦ repS (A j)) x₁) x₂)) = valE f₁ :=
        (realize_liftEmptyTerm t₁ _).trans hf₁
      have ht2_val : (liftEmptyTerm t₂).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (fun j ↦ repS (A j)) x₁) x₂)) = valE f₂ :=
        (realize_liftEmptyTerm t₂ _).trans hf₂
      rw [hAdd _ _ _ f₁ e₁ ht1_val he₁, hAdd _ _ _ f₂ e₂ ht2_val he₂] at hsum
      obtain ⟨rfl, rfl⟩ := (isDirectSum_add_iff.mp (hds j)) f₁ ⟨t₁, ht₁, hf₁⟩ e₁ hm1'
        f₂ ⟨t₂, ht₂, hf₂⟩ e₂ hm2' (valE_inj hsum)
      exact ⟨ht1_val.trans ht2_val.symm, by simp [he1'.trans he2'.symm]⟩
    · rw [realize_listConj]
      intro φ₁ hφ₁
      simp only [List.mem_ofFn] at hφ₁
      obtain ⟨i, rfl⟩ := hφ₁
      rw [realize_listConj]
      intro φ₂ hφ₂
      simp only [List.mem_ofFn] at hφ₂
      obtain ⟨j, rfl⟩ := hφ₂
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceDIte]
        rw [realize_listConj]
        intro ψ hψ
        simp only [List.mem_flatMap, List.mem_map] at hψ
        obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hψ
        simp_rw [BoundedFormula.realize_all]
        intro x₁ x₂
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not,
          BoundedFormula.realize_bdEqual]
        intro hx1 hx2 hm1 hm2 hsum
        obtain ⟨e₁, he₁⟩ := (hSortE Empty.elim _ _).mp hx1
        obtain ⟨e₂, he₂⟩ := (hSortE Empty.elim _ _).mp hx2
        have hm1' : e₁ ∈ carrierS (A i) :=
          (hMem Empty.elim _ _ _ e₁ (A i) he₁ (by simp)).mp hm1
        have hm2' : e₂ ∈ carrierS (A j) :=
          (hMem Empty.elim _ _ _ e₂ (A j) he₂ (by simp)).mp hm2
        obtain ⟨f₁, hf₁⟩ := hTiles i t₁ ht₁
        obtain ⟨f₂, hf₂⟩ := hTiles j t₂ ht₂
        have ht1_val : (liftEmptyTerm t₁).realize
            (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (fun j ↦ repS (A j)) x₁) x₂)) = valE f₁ :=
          (realize_liftEmptyTerm t₁ _).trans hf₁
        have ht2_val : (liftEmptyTerm t₂).realize
            (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (fun j ↦ repS (A j)) x₁) x₂)) = valE f₂ :=
          (realize_liftEmptyTerm t₂ _).trans hf₂
        rw [hAdd _ _ _ f₁ e₁ ht1_val he₁, hAdd _ _ _ f₂ e₂ ht2_val he₂] at hsum
        exact Set.disjoint_left.mp (hdisj hij)
          ⟨f₁, ⟨t₁, ht₁, hf₁⟩, e₁, hm1', rfl⟩
          ⟨f₂, ⟨t₂, ht₂, hf₂⟩, e₂, hm2', (valE_inj hsum).symm⟩
    · rw [BoundedFormula.realize_all]
      intro x
      rw [BoundedFormula.realize_imp, realize_listDisj]
      intro hx
      obtain ⟨e, he⟩ := (hSortE Empty.elim _ _).mp hx
      have he' : x = valE e := by simpa using he
      have he_mem : e ∈ ⋃ j, F_eval j + carrierS (A j) := hunion ▸ Set.mem_univ e
      obtain ⟨_, ⟨j, rfl⟩, f, ⟨t, ht, hf⟩, a, ha, hfa⟩ := he_mem
      refine ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
      rw [realize_listDisj]
      refine ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      rw [BoundedFormula.realize_ex]
      refine ⟨valE a, ?_⟩
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual]
      have ha_bv : (bvTerm (d := d) (n := k + 2) (Fin.last (k + 1))).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (fun j ↦ repS (A j)) x) (valE a))) =
          valE a := by
        simp
      have ht_val : (liftEmptyTerm t).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (fun j ↦ repS (A j)) x) (valE a))) =
          valE f :=
        (realize_liftEmptyTerm t _).trans hf
      have hx_bv : (bvTerm (d := d) (n := k + 2) (Fin.castSucc (Fin.last k))).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (fun j ↦ repS (A j)) x) (valE a))) =
          valE e := by
        simp [he']
      refine ⟨⟨(hSortE Empty.elim _ _).mpr ⟨a, ha_bv⟩,
        (hMem Empty.elim _ _ _ a (A j) ha_bv (by simp)).mpr ha⟩, ?_⟩
      rw [hAdd _ _ _ f a ht_val ha_bv, hx_bv]
      exact congrArg valE hfa

/-- Exact semantic characterization of `tilingSentenceZ F_tilde` in any model
$M' \models \mathrm{tilingBaseTheory}\,d\,\pi\,hD$. -/
theorem realize_tilingSentenceZ_iff {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (F_tilde : Fin k → Finset (Fin d → ℤ)) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    M' ⊨ tilingSentenceZ F_tilde ↔
      ∃ A : Fin k → InternalZSet d M',
        (fun j ↦ (A j).carrier) ∈
          Tile (fun j ↦ castVec hM '' (F_tilde j : Set (Fin d → ℤ))) Set.univ := by
  intro _
  let tiles : Fin k → List ((TilingLang d).Term Empty) :=
    fun j ↦ (F_tilde j).toList.map vecTerm
  have hiff := realize_finTileListSentence_iff (d := d) (k := k) (M' := M')
    (E := ZVec d M') ZVec.val (fun _ _ h ↦ ZVec.ext h)
    (S := InternalZSet d M') InternalZSet.rep InternalZSet.carrier
    .isZVec .isZSet .memZSet vecAddT tiles
    (fun w xs t ↦ realize_isZVecF_iff w xs t)
    (fun w xs t ↦ realize_isZSetF_iff w xs t)
    (fun w xs te ts e S he hs ↦ realize_memZSetF_iff w xs te ts e S he hs)
    (fun w t₁ t₂ e₁ e₂ h₁ h₂ ↦ by
      have ha := realize_vecAddT hM w t₁ t₂ e₁ e₂ h₁ h₂
      dsimp only at ha
      exact ha)
    (fun j t ht ↦ by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
      exact ⟨castVec hM u, realize_vecTerm hM Empty.elim u⟩)
  rw [tilingSentenceZ_def]
  refine hiff.trans ?_
  have hF : (fun j : Fin k ↦ { e : ZVec d M' | ∃ t ∈ tiles j, t.realize Empty.elim = e.val }) =
      fun j : Fin k ↦ castVec hM '' (F_tilde j : Set (Fin d → ℤ)) := by
    ext j e
    simp only [tiles, Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, Set.mem_image,
      Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, he⟩
      rw [realize_vecTerm hM] at he
      exact ⟨u, hu, ZVec.ext he⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨vecTerm u, ⟨u, hu, rfl⟩, realize_vecTerm hM Empty.elim u⟩
  rw [hF]

/-- Exact semantic characterization of `tilingSentenceG π hsurj hD F` in any model
$M' \models \mathrm{tilingBaseTheory}\,d\,\pi\,hD$. -/
theorem realize_tilingSentenceG_iff {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (F : Fin k → Finset Γ) :
    let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
    M' ⊨ tilingSentenceG π hsurj hD F ↔
      ∃ A : Fin k → InternalGSet d M',
        (fun j ↦ (A j).carrier) ∈
          Tile (fun j ↦ piM hM '' (castVec hM ''
            (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ)))) Set.univ := by
  intro _
  let tiles : Fin k → List ((TilingLang d).Term Empty) :=
    fun j ↦ (F j).toList.map fun g ↦ grpTerm (cosetRep π hsurj hD g)
  have hiff := realize_finTileListSentence_iff (d := d) (k := k) (M' := M')
    (E := Grp d M') Grp.val (fun _ _ h ↦ Grp.ext h)
    (S := InternalGSet d M') InternalGSet.rep InternalGSet.carrier
    .isGrp .isGSet .memGSet addGrpT tiles
    (fun w xs t ↦ realize_isGrpF_iff w xs t)
    (fun w xs t ↦ realize_isGSetF_iff w xs t)
    (fun w xs te ts e A he hs ↦ realize_memGSetF_iff w xs te ts e A he hs)
    (fun w t₁ t₂ e₁ e₂ h₁ h₂ ↦ by
      have ha := realize_addGrpT hM w t₁ t₂ e₁ e₂ h₁ h₂
      dsimp only at ha
      exact ha)
    (fun j t ht ↦ by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp ht
      exact ⟨piM hM (castVec hM (cosetRep π hsurj hD g)),
        realize_grpTerm hM Empty.elim (cosetRep π hsurj hD g)⟩)
  rw [tilingSentenceG_def]
  refine hiff.trans ?_
  have hF : (fun j : Fin k ↦ { e : Grp d M' | ∃ t ∈ tiles j, t.realize Empty.elim = e.val }) =
      fun j : Fin k ↦ piM hM '' (castVec hM ''
        (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ))) := by
    ext j e
    simp only [tiles, Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, Set.mem_image,
      Finset.mem_coe, mem_cosetLiftFinset_iff]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, he⟩
      rw [realize_grpTerm hM] at he
      exact ⟨castVec hM (cosetRep π hsurj hD g),
        ⟨cosetRep π hsurj hD g, ⟨g, hg, rfl⟩, rfl⟩, Grp.ext he⟩
    · rintro ⟨_, ⟨u, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact ⟨grpTerm (cosetRep π hsurj hD g), ⟨g, hg, rfl⟩,
        realize_grpTerm hM Empty.elim _⟩
  rw [hF]

end TilingSemantics

end Papers.arxiv_2211_07140

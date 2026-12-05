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

public import Papers.arxiv_2211_06851.WindowLines
public import PaperLib.Algebra.Lie.ParabolicAdjoint.WeierstrassSection
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Composite Lines in Neighbouring-Column Windows and Benlolo--Sanderson Restriction

Formalizes the uniqueness of the disjoint composite line family $\mathscr{U}^t[C, C']$ in
neighbouring-column windows and the restriction of Benlolo--Sanderson invariants along the
canonical affine slice $e + V$ over any commutative ring.

## Main declarations and source correspondence (`main.tex`)

- §§5.7–5.8 (L950–1008): `IsCompositeLine`, `IsCompositeLineFamily`, `IsWindowMatching`,
  `OneLineOrNeighbourStar`, `canonicalWindowMatching`, `windowMatching_eq_canonical`,
  `compositeLineFamilyEquivWindowMatching`, `existsUnique_compositeLineFamily_oneLines_and_star`
  (Proposition 5.7), `existsUnique_compositeLineFamily`, `canonicalBsTopPerm`,
  `existsUnique_bsTopIdx_perm` (Theorem 5.8).
- §5.9 (L1009–1018) and witnesses: `bsInvariantGen`, `no_line_top_to_bot_bs`, `bsSliceSign`,
  `eval_benloloSandersonPoly_slice`, `invariantRestrictionHom_bsInvariantGen`,
  `example121_compositeLines_and_bsRestriction`.
-/

@[expose] public section

namespace Papers.arxiv_2211_06851

open LieAlgebra.SpecialLinear
  (NilradicalIdx nilradicalToMatrix nilradicalToMatrix_apply nilradicalToMatrix_apply_of_le
   derivedParabolicSubgroup IsNeighbouringBlock isNeighbouringBlock_def
   BsRowIdx BsColIdx bsRowColEquiv BsTopIdx bsTopSubmatrix bsTopSubmatrix_apply
   bsMatrix bsMatrix_map bsUniversalMatrix benloloSandersonPoly benloloSandersonPoly_def
   eval_benloloSandersonPoly benloloSandersonPoly_mem_fixedPoints
   eval_benloloSandersonPoly_eq_det_topSubmatrix index_bsRowColEquiv_of_eq
   bsRowColEquiv_apply_of_gt bsRowColEquiv_symm_apply_of_lt)

/-! ### Section 3: Composite Lines, Window Matchings, and Uniqueness -/

section CompositeLinesSection
variable {n : ℕ}

/-- A composite line in $R^t[C_p, C_q]$ for an edge relation `R`: a nonempty chain starting in
column $p$, ending in column $q$, staying inside $R^t[C_p, C_q]$, and advancing by `R`. -/
def IsCompositeLine (c : Composition n) (p q : Fin c.length) (R : Fin n → Fin n → Prop)
    (l : List (Fin n)) : Prop :=
  ∃ hne : l ≠ [], colOf c (l.head hne) = p ∧ colOf c (l.getLast hne) = q ∧
    (∀ x ∈ l, InWindowClosed c p q x) ∧ l.IsChain R

/-- A disjoint family of composite lines covering every box of $R^t[C_p, C_q]$. -/
def IsCompositeLineFamily (c : Composition n) (p q : Fin c.length) (R : Fin n → Fin n → Prop)
    (F : Finset (List (Fin n))) : Prop :=
  (∀ l ∈ F, IsCompositeLine c p q R l) ∧
  (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → List.Disjoint l₁ l₂) ∧
  (∀ b : Fin n, InWindowClosed c p q b → ∃ l ∈ F, b ∈ l)

/-- A bijection $R^t[C_p, C_q[ \simeq R^t]C_p, C_q]$ whose matched pairs satisfy `R`. -/
def IsWindowMatching (c : Composition n) (p q : Fin c.length) (R : Fin n → Fin n → Prop)
    (M : {a : Fin n // InWindowLeftClosed c p q a} ≃
      {b : Fin n // InWindowRightClosed c p q b}) : Prop :=
  ∀ a : {a : Fin n // InWindowLeftClosed c p q a}, R a.1 (M a).1

private lemma preceqLt_of_starLine_of_oneLine (c : Composition n) {a a' w : Fin n}
    (h1 : oneLine c a w) (hs : starLine c a' w) : PreceqLt c a' a := by
  rcases (starLine_iff c a' w).mp hs with ⟨s, rfl, rfl⟩
  obtain ⟨hj, hcol, hrow⟩ := (oneLine_iff_coords c a (starTarget c s)).mp h1
  rw [colOf_starTarget] at hcol; have hspos := starIdxPos c s
  have hcol_val : s.1.val = (finColOf c a).val + 1 := by
    simpa only [Fin.val_mk] using congrArg Fin.val hcol
  have hfc_eq : finColOf c a = ⟨s.1.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hblk_eq : c.blocksFun ⟨(finColOf c a).val + 1, hj⟩ = c.blocksFun s.1 :=
    congrArg c.blocksFun hcol.symm
  rw [rowOf_starTarget, hblk_eq] at hrow; have hpos := c.one_le_blocksFun s.1
  have hfr_eq : finRowOf c a = c.blocksFun s.1 := by
    rcases hrow with ⟨heq, _⟩ | ⟨_, hrow'⟩
    · exact heq.symm
    · exact absurd (hcol ▸ s.2)
        (not_hasLeftNeighbour_of_finRowOf_add_one_eq_blocksFun_succ hj (by rw [hblk_eq]; omega))
  exact compTableauInf_col_strictMono_preceq c ⟨s.1.val - 1, by omega⟩
    (show c.blocksFun s.1 - 1 < c.blocksFun s.1 by omega)
    (compTableauInf_prev_starSource c s)
    (by rw [← hfc_eq, ← hfr_eq]; exact compTableauInf_finColOf_finRowOf c a)

/-- The restricted edge relation consisting of all $1$-lines together with the single neighbouring
$\ast$-line $\ell_\ast$ for `(p, q)`. -/
def OneLineOrNeighbourStar (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) (a b : Fin n) : Prop :=
  oneLine c a b ∨ (a = starSource c (neighbourStarIdx c hpq) ∧
    b = starTarget c (neighbourStarIdx c hpq))

/-- Underlying function of `canonicalWindowMatching`. -/
noncomputable def canonicalWindowFun (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) (a : {a : Fin n // InWindowLeftClosed c p q a}) :
    {b : Fin n // InWindowRightClosed c p q b} := by
  classical
  exact if h : a.1 = starSource c (neighbourStarIdx c hpq) then
    ⟨starTarget c (neighbourStarIdx c hpq), ((right_oneLine_inWindowLeftClosed c hpq a.2).1 h).2.1⟩
  else
    let hb := ((right_oneLine_inWindowLeftClosed c hpq a.2).2 h).1
    ⟨hb.choose, ((right_oneLine_inWindowLeftClosed c hpq a.2).2 h).2 hb.choose hb.choose_spec.1⟩

lemma canonicalWindowFun_rel (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) (a : {a : Fin n // InWindowLeftClosed c p q a}) :
    OneLineOrNeighbourStar c hpq a.1 (canonicalWindowFun c hpq a).1 := by
  classical
  dsimp only [canonicalWindowFun]; split_ifs with h
  · exact Or.inr ⟨h, rfl⟩
  · exact Or.inl (((right_oneLine_inWindowLeftClosed c hpq a.2).2 h).1.choose_spec.1)

private lemma exists_oneLine_pred_of_inWindowRightClosed (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) {b : Fin n} (hb : InWindowRightClosed c p q b)
    (hne_bq : b ≠ starTarget c (neighbourStarIdx c hpq)) :
    ∃ a : Fin n, InWindowLeftClosed c p q a ∧ oneLine c a b := by
  by_cases hbq : colOf c b = q
  · let r : Fin (c.blocksFun q) := ⟨rowOf c b, (rowOf_lt_blocksFun c b).trans_eq (congrArg _ hbq)⟩
    have hb_eq : b = c.embedding q r := eq_of_colOf_eq_of_rowOf_eq c
      (hbq.trans (colOf_embedding c q r).symm) (rowOf_embedding c q r).symm
    have hq := existsUnique_left_line_from_rightNeighbour c hpq r
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt r.isLt) with hr_lt | hr_eq
    · obtain ⟨a, ⟨ha_win, hline⟩, _⟩ := (hq.1 hr_lt).1
      exact ⟨a, ha_win, hb_eq ▸ ((hq.1 hr_lt).2 a ha_win hline).1⟩
    · exact absurd (hb_eq.trans (hq.2 hr_eq).1) hne_bq
  · obtain ⟨⟨a, ha, _⟩, ha_win⟩ :=
      existsUnique_left_oneLine_inWindowOpen c hpq ⟨hb.1, lt_of_le_of_ne hb.2.1 hbq, hb.2.2⟩
    exact ⟨a, ha_win a ha, ha⟩

/-- The canonical window matching $M_0$ on $R^t[C_p, C_q[ \simeq R^t]C_p, C_q]$ using $\ell_\ast$
and all $1$-lines inside the window. -/
noncomputable def canonicalWindowMatching (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) :
    {a : Fin n // InWindowLeftClosed c p q a} ≃ {b : Fin n // InWindowRightClosed c p q b} :=
  Equiv.ofBijective (canonicalWindowFun c hpq) <| by
    classical
    let s := neighbourStarIdx c hpq
    have hno_bq : ∀ a : {a : Fin n // InWindowLeftClosed c p q a},
        ¬ oneLine c a.1 (starTarget c s) := fun a h1 ↦
      ((existsUnique_left_line_from_rightNeighbour c hpq ⟨c.blocksFun q - 1,
        Nat.sub_lt (c.one_le_blocksFun q) zero_lt_one⟩).2
        (Nat.sub_add_cancel (c.one_le_blocksFun q))).2.2 a.1 a.2 (Or.inl h1) |>.2.2 h1
    refine ⟨fun a₁ a₂ heq ↦ ?_, fun b ↦ ?_⟩
    · have hval : (canonicalWindowFun c hpq a₁).1 = (canonicalWindowFun c hpq a₂).1 :=
        congrArg Subtype.val heq
      rcases canonicalWindowFun_rel c hpq a₁ with h1 | ⟨hs1, ht1⟩ <;>
        rcases canonicalWindowFun_rel c hpq a₂ with h2 | ⟨hs2, ht2⟩
      · exact Subtype.ext (oneLine_inj_left c h1 (hval ▸ h2))
      · exact absurd (ht2 ▸ hval ▸ h1) (hno_bq a₁)
      · exact absurd (ht1 ▸ hval.symm ▸ h2) (hno_bq a₂)
      · exact Subtype.ext (hs1.trans hs2.symm)
    · by_cases hbq : b.1 = starTarget c s
      · refine ⟨⟨starSource c s, starSource_inWindowLeftClosed c hpq⟩, Subtype.ext ?_⟩
        dsimp only [canonicalWindowFun]; rw [dite_eq_left rfl]; exact hbq.symm
      · obtain ⟨a, ha_win, hone⟩ := exists_oneLine_pred_of_inWindowRightClosed c hpq b.2 hbq
        have hne : a ≠ starSource c s := fun heq ↦ absurd
          (lt_of_le_of_lt b.2.2.1
            (((right_oneLine_inWindowLeftClosed c hpq ha_win).1 heq).2.2 b.1 hone)) (lt_irrefl _)
        refine ⟨⟨a, ha_win⟩, Subtype.ext ?_⟩
        dsimp only [canonicalWindowFun]; rw [dite_eq_right hne]
        exact oneLine_inj_right c
          (((right_oneLine_inWindowLeftClosed c hpq ha_win).2 hne).1.choose_spec.1) hone

lemma canonicalWindowMatching_rel (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) (a : {a : Fin n // InWindowLeftClosed c p q a}) :
    OneLineOrNeighbourStar c hpq a.1 (canonicalWindowMatching c hpq a).1 :=
  canonicalWindowFun_rel c hpq a

/-- Any window matching using arbitrary lines (`oneLine ∨ starLine`) must equal the canonical
matching `canonicalWindowMatching c hpq`. -/
theorem windowMatching_eq_canonical (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q)
    {M : {a : Fin n // InWindowLeftClosed c p q a} ≃ {b : Fin n // InWindowRightClosed c p q b}}
    (hM : IsWindowMatching c p q (fun a b ↦ oneLine c a b ∨ starLine c a b) M) :
    M = canonicalWindowMatching c hpq := by
  classical
  let s := neighbourStarIdx c hpq
  let bq : {b : Fin n // InWindowRightClosed c p q b} := ⟨starTarget c s,
    ((right_oneLine_inWindowLeftClosed c hpq (starSource_inWindowLeftClosed c hpq)).1 rfl).2.1⟩
  have hq_bot := (existsUnique_left_line_from_rightNeighbour c hpq
    ⟨c.blocksFun q - 1, Nat.sub_lt (c.one_le_blocksFun q) zero_lt_one⟩).2
    (Nat.sub_add_cancel (c.one_le_blocksFun q))
  have hbq_eq : bq.1 = c.embedding q ⟨c.blocksFun q - 1,
      Nat.sub_lt (c.one_le_blocksFun q) zero_lt_one⟩ := hq_bot.1.symm
  have hM_bq : (M.symm bq).1 = starSource c s :=
    (hq_bot.2.2 (M.symm bq).1 (M.symm bq).2 (by
      have h := hM (M.symm bq); rw [Equiv.apply_symm_apply, hbq_eq] at h; exact h)).1
  let S := Finset.univ.filter fun a : {a : Fin n // InWindowLeftClosed c p q a} ↦
    a.1 ≠ starSource c s ∧ starLine c a.1 (M a).1
  have hS_empty : S = ∅ := by
    by_contra hne
    obtain ⟨a, haS, hmin⟩ := Finset.exists_min_image S (fun x ↦ (preceqRank c x.1).val)
      (Finset.nonempty_iff_ne_empty.mpr hne)
    obtain ⟨ha_ne, ha_star⟩ := (Finset.mem_filter.mp haS).2
    obtain ⟨⟨w, haw, _⟩, hw_win⟩ := (right_oneLine_inWindowLeftClosed c hpq a.2).2 ha_ne
    let wb : {b : Fin n // InWindowRightClosed c p q b} := ⟨w, hw_win w haw⟩
    have hwb_ne : wb ≠ bq := fun heq ↦ by
      have hw_eq : w = c.embedding q ⟨c.blocksFun q - 1,
          Nat.sub_lt (c.one_le_blocksFun q) zero_lt_one⟩ :=
        (congrArg Subtype.val heq).trans hbq_eq
      exact (hq_bot.2.2 a.1 a.2 (Or.inl (hw_eq ▸ haw))).2.2 (hw_eq ▸ haw)
    let a' := M.symm wb
    have ha'_ne : a'.1 ≠ starSource c s := fun heq ↦ hwb_ne <| by
      have h1 : M a' = wb := Equiv.apply_symm_apply M wb
      have h2 : a' = M.symm bq := Subtype.ext (heq.trans hM_bq.symm)
      rw [h2, Equiv.apply_symm_apply] at h1; exact h1.symm
    have hrel' : oneLine c a'.1 w ∨ starLine c a'.1 w := by simpa [a', wb] using hM a'
    have ha'_star : starLine c a'.1 w := hrel'.resolve_left fun h1 ↦
      not_oneLine_and_starLine c haw ((show (M a).1 = w by
        rw [← Subtype.ext (oneLine_inj_left c h1 haw)]
        exact congrArg Subtype.val (M.apply_symm_apply wb)) ▸ ha_star)
    have hlt := (preceqLt_iff_preceqRank_lt c a'.1 a.1).mp
      (preceqLt_of_starLine_of_oneLine c haw ha'_star)
    have hle := hmin a' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ha'_ne, by simpa [a', wb] using ha'_star⟩)
    omega
  refine Equiv.ext fun a ↦ Subtype.ext ?_
  have ha_notS : a ∉ S := hS_empty ▸ Finset.notMem_empty a
  by_cases ha_src : a.1 = starSource c s
  · have hM_val : (M a).1 = starTarget c s := by
      have h1 : a = M.symm bq := Subtype.ext (ha_src.trans hM_bq.symm)
      rw [h1, Equiv.apply_symm_apply]
    have hC_val : (canonicalWindowMatching c hpq a).1 = starTarget c s := by
      rcases canonicalWindowMatching_rel c hpq a with h1 | ⟨_, ht⟩
      · exact absurd (lt_of_le_of_lt (canonicalWindowMatching c hpq a).2.2.1
          (((right_oneLine_inWindowLeftClosed c hpq a.2).1 ha_src).2.2 _ h1)) (lt_irrefl _)
      · exact ht
    exact hM_val.trans hC_val.symm
  · exact oneLine_inj_right c
      ((hM a).resolve_right fun hs ↦
        ha_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_src, hs⟩))
      ((canonicalWindowMatching_rel c hpq a).resolve_right fun ⟨hs, _⟩ ↦ ha_src hs)

lemma isChain_col_lt (c : Composition n) {R : Fin n → Fin n → Prop}
    (hR_col : ∀ a b, R a b → colOf c a < colOf c b) :
    ∀ {l : List (Fin n)}, l.IsChain R →
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j → colOf c l[i] < colOf c l[j] := by
  intro l hch i j hi hj hij
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  induction d with
  | zero => exact hR_col _ _ (List.isChain_iff_getElem.mp hch i hj)
  | succ d ih =>
    exact lt_trans (ih (by omega) (by omega))
      (hR_col _ _ (List.isChain_iff_getElem.mp hch (i + d + 1) hj))

lemma isChain_nodup (c : Composition n) {R : Fin n → Fin n → Prop}
    (hR_col : ∀ a b, R a b → colOf c a < colOf c b) {l : List (Fin n)} (hch : l.IsChain R) :
    l.Nodup :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij heq ↦
    lt_irrefl _ (heq ▸ isChain_col_lt c hR_col hch i j hi hj hij)

/-- Forward-traced path from a window vertex under a window matching `M` with fuel `k`. -/
def traceWindowPath (c : Composition n) {p q : Fin c.length}
    (M : {a : Fin n // InWindowLeftClosed c p q a} ≃ {b : Fin n // InWindowRightClosed c p q b}) :
    ℕ → (v : Fin n) → InWindowClosed c p q v → List (Fin n)
  | 0, v, _ => [v]
  | k + 1, v, hv =>
    if hq : colOf c v < q then
      let w := M ⟨v, hv.1, hq, hv.2.2⟩
      v :: traceWindowPath c M k w.1 ⟨le_of_lt w.2.1, w.2.2.1, w.2.2.2⟩
    else [v]

lemma traceWindowPath_props (c : Composition n) {p q : Fin c.length} {R : Fin n → Fin n → Prop}
    (M : {a : Fin n // InWindowLeftClosed c p q a} ≃ {b : Fin n // InWindowRightClosed c p q b})
    (hM : IsWindowMatching c p q R M) (hstep : ∀ a, colOf c a.1 < colOf c (M a).1) :
    ∀ (k : ℕ) (v : Fin n) (hv : InWindowClosed c p q v), q.val - (colOf c v).val ≤ k →
      (∃ hne : traceWindowPath c M k v hv ≠ [], (traceWindowPath c M k v hv).head hne = v ∧
        colOf c ((traceWindowPath c M k v hv).getLast hne) = q) ∧
      (∀ x ∈ traceWindowPath c M k v hv, InWindowClosed c p q x) ∧
      (traceWindowPath c M k v hv).IsChain R ∧
      (∀ x ∈ traceWindowPath c M k v hv, x = v ∨ colOf c v < colOf c x) ∧
      (∀ a : {a : Fin n // InWindowLeftClosed c p q a},
        a.1 ∈ traceWindowPath c M k v hv ↔ (M a).1 ∈ traceWindowPath c M k v hv ∧ (M a).1 ≠ v) ∧
      (∀ (j : ℕ) (a : {a : Fin n // InWindowLeftClosed c p q a}),
        (traceWindowPath c M k v hv)[j]? = some a.1 →
          (traceWindowPath c M k v hv)[j + 1]? = some (M a).1) := by
  have hbase : ∀ (k : ℕ) (v : Fin n) (hv : InWindowClosed c p q v),
      traceWindowPath c M k v hv = [v] → colOf c v = q →
      (∃ hne : traceWindowPath c M k v hv ≠ [], (traceWindowPath c M k v hv).head hne = v ∧
        colOf c ((traceWindowPath c M k v hv).getLast hne) = q) ∧
      (∀ x ∈ traceWindowPath c M k v hv, InWindowClosed c p q x) ∧
      (traceWindowPath c M k v hv).IsChain R ∧
      (∀ x ∈ traceWindowPath c M k v hv, x = v ∨ colOf c v < colOf c x) ∧
      (∀ a : {a : Fin n // InWindowLeftClosed c p q a},
        a.1 ∈ traceWindowPath c M k v hv ↔ (M a).1 ∈ traceWindowPath c M k v hv ∧ (M a).1 ≠ v) ∧
      (∀ (j : ℕ) (a : {a : Fin n // InWindowLeftClosed c p q a}),
        (traceWindowPath c M k v hv)[j]? = some a.1 →
          (traceWindowPath c M k v hv)[j + 1]? = some (M a).1) := fun k v hv htr hq ↦ by
    rw [htr]
    refine ⟨⟨List.cons_ne_nil _ _, rfl, hq⟩, fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hv,
      List.isChain_singleton _, fun _ hx ↦ Or.inl (List.mem_singleton.mp hx),
      fun a ↦ by simp only [List.mem_singleton]; exact
        ⟨fun ha ↦ absurd (ha ▸ hq) (ne_of_lt a.2.2.1), fun ⟨h1, h2⟩ ↦ absurd h1 h2⟩,
      fun j a hj ↦ by
        rcases j with _ | j <;> simp at hj
        exact absurd (hj.symm ▸ hq) (ne_of_lt a.2.2.1)⟩
  intro k; induction k with
  | zero =>
    intro v hv hk
    exact hbase 0 v hv rfl (Fin.ext (by have : (colOf c v).val ≤ q.val := hv.2.1; omega))
  | succ k ih =>
    intro v hv hk; by_cases hq : colOf c v < q
    · let a₀ : {a : Fin n // InWindowLeftClosed c p q a} := ⟨v, hv.1, hq, hv.2.2⟩
      let w := M a₀
      have hw : InWindowClosed c p q w.1 := ⟨le_of_lt w.2.1, w.2.2.1, w.2.2.2⟩
      have hvw : colOf c v < colOf c w.1 := hstep a₀
      obtain ⟨⟨hne', hhd', hlast'⟩, hwin', hch', hcol', hstep', hnext'⟩ := ih w.1 hw (by
        have : (colOf c v).val < (colOf c w.1).val := hvw; omega)
      have htr : traceWindowPath c M (k + 1) v hv = v :: traceWindowPath c M k w.1 hw := by
        simp [traceWindowPath, hq, a₀, w]
      rw [htr]
      refine ⟨⟨List.cons_ne_nil _ _, rfl, by rwa [List.getLast_cons hne']⟩,
        fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hv) (hwin' x),
        List.IsChain.cons hch' fun y hy ↦ by
          rw [List.head?_eq_some_head hne'] at hy; exact (Option.some.inj hy ▸ hhd') ▸ hM a₀,
        fun x hx ↦ (List.mem_cons.mp hx).elim Or.inl fun h ↦
          Or.inr ((hcol' x h).elim (fun hx ↦ hx ▸ hvw) (lt_trans hvw)),
        fun a ↦ ?_, fun j a hj ↦ ?_⟩
      · simp only [List.mem_cons]; constructor
        · rintro (ha_eq | ha_tail)
          · have ha₀ : a = a₀ := Subtype.ext ha_eq
            have hw_eq : (M a).1 = w.1 := congrArg Subtype.val (congrArg M ha₀)
            refine ⟨Or.inr ?_, fun h ↦ absurd (by rw [ha₀] at h; exact h ▸ hvw) (lt_irrefl _)⟩
            have hmem : w.1 ∈ traceWindowPath c M k w.1 hw := by
              have hm := List.head_mem hne'; rwa [hhd'] at hm
            rwa [hw_eq]
          · obtain ⟨hMa, _⟩ := (hstep' a).mp ha_tail
            refine ⟨Or.inr hMa, fun heq ↦ ?_⟩
            rcases hcol' _ hMa with h1 | h2
            · exact absurd (heq ▸ h1 ▸ hvw) (lt_irrefl _)
            · exact absurd (lt_trans hvw (heq ▸ h2)) (lt_irrefl _)
        · rintro ⟨rfl | hMa_tail, hne_v⟩
          · exact absurd rfl hne_v
          · by_cases hMa_w : M a = w
            · exact Or.inl (congrArg Subtype.val (M.injective hMa_w))
            · exact Or.inr ((hstep' a).mpr ⟨hMa_tail, fun h ↦ hMa_w (Subtype.ext h)⟩)
      · cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          have hw_eq : (M a).1 = w.1 := congrArg Subtype.val (congrArg M (Subtype.ext hj.symm))
          have h0 : (traceWindowPath c M k w.1 hw)[0]? = some w.1 := by
            rw [List.getElem?_eq_getElem (List.length_pos_iff.mpr hne'),
              ← List.head_eq_getElem hne', hhd']
          rw [List.getElem?_cons_succ, h0, hw_eq]
        | succ j' => exact hnext' j' a (by simpa using hj)
    · exact hbase (k + 1) v hv (by simp [traceWindowPath, hq]) (le_antisymm hv.2.1 (not_lt.mp hq))

/-- Every left-window box has a unique successor along a composite line family. -/
theorem family_unique_next (c : Composition n) {p q : Fin c.length}
    {R : Fin n → Fin n → Prop} (hR_col : ∀ a b, R a b → colOf c a < colOf c b)
    {F : Finset (List (Fin n))} (hF : IsCompositeLineFamily c p q R F)
    (a : {a : Fin n // InWindowLeftClosed c p q a}) :
    ∃! b : {b : Fin n // InWindowRightClosed c p q b},
      ∃ l ∈ F, ∃ (i : ℕ) (hi1 : i + 1 < l.length), l[i] = a.1 ∧ l[i + 1] = b.1 := by
  obtain ⟨l, hlF, hal⟩ := hF.2.2 a.1 ⟨a.2.1, le_of_lt a.2.2.1, a.2.2.2⟩
  obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hal
  obtain ⟨hne, _, hlast, hwin, hch⟩ := hF.1 l hlF
  have hi1 : i + 1 < l.length := by
    by_contra hge
    have : l[i] = l.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
    exact ne_of_lt a.2.2.1 (by rw [← hieq, this, hlast])
  have hR : R a.1 l[i + 1] := hieq ▸ List.isChain_iff_getElem.mp hch i hi1
  have hwb := hwin l[i + 1] (List.getElem_mem hi1)
  refine ⟨⟨l[i + 1], lt_of_le_of_lt a.2.1 (hR_col _ _ hR), hwb.2.1, hwb.2.2⟩,
    ⟨l, hlF, i, hi1, hieq, rfl⟩, fun b' ⟨l', hl'F, i', hi'1, hi'a, hi'b⟩ ↦ ?_⟩
  have hleq : l' = l := by_contra fun hne' ↦
    hF.2.1 l' hl'F l hlF hne' (hi'a ▸ List.getElem_mem (by omega)) hal
  subst hleq
  have hi_eq := (List.Nodup.getElem_inj_iff (isChain_nodup c hR_col hch)).mp (hi'a.trans hieq.symm)
  exact Subtype.ext (hi'b.symm.trans (by subst hi_eq; rfl))

/-- Every window matching `M` for a column-increasing edge relation `R` canonically induces a
disjoint family of composite lines covering $R^t[C_p, C_q]$, and conversely every such composite
line family induces a window matching; these constructions are mutual inverses. -/
noncomputable def compositeLineFamilyEquivWindowMatching (c : Composition n) {p q : Fin c.length}
    (hpq_lt : p < q) {R : Fin n → Fin n → Prop} (hR_col : ∀ a b, R a b → colOf c a < colOf c b) :
    {F : Finset (List (Fin n)) // IsCompositeLineFamily c p q R F} ≃
      {M : {a : Fin n // InWindowLeftClosed c p q a} ≃
        {b : Fin n // InWindowRightClosed c p q b} // IsWindowMatching c p q R M} := by
  classical
  let toM : {F : Finset (List (Fin n)) // IsCompositeLineFamily c p q R F} →
      {M : {a : Fin n // InWindowLeftClosed c p q a} ≃
        {b : Fin n // InWindowRightClosed c p q b} // IsWindowMatching c p q R M} :=
    fun ⟨F, hF⟩ ↦ by
    let f := fun a ↦ (family_unique_next c hR_col hF a).choose
    have hf_spec : ∀ a, ∃ l ∈ F, ∃ (i : ℕ) (hi1 : i + 1 < l.length),
        l[i] = a.1 ∧ l[i + 1] = (f a).1 := fun a ↦ (family_unique_next c hR_col hF a).choose_spec.1
    have hf_inj : Function.Injective f := fun a₁ a₂ heq ↦ by
      obtain ⟨l₁, hl₁F, i₁, hi₁, h1a, h1b⟩ := hf_spec a₁
      obtain ⟨l₂, hl₂F, i₂, hi₂, h2a, h2b⟩ := hf_spec a₂
      have hleq : l₁ = l₂ := by_contra fun hne ↦ hF.2.1 l₁ hl₁F l₂ hl₂F hne
        (h1b ▸ List.getElem_mem hi₁) ((congrArg Subtype.val heq).symm ▸ h2b ▸ List.getElem_mem hi₂)
      subst hleq
      have hi_eq := Nat.succ.inj <|
        (List.Nodup.getElem_inj_iff (isChain_nodup c hR_col (hF.1 l₁ hl₁F).choose_spec.2.2.2)).mp
          (h1b.trans ((congrArg Subtype.val heq).trans h2b.symm))
      exact Subtype.ext (h1a.symm.trans (by subst hi_eq; exact h2a))
    have hf_surj : Function.Surjective f := fun b ↦ by
      obtain ⟨l, hlF, hbl⟩ := hF.2.2 b.1 ⟨le_of_lt b.2.1, b.2.2.1, b.2.2.2⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hbl
      obtain ⟨hne, hhd, _, hwin, hch⟩ := hF.1 l hlF
      have hj_pos : 0 < j := by
        by_contra h0; have hj0 : j = 0 := by omega
        subst hj0; rw [← List.head_eq_getElem hne] at hjeq
        exact ne_of_gt b.2.1 (by rw [← hjeq, hhd])
      have hwp := hwin l[j - 1] (List.getElem_mem (by omega))
      have hcp := lt_of_lt_of_le (isChain_col_lt c hR_col hch (j - 1) j (by omega) hj (by omega))
        (hjeq ▸ b.2.2.1)
      let a : {a : Fin n // InWindowLeftClosed c p q a} := ⟨l[j - 1], hwp.1, hcp, hwp.2.2⟩
      exact ⟨a, ((family_unique_next c hR_col hF a).choose_spec.2 b
        ⟨l, hlF, j - 1, by omega, rfl, by convert hjeq using 2; omega⟩).symm⟩
    refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun a ↦ ?_⟩
    obtain ⟨l, hlF, i, hi1, hia, hib⟩ := hf_spec a
    exact hia ▸ hib ▸ List.isChain_iff_getElem.mp (hF.1 l hlF).choose_spec.2.2.2 i hi1
  let toF : {M : {a : Fin n // InWindowLeftClosed c p q a} ≃
        {b : Fin n // InWindowRightClosed c p q b} // IsWindowMatching c p q R M} →
      {F : Finset (List (Fin n)) // IsCompositeLineFamily c p q R F} := fun ⟨M, hM⟩ ↦ by
    have hstep : ∀ a, colOf c a.1 < colOf c (M a).1 := fun a ↦ hR_col a.1 (M a).1 (hM a)
    let sb : Fin (c.blocksFun p) → Fin n := fun r ↦ c.embedding p r
    have hsw : ∀ r, InWindowClosed c p q (sb r) := fun r ↦
      ⟨by rw [colOf_embedding], by rw [colOf_embedding]; exact le_of_lt hpq_lt,
        by rw [rowOf_embedding]; exact r.isLt⟩
    let F := Finset.univ.image fun r : Fin (c.blocksFun p) ↦
      traceWindowPath c M q.val (sb r) (hsw r)
    have hcover : ∀ k (x : Fin n), InWindowClosed c p q x → (colOf c x).val = k →
        ∃ r : Fin (c.blocksFun p), x ∈ traceWindowPath c M q.val (sb r) (hsw r) := by
      intro k; induction k using Nat.strongRecOn with
      | ind k ih =>
        rintro x hx rfl; by_cases hxp : colOf c x = p
        · let r : Fin (c.blocksFun p) := ⟨rowOf c x, hx.2.2⟩
          have hxeq : x = sb r := eq_of_colOf_eq_of_rowOf_eq c
            (hxp.trans (colOf_embedding c p r).symm) (rowOf_embedding c p r).symm
          obtain ⟨⟨hne, hhd, _⟩, _⟩ :=
            traceWindowPath_props c M hM hstep q.val (sb r) (hsw r) (Nat.sub_le _ _)
          have hmem : sb r ∈ traceWindowPath c M q.val (sb r) (hsw r) := by
            have hm := List.head_mem hne; rwa [hhd] at hm
          exact ⟨r, by rwa [hxeq]⟩
        · let a := M.symm ⟨x, lt_of_le_of_ne hx.1 (Ne.symm hxp), hx.2.1, hx.2.2⟩
          have ha_lt : (colOf c a.1).val < (colOf c x).val := by
            have := hstep a; rwa [Equiv.apply_symm_apply] at this
          obtain ⟨r, hr⟩ := ih _ ha_lt a.1 ⟨a.2.1, le_of_lt a.2.2.1, a.2.2.2⟩ rfl
          have hp := traceWindowPath_props c M hM hstep q.val (sb r) (hsw r) (Nat.sub_le _ _)
          exact ⟨r, by have := ((hp.2.2.2.2.1 a).mp hr).1; rwa [Equiv.apply_symm_apply] at this⟩
    have hdisj : ∀ k (r₁ r₂ : Fin (c.blocksFun p)), r₁ ≠ r₂ → ∀ x : Fin n,
        (colOf c x).val = k → x ∈ traceWindowPath c M q.val (sb r₁) (hsw r₁) →
        x ∈ traceWindowPath c M q.val (sb r₂) (hsw r₂) → False := by
      intro k; induction k using Nat.strongRecOn with
      | ind k ih =>
        rintro r₁ r₂ hne x rfl h1 h2
        have hp1 := traceWindowPath_props c M hM hstep q.val (sb r₁) (hsw r₁) (Nat.sub_le _ _)
        have hp2 := traceWindowPath_props c M hM hstep q.val (sb r₂) (hsw r₂) (Nat.sub_le _ _)
        have hcl := hp1.2.1 x h1
        by_cases hxp : colOf c x = p
        · have h1eq : x = sb r₁ := (hp1.2.2.2.1 x h1).resolve_right fun hlt ↦ by
            rw [colOf_embedding, hxp] at hlt; exact lt_irrefl _ hlt
          have h2eq : x = sb r₂ := (hp2.2.2.2.1 x h2).resolve_right fun hlt ↦ by
            rw [colOf_embedding, hxp] at hlt; exact lt_irrefl _ hlt
          exact hne ((c.embedding p).injective (h1eq.symm.trans h2eq))
        · let b : {b : Fin n // InWindowRightClosed c p q b} :=
            ⟨x, lt_of_le_of_ne hcl.1 (Ne.symm hxp), hcl.2.1, hcl.2.2⟩
          let a := M.symm b
          have hne_sb : ∀ r, (M a).1 ≠ sb r := fun r h ↦ hxp <| by
            have hbx : x = sb r := (congrArg Subtype.val (M.apply_symm_apply b)).symm.trans h
            rw [hbx, colOf_embedding]
          have ha_lt : (colOf c a.1).val < (colOf c x).val := by
            have := hstep a; rwa [Equiv.apply_symm_apply] at this
          exact ih _ ha_lt r₁ r₂ hne a.1 rfl
            ((hp1.2.2.2.2.1 a).mpr ⟨by rwa [Equiv.apply_symm_apply], hne_sb r₁⟩)
            ((hp2.2.2.2.2.1 a).mpr ⟨by rwa [Equiv.apply_symm_apply], hne_sb r₂⟩)
    refine ⟨F, fun l hl ↦ ?_, fun l₁ hl₁ l₂ hl₂ hne x h1 h2 ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨⟨hne, hhd, hlast⟩, hwin, hch, _⟩ :=
        traceWindowPath_props c M hM hstep q.val (sb r) (hsw r) (Nat.sub_le _ _)
      exact ⟨hne, by rw [hhd, colOf_embedding], hlast, hwin, hch⟩
    · obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hl₁
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hl₂
      exact hdisj _ r₁ r₂ (fun h ↦ hne (by subst h; rfl)) x rfl h1 h2
    · obtain ⟨r, hr⟩ := hcover (colOf c b).val b hb rfl
      exact ⟨_, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩, hr⟩
  have htrace_eq : ∀ (F : {F : Finset (List (Fin n)) // IsCompositeLineFamily c p q R F})
      (l : List (Fin n)), l ∈ F.1 → ∀ (k : ℕ) (v : Fin n) (hv : InWindowClosed c p q v),
      q.val - (colOf c v).val ≤ k → ∀ (l' : List (Fin n)) (hne' : l' ≠ []),
      l'.head hne' = v → (∃ pre, l = pre ++ l') → l' = traceWindowPath c (toM F).1 k v hv := by
    intro F l hlF k; induction k with
    | zero =>
      rintro v hv hk (_ | ⟨x, t⟩) hne' hhd' ⟨pre, hpre⟩
      · exact absurd rfl hne'
      · have hcolq : colOf c v = q := Fin.ext (by have : (colOf c v).val ≤ q.val := hv.2.1; omega)
        have hx : x = v := hhd'; subst hx
        rcases t with _ | ⟨y, t'⟩
        · rfl
        · have hxy : R x y := by
            have hch := (F.2.1 l hlF).choose_spec.2.2.2
            rw [hpre] at hch
            simpa using List.isChain_iff_getElem.mp hch pre.length (by simp)
          have hy_win := (F.2.1 l hlF).choose_spec.2.2.1 y (by rw [hpre]; simp)
          exact absurd (lt_of_le_of_lt hy_win.2.1 (hcolq ▸ hR_col x y hxy)) (lt_irrefl _)
    | succ k ih =>
      rintro v hv hk (_ | ⟨x, t⟩) hne' hhd' ⟨pre, hpre⟩
      · exact absurd rfl hne'
      · have hx : x = v := hhd'; subst hx; by_cases hq : colOf c x < q
        · rcases t with _ | ⟨y, t'⟩
          · obtain ⟨hne_l, _, hlast_l, _, _⟩ := F.2.1 l hlF
            have hlast_eq : l.getLast hne_l = x := by
              have h1 : l.getLast hne_l = (pre ++ [x]).getLast (by simp) := by congr 1
              rw [h1, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
            exact absurd (hlast_eq ▸ hlast_l) (ne_of_lt hq)
          · have hy_win := (F.2.1 l hlF).choose_spec.2.2.1 y (by rw [hpre]; simp)
            have hxy : R x y := by
              have hch := (F.2.1 l hlF).choose_spec.2.2.2
              rw [hpre] at hch
              simpa using List.isChain_iff_getElem.mp hch pre.length (by simp)
            let xa : {a : Fin n // InWindowLeftClosed c p q a} := ⟨x, hv.1, hq, hv.2.2⟩
            let yb : {b : Fin n // InWindowRightClosed c p q b} :=
              ⟨y, lt_of_le_of_lt hv.1 (hR_col x y hxy), hy_win.2.1, hy_win.2.2⟩
            have hMa : (toM F).1 xa = yb :=
              ((family_unique_next c hR_col F.2 xa).choose_spec.2 yb
                ⟨l, hlF, pre.length, by rw [hpre]; simp,
                  by simp [hpre, xa], by simp [hpre, yb]⟩).symm
            have htr : traceWindowPath c (toM F).1 (k + 1) x hv =
                x :: traceWindowPath c (toM F).1 k ((toM F).1 xa).1
                  ⟨le_of_lt ((toM F).1 xa).2.1, ((toM F).1 xa).2.2.1, ((toM F).1 xa).2.2.2⟩ := by
              simp [traceWindowPath, hq, xa]
            rw [htr]; congr 1
            have hstep_lt := hR_col xa.1 _ ((toM F).2 xa)
            exact ih ((toM F).1 xa).1 _
              (by have : (colOf c x).val < (colOf c ((toM F).1 xa).1).val := hstep_lt; omega)
              (y :: t') (List.cons_ne_nil _ _) (congrArg Subtype.val hMa).symm
              ⟨pre ++ [x], by simp [hpre]⟩
        · have hcolq : colOf c x = q := le_antisymm hv.2.1 (not_lt.mp hq)
          rcases t with _ | ⟨y, t'⟩
          · simp [traceWindowPath, hq]
          · have hxy : R x y := by
              have hch := (F.2.1 l hlF).choose_spec.2.2.2
              rw [hpre] at hch
              simpa using List.isChain_iff_getElem.mp hch pre.length (by simp)
            have hy_win := (F.2.1 l hlF).choose_spec.2.2.1 y (by rw [hpre]; simp)
            exact absurd (lt_of_le_of_lt hy_win.2.1 (hcolq ▸ hR_col x y hxy)) (lt_irrefl _)
  refine ⟨toM, toF, fun F ↦ ?_, fun M ↦ ?_⟩
  · apply Subtype.ext; ext l
    simp only [toF, Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨r, rfl⟩
      have hwin_r : InWindowClosed c p q (c.embedding p r) :=
        ⟨by rw [colOf_embedding], by rw [colOf_embedding]; exact le_of_lt hpq_lt,
          by rw [rowOf_embedding]; exact r.isLt⟩
      obtain ⟨l, hlF, hmem⟩ := F.2.2.2 (c.embedding p r) hwin_r
      obtain ⟨hne, hhd, _, _, hch⟩ := F.2.1 l hlF
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      have hj0 : j = 0 := by_contra fun hpos ↦ by
        have hlt := isChain_col_lt c hR_col hch 0 j (List.length_pos_iff.mpr hne) hj
          (Nat.pos_of_ne_zero hpos)
        rw [← List.head_eq_getElem hne, hhd, hjeq, colOf_embedding] at hlt; exact lt_irrefl _ hlt
      exact (htrace_eq F l hlF q.val (c.embedding p r) hwin_r (Nat.sub_le _ _) l hne
        (by subst hj0; rwa [List.head_eq_getElem hne]) ⟨[], rfl⟩) ▸ hlF
    · intro hlF; obtain ⟨hne, hhd, _, hwin, _⟩ := F.2.1 l hlF
      have hv := hwin (l.head hne) (List.head_mem hne)
      refine ⟨⟨rowOf c (l.head hne), hv.2.2⟩, ?_⟩
      have heq : c.embedding p ⟨rowOf c (l.head hne), hv.2.2⟩ = l.head hne :=
        eq_of_colOf_eq_of_rowOf_eq c (by rw [colOf_embedding, hhd]) (rowOf_embedding c _ _)
      have hwin_r : InWindowClosed c p q (c.embedding p ⟨rowOf c (l.head hne), hv.2.2⟩) :=
        ⟨by rw [colOf_embedding], by rw [colOf_embedding]; exact le_of_lt hpq_lt,
          by rw [rowOf_embedding]; exact hv.2.2⟩
      exact (htrace_eq F l hlF q.val _ hwin_r (Nat.sub_le _ _) l hne heq.symm ⟨[], rfl⟩).symm
  · refine Subtype.ext (Equiv.ext fun a ↦ Subtype.ext ?_)
    obtain ⟨l, hlF, i, hi1, hia, hib⟩ := (family_unique_next c hR_col (toF M).2 a).choose_spec.1
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hlF
    have hwin_r : InWindowClosed c p q (c.embedding p r) :=
      ⟨by rw [colOf_embedding], by rw [colOf_embedding]; exact le_of_lt hpq_lt,
        by rw [rowOf_embedding]; exact r.isLt⟩
    have htr := traceWindowPath_props c M.1 M.2 (fun x ↦ hR_col _ _ (M.2 x)) q.val
      (c.embedding p r) hwin_r (Nat.sub_le _ _)
    have hnext := htr.2.2.2.2.2 i a (by
      rw [List.getElem?_eq_getElem (Nat.lt_trans (Nat.lt_succ_self i) hi1), hia])
    rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hnext
    exact hib.symm.trans hnext

/-- There is a unique disjoint family of composite lines covering $R^t[C_p, C_q]$ formed from
$\ell_\ast$ and $1$-lines inside the window, and it consists of $c_p$ composite lines. -/
theorem existsUnique_compositeLineFamily_oneLines_and_star (c : Composition n)
    {p q : Fin c.length} (hpq : IsNeighbouringBlock c p q) :
    ∃! F : Finset (List (Fin n)),
      IsCompositeLineFamily c p q (OneLineOrNeighbourStar c hpq) F ∧ F.card = c.blocksFun p := by
  have hpq' := (isNeighbouringBlock_def c p q).mp hpq
  have hR_col : ∀ a b, OneLineOrNeighbourStar c hpq a b → colOf c a < colOf c b := fun a b h ↦
    h.elim oneLine_col_lt fun ⟨h1, h2⟩ ↦
      h1 ▸ h2 ▸ starSource_col_lt_starTarget c (neighbourStarIdx c hpq)
  let e := compositeLineFamilyEquivWindowMatching c hpq'.1 hR_col
  let M₀ : {M : {a : Fin n // InWindowLeftClosed c p q a} ≃
      {b : Fin n // InWindowRightClosed c p q b} //
      IsWindowMatching c p q (OneLineOrNeighbourStar c hpq) M} :=
    ⟨canonicalWindowMatching c hpq, canonicalWindowMatching_rel c hpq⟩
  have hcard : ∀ F, IsCompositeLineFamily c p q (OneLineOrNeighbourStar c hpq) F →
      F.card = c.blocksFun p := fun F hF ↦ by
    rw [← Fintype.card_fin (c.blocksFun p), ← Finset.card_univ]
    refine Finset.card_bij (fun l hl ↦ ⟨rowOf c (l.head (hF.1 l hl).choose),
        ((hF.1 l hl).choose_spec.2.2.1 _ (List.head_mem _)).2.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun l₁ hl₁ l₂ hl₂ heq ↦ by_contra fun hne ↦
        hF.2.1 l₁ hl₁ l₂ hl₂ hne (List.head_mem _) ((eq_of_colOf_eq_of_rowOf_eq c
          ((hF.1 l₁ hl₁).choose_spec.1.trans (hF.1 l₂ hl₂).choose_spec.1.symm)
          (congrArg Fin.val heq)).symm ▸ List.head_mem _)) fun r _ ↦ by
      obtain ⟨l, hlF, hmem⟩ := hF.2.2 (c.embedding p r) ⟨by rw [colOf_embedding],
        by rw [colOf_embedding]; exact le_of_lt hpq'.1, by rw [rowOf_embedding]; exact r.isLt⟩
      obtain ⟨hne, hhd, _, _, hch⟩ := hF.1 l hlF
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      have hj0 : j = 0 := by_contra fun hpos ↦ by
        have hlt := isChain_col_lt c hR_col hch 0 j (List.length_pos_iff.mpr hne) hj
          (Nat.pos_of_ne_zero hpos)
        rw [← List.head_eq_getElem hne, hhd, hjeq, colOf_embedding] at hlt; exact lt_irrefl _ hlt
      exact ⟨l, hlF, Fin.ext (by
        change rowOf c (l.head (hF.1 l hlF).choose) = r.val
        subst hj0; rw [List.head_eq_getElem hne, hjeq, rowOf_embedding])⟩
  refine ⟨(e.symm M₀).1, ⟨(e.symm M₀).2, hcard _ (e.symm M₀).2⟩, fun F ⟨hF, _⟩ ↦ ?_⟩
  have hMeq := windowMatching_eq_canonical c hpq fun a ↦
    ((e ⟨F, hF⟩).2 a).elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨neighbourStarIdx c hpq, h1.symm, h2.symm⟩
  exact congrArg Subtype.val (e.injective ((Subtype.ext hMeq).trans (e.apply_symm_apply M₀).symm))

/-- There is a unique disjoint family $\mathscr{U}^t[C_p, C_q]$ of composite lines covering
$R^t[C_p, C_q]$ using arbitrary lines from $\ell(\mathscr{D})$ (`oneLine ∨ starLine`), and it
coincides with the family formed from $\ell_\ast$ and $1$-lines. -/
theorem existsUnique_compositeLineFamily (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) :
    ∃! F : Finset (List (Fin n)),
      IsCompositeLineFamily c p q (fun a b ↦ oneLine c a b ∨ starLine c a b) F := by
  have hpq' := (isNeighbouringBlock_def c p q).mp hpq
  have hR_col : ∀ a b, (oneLine c a b ∨ starLine c a b) → colOf c a < colOf c b := fun _ _ h ↦
    h.elim oneLine_col_lt starLine_col_lt
  let e := compositeLineFamilyEquivWindowMatching c hpq'.1 hR_col
  let M₀ : {M : {a : Fin n // InWindowLeftClosed c p q a} ≃
      {b : Fin n // InWindowRightClosed c p q b} //
      IsWindowMatching c p q (fun a b ↦ oneLine c a b ∨ starLine c a b) M} :=
    ⟨canonicalWindowMatching c hpq, fun a ↦
      (canonicalWindowMatching_rel c hpq a).elim Or.inl fun ⟨h1, h2⟩ ↦
        Or.inr ⟨neighbourStarIdx c hpq, h1.symm, h2.symm⟩⟩
  refine ⟨(e.symm M₀).1, (e.symm M₀).2, fun F hF ↦ ?_⟩
  exact congrArg Subtype.val (e.injective
    ((Subtype.ext (windowMatching_eq_canonical c hpq (e ⟨F, hF⟩).2)).trans
      (e.apply_symm_apply M₀).symm))

/-- Equivalence between `BsTopIdx c p q` and the half-open window $R^t[C_p, C_q[$. -/
def bsTopIdxEquivLeftClosed (c : Composition n) (p q : Fin c.length) :
    BsTopIdx c p q ≃ {a : Fin n // InWindowLeftClosed c p q a} where
  toFun a := ⟨a.1.1, a.1.2.1, a.1.2.2, a.2⟩
  invFun a := ⟨⟨a.1, a.2.1, a.2.2.1⟩, a.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `BsTopIdx c p q` and the half-open window $R^t]C_p, C_q]$ via
`bsRowColEquiv`. -/
noncomputable def bsTopIdxEquivRightClosed (c : Composition n) {p q : Fin c.length}
    (hpq_lt : p < q) (hpq_eq : c.blocksFun p = c.blocksFun q) :
    BsTopIdx c p q ≃ {b : Fin n // InWindowRightClosed c p q b} where
  toFun a :=
    let b := bsRowColEquiv c hpq_lt hpq_eq a.1
    ⟨b.1, b.2.1, b.2.2, by
      by_cases h : c.index a.1.1 = p
      · exact lt_of_lt_of_eq (rowOf_lt_blocksFun c b.1)
          ((congrArg c.blocksFun (index_bsRowColEquiv_of_eq c hpq_lt hpq_eq h)).trans hpq_eq.symm)
      · rw [bsRowColEquiv_apply_of_gt c hpq_lt hpq_eq (lt_of_le_of_ne a.1.2.1 (Ne.symm h))]
        exact a.2⟩
  invFun b :=
    let b' : BsColIdx c p q := ⟨b.1, b.2.1, b.2.2.1⟩
    let a := (bsRowColEquiv c hpq_lt hpq_eq).symm b'
    ⟨a, by
      by_cases h : c.index b'.1 < q
      · change rowOf c a.1 < c.blocksFun p
        rw [bsRowColEquiv_symm_apply_of_lt c hpq_lt hpq_eq h]; exact b.2.2.2
      · have hap : c.index a.1 = p := by_contra fun hne ↦ by
          have hbe' : b'.1 = a.1 :=
            (congrArg Subtype.val ((bsRowColEquiv c hpq_lt hpq_eq).apply_symm_apply b')).symm.trans
              (bsRowColEquiv_apply_of_gt c hpq_lt hpq_eq (lt_of_le_of_ne a.2.1 (Ne.symm hne)))
          exact absurd (show c.index b'.1 < q by rw [hbe']; exact a.2.2) h
        exact lt_of_lt_of_eq (rowOf_lt_blocksFun c a.1) (congrArg c.blocksFun hap)⟩
  left_inv a := Subtype.ext ((bsRowColEquiv c hpq_lt hpq_eq).symm_apply_apply a.1)
  right_inv b := Subtype.ext <| by
    change (bsRowColEquiv c hpq_lt hpq_eq
      ((bsRowColEquiv c hpq_lt hpq_eq).symm ⟨b.1, b.2.1, b.2.2.1⟩)).1 = b.1
    rw [Equiv.apply_symm_apply]

/-- The canonical permutation on `BsTopIdx c p q` corresponding to `canonicalWindowMatching c hpq`.
-/
noncomputable def canonicalBsTopPerm (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) : Equiv.Perm (BsTopIdx c p q) :=
  let hpq' := (isNeighbouringBlock_def c p q).mp hpq
  (bsTopIdxEquivLeftClosed c p q).trans
    ((canonicalWindowMatching c hpq).trans (bsTopIdxEquivRightClosed c hpq'.1 hpq'.2.1).symm)

lemma bsRowColEquiv_canonicalBsTopPerm (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) (a : BsTopIdx c p q) :
    let hpq' := (isNeighbouringBlock_def c p q).mp hpq
    (bsRowColEquiv c hpq'.1 hpq'.2.1 (canonicalBsTopPerm c hpq a).1).1 =
      (canonicalWindowMatching c hpq (bsTopIdxEquivLeftClosed c p q a)).1 :=
  congrArg Subtype.val ((bsTopIdxEquivRightClosed c ((isNeighbouringBlock_def c p q).mp hpq).1
    ((isNeighbouringBlock_def c p q).mp hpq).2.1).apply_symm_apply
    (canonicalWindowMatching c hpq (bsTopIdxEquivLeftClosed c p q a)))

lemma canonicalBsTopPerm_rel (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) (a : BsTopIdx c p q) :
    let hpq' := (isNeighbouringBlock_def c p q).mp hpq
    oneLine c a.1.1 (bsRowColEquiv c hpq'.1 hpq'.2.1 (canonicalBsTopPerm c hpq a).1).1 ∨
    starLine c a.1.1 (bsRowColEquiv c hpq'.1 hpq'.2.1 (canonicalBsTopPerm c hpq a).1).1 := by
  intro hpq'; rw [bsRowColEquiv_canonicalBsTopPerm c hpq a]
  exact (canonicalWindowMatching_rel c hpq (bsTopIdxEquivLeftClosed c p q a)).elim Or.inl
    fun ⟨h1, h2⟩ ↦ Or.inr ⟨neighbourStarIdx c hpq, h1.symm, h2.symm⟩

/-- There is a unique permutation $\sigma$ of `BsTopIdx c p q` whose matched pairs
`(a, bsRowColEquiv (σ a))` all belong to $\ell(\mathscr{D})$ (`oneLine ∨ starLine`), and it is
`canonicalBsTopPerm c hpq`. -/
theorem existsUnique_bsTopIdx_perm (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) :
    let hpq' := (isNeighbouringBlock_def c p q).mp hpq
    ∃! σ : Equiv.Perm (BsTopIdx c p q),
      ∀ a : BsTopIdx c p q,
        oneLine c a.1.1 (bsRowColEquiv c hpq'.1 hpq'.2.1 (σ a).1).1 ∨
        starLine c a.1.1 (bsRowColEquiv c hpq'.1 hpq'.2.1 (σ a).1).1 := by
  intro hpq'
  let eL := bsTopIdxEquivLeftClosed c p q
  let eR := bsTopIdxEquivRightClosed c hpq'.1 hpq'.2.1
  refine ⟨canonicalBsTopPerm c hpq, canonicalBsTopPerm_rel c hpq, fun σ hσ ↦ ?_⟩
  have hMeq := windowMatching_eq_canonical c hpq (M := eL.symm.trans (σ.trans eR)) fun a ↦
    hσ (eL.symm a)
  exact Equiv.ext fun a ↦ by
    simpa [canonicalBsTopPerm] using congrArg (fun f : _ ≃ _ ↦ eR.symm (f (eL a))) hMeq

end CompositeLinesSection

/-! ### Section 4: Benlolo--Sanderson Invariant Restriction Along $e + V$ -/

section BenloloSandersonRestriction
variable {n : ℕ}

/-- The Benlolo--Sanderson invariant polynomial attached to `s : StarIdx c`, bundled in the
fixed-point subalgebra of `derivedParabolicSubgroup c R`. -/
noncomputable def bsInvariantGen (c : Composition n) (R : Type*) [CommRing R] (s : StarIdx c) :
    FixedPoints.subalgebra R (MvPolynomial (NilradicalIdx c) R)
      (derivedParabolicSubgroup c R) :=
  let pq := starIdxEquivNeighbouring c s
  let hpq' := (isNeighbouringBlock_def c pq.1.1 pq.1.2).mp pq.2
  ⟨benloloSandersonPoly c R hpq'.1 hpq'.2.1,
    benloloSandersonPoly_mem_fixedPoints c R hpq'.1 hpq'.2.1⟩

/-- No $1$-line or $\ast$-line joins a top-window row index in $R^t[C_p, C_q[$ to a bottom-window
column index strictly below $R^t$ in columns $]C_p, C_q[$. -/
theorem no_line_top_to_bot_bs (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) (a : BsRowIdx c p q)
    (ha : (c.invEmbedding a.1 : ℕ) < c.blocksFun p) (b : BsColIdx c p q)
    (hbq : c.index b.1 < q) (hb : c.blocksFun p ≤ (c.invEmbedding b.1 : ℕ)) :
    ¬ oneLine c a.1 b.1 ∧ ¬ starLine c a.1 b.1 := by
  have ha_win : InWindowLeftClosed c p q a.1 := ⟨a.2.1, a.2.2, ha⟩
  refine ⟨fun h1 ↦ ?_, fun hs ↦ ?_⟩
  · by_cases hsrc : a.1 = starSource c (neighbourStarIdx c hpq)
    · exact absurd (lt_trans hbq (((right_oneLine_inWindowLeftClosed c hpq ha_win).1 hsrc).2.2
        b.1 h1)) (lt_irrefl _)
    · have hrow := ((right_oneLine_inWindowLeftClosed c hpq ha_win).2 hsrc).2 b.1 h1 |>.2.2
      rw [rowOf_def] at hrow; omega
  · rcases (starLine_iff c a.1 b.1).mp hs with ⟨s, hsrc, htgt⟩
    have hpos := starIdxPos c s
    have htab := compTableauInf_prev_starSource c s; rw [hsrc] at htab
    have hs_lt : s.1 < q := by rw [← colOf_starTarget c s, htgt]; exact hbq
    have hlt := compTableauInf_row_lt_of_inWindowLeftClosed c hpq ha_win htab
      (lt_trans (Fin.lt_def.mpr (by dsimp only; omega)) hs_lt)
    have hrowb : rowOf c b.1 = c.blocksFun s.1 - 1 := htgt ▸ rowOf_starTarget c s
    rw [rowOf_def] at hrowb; omega

/-- Canonical sign $\pm 1 \in \mathbb{Z}^\times$ of the unique surviving permutation in the
Benlolo--Sanderson determinant evaluated on the affine slice $e + V$. -/
noncomputable def bsSliceSign (c : Composition n) (s : StarIdx c) : ℤˣ :=
  Equiv.Perm.sign (canonicalBsTopPerm c (starIdxEquivNeighbouring c s).2)

private lemma sliceMatrix_entry (c : Composition n) (R : Type*) [CommRing R] (v : StarIdx c → R)
    (i j : Fin n) :
    nilradicalToMatrix c R (eCoord c R + starIncl c R v) i j =
      (if oneLine c i j then (1 : R) else 0) +
      (∑ s' : StarIdx c, if starSource c s' = i ∧ starTarget c s' = j then v s' else 0) := by
  rw [nilradicalToMatrix_apply]; by_cases hlt : c.index i < c.index j
  · simp only [hlt, ↓reduceDIte, Pi.add_apply, eCoord_apply, starIncl_apply]
    congr 1; refine Finset.sum_congr rfl fun s' _ ↦ if_congr ?_ rfl rfl
    rw [Subtype.ext_iff]; change (starSource c s', starTarget c s') = (i, j) ↔ _; exact Prod.ext_iff
  · simp only [hlt, ↓reduceDIte]; rw [ite_eq_right fun h1 ↦ hlt (oneLine_index_lt h1), zero_add]
    exact (Finset.sum_eq_zero fun s' _ ↦
      ite_eq_right fun ⟨h1, h2⟩ ↦ hlt (h1 ▸ h2 ▸ starSource_col_lt_starTarget c s')).symm

private lemma sliceMatrix_zero (c : Composition n) (R : Type*) [CommRing R] (v : StarIdx c → R)
    {i j : Fin n} (h1 : ¬ oneLine c i j) (hs : ¬ starLine c i j) :
    nilradicalToMatrix c R (eCoord c R + starIncl c R v) i j = 0 := by
  rw [sliceMatrix_entry, ite_eq_right h1, zero_add]
  exact Finset.sum_eq_zero fun s' _ ↦ ite_eq_right fun ⟨hsrc, htgt⟩ ↦ hs ⟨s', hsrc, htgt⟩

private lemma sliceMatrix_one (c : Composition n) (R : Type*) [CommRing R] (v : StarIdx c → R)
    {i j : Fin n} (h1 : oneLine c i j) :
    nilradicalToMatrix c R (eCoord c R + starIncl c R v) i j = 1 := by
  rw [sliceMatrix_entry, ite_eq_left h1, Finset.sum_eq_zero (fun s' _ ↦
    ite_eq_right fun ⟨hsrc, htgt⟩ ↦ not_oneLine_and_starLine c h1 ⟨s', hsrc, htgt⟩), add_zero]

private lemma sliceMatrix_star (c : Composition n) (R : Type*) [CommRing R] (v : StarIdx c → R)
    (s' : StarIdx c) :
    nilradicalToMatrix c R (eCoord c R + starIncl c R v) (starSource c s') (starTarget c s') =
      v s' := by
  rw [sliceMatrix_entry, ite_eq_right fun h1 ↦ not_oneLine_and_starLine c h1 ⟨s', rfl, rfl⟩,
    zero_add, Finset.sum_eq_single s']
  · simp
  · intro s'' _ hne; exact ite_eq_right fun ⟨_, ht⟩ ↦ hne (starTarget_injective c ht)
  · intro h; exact absurd (Finset.mem_univ s') h

/-- Evaluating the Benlolo--Sanderson invariant `bsInvariantGen c R s` at the affine slice point
`eCoord c R + starIncl c R v` returns `bsSliceSign c s * v s` over any commutative ring `R`. -/
theorem eval_benloloSandersonPoly_slice (c : Composition n) (R : Type*) [CommRing R]
    (s : StarIdx c) (v : StarIdx c → R) :
    MvPolynomial.eval (eCoord c R + starIncl c R v)
      (bsInvariantGen c R s : MvPolynomial (NilradicalIdx c) R) =
      ((bsSliceSign c s : ℤ) : R) * v s := by
  let pq := starIdxEquivNeighbouring c s; let p := pq.1.1; let q := pq.1.2
  have hpq : IsNeighbouringBlock c p q := pq.2
  have hpq' := (isNeighbouringBlock_def c p q).mp hpq
  have hs_eq : neighbourStarIdx c hpq = s := Subtype.ext rfl
  let x := eCoord c R + starIncl c R v
  change MvPolynomial.eval x (benloloSandersonPoly c R hpq'.1 hpq'.2.1) = _
  rw [eval_benloloSandersonPoly_eq_det_topSubmatrix c hpq'.1 hpq'.2.1 x fun a ha b hbq hb ↦
    have h := no_line_top_to_bot_bs c hpq a ha b hbq hb; sliceMatrix_zero c R v h.1 h.2,
    Matrix.det_apply']
  let σ₀ := canonicalBsTopPerm c hpq; have huniq := existsUnique_bsTopIdx_perm c hpq
  rw [Finset.sum_eq_single σ₀⁻¹]
  · rw [Equiv.Perm.sign_inv σ₀]; congr 1
    rw [Fintype.prod_equiv σ₀⁻¹ _ (fun a ↦ bsTopSubmatrix c hpq'.1 hpq'.2.1 x a (σ₀ a)) (by simp)]
    have hsrc_win := hs_eq ▸ starSource_inWindowLeftClosed c hpq
    let aStar : BsTopIdx c p q := (bsTopIdxEquivLeftClosed c p q).symm ⟨starSource c s, hsrc_win⟩
    rw [Finset.prod_eq_single aStar]
    · rw [bsTopSubmatrix_apply, bsRowColEquiv_canonicalBsTopPerm c hpq aStar]
      rcases canonicalWindowMatching_rel c hpq (bsTopIdxEquivLeftClosed c p q aStar) with
        h1 | ⟨_, ht⟩
      · exact absurd (lt_of_le_of_lt (canonicalWindowMatching c hpq _).2.2.1
          (((right_oneLine_inWindowLeftClosed c hpq hsrc_win).1 (hs_eq ▸ rfl)).2.2 _ h1))
          (lt_irrefl _)
      · rw [show aStar.1.1 = starSource c s from rfl, ht, hs_eq]; exact sliceMatrix_star c R v s
    · intro a _ hne; rw [bsTopSubmatrix_apply, bsRowColEquiv_canonicalBsTopPerm c hpq a]
      exact sliceMatrix_one c R v <|
        (canonicalWindowMatching_rel c hpq (bsTopIdxEquivLeftClosed c p q a)).resolve_right
          fun ⟨h1, _⟩ ↦ hne (Subtype.ext (Subtype.ext (by
            change a.1.1 = starSource c s; rw [← hs_eq]; exact h1)))
    · intro h; exact absurd (Finset.mem_univ aStar) h
  · intro τ _ hτ_ne
    have hnot : ¬ ∀ a : BsTopIdx c p q,
        oneLine c a.1.1 (bsRowColEquiv c hpq'.1 hpq'.2.1 (τ⁻¹ a).1).1 ∨
        starLine c a.1.1 (bsRowColEquiv c hpq'.1 hpq'.2.1 (τ⁻¹ a).1).1 := fun hall ↦
      hτ_ne (by
        rw [← (huniq.choose_spec.2 τ⁻¹ hall).trans
          (huniq.choose_spec.2 σ₀ (canonicalBsTopPerm_rel c hpq)).symm, inv_inv])
    push Not at hnot; obtain ⟨a, ha1, has⟩ := hnot
    have hzero : bsTopSubmatrix c hpq'.1 hpq'.2.1 x (τ (τ⁻¹ a)) (τ⁻¹ a) = 0 := by
      rw [show τ (τ⁻¹ a) = a from Equiv.apply_symm_apply τ a, bsTopSubmatrix_apply]
      exact sliceMatrix_zero c R v ha1 has
    rw [Finset.prod_eq_zero (f := fun i ↦ bsTopSubmatrix c hpq'.1 hpq'.2.1 x (τ i) i)
      (Finset.mem_univ (τ⁻¹ a)) hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Over any commutative ring `R`, the restriction of each Benlolo--Sanderson generator
`bsInvariantGen c R s` along the affine slice $e + V$ is the unit scalar multiple
`bsSliceSign c s * X s`. -/
theorem invariantRestrictionHom_bsInvariantGen (c : Composition n) (R : Type*) [CommRing R]
    (s : StarIdx c) :
    MvPolynomial.invariantRestrictionHom (derivedParabolicSubgroup c R) (eCoord c R) (starIncl c R)
      (bsInvariantGen c R s) =
      MvPolynomial.C (Units.map (Int.castRingHom R).toMonoidHom (bsSliceSign c s) : R) *
        MvPolynomial.X s := by
  classical
  let R' := MvPolynomial (StarIdx c) R
  let pq := starIdxEquivNeighbouring c s
  let hpq' := (isNeighbouringBlock_def c pq.1.1 pq.1.2).mp pq.2
  have hmap_bs : (benloloSandersonPoly c R hpq'.1 hpq'.2.1).map (MvPolynomial.C : R →+* R') =
      benloloSandersonPoly c R' hpq'.1 hpq'.2.1 := by
    let φ := MvPolynomial.map (σ := NilradicalIdx c) (MvPolynomial.C : R →+* R')
    rw [benloloSandersonPoly_def, benloloSandersonPoly_def,
      ← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom, RingHom.map_det,
      RingHom.mapMatrix_apply]
    have hmat : (nilradicalToMatrix c (MvPolynomial (NilradicalIdx c) R) MvPolynomial.X).map φ =
        nilradicalToMatrix c (MvPolynomial (NilradicalIdx c) R') MvPolynomial.X := by
      ext i j
      simp only [Matrix.map_apply, nilradicalToMatrix_apply, φ]
      split_ifs <;> simp
    have hbu : (bsUniversalMatrix c R hpq'.1 hpq'.2.1).map (Polynomial.mapRingHom φ) =
        bsUniversalMatrix c R' hpq'.1 hpq'.2.1 :=
      (bsMatrix_map c φ hpq'.1 hpq'.2.1
        (nilradicalToMatrix c (MvPolynomial (NilradicalIdx c) R) MvPolynomial.X)).trans
        (congrArg (bsMatrix c hpq'.1 hpq'.2.1) hmat)
    rw [hbu]
  have hhom : (MvPolynomial.affineRestrictionHom (eCoord c R) (starIncl c R)).toRingHom =
      MvPolynomial.eval₂Hom (MvPolynomial.C : R →+* R')
        (eCoord c R' + starIncl c R' MvPolynomial.X) := by
    apply MvPolynomial.ringHom_ext' (by ext r; simp) fun p ↦ by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.affineRestrictionHom_X,
        MvPolynomial.eval₂Hom_X', Pi.add_apply, eCoord_apply, starIncl_apply]
      congr 1
      · split_ifs <;> simp
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_eq_single t (fun _ _ hne ↦ by rw [Pi.single_eq_of_ne hne]; simp)
          (fun ht ↦ absurd (Finset.mem_univ t) ht)]
        split_ifs <;> simp
  rw [MvPolynomial.invariantRestrictionHom_apply]
  change MvPolynomial.affineRestrictionHom (eCoord c R) (starIncl c R)
    (benloloSandersonPoly c R hpq'.1 hpq'.2.1) = _
  rw [show MvPolynomial.affineRestrictionHom (eCoord c R) (starIncl c R) _ =
      MvPolynomial.eval₂ (MvPolynomial.C : R →+* R')
        (eCoord c R' + starIncl c R' MvPolynomial.X)
        (benloloSandersonPoly c R hpq'.1 hpq'.2.1) from
    DFunLike.congr_fun hhom _, ← MvPolynomial.eval_map, hmap_bs]
  simpa [bsInvariantGen, Units.map] using eval_benloloSandersonPoly_slice c R' s MvPolynomial.X

end BenloloSandersonRestriction

/-! ### Section 5: Concrete Witnesses on $(1, 2, 1)$ -/

section Witnesses

private lemma comp121_sign_aux :
    let p : Fin comp121.length := ⟨0, by decide⟩
    let q : Fin comp121.length := ⟨2, by decide⟩
    ∀ (hpq : IsNeighbouringBlock comp121 p q),
      bsSliceSign comp121 (neighbourStarIdx comp121 hpq) = -1 := by
  intro p q hpq; let s : StarIdx comp121 := neighbourStarIdx comp121 hpq
  have hex := example121_lines_witnesses
  have h0 := (boxAt_eq_some_iff comp121 ⟨0, by decide⟩ 0 0).mp (by decide)
  have h1 := (boxAt_eq_some_iff comp121 ⟨1, by decide⟩ 0 1).mp (by decide)
  have h2 := (boxAt_eq_some_iff comp121 ⟨1, by decide⟩ 1 2).mp (by decide)
  have h3 := (boxAt_eq_some_iff comp121 ⟨2, by decide⟩ 0 3).mp (by decide)
  have hp_eq := IsNeighbouringBlock.eq_left_of_eq_right (starIdxEquivNeighbouring comp121 s).2 hpq
  have hsign_of : ∀ {p' q' : Fin comp121.length}, p' = p → q' = q →
      ∀ h : IsNeighbouringBlock comp121 p' q',
      Equiv.Perm.sign (canonicalBsTopPerm comp121 h) = -1 := by
    rintro _ _ rfl rfl h; have hpq' := (isNeighbouringBlock_def comp121 p q).mp h
    let a0 : BsTopIdx comp121 p q :=
      ⟨⟨0, le_of_eq h0.1.symm, by change colOf comp121 0 < q; rw [h0.1]; decide⟩,
        by change rowOf comp121 0 < comp121.blocksFun p; rw [h0.2]; decide⟩
    let a1 : BsTopIdx comp121 p q :=
      ⟨⟨1, by change p ≤ colOf comp121 1; rw [h1.1]; decide,
        by change colOf comp121 1 < q; rw [h1.1]; decide⟩,
        by change rowOf comp121 1 < comp121.blocksFun p; rw [h1.2]; decide⟩
    have ha_ne : a0 ≠ a1 := fun hne ↦
      zero_ne_one (congrArg (fun u : BsTopIdx comp121 p q ↦ u.1.1) hne)
    have htop_two : ∀ a : BsTopIdx comp121 p q, a = a0 ∨ a = a1 := by
      rintro ⟨⟨v, _, hv2⟩, htop⟩; fin_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; have hr : rowOf comp121 2 < comp121.blocksFun p := htop
        rw [h2.2] at hr; revert hr; decide
      · exfalso; have hc : colOf comp121 3 < q := hv2; rw [h3.1] at hc; exact lt_irrefl _ hc
    have hβ0 : (bsRowColEquiv comp121 hpq'.1 hpq'.2.1 a0.1).1 = 3 := by
      have hq3 := index_bsRowColEquiv_of_eq comp121 hpq'.1 hpq'.2.1 (a := a0.1) h0.1
      generalize hv : (bsRowColEquiv comp121 hpq'.1 hpq'.2.1 a0.1).1 = v at hq3; fin_cases v
      · change colOf comp121 0 = q at hq3; rw [h0.1] at hq3; exact absurd hq3 (by decide)
      · change colOf comp121 1 = q at hq3; rw [h1.1] at hq3; exact absurd hq3 (by decide)
      · change colOf comp121 2 = q at hq3; rw [h2.1] at hq3; exact absurd hq3 (by decide)
      · rfl
    have hβ1 : (bsRowColEquiv comp121 hpq'.1 hpq'.2.1 a1.1).1 = 1 :=
      bsRowColEquiv_apply_of_gt comp121 hpq'.1 hpq'.2.1 (a := a1.1)
        (by change p < colOf comp121 1; rw [h1.1]; decide)
    have huniq := existsUnique_bsTopIdx_perm comp121 h
    have hsw : ∀ a : BsTopIdx comp121 p q,
        oneLine comp121 a.1.1
          (bsRowColEquiv comp121 hpq'.1 hpq'.2.1 (Equiv.swap a0 a1 a).1).1 ∨
        starLine comp121 a.1.1
          (bsRowColEquiv comp121 hpq'.1 hpq'.2.1 (Equiv.swap a0 a1 a).1).1 := by
      intro a; rcases htop_two a with rfl | rfl
      · rw [Equiv.swap_apply_left, hβ1]; exact Or.inl hex.2.2.2.2.2.1
      · rw [Equiv.swap_apply_right, hβ0]; exact Or.inr hex.2.1
    rw [(huniq.choose_spec.2 _ (canonicalBsTopPerm_rel comp121 h)).trans
      (huniq.choose_spec.2 _ hsw).symm, Equiv.Perm.sign_swap ha_ne]
  exact hsign_of hp_eq rfl (starIdxEquivNeighbouring comp121 s).2

/-- Concrete witness on `comp121 = (1, 2, 1)`: verifies the unique composite line family on
$R^1[C_0, C_2]$, the sign `bsSliceSign`, and the Benlolo--Sanderson invariant restriction identity
over any commutative ring `R`. -/
theorem example121_compositeLines_and_bsRestriction (R : Type*) [CommRing R] :
    let p : Fin comp121.length := ⟨0, by decide⟩
    let q : Fin comp121.length := ⟨2, by decide⟩
    have hpq : IsNeighbouringBlock comp121 p q :=
      (isNeighbouringBlock_def comp121 p q).mpr ⟨by decide, by decide, fun r hr1 hr2 hreq ↦ by
        have h1 : 0 < r.val := hr1; have h2 : r.val < 2 := hr2
        have hr : r = ⟨1, by decide⟩ := Fin.ext (by change r.val = 1; omega)
        subst hr; revert hreq; decide⟩
    let s : StarIdx comp121 := neighbourStarIdx comp121 hpq
    (∃! F : Finset (List (Fin 4)),
      IsCompositeLineFamily comp121 p q (fun a b ↦ oneLine comp121 a b ∨ starLine comp121 a b) F) ∧
    IsCompositeLineFamily comp121 p q (fun a b ↦ oneLine comp121 a b ∨ starLine comp121 a b)
      {[0, 1, 3]} ∧
    bsSliceSign comp121 s = -1 ∧
    MvPolynomial.invariantRestrictionHom (derivedParabolicSubgroup comp121 R)
      (eCoord comp121 R) (starIncl comp121 R) (bsInvariantGen comp121 R s) =
      -(MvPolynomial.X s) := by
  intro p q hpq s; have hex := example121_lines_witnesses
  have h0 := (boxAt_eq_some_iff comp121 ⟨0, by decide⟩ 0 0).mp (by decide)
  have h1 := (boxAt_eq_some_iff comp121 ⟨1, by decide⟩ 0 1).mp (by decide)
  have h2 := (boxAt_eq_some_iff comp121 ⟨1, by decide⟩ 1 2).mp (by decide)
  have h3 := (boxAt_eq_some_iff comp121 ⟨2, by decide⟩ 0 3).mp (by decide)
  have hfam : IsCompositeLineFamily comp121 p q
      (fun a b ↦ oneLine comp121 a b ∨ starLine comp121 a b) {[0, 1, 3]} := by
    refine ⟨fun l hl ↦ ?_, fun l₁ hl₁ l₂ hl₂ hne ↦ absurd
      ((Finset.mem_singleton.mp hl₁).trans (Finset.mem_singleton.mp hl₂).symm) hne, fun b hb ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hl]
      refine ⟨List.cons_ne_nil _ _, h0.1, h3.1, fun x hx ↦ ?_, List.isChain_cons_cons.mpr
        ⟨Or.inl hex.2.2.2.2.2.1,
          List.isChain_cons_cons.mpr ⟨Or.inr hex.2.1, List.isChain_singleton _⟩⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨by rw [h0.1], by rw [h0.1]; decide, by rw [h0.2]; decide⟩
      · exact ⟨by rw [h1.1]; decide, by rw [h1.1]; decide, by rw [h1.2]; decide⟩
      · exact ⟨by rw [h3.1]; decide, by rw [h3.1], by rw [h3.2]; decide⟩
    · refine ⟨[0, 1, 3], Finset.mem_singleton_self _, ?_⟩; fin_cases b
      · simp
      · simp
      · exfalso; have hr : rowOf comp121 2 < 1 := hb.2.2; rw [h2.2] at hr; omega
      · simp
  have hsign : bsSliceSign comp121 s = -1 := comp121_sign_aux hpq
  refine ⟨existsUnique_compositeLineFamily comp121 hpq, hfam, hsign, ?_⟩
  rw [invariantRestrictionHom_bsInvariantGen comp121 R s, hsign]; simp

end Witnesses

end Papers.arxiv_2211_06851

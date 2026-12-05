module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2205_02477.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Odd-Edge $W$-Magic Total Colorings of Finite Trees and Caterpillar Subdivisions

Existence under standard Lean axioms of odd-edge $W$-magic total colorings for all finite trees
with at least one edge across all four $W$-magic families (`edgeMagic`, `edgeDifference`,
`felicitousDifference`, `gracefulDifference`), together with the closed-form odd-graceful
subdivision labeling of parameterized caterpillars `SimpleGraph.caterpillarGraph p` and its
induced set-ordered odd-edge $W$-magic total labelings.

## Main declarations

* **Tree existence (leaf peeling & root-depth alternating potential)**:
  * `exists_tree_zero_edgeDiff_coloring`: zero-error alternating edge-difference potential
    on `[0, q - 1]` with edge weights strictly ordered by root depth.
  * `tree_exists_oddEdgeWMagicTotalColoring`,
    `tree_exists_oddEdgeGracefulDifferenceTotalColoring`,
    `tree_exists_oddEdgeEdgeMagicTotalColoring`,
    `tree_exists_oddEdgeEdgeDifferenceTotalColoring`,
    `tree_exists_oddEdgeFelicitousDifferenceTotalColoring`.
* **Caterpillar subdivision algorithm**:
  * `catX`, `catY`, `caterpillarGraph_isBipartitePartition`: canonical bipartition of
    `caterpillarGraph p`.
  * `oddGracefulCatLabeling`, `caterpillarGraph_isSetOrderedOddGracefulLabeling`: closed-form
    set-ordered odd-graceful labeling of `caterpillarGraph p` (`1 ≤ r`, `1 ≤ q`).
  * `setOrderedOddEdgeWMagicTotalLabeling_of_setOrderedOddGracefulLabeling`,
    `caterpillarGraph_exists_setOrderedOddEdgeWMagicTotalLabeling`: derivation of set-ordered
    odd-edge $W$-magic total labelings for all four `WMagicKind`s.
* **Intended-domain & sharpness witnesses**: concrete checks on `caterpillarGraph ![1, 2]`,
  `pathGraph 3`, and boundary sharpness at `caterpillarGraph ![0]` (`q = 0`).

## Source correspondence

Corresponds to `arXiv:2205.02477` (`arXiv-odd-edge-4-magic-new.tex`,
ending at `\end{document}`):
* Theorem 6 (`thm:tree-adding-leaves-continuously`):
  `tree_exists_oddEdgeGracefulDifferenceTotalColoring`.
* Theorem 8 (`thm:edge-magic-tree-adding-leaves-continuously`):
  `tree_exists_oddEdgeEdgeMagicTotalColoring`.
* Theorem 10 (`thm:edge-difference-tree-adding-leaves-continuously`):
  `tree_exists_oddEdgeEdgeDifferenceTotalColoring`.
* Theorem 12 (`thm:felicitous-difference-tree-adding-leaves-continuously`):
  `tree_exists_oddEdgeFelicitousDifferenceTotalColoring`.
* Section 4.2.2 (`ODD-GRACEFUL subdivision-algorithm`):
  `caterpillarGraph_isSetOrderedOddGracefulLabeling` and
  `caterpillarGraph_exists_setOrderedOddEdgeWMagicTotalLabeling`.

## Formalization Notes

None (note that the source statements silently require at least one edge `q ≥ 1` so that
non-injectivity `|f(V)| < p` and `[1, 2q - 1]^o` are nonempty; this is stated explicitly as
`1 ≤ T.edgeSet.ncard`).
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

/-! ### 1. Odd-Edge $W$-Magic Total Colorings of Every Finite Tree -/

section TreeColorings

private lemma oddInterval_compl_image (q : ℕ) :
    (fun x ↦ 2 * q - x) '' oddInterval q = oddInterval q := by
  ext n
  simp only [Set.mem_image, mem_oddInterval_iff]
  constructor
  · rintro ⟨x, ⟨⟨k, rfl⟩, hlt⟩, rfl⟩
    refine ⟨⟨q - k - 1, ?_⟩, ?_⟩ <;> omega
  · rintro ⟨⟨k, rfl⟩, hlt⟩
    refine ⟨2 * (q - k - 1) + 1, ⟨⟨q - k - 1, by ring⟩, by omega⟩, by omega⟩

private lemma range_compRight_compl {V : Type*} {G : SimpleGraph V}
    (e : G.EdgeLabeling ℕ) (q : ℕ) (he : Set.range e = oddInterval q) :
    Set.range (e.compRight (fun x ↦ 2 * q - x)) = oddInterval q := by
  rw [← oddInterval_compl_image q, ← he]
  ext n
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨e y, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hyn⟩ ↦ ⟨y, hyn⟩⟩

private lemma exists_edgeMagic_of_card :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] {T : SimpleGraph V},
      Fintype.card V = n → T.IsTree → 2 ≤ n →
      ∃ f : TotalColoring T,
        IsOddEdgeWMagicTotalColoring .edgeMagic T f (2 * T.edgeSet.ncard - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hcard hT hn
    classical
    have hq_add : T.edgeSet.ncard + 1 = n := by
      have := hT.ncard_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, hcard] at this
      exact this
    rcases eq_or_lt_of_le hn with rfl | h3
    · have hq1 : T.edgeSet.ncard = 1 := by omega
      let f : TotalColoring T :=
        TotalColoring.mk' (fun _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)
      refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro _; simp [f, hq1]
      · ext k
        simp only [mem_oddInterval_iff]
        constructor
        · rintro ⟨⟨e, he⟩, rfl⟩
          induction e using Sym2.inductionOn with | _ u v =>
          have hadj : T.Adj u v := he
          change f.edgeVal u v hadj ∈ oddInterval T.edgeSet.ncard
          simp [f, hq1]
        · rintro ⟨⟨m, rfl⟩, hm⟩
          have hm0 : m = 0 := by omega
          subst hm0
          obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (show T.edgeSet.ncard ≠ 0 by omega)
          induction e using Sym2.inductionOn with | _ u v =>
          have hadj : T.Adj u v := he
          refine ⟨⟨s(u, v), hadj⟩, ?_⟩
          change f.edgeVal u v hadj = 1
          simp [f]
      · intro u v huv
        simp [f, hq1]
      · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨u, v, huv⟩ := exists_pair_ne V
        exact fun hinj ↦ huv (hinj rfl)
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hadj, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
      let S : Set V := {l}ᶜ
      let T' : SimpleGraph S := T.induce S
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce S⟩
      have hcardS : Fintype.card S = n - 1 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ S) = Finset.univ.erase l := by
          ext v
          simp [S, Finset.mem_erase, Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hcard]
      have hq'_add : T'.edgeSet.ncard + 1 = n - 1 := by
        have := hT'.ncard_edgeSet_add_one
        rw [Nat.card_eq_fintype_card, hcardS] at this
        exact this
      have hq_rel : T.edgeSet.ncard = T'.edgeSet.ncard + 1 := by omega
      have hq'_pos : 1 ≤ T'.edgeSet.ncard := by omega
      obtain ⟨f', hf'⟩ := ih (n - 1) (by omega) hcardS hT' (by omega)
      let u' : S := ⟨u, hadj.ne.symm⟩
      let fv : V → ℕ := fun v ↦
        if hv : v = l then 2 * T'.edgeSet.ncard - f'.vertex u' else f'.vertex ⟨v, hv⟩
      let fe : ∀ x y : V, T.Adj x y → ℕ := fun x y hxy ↦
        if hx : x = l then 1
        else if hy : y = l then 1
        else f'.edgeVal ⟨x, hx⟩ ⟨y, hy⟩ hxy + 2
      have fe_symm : ∀ (x y : V) (hxy : T.Adj x y), fe y x hxy.symm = fe x y hxy := by
        intro x y hxy
        dsimp only [fe]
        by_cases hx : x = l <;> by_cases hy : y = l
        · exact absurd (hx.trans hy.symm) hxy.ne
        · simp [hx, hy]
        · simp [hx, hy]
        · simp only [hx, hy, ↓reduceDIte]
          exact congrArg (· + 2) (f'.edgeVal_comm ⟨x, hx⟩ ⟨y, hy⟩ hxy)
      let f : TotalColoring T := TotalColoring.mk' fv fe fe_symm
      refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro v
        dsimp only [f, TotalColoring.mk'_vertex, fv]
        split_ifs with hv
        · omega
        · have hv' := hf'.1.1 ⟨v, hv⟩
          omega
      · ext k
        simp only [mem_oddInterval_iff]
        constructor
        · rintro ⟨⟨e, he⟩, rfl⟩
          induction e using Sym2.inductionOn with | _ x y =>
          have hxy : T.Adj x y := he
          change Odd (f.edgeVal x y hxy) ∧ f.edgeVal x y hxy < 2 * T.edgeSet.ncard
          dsimp only [f, TotalColoring.mk'_edgeVal, fe]
          split_ifs with hx hy
          · exact ⟨⟨0, by ring⟩, by omega⟩
          · exact ⟨⟨0, by ring⟩, by omega⟩
          · have hmem : f'.edge ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩ ∈ Set.range f'.edge := ⟨_, rfl⟩
            rw [hf'.1.2.1, mem_oddInterval_iff] at hmem
            change Odd (f'.edgeVal ⟨x, hx⟩ ⟨y, hy⟩ hxy) ∧
              f'.edgeVal ⟨x, hx⟩ ⟨y, hy⟩ hxy < 2 * T'.edgeSet.ncard at hmem
            obtain ⟨⟨m, hm⟩, hlt⟩ := hmem
            exact ⟨⟨m + 1, by omega⟩, by omega⟩
        · rintro ⟨⟨m, rfl⟩, hm⟩
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · refine ⟨⟨s(l, u), hadj⟩, ?_⟩
            change f.edgeVal l u hadj = 1
            simp [f, fe]
          · have hmem : 2 * (m - 1) + 1 ∈ oddInterval T'.edgeSet.ncard :=
              ⟨⟨m - 1, by ring⟩, by omega⟩
            rw [← hf'.1.2.1] at hmem
            obtain ⟨⟨e', he'⟩, hfe'⟩ := hmem
            induction e' using Sym2.inductionOn with | _ x' y' =>
            have hx'y' : T'.Adj x' y' := he'
            have hx' : x'.1 ≠ l := x'.2
            have hy' : y'.1 ≠ l := y'.2
            refine ⟨⟨s(x'.1, y'.1), hx'y'⟩, ?_⟩
            change fe x'.1 y'.1 hx'y' = 2 * m + 1
            have hfe : fe x'.1 y'.1 hx'y' = f'.edgeVal x' y' hx'y' + 2 := by
              dsimp only [fe]
              split_ifs <;> first | contradiction | rfl
            change f'.edge ⟨s(x', y'), hx'y'⟩ = 2 * (m - 1) + 1 at hfe'
            rw [hfe, TotalColoring.edgeVal_def, EdgeLabeling.get_eq, hfe']
            omega
      · intro x y hxy
        rw [wMagicEq_edgeMagic]
        refine ⟨by omega, ?_⟩
        change fv x + fe x y hxy + fv y = 2 * T.edgeSet.ncard - 1
        by_cases hx : x = l
        · have hy : y ≠ l := fun h ↦ hxy.ne (hx.trans h.symm)
          have hyu : y = u := huniq y (hx ▸ hxy)
          have hfv_x : fv x = 2 * T'.edgeSet.ncard - f'.vertex u' := by
            rw [hx]; dsimp only [fv]; simp
          have hfv_y : fv y = f'.vertex u' := by
            rw [hyu]; dsimp only [fv]; simp [hadj.ne.symm]; rfl
          have hfe_xy : fe x y hxy = 1 := by
            dsimp only [fe]; split_ifs; rfl
          have hu' : f'.vertex u' < 2 * T'.edgeSet.ncard := hf'.1.1 u'
          rw [hfv_x, hfv_y, hfe_xy]
          omega
        · by_cases hy : y = l
          · have hxu : x = u := huniq x (hy ▸ hxy.symm)
            have hfv_x : fv x = f'.vertex u' := by
              rw [hxu]; dsimp only [fv]; simp [hadj.ne.symm]; rfl
            have hfv_y : fv y = 2 * T'.edgeSet.ncard - f'.vertex u' := by
              rw [hy]; dsimp only [fv]; simp
            have hfe_xy : fe x y hxy = 1 := by
              dsimp only [fe]; split_ifs; rfl
            have hu' : f'.vertex u' < 2 * T'.edgeSet.ncard := hf'.1.1 u'
            rw [hfv_x, hfv_y, hfe_xy]
            omega
          · have hfv_x : fv x = f'.vertex ⟨x, hx⟩ := by dsimp only [fv]; simp [hx]
            have hfv_y : fv y = f'.vertex ⟨y, hy⟩ := by dsimp only [fv]; simp [hy]
            have hfe_xy : fe x y hxy = f'.edgeVal ⟨x, hx⟩ ⟨y, hy⟩ hxy + 2 := by
              dsimp only [fe]; split_ifs; rfl
            have hmag := (wMagicEq_edgeMagic.mp (hf'.1.2.2 ⟨x, hx⟩ ⟨y, hy⟩ hxy)).2
            rw [hfv_x, hfv_y, hfe_xy]
            omega
      · intro hinj
        apply hf'.2
        intro x y hxy
        apply Subtype.ext
        exact hinj (by
          dsimp only [f, TotalColoring.mk'_vertex, fv]
          have hx : x.1 ≠ l := x.2
          have hy : y.1 ≠ l := y.2
          simp only [hx, hy, ↓reduceDIte]
          exact hxy)

/-- Every finite tree with at least one edge admits an odd-edge edge-magic total coloring. -/
theorem tree_exists_oddEdgeEdgeMagicTotalColoring {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hq : 1 ≤ T.edgeSet.ncard) :
    ∃ f : TotalColoring T, ∃ c : ℕ, IsOddEdgeWMagicTotalColoring .edgeMagic T f c := by
  have : Fintype V := Fintype.ofFinite V
  have hcard2 : 2 ≤ Fintype.card V := by
    have := hT.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card] at this
    omega
  obtain ⟨f, hf⟩ := exists_edgeMagic_of_card (Fintype.card V) rfl hT hcard2
  exact ⟨f, 2 * T.edgeSet.ncard - 1, hf⟩

/-- Every finite tree with at least one edge admits an odd-edge felicitous-difference total
coloring (with magic constant `1`). -/
theorem tree_exists_oddEdgeFelicitousDifferenceTotalColoring {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hq : 1 ≤ T.edgeSet.ncard) :
    ∃ f : TotalColoring T, ∃ c : ℕ,
      IsOddEdgeWMagicTotalColoring .felicitousDifference T f c := by
  have : Fintype V := Fintype.ofFinite V
  have hcard2 : 2 ≤ Fintype.card V := by
    have := hT.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card] at this
    omega
  obtain ⟨f, hf⟩ := exists_edgeMagic_of_card (Fintype.card V) rfl hT hcard2
  let q := T.edgeSet.ncard
  let h : TotalColoring T :=
    { vertex := f.vertex
      edge := f.edge.compRight (fun x ↦ 2 * q - x) }
  refine ⟨h, 1, ⟨hf.1.1, range_compRight_compl f.edge q hf.1.2.1, ?_⟩, hf.2⟩
  intro u v huv
  rw [wMagicEq_felicitousDifference]
  change Int.natAbs ((f.vertex u + f.vertex v : ℤ) - ((2 * q - f.edgeVal u v huv : ℕ) : ℤ)) = 1
  have hlt : f.edgeVal u v huv < 2 * q := by
    have hmem : f.edge ⟨s(u, v), huv⟩ ∈ Set.range f.edge := ⟨_, rfl⟩
    rw [hf.1.2.1, mem_oddInterval_iff] at hmem
    exact hmem.2
  have hmag := (wMagicEq_edgeMagic.mp (hf.1.2.2 u v huv)).2
  have hsub : ((2 * q - f.edgeVal u v huv : ℕ) : ℤ) = 2 * (q : ℤ) - (f.edgeVal u v huv : ℤ) := by
    omega
  rw [hsub]
  have heq : (f.vertex u + f.vertex v : ℤ) - (2 * (q : ℤ) - (f.edgeVal u v huv : ℤ)) = -1 := by
    omega
  rw [heq]
  rfl

/-- Key root-depth alternating potential lemma for finite trees: every finite tree with
`q ≥ 1` edges admits a non-injective vertex map `g : V → [0, q - 1]` and an edge bijection
`w : T.edgeSet ≃ Fin q` satisfying `|g u - g v| = w(uv)` for every edge `uv`. -/
theorem exists_tree_zero_edgeDiff_coloring {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hq : 1 ≤ T.edgeSet.ncard) :
    ∃ (g : V → ℕ) (w : T.edgeSet ≃ Fin T.edgeSet.ncard),
      (∀ v, g v < T.edgeSet.ncard) ∧
      ¬ Function.Injective g ∧
      ∀ u v (h : T.Adj u v), Int.natAbs ((g u : ℤ) - g v) = (w ⟨s(u, v), h⟩).val := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  set q : ℕ := T.edgeSet.ncard
  have hqcard : Fintype.card T.edgeSet = q :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq T.edgeSet)
  have hVcard : q + 1 = Fintype.card V := by
    have := hT.ncard_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card] at this
  obtain ⟨r⟩ := hT.connected.nonempty
  let edgeDepth : T.edgeSet → ℕ := fun e ↦
    Sym2.lift ⟨fun a b ↦ min (T.dist r a) (T.dist r b), fun a b ↦ min_comm _ _⟩ e.1
  let idx : T.edgeSet ≃ Fin q := Fintype.equivFinOfCardEq hqcard
  let key : T.edgeSet → Lex (ℕ × Fin q) := fun e ↦ toLex (edgeDepth e, idx e)
  have hkey_inj : Function.Injective key := fun e₁ e₂ he ↦
    idx.injective (congrArg (fun x : Lex (ℕ × Fin q) ↦ (ofLex x).2) he)
  let S : Finset (Lex (ℕ × Fin q)) := Finset.univ.image key
  have hScard : S.card = q := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, hqcard]
  let iso : Fin q ≃o S := S.orderIsoOfFin hScard
  let rankFun : T.edgeSet → Fin q := fun e ↦
    iso.symm ⟨key e, Finset.mem_image_of_mem key (Finset.mem_univ e)⟩
  have hrank_inj : Function.Injective rankFun := fun e₁ e₂ he ↦
    hkey_inj (congrArg Subtype.val (iso.symm.injective he))
  have hrank_bij : Function.Bijective rankFun :=
    (Fintype.bijective_iff_injective_and_card rankFun).mpr ⟨hrank_inj, by simp [hqcard]⟩
  let rank : T.edgeSet ≃ Fin q := Equiv.ofBijective rankFun hrank_bij
  have hrank_mono : ∀ {e₁ e₂ : T.edgeSet},
      edgeDepth e₁ < edgeDepth e₂ → (rank e₁).val < (rank e₂).val := by
    intro e₁ e₂ hlt
    exact iso.symm.strictMono (Subtype.mk_lt_mk.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)))
  let w : T.edgeSet ≃ Fin q := rank.trans Fin.revPerm
  have hw_anti : ∀ {e₁ e₂ : T.edgeSet},
      edgeDepth e₁ < edgeDepth e₂ → (w e₂).val < (w e₁).val := by
    intro e₁ e₂ hlt
    have h1 := hrank_mono hlt
    have hlt1 : (rank e₁).val < q := (rank e₁).isLt
    have hlt2 : (rank e₂).val < q := (rank e₂).isLt
    change (Fin.rev (rank e₂)).val < (Fin.rev (rank e₁)).val
    rw [Fin.val_rev, Fin.val_rev]
    omega
  let parentEdge : ∀ {v : V}, v ≠ r → T.edgeSet := fun {v} hv ↦
    ⟨s(hT.treeParent r v, v), hT.adj_treeParent hv⟩
  let fIntAux : ℕ → V → ℤ :=
    Nat.rec (fun _ ↦ 0) (fun d rec v ↦
      if hv : v = r then 0
      else rec (hT.treeParent r v) + (-1 : ℤ) ^ d * ((w (parentEdge hv)).val : ℤ))
  let fInt : V → ℤ := fun v ↦ fIntAux (T.dist r v) v
  have hfInt_root : fInt r = 0 := by simp [fInt, fIntAux]
  have hfInt_step : ∀ {v : V} (hv : v ≠ r),
      fInt v = fInt (hT.treeParent r v) +
        (-1 : ℤ) ^ (T.dist r (hT.treeParent r v)) * ((w (parentEdge hv)).val : ℤ) := by
    intro v hv
    have hlen : T.dist r (hT.treeParent r v) + 1 = T.dist r v := by
      simpa [vertexLength_def] using hT.vertexLength_treeParent_add_one hv
    dsimp only [fInt]
    rw [← hlen]
    dsimp only [fIntAux]
    simp [hv]
  have hinv : ∀ d : ℕ, ∀ v : V, T.dist r v = d →
      (d = 0 → fInt v = 0) ∧
      (∀ hv : v ≠ r, Odd d → ((w (parentEdge hv)).val : ℤ) ≤ fInt v ∧ fInt v ≤ (q : ℤ) - 1) ∧
      (∀ hv : v ≠ r, Even d →
        0 ≤ fInt v ∧ fInt v + ((w (parentEdge hv)).val : ℤ) ≤ (q : ℤ) - 1) := by
    intro d
    induction d with
    | zero =>
      intro v hd
      have hvr : v = r := (hT.connected.dist_eq_zero_iff.mp hd).symm
      subst hvr
      exact ⟨fun _ ↦ hfInt_root, fun hv _ ↦ (hv rfl).elim, fun hv _ ↦ (hv rfl).elim⟩
    | succ d' ih =>
      intro v hd
      have hv : v ≠ r := by
        rintro rfl
        simp at hd
      set u := hT.treeParent r v
      have hdu : T.dist r u = d' := by
        have hlen := hT.vertexLength_treeParent_add_one hv
        rw [vertexLength_def, vertexLength_def] at hlen
        change T.dist r u + 1 = T.dist r v at hlen
        omega
      have hstep := hfInt_step hv
      change fInt v = fInt u + (-1 : ℤ) ^ T.dist r u * ((w (parentEdge hv)).val : ℤ) at hstep
      have hlt_q : (w (parentEdge hv)).val < q := (w (parentEdge hv)).isLt
      have ihu := ih u hdu
      have hw_lt_of_ne : ∀ hu_ne : u ≠ r,
          ((w (parentEdge hv)).val : ℤ) < ((w (parentEdge hu_ne)).val : ℤ) := by
        intro hu_ne
        have hlen_u := hT.vertexLength_treeParent_add_one hu_ne
        rw [vertexLength_def, vertexLength_def] at hlen_u
        have hdepth : edgeDepth (parentEdge hu_ne) < edgeDepth (parentEdge hv) := by
          dsimp only [edgeDepth, parentEdge]
          rw [Sym2.lift_mk, Sym2.lift_mk]
          change min (T.dist r (hT.treeParent r u)) (T.dist r u) < min (T.dist r u) (T.dist r v)
          omega
        exact_mod_cast hw_anti hdepth
      refine ⟨fun h ↦ by omega, ?_, ?_⟩
      · intro _ hodd
        have heven : Even d' := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        have hpow : (-1 : ℤ) ^ d' = 1 := Even.neg_one_pow heven
        rw [hdu, hpow, one_mul] at hstep
        rcases Nat.eq_zero_or_pos d' with rfl | hd'_pos
        · have hu0 : fInt u = 0 := ihu.1 rfl
          rw [hu0, zero_add] at hstep
          omega
        · have hu_ne : u ≠ r := fun h ↦ by rw [h, SimpleGraph.dist_self] at hdu; omega
          have hw_lt := hw_lt_of_ne hu_ne
          obtain ⟨_, hle⟩ := ihu.2.2 hu_ne heven
          omega
      · intro _ heven
        have hodd : Odd d' := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
        have hpow : (-1 : ℤ) ^ d' = -1 := Odd.neg_one_pow hodd
        rw [hdu, hpow, neg_one_mul] at hstep
        have hu_ne : u ≠ r := fun h ↦ by
          rw [h, SimpleGraph.dist_self] at hdu
          rw [← hdu] at hodd
          exact Nat.not_odd_zero hodd
        have hw_lt := hw_lt_of_ne hu_ne
        obtain ⟨hle_u, _⟩ := ihu.2.1 hu_ne hodd
        omega
  have hfInt_bounds : ∀ v : V, 0 ≤ fInt v ∧ fInt v ≤ (q : ℤ) - 1 := by
    intro v
    have hv_inv := hinv (T.dist r v) v rfl
    by_cases hv : v = r
    · subst hv
      rw [hfInt_root]
      omega
    · have hpos : 0 ≤ ((w (parentEdge hv)).val : ℤ) := Int.natCast_nonneg _
      rcases Nat.even_or_odd (T.dist r v) with heven | hodd
      · obtain ⟨h0, hle⟩ := hv_inv.2.2 hv heven
        omega
      · obtain ⟨hle, hmax⟩ := hv_inv.2.1 hv hodd
        omega
  let g : V → ℕ := fun v ↦ (fInt v).toNat
  have hg_coe : ∀ v : V, (g v : ℤ) = fInt v := fun v ↦
    Int.toNat_of_nonneg (hfInt_bounds v).1
  have hg_lt : ∀ v : V, g v < q := fun v ↦ by
    have hb := (hfInt_bounds v).2
    have hcoe := hg_coe v
    omega
  refine ⟨g, w, hg_lt, ?_, ?_⟩
  · intro hinj
    let φ : V → Fin q := fun v ↦ ⟨g v, hg_lt v⟩
    have hφ_inj : Function.Injective φ := fun a b hab ↦
      hinj (congrArg Fin.val hab)
    have hle := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_fin] at hle
    omega
  · intro a b hab
    rw [hg_coe a, hg_coe b]
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hab with hc | hc
    · have hb : b ≠ r := hc.ne_root
      have hpa : hT.treeParent r b = a := hT.isAncestor_treeParent_of_isChild hc
      have he_eq : parentEdge hb = ⟨s(a, b), hab⟩ := Subtype.ext (by simp [parentEdge, hpa])
      have hstep := hfInt_step hb
      rw [hpa, he_eq] at hstep
      have hsub : fInt a - fInt b = -((-1 : ℤ) ^ (T.dist r a) * ((w ⟨s(a, b), hab⟩).val : ℤ)) :=
        by omega
      rw [hsub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow]
      simp
    · have ha : a ≠ r := hc.ne_root
      have hpb : hT.treeParent r a = b := hT.isAncestor_treeParent_of_isChild hc
      have he_eq : parentEdge ha = ⟨s(a, b), hab⟩ :=
        Subtype.ext (by simp [parentEdge, hpb, Sym2.eq_swap])
      have hstep := hfInt_step ha
      rw [hpb, he_eq] at hstep
      have hsub : fInt a - fInt b = (-1 : ℤ) ^ (T.dist r b) * ((w ⟨s(a, b), hab⟩).val : ℤ) :=
        by omega
      rw [hsub, Int.natAbs_mul, Int.natAbs_pow]
      simp

/-- Every finite tree with at least one edge admits an odd-edge edge-difference total coloring
(with magic constant `2q - 1`). -/
theorem tree_exists_oddEdgeEdgeDifferenceTotalColoring {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hq : 1 ≤ T.edgeSet.ncard) :
    ∃ f : TotalColoring T, ∃ c : ℕ, IsOddEdgeWMagicTotalColoring .edgeDifference T f c := by
  obtain ⟨g, w, hg_lt, hg_notInj, hdiff⟩ := exists_tree_zero_edgeDiff_coloring hT hq
  let q := T.edgeSet.ncard
  let f : TotalColoring T :=
    { vertex := fun v ↦ 2 * g v
      edge := fun e ↦ 2 * q - 1 - 2 * (w e).val }
  refine ⟨f, 2 * q - 1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v; change 2 * g v < 2 * q; have := hg_lt v; omega
  · ext n
    simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨e, rfl⟩
      change Odd (2 * q - 1 - 2 * (w e).val) ∧ 2 * q - 1 - 2 * (w e).val < 2 * q
      have hlt : (w e).val < q := (w e).isLt
      exact ⟨⟨q - 1 - (w e).val, by omega⟩, by omega⟩
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      refine ⟨w.symm ⟨q - 1 - k, by omega⟩, ?_⟩
      change 2 * q - 1 - 2 * (w (w.symm ⟨q - 1 - k, by omega⟩)).val = 2 * k + 1
      rw [Equiv.apply_symm_apply]
      dsimp only
      omega
  · intro u v huv
    rw [wMagicEq_edgeDifference]
    refine ⟨by omega, ?_⟩
    change (2 * q - 1 - 2 * (w ⟨s(u, v), huv⟩).val) +
      Int.natAbs ((2 * g u : ℤ) - 2 * g v) = 2 * q - 1
    have hmul : Int.natAbs ((2 * g u : ℤ) - 2 * g v) = 2 * Int.natAbs ((g u : ℤ) - g v) := by
      have hfac : (2 * g u : ℤ) - 2 * g v = 2 * ((g u : ℤ) - g v) := by ring
      rw [hfac, Int.natAbs_mul]
      rfl
    rw [hmul, hdiff u v huv]
    have hlt : (w ⟨s(u, v), huv⟩).val < q := (w _).isLt
    omega
  · intro hinj
    apply hg_notInj
    intro a b hab
    exact hinj (show 2 * g a = 2 * g b by omega)

/-- Every finite tree with at least one edge admits an odd-edge graceful-difference total
coloring (with magic constant `1`). -/
theorem tree_exists_oddEdgeGracefulDifferenceTotalColoring {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hq : 1 ≤ T.edgeSet.ncard) :
    ∃ f : TotalColoring T, ∃ c : ℕ,
      IsOddEdgeWMagicTotalColoring .gracefulDifference T f c := by
  obtain ⟨g, w, hg_lt, hg_notInj, hdiff⟩ := exists_tree_zero_edgeDiff_coloring hT hq
  let q := T.edgeSet.ncard
  let f : TotalColoring T :=
    { vertex := fun v ↦ 2 * g v
      edge := fun e ↦ 2 * (w e).val + 1 }
  refine ⟨f, 1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v; change 2 * g v < 2 * q; have := hg_lt v; omega
  · ext n
    simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨e, rfl⟩
      change Odd (2 * (w e).val + 1) ∧ 2 * (w e).val + 1 < 2 * q
      have hlt : (w e).val < q := (w e).isLt
      exact ⟨⟨(w e).val, rfl⟩, by omega⟩
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      refine ⟨w.symm ⟨k, by omega⟩, ?_⟩
      change 2 * (w (w.symm ⟨k, by omega⟩)).val + 1 = 2 * k + 1
      rw [Equiv.apply_symm_apply]
  · intro u v huv
    rw [wMagicEq_gracefulDifference]
    change Int.natAbs ((Int.natAbs ((2 * g u : ℤ) - 2 * g v) : ℤ) -
      ((2 * (w ⟨s(u, v), huv⟩).val + 1 : ℕ) : ℤ)) = 1
    have hmul : Int.natAbs ((2 * g u : ℤ) - 2 * g v) = 2 * Int.natAbs ((g u : ℤ) - g v) := by
      have hfac : (2 * g u : ℤ) - 2 * g v = 2 * ((g u : ℤ) - g v) := by ring
      rw [hfac, Int.natAbs_mul]
      rfl
    rw [hmul, hdiff u v huv]
    have hsub : ((2 * (w ⟨s(u, v), huv⟩).val : ℕ) : ℤ) -
        ((2 * (w ⟨s(u, v), huv⟩).val + 1 : ℕ) : ℤ) = -1 := by omega
    rw [hsub]
    rfl
  · intro hinj
    apply hg_notInj
    intro a b hab
    exact hinj (show 2 * g a = 2 * g b by omega)

/-- Unified existence theorem: every finite tree with at least one edge admits an odd-edge
$W$-magic total coloring for every `kind : WMagicKind`. -/
theorem tree_exists_oddEdgeWMagicTotalColoring {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hq : 1 ≤ T.edgeSet.ncard) (kind : WMagicKind) :
    ∃ f : TotalColoring T, ∃ c : ℕ, IsOddEdgeWMagicTotalColoring kind T f c := by
  cases kind with
  | edgeMagic => exact tree_exists_oddEdgeEdgeMagicTotalColoring hT hq
  | edgeDifference => exact tree_exists_oddEdgeEdgeDifferenceTotalColoring hT hq
  | felicitousDifference => exact tree_exists_oddEdgeFelicitousDifferenceTotalColoring hT hq
  | gracefulDifference => exact tree_exists_oddEdgeGracefulDifferenceTotalColoring hT hq

end TreeColorings

/-! ### 2. Odd-Graceful Subdivision Algorithm on Parameterized Caterpillars -/

section CaterpillarSubdivision

/-- Left part `X` of the canonical bipartition of `caterpillarGraph p`: even-indexed spine
vertices and pendant leaves attached to odd-indexed spine vertices. -/
def catX {r : ℕ} (p : Fin r → ℕ) : Set (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
  {v | match v with
    | .inl i => Even i.val
    | .inr ⟨i, _⟩ => Odd i.val}

/-- Right part `Y` of the canonical bipartition of `caterpillarGraph p`: odd-indexed spine
vertices and pendant leaves attached to even-indexed spine vertices. -/
def catY {r : ℕ} (p : Fin r → ℕ) : Set (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
  {v | match v with
    | .inl i => Odd i.val
    | .inr ⟨i, _⟩ => Even i.val}

lemma catX_def {r : ℕ} (p : Fin r → ℕ) :
    catX p = {v | match v with | .inl i => Even i.val | .inr ⟨i, _⟩ => Odd i.val} := rfl

lemma catY_def {r : ℕ} (p : Fin r → ℕ) :
    catY p = {v | match v with | .inl i => Odd i.val | .inr ⟨i, _⟩ => Even i.val} := rfl

@[simp, grind =]
lemma mem_catX_inl {r : ℕ} {p : Fin r → ℕ} {i : Fin r} :
    Sum.inl i ∈ catX p ↔ Even i.val := Iff.rfl

@[simp, grind =]
lemma mem_catX_inr {r : ℕ} {p : Fin r → ℕ} {x : Σ i : Fin r, Fin (p i)} :
    Sum.inr x ∈ catX p ↔ Odd x.1.val := Iff.rfl

@[simp, grind =]
lemma mem_catY_inl {r : ℕ} {p : Fin r → ℕ} {i : Fin r} :
    Sum.inl i ∈ catY p ↔ Odd i.val := Iff.rfl

@[simp, grind =]
lemma mem_catY_inr {r : ℕ} {p : Fin r → ℕ} {x : Σ i : Fin r, Fin (p i)} :
    Sum.inr x ∈ catY p ↔ Even x.1.val := Iff.rfl

/-- `(catX p, catY p)` is a full vertex bipartition of `caterpillarGraph p`. -/
theorem caterpillarGraph_isBipartitePartition {r : ℕ} (p : Fin r → ℕ) :
    IsBipartitePartition (caterpillarGraph p) (catX p) (catY p) where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun v hvX hvY ↦ by
        rcases v with i | ⟨i, k⟩
        · exact Nat.not_odd_iff_even.mpr hvX hvY
        · exact Nat.not_odd_iff_even.mpr hvY hvX
      mem_of_adj := fun u v huv ↦ by
        rcases u with i | ⟨i, k⟩ <;> rcases v with j | ⟨j, l⟩
        · rw [caterpillarGraph_adj_inl_inl, pathGraph_adj] at huv
          rcases Nat.even_or_odd i.val with hi | hi
          · refine Or.inl ⟨hi, ?_⟩
            rcases huv with h | h
            · rw [mem_catY_inl, ← h]; exact hi.add_one
            · rcases Nat.even_or_odd j.val with hj | hj
              · exfalso
                have hodd : Odd i.val := h ▸ hj.add_one
                exact Nat.not_odd_iff_even.mpr hi hodd
              · exact hj
          · refine Or.inr ⟨hi, ?_⟩
            rcases huv with h | h
            · rw [mem_catX_inl, ← h]; exact hi.add_one
            · rcases Nat.even_or_odd j.val with hj | hj
              · exact hj
              · exfalso
                have heven : Even i.val := h ▸ hj.add_one
                exact Nat.not_even_iff_odd.mpr hi heven
        · rw [caterpillarGraph_adj_inl_inr] at huv
          subst huv
          rcases Nat.even_or_odd i.val with hi | hi
          · exact Or.inl ⟨hi, hi⟩
          · exact Or.inr ⟨hi, hi⟩
        · rw [caterpillarGraph_adj_inr_inl] at huv
          subst huv
          rcases Nat.even_or_odd i.val with hi | hi
          · exact Or.inr ⟨hi, hi⟩
          · exact Or.inl ⟨hi, hi⟩
        · exact False.elim huv }
  union_univ := by
    ext v
    rcases v with i | ⟨i, k⟩
    · simp [Nat.even_or_odd]
    · simp only [Set.mem_union, mem_catX_inr, mem_catY_inr, Set.mem_univ, iff_true]
      exact (Nat.even_or_odd i.val).symm

/-- Number of vertices of `catX p` at spine index `i`. -/
def catXWeight {r : ℕ} (p : Fin r → ℕ) (i : Fin r) : ℕ :=
  if i.val % 2 = 0 then 1 else p i

/-- Number of vertices of `catY p` at spine index `i`. -/
def catYWeight {r : ℕ} (p : Fin r → ℕ) (i : Fin r) : ℕ :=
  if i.val % 2 = 1 then 1 else p i

/-- Number of vertices of `catX p` strictly before spine index `k`. -/
def catXCountBefore {r : ℕ} (p : Fin r → ℕ) (k : ℕ) : ℕ :=
  ∑ j : Fin r, if j.val < k then catXWeight p j else 0

/-- Number of vertices of `catX p` strictly after spine index `k`. -/
def catXCountAfter {r : ℕ} (p : Fin r → ℕ) (k : ℕ) : ℕ :=
  ∑ j : Fin r, if k < j.val then catXWeight p j else 0

/-- Number of vertices of `catY p` strictly after spine index `k`. -/
def catYCountAfter {r : ℕ} (p : Fin r → ℕ) (k : ℕ) : ℕ :=
  ∑ j : Fin r, if k < j.val then catYWeight p j else 0

/-- Total number of vertices in `catX p`. -/
def catTotalX {r : ℕ} (p : Fin r → ℕ) : ℕ :=
  ∑ j : Fin r, catXWeight p j

/-- Total number of vertices in `catY p`. -/
def catTotalY {r : ℕ} (p : Fin r → ℕ) : ℕ :=
  ∑ j : Fin r, catYWeight p j

/-- Total number of edges at spine indices strictly greater than `k`. -/
def catTailEdges {r : ℕ} (p : Fin r → ℕ) (k : ℕ) : ℕ :=
  ∑ j : Fin r, if k < j.val then p j + 1 else 0

private lemma sum_lt_add_single_add_gt {r : ℕ} (f : Fin r → ℕ) (i : Fin r) :
    (∑ j : Fin r, if j.val < i.val then f j else 0) + f i +
      (∑ j : Fin r, if i.val < j.val then f j else 0) = ∑ j : Fin r, f j := by
  have hsingle : f i = ∑ j : Fin r, if j = i then f j else 0 := by simp
  rw [add_assoc, add_comm (f i), ← add_assoc, ← Finset.sum_add_distrib,
    hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j.val i.val with hlt | heq | hgt
  · have hne : j ≠ i := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hlt)
    simp [hlt, hne, Nat.not_lt_of_gt hlt]
  · obtain rfl : j = i := Fin.ext heq; simp
  · have hne : j ≠ i := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hgt)
    simp [hgt, hne, Nat.not_lt_of_gt hgt]

private lemma sum_lt_succ {r : ℕ} (f : Fin r → ℕ) (i : Fin r) :
    (∑ j : Fin r, if j.val < i.val + 1 then f j else 0) =
      (∑ j : Fin r, if j.val < i.val then f j else 0) + f i := by
  have hsingle : f i = ∑ j : Fin r, if j = i then f j else 0 := by simp
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j.val i.val with hlt | heq | hgt
  · have hne : j ≠ i := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hlt)
    simp [hlt, Nat.lt_succ_of_lt hlt, hne]
  · obtain rfl : j = i := Fin.ext heq; simp
  · have hne : j ≠ i := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hgt)
    have hnot : ¬ j.val < i.val + 1 := by omega
    simp [hnot, Nat.not_lt_of_gt hgt, hne]

private lemma sum_gt_pred {r : ℕ} (f : Fin r → ℕ) {i : Fin r} (hi : 0 < i.val) :
    (∑ j : Fin r, if i.val - 1 < j.val then f j else 0) =
      f i + ∑ j : Fin r, if i.val < j.val then f j else 0 := by
  have hsingle : f i = ∑ j : Fin r, if j = i then f j else 0 := by simp
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j.val i.val with hlt | heq | hgt
  · have hne : j ≠ i := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hlt)
    have hnot : ¬ i.val - 1 < j.val := by omega
    simp [hnot, Nat.not_lt_of_gt hlt, hne]
  · obtain rfl : j = i := Fin.ext heq
    have hlt1 : j.val - 1 < j.val := by omega
    simp [hlt1]
  · have hne : j ≠ i := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hgt)
    have hlt1 : i.val - 1 < j.val := by omega
    simp [hlt1, hgt, hne]

private lemma catXWeight_add_catYWeight {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    catXWeight p i + catYWeight p i = p i + 1 := by
  dsimp only [catXWeight, catYWeight]
  have hmod : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h, add_comm]

private lemma catTotalX_add_catTotalY {r : ℕ} (p : Fin r → ℕ) :
    catTotalX p + catTotalY p = r + ∑ i : Fin r, p i := by
  rw [catTotalX, catTotalY, ← Finset.sum_add_distrib]
  simp_rw [catXWeight_add_catYWeight, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, add_comm]

private lemma catXCountBefore_add_weight_add_after {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    catXCountBefore p i.val + catXWeight p i + catXCountAfter p i.val = catTotalX p :=
  sum_lt_add_single_add_gt (catXWeight p) i

private lemma catXCountBefore_succ {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    catXCountBefore p (i.val + 1) = catXCountBefore p i.val + catXWeight p i :=
  sum_lt_succ (catXWeight p) i

private lemma catXCountBefore_mono {r : ℕ} (p : Fin r → ℕ) {a b : ℕ} (hab : a ≤ b) :
    catXCountBefore p a ≤ catXCountBefore p b := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs <;> omega

private lemma catXCountAfter_eq_succ {r : ℕ} (p : Fin r → ℕ) {i : Fin r} (hi : i.val + 1 < r) :
    catXCountAfter p i.val =
      catXWeight p ⟨i.val + 1, hi⟩ + catXCountAfter p (i.val + 1) := by
  have h := sum_gt_pred (catXWeight p) (i := ⟨i.val + 1, hi⟩) (by simp)
  simp only [Nat.add_sub_cancel] at h
  exact h

private lemma catYCountAfter_eq_succ {r : ℕ} (p : Fin r → ℕ) {i : Fin r} (hi : i.val + 1 < r) :
    catYCountAfter p i.val =
      catYWeight p ⟨i.val + 1, hi⟩ + catYCountAfter p (i.val + 1) := by
  have h := sum_gt_pred (catYWeight p) (i := ⟨i.val + 1, hi⟩) (by simp)
  simp only [Nat.add_sub_cancel] at h
  exact h

private lemma catYCountAfter_add_weight_le_of_lt {r : ℕ} (p : Fin r → ℕ)
    {i j : Fin r} (hij : i.val < j.val) :
    catYCountAfter p j.val + catYWeight p j ≤ catYCountAfter p i.val := by
  rw [catYCountAfter, catYCountAfter]
  have hsingle : catYWeight p j = ∑ k : Fin r, if k = j then catYWeight p k else 0 := by simp
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp [hij]
  · split_ifs <;> omega

private lemma catYCountAfter_add_weight_le_total {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    catYCountAfter p i.val + catYWeight p i ≤ catTotalY p := by
  rw [catYCountAfter, catTotalY]
  have hsingle : catYWeight p i = ∑ k : Fin r, if k = i then catYWeight p k else 0 := by simp
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs <;> simp_all

private lemma catXCountAfter_add_catYCountAfter {r : ℕ} (p : Fin r → ℕ) (k : ℕ) :
    catXCountAfter p k + catYCountAfter p k = catTailEdges p k := by
  rw [catXCountAfter, catYCountAfter, catTailEdges, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [catXWeight_add_catYWeight]

private lemma catTailEdges_last {r : ℕ} (p : Fin r → ℕ) :
    catTailEdges p (r - 1) = 0 := by
  rw [catTailEdges, Finset.sum_eq_zero]
  intro j _
  have hj : ¬ r - 1 < j.val := by omega
  simp [hj]

private lemma catTailEdges_zero_add {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r) :
    catTailEdges p 0 + p ⟨0, hr⟩ = (r - 1) + ∑ j : Fin r, p j := by
  have hsplit := sum_lt_add_single_add_gt (fun j : Fin r ↦ p j + 1) ⟨0, hr⟩
  have hlt0 : (∑ j : Fin r, if j.val < (⟨0, hr⟩ : Fin r).val then p j + 1 else 0) = 0 := by
    simp
  rw [hlt0, zero_add] at hsplit
  have htail : (∑ j : Fin r, if (⟨0, hr⟩ : Fin r).val < j.val then p j + 1 else 0) =
      catTailEdges p 0 := rfl
  rw [htail, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsplit
  omega

private lemma catTailEdges_pred {r : ℕ} (p : Fin r → ℕ) {i : Fin r} (hi : 0 < i.val) :
    catTailEdges p (i.val - 1) = catTailEdges p i.val + (p i + 1) := by
  rw [add_comm]
  exact sum_gt_pred (fun j : Fin r ↦ p j + 1) hi

/-- Rank of a vertex within `catX p` (indexed left-to-right along the spine). -/
def catXRank {r : ℕ} (p : Fin r → ℕ) : Fin r ⊕ (Σ i : Fin r, Fin (p i)) → ℕ
  | .inl i => catXCountBefore p i.val
  | .inr ⟨i, k⟩ => catXCountBefore p i.val + k.val

/-- Rank of a vertex within `catY p` (indexed right-to-left along the spine). -/
def catYRank {r : ℕ} (p : Fin r → ℕ) : Fin r ⊕ (Σ i : Fin r, Fin (p i)) → ℕ
  | .inl i => catYCountAfter p i.val
  | .inr ⟨i, k⟩ => catYCountAfter p i.val + k.val

/-- Closed-form set-ordered odd-graceful labeling on `caterpillarGraph p` implementing the
odd-graceful subdivision algorithm. -/
def oddGracefulCatLabeling {r : ℕ} (p : Fin r → ℕ) :
    Fin r ⊕ (Σ i : Fin r, Fin (p i)) → ℕ
  | .inl i =>
    if i.val % 2 = 0 then 2 * catXRank p (.inl i)
    else 2 * catTotalX p - 1 + 2 * catYRank p (.inl i)
  | .inr ⟨i, k⟩ =>
    if i.val % 2 = 1 then 2 * catXRank p (.inr ⟨i, k⟩)
    else 2 * catTotalX p - 1 + 2 * catYRank p (.inr ⟨i, k⟩)

lemma oddGracefulCatLabeling_def {r : ℕ} (p : Fin r → ℕ) :
    oddGracefulCatLabeling p = fun v ↦ match v with
      | .inl i =>
        if i.val % 2 = 0 then 2 * catXRank p (.inl i)
        else 2 * catTotalX p - 1 + 2 * catYRank p (.inl i)
      | .inr ⟨i, k⟩ =>
        if i.val % 2 = 1 then 2 * catXRank p (.inr ⟨i, k⟩)
        else 2 * catTotalX p - 1 + 2 * catYRank p (.inr ⟨i, k⟩) := rfl

@[simp]
lemma oddGracefulCatLabeling_of_mem_catX {r : ℕ} {p : Fin r → ℕ}
    {v : Fin r ⊕ (Σ i : Fin r, Fin (p i))} (hv : v ∈ catX p) :
    oddGracefulCatLabeling p v = 2 * catXRank p v := by
  rcases v with i | ⟨i, k⟩
  · rw [mem_catX_inl, Nat.even_iff] at hv
    simp [oddGracefulCatLabeling, hv]
  · rw [mem_catX_inr, Nat.odd_iff] at hv
    simp [oddGracefulCatLabeling, hv]

@[simp]
lemma oddGracefulCatLabeling_of_mem_catY {r : ℕ} {p : Fin r → ℕ}
    {v : Fin r ⊕ (Σ i : Fin r, Fin (p i))} (hv : v ∈ catY p) :
    oddGracefulCatLabeling p v = 2 * catTotalX p - 1 + 2 * catYRank p v := by
  rcases v with i | ⟨i, k⟩
  · rw [mem_catY_inl, Nat.odd_iff] at hv
    simp [oddGracefulCatLabeling, hv]
  · rw [mem_catY_inr, Nat.even_iff] at hv
    simp [oddGracefulCatLabeling, hv]

private lemma catXRank_lt_total {r : ℕ} (p : Fin r → ℕ)
    {v : Fin r ⊕ (Σ i : Fin r, Fin (p i))} (hv : v ∈ catX p) :
    catXRank p v < catTotalX p := by
  rcases v with i | ⟨i, k⟩
  · rw [mem_catX_inl, Nat.even_iff] at hv
    have hsplit := catXCountBefore_add_weight_add_after p i
    have hw : catXWeight p i = 1 := by simp [catXWeight, hv]
    dsimp only [catXRank]
    omega
  · rw [mem_catX_inr, Nat.odd_iff] at hv
    have hsplit := catXCountBefore_add_weight_add_after p i
    have hw : catXWeight p i = p i := by simp [catXWeight, hv]
    dsimp only [catXRank]
    have hk := k.isLt
    omega

private lemma catYRank_lt_total {r : ℕ} (p : Fin r → ℕ)
    {v : Fin r ⊕ (Σ i : Fin r, Fin (p i))} (hv : v ∈ catY p) :
    catYRank p v < catTotalY p := by
  rcases v with i | ⟨i, k⟩
  · rw [mem_catY_inl, Nat.odd_iff] at hv
    have hle := catYCountAfter_add_weight_le_total p i
    have hw : catYWeight p i = 1 := by simp [catYWeight, hv]
    dsimp only [catYRank]
    omega
  · rw [mem_catY_inr, Nat.even_iff] at hv
    have hle := catYCountAfter_add_weight_le_total p i
    have hw : catYWeight p i = p i := by simp [catYWeight, hv]
    dsimp only [catYRank]
    have hk := k.isLt
    omega

private lemma one_le_catTotalX {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r) :
    1 ≤ catTotalX p := by
  have hle : catXWeight p ⟨0, hr⟩ ≤ catTotalX p :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hw : catXWeight p ⟨0, hr⟩ = 1 := by simp [catXWeight]
  omega

private lemma one_le_catTotalY {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hq : 1 ≤ (caterpillarGraph p).edgeSet.ncard) : 1 ≤ catTotalY p := by
  rw [ncard_edgeSet_caterpillarGraph p hr] at hq
  by_cases hr1 : r = 1
  · subst hr1
    have hp0 : 1 ≤ p ⟨0, hr⟩ := by
      have hsum : ∑ i : Fin 1, p i = p ⟨0, hr⟩ := Fin.sum_univ_one p
      omega
    have hle : catYWeight p ⟨0, hr⟩ ≤ catTotalY p :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hw : catYWeight p ⟨0, hr⟩ = p ⟨0, hr⟩ := by simp [catYWeight]
    omega
  · have hr2 : 2 ≤ r := by omega
    have hle : catYWeight p ⟨1, hr2⟩ ≤ catTotalY p :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hw : catYWeight p ⟨1, hr2⟩ = 1 := by simp [catYWeight]
    omega

private lemma catXRank_injOn {r : ℕ} (p : Fin r → ℕ) :
    Set.InjOn (catXRank p) (catX p) := by
  intro u hu v hv heq
  let idxOf : Fin r ⊕ (Σ i : Fin r, Fin (p i)) → Fin r
    | .inl i => i
    | .inr ⟨i, _⟩ => i
  have hbounds : ∀ w ∈ catX p,
      catXCountBefore p (idxOf w).val ≤ catXRank p w ∧
        catXRank p w < catXCountBefore p ((idxOf w).val + 1) := by
    intro w hw
    rw [catXCountBefore_succ]
    rcases w with i | ⟨i, k⟩
    · rw [mem_catX_inl, Nat.even_iff] at hw
      have hwt : catXWeight p i = 1 := by simp [catXWeight, hw]
      exact ⟨by simp [idxOf, catXRank], by simp [idxOf, catXRank, hwt]⟩
    · rw [mem_catX_inr, Nat.odd_iff] at hw
      have hwt : catXWeight p i = p i := by simp [catXWeight, hw]
      have hk := k.isLt
      exact ⟨by simp [idxOf, catXRank], by simp [idxOf, catXRank, hwt, hk]⟩
  have hidx : idxOf u = idxOf v := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 := (hbounds u hu).2
      have h2 := (hbounds v hv).1
      have hmono := catXCountBefore_mono p (show (idxOf u).val + 1 ≤ (idxOf v).val by omega)
      omega
    · have h1 := (hbounds v hv).2
      have h2 := (hbounds u hu).1
      have hmono := catXCountBefore_mono p (show (idxOf v).val + 1 ≤ (idxOf u).val by omega)
      omega
  rcases u with i | ⟨i, k₁⟩ <;> rcases v with j | ⟨j, k₂⟩
  · exact congrArg Sum.inl hidx
  · exfalso; have hij : i = j := hidx; subst hij; exact Nat.not_odd_iff_even.mpr hu hv
  · exfalso; have hij : i = j := hidx; subst hij; exact Nat.not_odd_iff_even.mpr hv hu
  · dsimp only [idxOf] at hidx
    subst hidx
    dsimp only [catXRank] at heq
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hk
    rfl

private lemma catYRank_injOn {r : ℕ} (p : Fin r → ℕ) :
    Set.InjOn (catYRank p) (catY p) := by
  intro u hu v hv heq
  let idxOf : Fin r ⊕ (Σ i : Fin r, Fin (p i)) → Fin r
    | .inl i => i
    | .inr ⟨i, _⟩ => i
  have hbounds : ∀ w ∈ catY p,
      catYCountAfter p (idxOf w).val ≤ catYRank p w ∧
        catYRank p w < catYCountAfter p (idxOf w).val + catYWeight p (idxOf w) := by
    intro w hw
    rcases w with i | ⟨i, k⟩
    · rw [mem_catY_inl, Nat.odd_iff] at hw
      have hwt : catYWeight p i = 1 := by simp [catYWeight, hw]
      exact ⟨by simp [idxOf, catYRank], by simp [idxOf, catYRank, hwt]⟩
    · rw [mem_catY_inr, Nat.even_iff] at hw
      have hwt : catYWeight p i = p i := by simp [catYWeight, hw]
      have hk := k.isLt
      exact ⟨by simp [idxOf, catYRank], by simp [idxOf, catYRank, hwt, hk]⟩
  have hidx : idxOf u = idxOf v := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 := (hbounds u hu).1
      have h2 := (hbounds v hv).2
      have hle := catYCountAfter_add_weight_le_of_lt p hlt
      omega
    · have h1 := (hbounds v hv).1
      have h2 := (hbounds u hu).2
      have hle := catYCountAfter_add_weight_le_of_lt p hgt
      omega
  rcases u with i | ⟨i, k₁⟩ <;> rcases v with j | ⟨j, k₂⟩
  · exact congrArg Sum.inl hidx
  · exfalso; have hij : i = j := hidx; subst hij; exact Nat.not_odd_iff_even.mpr hv hu
  · exfalso; have hij : i = j := hidx; subst hij; exact Nat.not_odd_iff_even.mpr hu hv
  · dsimp only [idxOf] at hidx
    subst hidx
    dsimp only [catYRank] at heq
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hk
    rfl

private lemma oddGracefulCatLabeling_edgeDiff_of_mem {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    {x y : Fin r ⊕ (Σ i : Fin r, Fin (p i))} (hx : x ∈ catX p) (hy : y ∈ catY p) :
    Int.natAbs ((oddGracefulCatLabeling p x : ℤ) - oddGracefulCatLabeling p y) =
      2 * ((catTotalX p - 1 - catXRank p x) + catYRank p y) + 1 := by
  have hx1 := one_le_catTotalX p hr
  have hxlt := catXRank_lt_total p hx
  rw [oddGracefulCatLabeling_of_mem_catX hx, oddGracefulCatLabeling_of_mem_catY hy]
  omega

/-- Closed-form `oddGracefulCatLabeling p` is a set-ordered odd-graceful labeling of
`caterpillarGraph p` with respect to `(catX p, catY p)`. -/
theorem caterpillarGraph_isSetOrderedOddGracefulLabeling {r : ℕ} (p : Fin r → ℕ)
    (hr : 1 ≤ r) (hq : 1 ≤ (caterpillarGraph p).edgeSet.ncard) :
    IsSetOrderedOddGracefulLabeling (caterpillarGraph p) (catX p) (catY p)
      (oddGracefulCatLabeling p) := by
  have hBip := caterpillarGraph_isBipartitePartition p
  have hx1 := one_le_catTotalX p hr
  have hy1 := one_le_catTotalY p hr hq
  let q := (caterpillarGraph p).edgeSet.ncard
  have htot : catTotalX p + catTotalY p = q + 1 := by
    rw [catTotalX_add_catTotalY, show q = (caterpillarGraph p).edgeSet.ncard from rfl,
      ncard_edgeSet_caterpillarGraph p hr]
    omega
  refine ⟨hBip, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v heq
    rcases hBip.mem_or_mem u with huX | huY <;> rcases hBip.mem_or_mem v with hvX | hvY
    · rw [oddGracefulCatLabeling_of_mem_catX huX, oddGracefulCatLabeling_of_mem_catX hvX] at heq
      exact catXRank_injOn p huX hvX (by omega)
    · exfalso
      rw [oddGracefulCatLabeling_of_mem_catX huX, oddGracefulCatLabeling_of_mem_catY hvY] at heq
      have hxlt := catXRank_lt_total p huX
      omega
    · exfalso
      rw [oddGracefulCatLabeling_of_mem_catY huY, oddGracefulCatLabeling_of_mem_catX hvX] at heq
      have hxlt := catXRank_lt_total p hvX
      omega
    · rw [oddGracefulCatLabeling_of_mem_catY huY, oddGracefulCatLabeling_of_mem_catY hvY] at heq
      exact catYRank_injOn p huY hvY (by omega)
  · intro v
    rcases hBip.mem_or_mem v with hvX | hvY
    · rw [oddGracefulCatLabeling_of_mem_catX hvX]
      have hxlt := catXRank_lt_total p hvX
      omega
    · rw [oddGracefulCatLabeling_of_mem_catY hvY]
      have hylt := catYRank_lt_total p hvY
      omega
  · refine ⟨Sum.inl ⟨0, hr⟩, ?_⟩
    have hmem : Sum.inl (⟨0, hr⟩ : Fin r) ∈ catX p := by simp [mem_catX_inl]
    rw [oddGracefulCatLabeling_of_mem_catX hmem]
    simp [catXRank, catXCountBefore]
  · ext n
    simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have huv : (caterpillarGraph p).Adj u v := he
      change (edgeDiffLabeling (caterpillarGraph p) (oddGracefulCatLabeling p)).get u v huv ∈
        oddInterval q
      rw [edgeDiffLabeling_get, mem_oddInterval_iff]
      have hubound : oddGracefulCatLabeling p u < 2 * q := by
        rcases hBip.mem_or_mem u with huX | huY
        · rw [oddGracefulCatLabeling_of_mem_catX huX]; have := catXRank_lt_total p huX; omega
        · rw [oddGracefulCatLabeling_of_mem_catY huY]; have := catYRank_lt_total p huY; omega
      have hvbound : oddGracefulCatLabeling p v < 2 * q := by
        rcases hBip.mem_or_mem v with hvX | hvY
        · rw [oddGracefulCatLabeling_of_mem_catX hvX]; have := catXRank_lt_total p hvX; omega
        · rw [oddGracefulCatLabeling_of_mem_catY hvY]; have := catYRank_lt_total p hvY; omega
      rcases hBip.bipartite.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · have hdiff := oddGracefulCatLabeling_edgeDiff_of_mem p hr huX hvY
        rw [oddGracefulCatLabeling_of_mem_catX huX] at hubound
        rw [oddGracefulCatLabeling_of_mem_catY hvY] at hvbound
        rw [hdiff]
        exact ⟨⟨_, rfl⟩, by omega⟩
      · rw [show Int.natAbs ((oddGracefulCatLabeling p u : ℤ) - oddGracefulCatLabeling p v) =
            Int.natAbs ((oddGracefulCatLabeling p v : ℤ) - oddGracefulCatLabeling p u) from
          by rw [← Int.natAbs_neg, neg_sub]]
        have hdiff := oddGracefulCatLabeling_edgeDiff_of_mem p hr hvX huY
        rw [oddGracefulCatLabeling_of_mem_catY huY] at hubound
        rw [oddGracefulCatLabeling_of_mem_catX hvX] at hvbound
        rw [hdiff]
        exact ⟨⟨_, rfl⟩, by omega⟩
    · rintro ⟨⟨d, rfl⟩, hlt⟩
      have hdq : d < q := by omega
      let S : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ catTailEdges p j.val ≤ d
      have hSne : S.Nonempty := ⟨⟨r - 1, by omega⟩, by simp [S, catTailEdges_last]⟩
      let i : Fin r := S.min' hSne
      have hi_mem : i ∈ S := Finset.min'_mem S hSne
      have hi_le : catTailEdges p i.val ≤ d := (Finset.mem_filter.mp hi_mem).2
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
      · have hi_eq : i = ⟨0, hr⟩ := Fin.ext hi0
        simp only [hi_eq, Fin.val_mk] at hi_le
        have hq_cat : q = (r - 1) + ∑ j : Fin r, p j := ncard_edgeSet_caterpillarGraph p hr
        have hsum0 := catTailEdges_zero_add p hr
        have hk : d - catTailEdges p 0 < p ⟨0, hr⟩ := by omega
        let u : Fin r ⊕ (Σ j : Fin r, Fin (p j)) := .inl ⟨0, hr⟩
        let v : Fin r ⊕ (Σ j : Fin r, Fin (p j)) := .inr ⟨⟨0, hr⟩, ⟨d - catTailEdges p 0, hk⟩⟩
        have hadj : (caterpillarGraph p).Adj u v := rfl
        refine ⟨⟨s(u, v), hadj⟩, ?_⟩
        change Int.natAbs ((oddGracefulCatLabeling p u : ℤ) - oddGracefulCatLabeling p v) =
          2 * d + 1
        have huX : u ∈ catX p := by simp [u, mem_catX_inl]
        have hvY : v ∈ catY p := by simp [v, mem_catY_inr]
        rw [oddGracefulCatLabeling_edgeDiff_of_mem p hr huX hvY]
        have hsplit := catXCountBefore_add_weight_add_after p ⟨0, hr⟩
        change catXCountBefore p 0 + catXWeight p ⟨0, hr⟩ + catXCountAfter p 0 =
          catTotalX p at hsplit
        have hwt : catXWeight p ⟨0, hr⟩ = 1 := by simp [catXWeight]
        have htail := catXCountAfter_add_catYCountAfter p 0
        dsimp only [u, v, catXRank, catYRank]
        omega
      · let i' : Fin r := ⟨i.val - 1, by omega⟩
        have hi'_lt : i' < i := by simp [i', Fin.lt_def]; omega
        have hi'_nmem : i' ∉ S := fun h ↦ absurd (Finset.min'_le S i' h) (not_le_of_gt hi'_lt)
        have hd_lt : d < catTailEdges p i'.val := by simpa [S] using hi'_nmem
        have hpred := catTailEdges_pred p hi_pos
        change catTailEdges p i'.val = catTailEdges p i.val + (p i + 1) at hpred
        rcases lt_or_eq_of_le (show d ≤ catTailEdges p i.val + p i by omega) with hd_p | hd_eq
        · have hk : d - catTailEdges p i.val < p i := by omega
          rcases Nat.even_or_odd i.val with hi_even | hi_odd
          · let u : Fin r ⊕ (Σ j : Fin r, Fin (p j)) := .inl i
            let v : Fin r ⊕ (Σ j : Fin r, Fin (p j)) :=
              .inr ⟨i, ⟨d - catTailEdges p i.val, hk⟩⟩
            have hadj : (caterpillarGraph p).Adj u v := rfl
            refine ⟨⟨s(u, v), hadj⟩, ?_⟩
            change Int.natAbs ((oddGracefulCatLabeling p u : ℤ) - oddGracefulCatLabeling p v) =
              2 * d + 1
            rw [oddGracefulCatLabeling_edgeDiff_of_mem p hr hi_even hi_even]
            have hsplit := catXCountBefore_add_weight_add_after p i
            have hwt : catXWeight p i = 1 := by simp [catXWeight, Nat.even_iff.mp hi_even]
            have htail := catXCountAfter_add_catYCountAfter p i.val
            dsimp only [u, v, catXRank, catYRank]; omega
          · let u : Fin r ⊕ (Σ j : Fin r, Fin (p j)) :=
              .inr ⟨i, ⟨p i - 1 - (d - catTailEdges p i.val), by omega⟩⟩
            let v : Fin r ⊕ (Σ j : Fin r, Fin (p j)) := .inl i
            have hadj : (caterpillarGraph p).Adj u v := rfl
            refine ⟨⟨s(u, v), hadj⟩, ?_⟩
            change Int.natAbs ((oddGracefulCatLabeling p u : ℤ) - oddGracefulCatLabeling p v) =
              2 * d + 1
            rw [oddGracefulCatLabeling_edgeDiff_of_mem p hr hi_odd hi_odd]
            have hsplit := catXCountBefore_add_weight_add_after p i
            have hwt : catXWeight p i = p i := by simp [catXWeight, Nat.odd_iff.mp hi_odd]
            have htail := catXCountAfter_add_catYCountAfter p i.val
            dsimp only [u, v, catXRank, catYRank]; omega
        · have hadj_path : (pathGraph r).Adj i' i := by
            rw [pathGraph_adj]; left; simp [i']; omega
          have hi'_succ : i'.val + 1 = i.val := by simp [i']; omega
          have hi'_bound : i'.val + 1 < r := by omega
          have hi_eq_mk : (⟨i'.val + 1, hi'_bound⟩ : Fin r) = i := Fin.ext hi'_succ
          rcases Nat.even_or_odd i.val with hi_even | hi_odd
          · have hi'_odd : Odd i'.val := by
              rw [← hi'_succ] at hi_even
              exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hi_even)
            let u : Fin r ⊕ (Σ j : Fin r, Fin (p j)) := .inl i
            let v : Fin r ⊕ (Σ j : Fin r, Fin (p j)) := .inl i'
            have hadj : (caterpillarGraph p).Adj u v := hadj_path.symm
            refine ⟨⟨s(u, v), hadj⟩, ?_⟩
            change Int.natAbs ((oddGracefulCatLabeling p u : ℤ) - oddGracefulCatLabeling p v) =
              2 * d + 1
            rw [oddGracefulCatLabeling_edgeDiff_of_mem p hr hi_even hi'_odd]
            have hsplit := catXCountBefore_add_weight_add_after p i
            have hwtX : catXWeight p i = 1 := by simp [catXWeight, Nat.even_iff.mp hi_even]
            have hsuccY := catYCountAfter_eq_succ p hi'_bound
            rw [hi_eq_mk, hi'_succ] at hsuccY
            have hwtY : catYWeight p i = p i := by simp [catYWeight, Nat.even_iff.mp hi_even]
            have htail := catXCountAfter_add_catYCountAfter p i.val
            dsimp only [u, v, catXRank, catYRank]; omega
          · have hi'_even : Even i'.val := by
              rw [← hi'_succ] at hi_odd
              exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hi_odd)
            let u : Fin r ⊕ (Σ j : Fin r, Fin (p j)) := .inl i'
            let v : Fin r ⊕ (Σ j : Fin r, Fin (p j)) := .inl i
            have hadj : (caterpillarGraph p).Adj u v := hadj_path
            refine ⟨⟨s(u, v), hadj⟩, ?_⟩
            change Int.natAbs ((oddGracefulCatLabeling p u : ℤ) - oddGracefulCatLabeling p v) =
              2 * d + 1
            rw [oddGracefulCatLabeling_edgeDiff_of_mem p hr hi'_even hi_odd]
            have hsplit := catXCountBefore_add_weight_add_after p i'
            have hwtX' : catXWeight p i' = 1 := by simp [catXWeight, Nat.even_iff.mp hi'_even]
            have hsuccX := catXCountAfter_eq_succ p hi'_bound
            rw [hi_eq_mk, hi'_succ] at hsuccX
            have hwtX : catXWeight p i = p i := by simp [catXWeight, Nat.odd_iff.mp hi_odd]
            have htail := catXCountAfter_add_catYCountAfter p i.val
            dsimp only [u, v, catXRank, catYRank]; omega
  · intro x hx y hy
    rw [oddGracefulCatLabeling_of_mem_catX hx, oddGracefulCatLabeling_of_mem_catY hy]
    have hxlt := catXRank_lt_total p hx
    omega

private lemma flipX_properties {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    [DecidablePred (· ∈ X)] {θ : V → ℕ}
    (hBip : IsBipartitePartition G X Y) (hθ_inj : Function.Injective θ)
    (hθ_lt : ∀ v, θ v < 2 * G.edgeSet.ncard)
    {maxX minY : ℕ} (hle_maxX : ∀ x ∈ X, θ x ≤ maxX) (hminY_le : ∀ y ∈ Y, minY ≤ θ y)
    (hmaxX_lt_minY : maxX < minY) (hmaxX_lt_2q : maxX < 2 * G.edgeSet.ncard) :
    let fv : V → ℕ := fun v ↦ if v ∈ X then maxX - θ v else θ v
    Function.Injective fv ∧ (∀ v, fv v < 2 * G.edgeSet.ncard) ∧ IsSetOrdered X Y fv := by
  intro fv
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    dsimp only [fv] at huv
    rcases hBip.mem_or_mem u with huX | huY <;> rcases hBip.mem_or_mem v with hvX | hvY
    · simp only [huX, hvX, ↓reduceIte] at huv
      have hu_le := hle_maxX u huX; have hv_le := hle_maxX v hvX
      exact hθ_inj (by omega)
    · have hnv := hBip.notMem_left_of_mem hvY
      simp only [huX, hnv, ↓reduceIte] at huv
      have hmin := hminY_le v hvY; omega
    · have hnu := hBip.notMem_left_of_mem huY
      simp only [hnu, hvX, ↓reduceIte] at huv
      have hmin := hminY_le u huY; omega
    · have hnu := hBip.notMem_left_of_mem huY; have hnv := hBip.notMem_left_of_mem hvY
      simp only [hnu, hnv, ↓reduceIte] at huv
      exact hθ_inj huv
  · intro v
    dsimp only [fv]
    split_ifs
    · omega
    · exact hθ_lt v
  · intro x hx y hy
    have hny := hBip.notMem_left_of_mem hy
    dsimp only [fv]; simp only [hx, hny, ↓reduceIte]
    have hmin := hminY_le y hy; omega

/-- Any graph admitting a set-ordered odd-graceful labeling (with at least one edge) admits a
set-ordered odd-edge $W$-magic total labeling for every `kind : WMagicKind` on the same
bipartition `(X, Y)`. -/
theorem setOrderedOddEdgeWMagicTotalLabeling_of_setOrderedOddGracefulLabeling
    {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {θ : V → ℕ}
    (hq : 1 ≤ G.edgeSet.ncard) (hθ : IsSetOrderedOddGracefulLabeling G X Y θ)
    (kind : WMagicKind) :
    ∃ f : TotalColoring G, ∃ k : ℕ, IsSetOrderedOddEdgeWMagicTotalLabeling kind G X Y f k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases hθ with ⟨hBip, ⟨hθ_inj, hθ_lt, _, hθ_range⟩, hθ_ord⟩
  obtain ⟨e0, he0⟩ := Set.nonempty_of_ncard_ne_zero (show G.edgeSet.ncard ≠ 0 by omega)
  have hXY_ne : X.Nonempty ∧ Y.Nonempty := by
    induction e0 using Sym2.inductionOn with | _ u v => exact hBip.nonempty_of_adj he0
  let q := G.edgeSet.ncard
  let finX : Finset V := Finset.univ.filter (· ∈ X)
  let finY : Finset V := Finset.univ.filter (· ∈ Y)
  have hfinX_ne : finX.Nonempty := by
    obtain ⟨x, hx⟩ := hXY_ne.1; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hfinY_ne : finY.Nonempty := by
    obtain ⟨y, hy⟩ := hXY_ne.2; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
  let maxX : ℕ := finX.sup' hfinX_ne θ
  let minY : ℕ := finY.inf' hfinY_ne θ
  have hle_maxX : ∀ x ∈ X, θ x ≤ maxX := fun x hx ↦
    Finset.le_sup' θ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  have hminY_le : ∀ y ∈ Y, minY ≤ θ y := fun y hy ↦
    Finset.inf'_le θ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  have hmaxX_lt_minY : maxX < minY :=
    (isSetOrdered_iff_sup'_lt_inf' θ hfinX_ne hfinY_ne).mp hθ_ord
  have hmaxX_lt_2q : maxX < 2 * q := by
    rcases Finset.exists_mem_eq_sup' hfinX_ne θ with ⟨xmax, _, heq⟩
    change maxX = θ xmax at heq
    rw [heq]; exact hθ_lt xmax
  have hed_lt : ∀ {u v : V} (h : G.Adj u v), Int.natAbs ((θ u : ℤ) - θ v) < 2 * q := by
    intro u v huv
    have hmem : edgeDiffLabeling G θ ⟨s(u, v), huv⟩ ∈ Set.range (edgeDiffLabeling G θ) :=
      ⟨_, rfl⟩
    rw [hθ_range, mem_oddInterval_iff] at hmem
    exact hmem.2
  cases kind with
  | edgeDifference =>
    let f : TotalColoring G :=
      { vertex := θ
        edge := (edgeDiffLabeling G θ).compRight (fun x ↦ 2 * q - x) }
    refine ⟨f, 2 * q, ⟨hBip, ⟨hθ_lt, range_compRight_compl _ q hθ_range, ?_⟩, hθ_ord⟩, hθ_inj⟩
    intro u v huv
    rw [wMagicEq_edgeDifference]
    refine ⟨by omega, ?_⟩
    change (2 * q - Int.natAbs ((θ u : ℤ) - θ v)) + Int.natAbs ((θ u : ℤ) - θ v) = 2 * q
    have hlt := hed_lt huv; omega
  | edgeMagic =>
    let fv : V → ℕ := fun v ↦ if v ∈ X then maxX - θ v else θ v
    obtain ⟨hfv_inj, hfv_lt, hfv_ord⟩ :=
      flipX_properties hBip hθ_inj hθ_lt hle_maxX hminY_le hmaxX_lt_minY hmaxX_lt_2q
    let f : TotalColoring G :=
      { vertex := fv
        edge := (edgeDiffLabeling G θ).compRight (fun x ↦ 2 * q - x) }
    refine ⟨f, 2 * q + maxX,
      ⟨hBip, ⟨hfv_lt, range_compRight_compl _ q hθ_range, ?_⟩, hfv_ord⟩, hfv_inj⟩
    have hstep : ∀ {a b : V} (hab : G.Adj a b), a ∈ X → b ∈ Y →
        WMagicEq .edgeMagic (2 * q + maxX) (f.vertex a) (f.vertex b) (f.edgeVal a b hab) := by
      intro a b hab haX hbY
      rw [wMagicEq_edgeMagic]
      refine ⟨by omega, ?_⟩
      change fv a + (2 * q - Int.natAbs ((θ a : ℤ) - θ b)) + fv b = 2 * q + maxX
      have hlt := hed_lt hab; have hnb := hBip.notMem_left_of_mem hbY
      have hord := hθ_ord a haX b hbY; have hle := hle_maxX a haX
      dsimp only [fv]; simp only [haX, hnb, ↓reduceIte]
      have hdiff : Int.natAbs ((θ a : ℤ) - θ b) = θ b - θ a := by omega
      rw [hdiff]; omega
    intro u v huv
    rcases hBip.bipartite.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · exact hstep huv huX hvY
    · simpa [f.edgeVal_comm u v huv] using (hstep huv.symm hvX huY).symm
  | felicitousDifference =>
    let fv : V → ℕ := fun v ↦ if v ∈ X then maxX - θ v else θ v
    obtain ⟨hfv_inj, hfv_lt, hfv_ord⟩ :=
      flipX_properties hBip hθ_inj hθ_lt hle_maxX hminY_le hmaxX_lt_minY hmaxX_lt_2q
    let f : TotalColoring G :=
      { vertex := fv
        edge := edgeDiffLabeling G θ }
    refine ⟨f, maxX, ⟨hBip, ⟨hfv_lt, hθ_range, ?_⟩, hfv_ord⟩, hfv_inj⟩
    have hstep : ∀ {a b : V} (hab : G.Adj a b), a ∈ X → b ∈ Y →
        WMagicEq .felicitousDifference maxX (f.vertex a) (f.vertex b) (f.edgeVal a b hab) := by
      intro a b hab haX hbY
      rw [wMagicEq_felicitousDifference]
      change Int.natAbs ((fv a + fv b : ℤ) - (Int.natAbs ((θ a : ℤ) - θ b) : ℤ)) = maxX
      have hnb := hBip.notMem_left_of_mem hbY
      have hord := hθ_ord a haX b hbY; have hle := hle_maxX a haX
      dsimp only [fv]; simp only [haX, hnb, ↓reduceIte]
      have hdiff : Int.natAbs ((θ a : ℤ) - θ b) = θ b - θ a := by omega
      rw [hdiff]
      have heq : ((maxX - θ a : ℕ) + (θ b : ℤ)) - ((θ b - θ a : ℕ) : ℤ) = (maxX : ℤ) := by omega
      rw [heq]; simp
    intro u v huv
    rcases hBip.bipartite.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · exact hstep huv huX hvY
    · simpa [f.edgeVal_comm u v huv] using (hstep huv.symm hvX huY).symm
  | gracefulDifference =>
    let fv : V → ℕ := fun v ↦ if v ∈ X then maxX - θ v else 2 * q - 1 + minY - θ v
    let f : TotalColoring G :=
      { vertex := fv
        edge := (edgeDiffLabeling G θ).compRight (fun x ↦ 2 * q - x) }
    have hfv_inj : Function.Injective fv := by
      intro u v huv
      dsimp only [fv] at huv
      rcases hBip.mem_or_mem u with huX | huY <;> rcases hBip.mem_or_mem v with hvX | hvY
      · simp only [huX, hvX, ↓reduceIte] at huv
        have hu_le := hle_maxX u huX; have hv_le := hle_maxX v hvX
        exact hθ_inj (by omega)
      · have hnv := hBip.notMem_left_of_mem hvY
        simp only [huX, hnv, ↓reduceIte] at huv
        have hv_lt := hθ_lt v; omega
      · have hnu := hBip.notMem_left_of_mem huY
        simp only [hnu, hvX, ↓reduceIte] at huv
        have hu_lt := hθ_lt u; omega
      · have hnu := hBip.notMem_left_of_mem huY; have hnv := hBip.notMem_left_of_mem hvY
        simp only [hnu, hnv, ↓reduceIte] at huv
        have hu_lt := hθ_lt u; have hv_lt := hθ_lt v
        exact hθ_inj (by omega)
    have hfv_ord : IsSetOrdered X Y fv := by
      intro x hx y hy
      have hny := hBip.notMem_left_of_mem hy
      dsimp only [fv]; simp only [hx, hny, ↓reduceIte]
      have hy_lt := hθ_lt y; omega
    refine ⟨f, minY - maxX - 1,
      ⟨hBip, ⟨?_, range_compRight_compl _ q hθ_range, ?_⟩, hfv_ord⟩, hfv_inj⟩
    · intro v
      dsimp only [f, fv]
      rcases hBip.mem_or_mem v with hvX | hvY
      · simp only [hvX, ↓reduceIte]; omega
      · have hnv := hBip.notMem_left_of_mem hvY
        simp only [hnv, ↓reduceIte]
        have hmin := hminY_le v hvY; have hv_lt := hθ_lt v; omega
    · have hstep : ∀ {a b : V} (hab : G.Adj a b), a ∈ X → b ∈ Y →
          WMagicEq .gracefulDifference (minY - maxX - 1)
            (f.vertex a) (f.vertex b) (f.edgeVal a b hab) := by
        intro a b hab haX hbY
        rw [wMagicEq_gracefulDifference]
        change Int.natAbs ((Int.natAbs ((fv a : ℤ) - fv b) : ℤ) -
          ((2 * q - Int.natAbs ((θ a : ℤ) - θ b) : ℕ) : ℤ)) = minY - maxX - 1
        have hlt := hed_lt hab; have hnb := hBip.notMem_left_of_mem hbY
        have hord := hθ_ord a haX b hbY; have hle := hle_maxX a haX
        have hb_lt := hθ_lt b; have hmin := hminY_le b hbY
        dsimp only [fv]; simp only [haX, hnb, ↓reduceIte]
        have hdiffθ : Int.natAbs ((θ a : ℤ) - θ b) = θ b - θ a := by omega
        have hdifff : Int.natAbs (((maxX - θ a : ℕ) : ℤ) -
            ((2 * q - 1 + minY - θ b : ℕ) : ℤ)) =
            2 * q - 1 + minY - maxX - (θ b - θ a) := by omega
        rw [hdiffθ, hdifff]
        have heq : ((2 * q - 1 + minY - maxX - (θ b - θ a) : ℕ) : ℤ) -
            ((2 * q - (θ b - θ a) : ℕ) : ℤ) = ((minY - maxX - 1 : ℕ) : ℤ) := by omega
        rw [heq]; simp
      intro u v huv
      rcases hBip.bipartite.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · exact hstep huv huX hvY
      · simpa [f.edgeVal_comm u v huv] using (hstep huv.symm hvX huY).symm

/-- Every parameterized caterpillar `caterpillarGraph p` with at least one edge admits a
set-ordered odd-edge $W$-magic total labeling on `(catX p, catY p)` for all four `WMagicKind`s. -/
theorem caterpillarGraph_exists_setOrderedOddEdgeWMagicTotalLabeling {r : ℕ} (p : Fin r → ℕ)
    (hr : 1 ≤ r) (hq : 1 ≤ (caterpillarGraph p).edgeSet.ncard) (kind : WMagicKind) :
    ∃ f : TotalColoring (caterpillarGraph p), ∃ k : ℕ,
      IsSetOrderedOddEdgeWMagicTotalLabeling kind (caterpillarGraph p) (catX p) (catY p) f k :=
  setOrderedOddEdgeWMagicTotalLabeling_of_setOrderedOddGracefulLabeling hq
    (caterpillarGraph_isSetOrderedOddGracefulLabeling p hr hq) kind

end CaterpillarSubdivision

/-! ### 3. Intended-Domain Witnesses and Boundary Sharpness -/

section Witnesses

/-- Positive witness: `caterpillarGraph ![1, 2]` (which has `4` edges) admits the closed-form
set-ordered odd-graceful labeling and set-ordered odd-edge $W$-magic total labelings for every
`kind : WMagicKind`. -/
theorem caterpillarGraph_one_two_oddEdgeWMagicTotalLabeling (kind : WMagicKind) :
    ∃ f : TotalColoring (caterpillarGraph (![1, 2] : Fin 2 → ℕ)), ∃ k : ℕ,
      IsSetOrderedOddEdgeWMagicTotalLabeling kind (caterpillarGraph (![1, 2] : Fin 2 → ℕ))
        (catX (![1, 2] : Fin 2 → ℕ)) (catY (![1, 2] : Fin 2 → ℕ)) f k := by
  have hq : 1 ≤ (caterpillarGraph (![1, 2] : Fin 2 → ℕ)).edgeSet.ncard := by
    rw [ncard_edgeSet_caterpillarGraph _ (by decide)]
    decide
  exact caterpillarGraph_exists_setOrderedOddEdgeWMagicTotalLabeling _ (by decide) hq kind

/-- Positive tree witness: `pathGraph 3` admits an odd-edge $W$-magic total coloring for every
`kind : WMagicKind`. -/
theorem pathGraph_three_oddEdgeWMagicTotalColoring (kind : WMagicKind) :
    ∃ f : TotalColoring (pathGraph 3), ∃ c : ℕ,
      IsOddEdgeWMagicTotalColoring kind (pathGraph 3) f c := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hq : 1 ≤ (pathGraph 3).edgeSet.ncard := by
    have := hT.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  exact tree_exists_oddEdgeWMagicTotalColoring hT hq kind

/-- Sharpness witness for `1 ≤ T.edgeSet.ncard`: the single-vertex tree `caterpillarGraph ![0]`
(`K_1`) has `0` edges and admits no odd-edge $W$-magic total coloring. -/
theorem not_exists_oddEdgeWMagicTotalColoring_caterpillarGraph_one_zero (kind : WMagicKind) :
    ¬ ∃ f : TotalColoring (caterpillarGraph (![0] : Fin 1 → ℕ)), ∃ c : ℕ,
      IsOddEdgeWMagicTotalColoring kind (caterpillarGraph (![0] : Fin 1 → ℕ)) f c := by
  rintro ⟨f, c, hf⟩
  have hq0 : (caterpillarGraph (![0] : Fin 1 → ℕ)).edgeSet.ncard = 0 := by
    rw [ncard_edgeSet_caterpillarGraph _ (by decide)]
    decide
  have hlt := hf.1.1 (.inl 0)
  rw [hq0, mul_zero] at hlt
  omega

end Witnesses

end Papers.arxiv_2205_02477

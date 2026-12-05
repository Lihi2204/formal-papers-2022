module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.FirstOrder
public import Papers.arxiv_2208_12543.SHierarchyCore
public import Papers.arxiv_2208_12543.VertexCoverW3
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `BinCSP / vc_d` to `Σ_{2d - 1}` FO Construction and Skolemization (`arXiv:2208.12543`, Sec. 5)

Defines the 5-relation signature `sig5`, the `Σ_{2d - 1}` sentence `mkSigmaFormula`, the padded
structure `buildSigmaStruct`, `buildSigmaFO`, code injectivity, validity, and exact strategy
Skolemization (`eval_mkSigmaFormula_iff`).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

public section

/-! ### Part 2: The `sig5` Structure and `Σ_{2d - 1}` Sentence (`arXiv:2208.12543`, Sec. 5) -/

/-- The 5-relation signature `Σ = {rt(·), pr(·,·), bag(·,·), dm(·,·), forb(·,·)}` of
`arXiv:2208.12543` Section 5 (line 856). -/
@[expose] def sig5 : RelSig := [1, 2, 2, 2, 2]

/-- Variable index for tree node `x_{j+1}` (`0 ≤ j < d`). -/
@[expose] def sVarX (j : ℕ) : ℕ := j

/-- Variable index for bag vertex `y_{j+1}^{i+1}` (`0 ≤ j < d`, `0 ≤ i < k'`). -/
@[expose] def sVarY (d k' j i : ℕ) : ℕ := d + 2 * (j * k' + i)

/-- Variable index for domain value `z_{j+1}^{i+1}` (`0 ≤ j < d`, `0 ≤ i < k'`). -/
@[expose] def sVarZ (d k' j i : ℕ) : ℕ := d + 2 * (j * k' + i) + 1

/-- Quantifier blocks of the `Σ_{2d-1}` sentence `φ` (`arXiv:2208.12543` lines 870–876). -/
@[expose] def mkSigmaBlocks (d k' : ℕ) : List (List ℕ) :=
  (sVarX 0 :: ((List.range k').flatMap fun i => [sVarY d k' 0 i, sVarZ d k' 0 i])) ::
    ((List.range (d - 1)).flatMap fun r =>
      [[sVarX (r + 1)],
       (List.range k').flatMap fun i => [sVarY d k' (r + 1) i, sVarZ d k' (r + 1) i]])

/-- Conjunction `ψ` of bag, distinctness, domain, and non-forbidden atoms (`arXiv:2208.12543`
lines 880–881). -/
@[expose] def mkSigmaPsi (d k' : ℕ) : QFFormula :=
  let bagAtoms : List QFFormula :=
    (List.range d).flatMap fun j =>
      (List.range k').map fun i => .rel 2 [sVarX j, sVarY d k' j i]
  let neqAtoms : List QFFormula :=
    (List.range d).flatMap fun j =>
      (List.range k').flatMap fun i =>
        ((List.range k').filter fun i' => decide (i < i')).map fun i' =>
          .neg (.eq (sVarY d k' j i) (sVarY d k' j i'))
  let dmAtoms : List QFFormula :=
    (List.range d).flatMap fun j =>
      (List.range k').map fun i => .rel 3 [sVarY d k' j i, sVarZ d k' j i]
  let forbAtoms : List QFFormula :=
    (List.range d).flatMap fun j =>
      (List.range k').flatMap fun i =>
        (List.range d).flatMap fun j' =>
          (List.range k').map fun i' =>
            .neg (.rel 4 [sVarZ d k' j i, sVarZ d k' j' i'])
  QFFormula.bigAnd (bagAtoms ++ neqAtoms ++ dmAtoms ++ forbAtoms)

theorem mkSigmaPsi_eq (d k' : ℕ) :
    mkSigmaPsi d k' = (
  let bagAtoms : List QFFormula :=
    (List.range d).flatMap fun j =>
      (List.range k').map fun i => .rel 2 [sVarX j, sVarY d k' j i]
  let neqAtoms : List QFFormula :=
    (List.range d).flatMap fun j =>
      (List.range k').flatMap fun i =>
        ((List.range k').filter fun i' => decide (i < i')).map fun i' =>
          .neg (.eq (sVarY d k' j i) (sVarY d k' j i'))
  let dmAtoms : List QFFormula :=
    (List.range d).flatMap fun j =>
      (List.range k').map fun i => .rel 3 [sVarY d k' j i, sVarZ d k' j i]
  let forbAtoms : List QFFormula :=
    (List.range d).flatMap fun j =>
      (List.range k').flatMap fun i =>
        (List.range d).flatMap fun j' =>
          (List.range k').map fun i' =>
            .neg (.rel 4 [sVarZ d k' j i, sVarZ d k' j' i'])
  QFFormula.bigAnd (bagAtoms ++ neqAtoms ++ dmAtoms ++ forbAtoms)
    ) := rfl

/-- The `Σ_{2d-1}` sentence `φ` of `arXiv:2208.12543` Section 5 (lines 870–882). -/
@[expose] def mkSigmaFormula (d k' : ℕ) : SigmaFormula where
  blocks := mkSigmaBlocks d k'
  matrix :=
    .and (.rel 0 [sVarX 0])
      (QFFormula.bigOr
        (((List.range (d - 1)).map fun r => .neg (.rel 1 [sVarX r, sVarX (r + 1)])) ++
          [mkSigmaPsi d k']))

theorem mkSigmaFormula_blocks (d k' : ℕ) :
    (mkSigmaFormula d k').blocks = mkSigmaBlocks d k' := rfl

theorem mkSigmaFormula_matrix (d k' : ℕ) :
    (mkSigmaFormula d k').matrix =
      .and (.rel 0 [sVarX 0])
        (QFFormula.bigOr
          (((List.range (d - 1)).map fun r => .neg (.rel 1 [sVarX r, sVarX (r + 1)])) ++
            [mkSigmaPsi d k'])) := rfl

/-- Tag `0`: padded tree node `(i, s)`. -/
@[expose] def codeTree (d i s : ℕ) : ℕ := 5 * (i * d + s)

theorem codeTree_eq (d i s : ℕ) :
    codeTree d i s = (5 * (i * d + s)) := rfl
/-- Tag `1`: original graph vertex `u`. -/
@[expose] def codeOrigVert (u : ℕ) : ℕ := 1 + 5 * u
/-- Tag `2`: dummy padding vertex `p` in bag `(i, s)`. -/
@[expose] def codeDummyVert (d k' i s p : ℕ) : ℕ := 2 + 5 * ((i * d + s) * k' + p)
/-- Tag `3`: disjointified domain value `(u, a)` using domain bound `M`. -/
@[expose] def codeOrigVal (M u a : ℕ) : ℕ := 3 + 5 * (u * M + a)
/-- Tag `4`: singleton dummy domain value for dummy vertex `(i, s, p)`. -/
@[expose] def codeDummyVal (d k' i s p : ℕ) : ℕ := 4 + 5 * ((i * d + s) * k' + p)

/-- Strict upper bound `M` on all domain values appearing in `I.domains`. -/
@[expose] def domValBound (I : BinCSPInstance) : ℕ :=
  I.domains.foldl (fun acc p => max acc p.2) 0 + 1

/-- Construct the finite relational structure `A` over `sig5` from `(I, k, T)` (`arXiv:2208.12543`
Section 5, lines 850–866), padding `T` with depth tails and dummy bag vertices so every root-to-leaf
path has length `d` and every bag has exact size `k' = max (min k |V(G)|) 1`. -/
@[expose] def buildSigmaStruct (d : ℕ) (I : BinCSPInstance) (k : ℕ) (T : FatElimData) :
    FinRelStruct :=
  let G := I.graph
  let doms := I.domains.filter fun p => G.vertices.any (· == p.1)
  let T₀ : FatElimData := if T.isEmpty then [(0, [])] else T
  let k' := max (min k G.vertices.length) 1
  let M := domValBound I
  let treeNodes : List ℕ :=
    (List.range T₀.length).flatMap fun i =>
      (List.range d).map fun s => codeTree d i s
  let origVerts : List ℕ := G.vertices.map codeOrigVert
  let dummyVerts : List ℕ :=
    (List.range T₀.length).flatMap fun i =>
      (List.range d).flatMap fun s =>
        let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
        (List.range (k' - origBag.length)).map fun p => codeDummyVert d k' i s p
  let origVals : List ℕ :=
    doms.map fun p => codeOrigVal M p.1 p.2
  let dummyVals : List ℕ :=
    (List.range T₀.length).flatMap fun i =>
      (List.range d).flatMap fun s =>
        let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
        (List.range (k' - origBag.length)).map fun p => codeDummyVal d k' i s p
  let univ := treeNodes ++ origVerts ++ dummyVerts ++ origVals ++ dummyVals
  let rtRel : List (List ℕ) := [[codeTree d 0 0]]
  let prOrig : List (List ℕ) :=
    ((List.range T₀.length).filter fun j => decide (0 < j)).map fun j =>
      [codeTree d (T₀.parentOf j) 0, codeTree d j 0]
  let prTail : List (List ℕ) :=
    (List.range T₀.length).flatMap fun i =>
      (List.range (d - 1)).map fun s =>
        [codeTree d i s, codeTree d i (s + 1)]
  let prRel := prOrig ++ prTail
  let bagOrig : List (List ℕ) :=
    (List.range T₀.length).flatMap fun i =>
      (T₀.getD i (0, [])).2.map fun u => [codeTree d i 0, codeOrigVert u]
  let bagDummy : List (List ℕ) :=
    (List.range T₀.length).flatMap fun i =>
      (List.range d).flatMap fun s =>
        let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
        (List.range (k' - origBag.length)).map fun p =>
          [codeTree d i s, codeDummyVert d k' i s p]
  let bagRel := bagOrig ++ bagDummy
  let dmOrig : List (List ℕ) :=
    doms.map fun p => [codeOrigVert p.1, codeOrigVal M p.1 p.2]
  let dmDummy : List (List ℕ) :=
    (List.range T₀.length).flatMap fun i =>
      (List.range d).flatMap fun s =>
        let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
        (List.range (k' - origBag.length)).map fun p =>
          [codeDummyVert d k' i s p, codeDummyVal d k' i s p]
  let dmRel := dmOrig ++ dmDummy
  let forbRel : List (List ℕ) :=
    doms.flatMap fun p =>
      (doms.filter fun q =>
        isAdjB G p.1 q.1 && !(allowsB I p.1 q.1 p.2 q.2)).map fun q =>
          [codeOrigVal M p.1 p.2, codeOrigVal M q.1 q.2]
  ⟨univ, [rtRel, prRel, bagRel, dmRel, forbRel]⟩

theorem buildSigmaStruct_eq (d : ℕ) (I : BinCSPInstance) (k : ℕ) (T : FatElimData) :
    buildSigmaStruct d I k T = (
  let G := I.graph
  let doms := I.domains.filter fun p => G.vertices.any (· == p.1)
  let T₀ : FatElimData := if T.isEmpty then [(0, [])] else T
  let k' := max (min k G.vertices.length) 1
  let M := domValBound I
  let treeNodes : List ℕ :=
    (List.range T₀.length).flatMap fun i =>
      (List.range d).map fun s => codeTree d i s
  let origVerts : List ℕ := G.vertices.map codeOrigVert
  let dummyVerts : List ℕ :=
    (List.range T₀.length).flatMap fun i =>
      (List.range d).flatMap fun s =>
        let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
        (List.range (k' - origBag.length)).map fun p => codeDummyVert d k' i s p
  let origVals : List ℕ :=
    doms.map fun p => codeOrigVal M p.1 p.2
  let dummyVals : List ℕ :=
    (List.range T₀.length).flatMap fun i =>
      (List.range d).flatMap fun s =>
        let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
        (List.range (k' - origBag.length)).map fun p => codeDummyVal d k' i s p
  let univ := treeNodes ++ origVerts ++ dummyVerts ++ origVals ++ dummyVals
  let rtRel : List (List ℕ) := [[codeTree d 0 0]]
  let prOrig : List (List ℕ) :=
    ((List.range T₀.length).filter fun j => decide (0 < j)).map fun j =>
      [codeTree d (T₀.parentOf j) 0, codeTree d j 0]
  let prTail : List (List ℕ) :=
    (List.range T₀.length).flatMap fun i =>
      (List.range (d - 1)).map fun s =>
        [codeTree d i s, codeTree d i (s + 1)]
  let prRel := prOrig ++ prTail
  let bagOrig : List (List ℕ) :=
    (List.range T₀.length).flatMap fun i =>
      (T₀.getD i (0, [])).2.map fun u => [codeTree d i 0, codeOrigVert u]
  let bagDummy : List (List ℕ) :=
    (List.range T₀.length).flatMap fun i =>
      (List.range d).flatMap fun s =>
        let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
        (List.range (k' - origBag.length)).map fun p =>
          [codeTree d i s, codeDummyVert d k' i s p]
  let bagRel := bagOrig ++ bagDummy
  let dmOrig : List (List ℕ) :=
    doms.map fun p => [codeOrigVert p.1, codeOrigVal M p.1 p.2]
  let dmDummy : List (List ℕ) :=
    (List.range T₀.length).flatMap fun i =>
      (List.range d).flatMap fun s =>
        let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
        (List.range (k' - origBag.length)).map fun p =>
          [codeDummyVert d k' i s p, codeDummyVal d k' i s p]
  let dmRel := dmOrig ++ dmDummy
  let forbRel : List (List ℕ) :=
    doms.flatMap fun p =>
      (doms.filter fun q =>
        isAdjB G p.1 q.1 && !(allowsB I p.1 q.1 p.2 q.2)).map fun q =>
          [codeOrigVal M p.1 p.2, codeOrigVal M q.1 q.2]
  ⟨univ, [rtRel, prRel, bagRel, dmRel, forbRel]⟩
    ) := rfl

/-- Construct the `SigmaFOMCInstance` from `(I, k, T)`. -/
@[expose] def buildSigmaFO (d : ℕ) (I : BinCSPInstance) (k : ℕ) (T : FatElimData) :
    SigmaFOMCInstance :=
  ⟨buildSigmaStruct d I k T, mkSigmaFormula d (max (min k I.graph.vertices.length) 1)⟩

theorem buildSigmaFO_eq (d : ℕ) (I : BinCSPInstance) (k : ℕ) (T : FatElimData) :
    buildSigmaFO d I k T = (
  ⟨buildSigmaStruct d I k T, mkSigmaFormula d (max (min k I.graph.vertices.length) 1)⟩
    ) := rfl

end

/-! ### Part 3: Injectivity of Codes, Structure Validity, and Formula Syntax -/

public theorem domValBound_gt {I : BinCSPInstance} {p : ℕ × ℕ} (hp : p ∈ I.domains) :
    p.2 < domValBound I := by
  have hfold : ∀ (L : List (ℕ × ℕ)) (init : ℕ), init ≤ L.foldl (fun acc q => max acc q.2) init ∧
      ∀ q ∈ L, q.2 ≤ L.foldl (fun acc q => max acc q.2) init := by
    intro L
    induction L with
    | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a xs ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init a.2)
      refine ⟨(le_max_left _ _).trans h1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact (le_max_right _ _).trans h1
      · exact h2 q hq'
  have h := (hfold I.domains 0).2 p hp
  dsimp only [domValBound]
  omega

public theorem codeTree_inj {d i₁ s₁ i₂ s₂ : ℕ} (hs₁ : s₁ < d) (hs₂ : s₂ < d)
    (h : codeTree d i₁ s₁ = codeTree d i₂ s₂) : i₁ = i₂ ∧ s₁ = s₂ := by
  dsimp only [codeTree] at h
  have h1 : d * i₁ + s₁ = d * i₂ + s₂ := by linarith
  have hdiv := congrArg (· / d) h1
  have hmod := congrArg (· % d) h1
  rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hs₁, Nat.div_eq_of_lt hs₂] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at hmod
  omega

public theorem codeOrigVert_inj {u₁ u₂ : ℕ} (h : codeOrigVert u₁ = codeOrigVert u₂) : u₁ = u₂ := by
  dsimp only [codeOrigVert] at h; omega

public theorem codeDummyVert_inj {d k' i₁ s₁ p₁ i₂ s₂ p₂ : ℕ}
    (hs₁ : s₁ < d) (hs₂ : s₂ < d) (hp₁ : p₁ < k') (hp₂ : p₂ < k')
    (h : codeDummyVert d k' i₁ s₁ p₁ = codeDummyVert d k' i₂ s₂ p₂) :
    i₁ = i₂ ∧ s₁ = s₂ ∧ p₁ = p₂ := by
  dsimp only [codeDummyVert] at h
  have h1 : k' * (i₁ * d + s₁) + p₁ = k' * (i₂ * d + s₂) + p₂ := by linarith
  have hdiv := congrArg (· / k') h1
  have hmod := congrArg (· % k') h1
  rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hp₁, Nat.div_eq_of_lt hp₂] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hp₁, Nat.mod_eq_of_lt hp₂] at hmod
  have h3 := codeTree_inj hs₁ hs₂ (show codeTree d i₁ s₁ = codeTree d i₂ s₂ by
    dsimp only [codeTree]; omega)
  exact ⟨h3.1, h3.2, hmod⟩

public theorem codeOrigVal_inj {M u₁ a₁ u₂ a₂ : ℕ} (ha₁ : a₁ < M) (ha₂ : a₂ < M)
    (h : codeOrigVal M u₁ a₁ = codeOrigVal M u₂ a₂) : u₁ = u₂ ∧ a₁ = a₂ := by
  dsimp only [codeOrigVal] at h
  have h1 : M * u₁ + a₁ = M * u₂ + a₂ := by linarith
  have hdiv := congrArg (· / M) h1
  have hmod := congrArg (· % M) h1
  rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
  omega

public theorem codeOrigVert_ne_codeDummyVert (u d k' i s p : ℕ) :
    codeOrigVert u ≠ codeDummyVert d k' i s p := by
  dsimp only [codeOrigVert, codeDummyVert]; omega

public theorem codeOrigVal_ne_codeDummyVal (M u a d k' i s p : ℕ) :
    codeOrigVal M u a ≠ codeDummyVal d k' i s p := by
  dsimp only [codeOrigVal, codeDummyVal]; omega

public theorem mkSigmaBlocks_length {d : ℕ} (hd : 1 ≤ d) (k' : ℕ) :
    (mkSigmaBlocks d k').length = 2 * d - 1 := by
  dsimp only [mkSigmaBlocks]
  have hflat : ((List.range (d - 1)).flatMap fun r =>
      [[sVarX (r + 1)],
       (List.range k').flatMap fun i => [sVarY d k' (r + 1) i, sVarZ d k' (r + 1) i]]).length =
      2 * (d - 1) := by
    rw [List.length_flatMap]
    have hmap : ((List.range (d - 1)).map fun r =>
        ([[sVarX (r + 1)], (List.range k').flatMap fun i =>
            [sVarY d k' (r + 1) i, sVarZ d k' (r + 1) i]] : List (List ℕ)).length) =
        List.replicate (d - 1) 2 := by
      apply List.ext_getElem
      · simp
      · intro i hi _; simp
    rw [hmap, List.sum_replicate, smul_eq_mul]; omega
  rw [List.length_cons, hflat]; omega

public theorem mkSigmaFormula_usesSig (d k' : ℕ) :
    (mkSigmaFormula d k').UsesSig sig5 := by
  refine ⟨⟨by decide, rfl⟩, QFFormula.usesSig_bigOr fun φ hφ => ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hφ
  rcases hφ with ⟨r, _, rfl⟩ | rfl
  · exact ⟨by decide, rfl⟩
  · refine QFFormula.usesSig_bigAnd fun ψ hψ => ?_
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_filter, decide_eq_true_eq] at hψ
    rcases hψ with (((⟨j, _, i, _, rfl⟩ | ⟨j, _, i, _, i', _, rfl⟩) | ⟨j, _, i, _, rfl⟩) |
      ⟨j, _, i, _, j', _, i', _, rfl⟩)
    · exact ⟨by decide, rfl⟩
    · trivial
    · exact ⟨by decide, rfl⟩
    · exact ⟨by decide, rfl⟩

public theorem mkSigmaFormula_isSentence {d : ℕ} (hd : 1 ≤ d) (k' : ℕ) :
    (mkSigmaFormula d k').IsSentence := by
  have hx_mem : ∀ j < d, sVarX j ∈ (mkSigmaBlocks d k').flatten := by
    intro j hj
    dsimp only [mkSigmaBlocks]
    simp only [List.flatten_cons, List.mem_append, List.mem_cons]
    cases j with
    | zero => left; left; rfl
    | succ r =>
      right
      rw [List.mem_flatten]
      refine ⟨[sVarX (r + 1)], ?_, List.mem_cons_self ..⟩
      rw [List.mem_flatMap]
      exact ⟨r, List.mem_range.mpr (by omega), List.mem_cons_self ..⟩
  have hy_mem : ∀ j < d, ∀ i < k', sVarY d k' j i ∈ (mkSigmaBlocks d k').flatten := by
    intro j hj i hi
    dsimp only [mkSigmaBlocks]
    simp only [List.flatten_cons, List.mem_append, List.mem_cons]
    cases j with
    | zero =>
      left; right
      rw [List.mem_flatMap]
      exact ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩
    | succ r =>
      right
      rw [List.mem_flatten]
      refine ⟨(List.range k').flatMap fun i => [sVarY d k' (r + 1) i, sVarZ d k' (r + 1) i], ?_,
        List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩⟩
      rw [List.mem_flatMap]
      exact ⟨r, List.mem_range.mpr (by omega), List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
  have hz_mem : ∀ j < d, ∀ i < k', sVarZ d k' j i ∈ (mkSigmaBlocks d k').flatten := by
    intro j hj i hi
    dsimp only [mkSigmaBlocks]
    simp only [List.flatten_cons, List.mem_append, List.mem_cons]
    cases j with
    | zero =>
      left; right
      rw [List.mem_flatMap]
      exact ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    | succ r =>
      right
      rw [List.mem_flatten]
      refine ⟨(List.range k').flatMap fun i => [sVarY d k' (r + 1) i, sVarZ d k' (r + 1) i], ?_,
        List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩⟩
      rw [List.mem_flatMap]
      exact ⟨r, List.mem_range.mpr (by omega), List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
  intro x hx
  simp only [mkSigmaFormula, QFFormula.freeVars_rel, QFFormula.freeVars_and, List.mem_append] at hx
  rcases hx with hx | hx
  · rw [List.mem_singleton.mp hx]; exact hx_mem 0 (by omega)
  · rw [QFFormula.mem_freeVars_bigOr] at hx
    rcases hx with ⟨φ, hφ, hx⟩
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hφ
    rcases hφ with ⟨r, hr, rfl⟩ | rfl
    · simp only [QFFormula.freeVars_rel, QFFormula.freeVars_neg,
      List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hx_mem r (by omega)
      · rw [hx]; exact hx_mem (r + 1) (by omega)
    · rw [mkSigmaPsi, QFFormula.mem_freeVars_bigAnd] at hx
      rcases hx with ⟨ψ, hψ, hx⟩
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
        List.mem_filter, decide_eq_true_eq] at hψ
      rcases hψ with (((⟨j, hj, i, hi, rfl⟩ | ⟨j, hj, i, hi, i', ⟨hi', _⟩, rfl⟩) |
          ⟨j, hj, i, hi, rfl⟩) | ⟨j, hj, i, hi, j', hj', i', hi', rfl⟩) <;>
        simp only [QFFormula.freeVars_eq, QFFormula.freeVars_rel, QFFormula.freeVars_neg,
          List.mem_cons, List.not_mem_nil, or_false] at hx
      · rcases hx with hx | hx
        · rw [hx]; exact hx_mem j hj
        · rw [hx]; exact hy_mem j hj i hi
      · rcases hx with hx | hx
        · rw [hx]; exact hy_mem j hj i hi
        · rw [hx]; exact hy_mem j hj i' hi'
      · rcases hx with hx | hx
        · rw [hx]; exact hy_mem j hj i hi
        · rw [hx]; exact hz_mem j hj i hi
      · rcases hx with hx | hx
        · rw [hx]; exact hz_mem j hj i hi
        · rw [hx]; exact hz_mem j' hj' i' hi'

public theorem buildSigmaStruct_isValidFor {d : ℕ} (hd : 1 ≤ d) {I : BinCSPInstance} {k : ℕ}
    {T : FatElimData} (hT : T.IsValidFor I.graph d k) :
    (buildSigmaStruct d I k T).IsValidFor sig5 := by
  set G := I.graph
  set doms := I.domains.filter fun p => G.vertices.any (· == p.1)
  set T₀ : FatElimData := if T.isEmpty then [(0, [])] else T
  set k' := max (min k G.vertices.length) 1
  set M := domValBound I
  have hT₀_pos : 0 < T₀.length := by
    dsimp only [T₀]; cases T <;> simp
  have hT₀_par : ∀ j, 0 < j → j < T₀.length → T₀.parentOf j < T₀.length := by
    intro j hjpos hjlt
    dsimp only [T₀] at hjlt ⊢
    split_ifs at hjlt ⊢ with hemp
    · simp at hjlt; omega
    · rw [FatElimData.parentOf_unfold_eq, List.getD_eq_getElem _ _ hjlt]
      exact ((hT.2.1 j hjlt).2.1 hjpos).trans hjlt
  have hT₀_bag : ∀ i < T₀.length, ∀ u ∈ (T₀.getD i (0, [])).2, u ∈ G.vertices := by
    intro i hilt u hu
    dsimp only [T₀] at hilt hu
    split_ifs at hilt hu with hemp
    · have hi0 : i = 0 := by simpa using hilt
      subst hi0; simp at hu
    · rw [List.getD_eq_getElem _ _ hilt] at hu
      exact (hT.2.1 i hilt).2.2.2.2.1 u hu
  have htree_mem : ∀ i < T₀.length, ∀ s < d, codeTree d i s ∈ (buildSigmaStruct d I k T).univ := by
    intro i hi s hs
    simp only [buildSigmaStruct, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    left; left; left; left
    exact ⟨i, hi, s, hs, rfl⟩
  have hovert_mem : ∀ u ∈ G.vertices, codeOrigVert u ∈ (buildSigmaStruct d I k T).univ := by
    intro u hu
    simp only [buildSigmaStruct, List.mem_append, List.mem_map]
    left; left; left; right
    exact ⟨u, hu, rfl⟩
  have hdvert_mem : ∀ i < T₀.length, ∀ s < d,
      ∀ p < k' - (if s == 0 then (T₀.getD i (0, [])).2 else []).length,
      codeDummyVert d k' i s p ∈ (buildSigmaStruct d I k T).univ := by
    intro i hi s hs p hp
    simp only [buildSigmaStruct, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    left; left; right
    exact ⟨i, hi, s, hs, p, hp, rfl⟩
  have hoval_mem : ∀ p ∈ doms, codeOrigVal M p.1 p.2 ∈ (buildSigmaStruct d I k T).univ := by
    intro p hp
    simp only [buildSigmaStruct, List.mem_append, List.mem_map]
    left; right
    exact ⟨p, hp, rfl⟩
  have hdval_mem : ∀ i < T₀.length, ∀ s < d,
      ∀ p < k' - (if s == 0 then (T₀.getD i (0, [])).2 else []).length,
      codeDummyVal d k' i s p ∈ (buildSigmaStruct d I k T).univ := by
    intro i hi s hs p hp
    simp only [buildSigmaStruct, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    right
    exact ⟨i, hi, s, hs, p, hp, rfl⟩
  refine ⟨rfl, fun r hr tup htup => ?_⟩
  have hr5 : r < 5 := hr
  interval_cases r
  · simp only [buildSigmaStruct, List.getD_cons_zero, List.mem_singleton] at htup
    subst htup
    refine ⟨rfl, fun x hx => ?_⟩
    rw [List.mem_singleton.mp hx]
    exact htree_mem 0 hT₀_pos 0 (by omega)
  · simp only [buildSigmaStruct, List.getD_cons_succ, List.getD_cons_zero,
      List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      List.mem_flatMap, decide_eq_true_eq] at htup
    rcases htup with ⟨j, ⟨hjlt, hjpos⟩, rfl⟩ | ⟨i, hi, s, hs, rfl⟩
    · refine ⟨rfl, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact htree_mem (T₀.parentOf j) (hT₀_par j hjpos hjlt) 0 (by omega)
      · exact htree_mem j hjlt 0 (by omega)
    · refine ⟨rfl, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact htree_mem i hi s (by omega)
      · exact htree_mem i hi (s + 1) (by omega)
  · simp only [buildSigmaStruct, List.getD_cons_succ, List.getD_cons_zero,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at htup
    rcases htup with ⟨i, hi, u, hu, rfl⟩ | ⟨i, hi, s, hs, p, hp, rfl⟩
    · refine ⟨rfl, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact htree_mem i hi 0 (by omega)
      · exact hovert_mem u (hT₀_bag i hi u hu)
    · refine ⟨rfl, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact htree_mem i hi s hs
      · exact hdvert_mem i hi s hs p hp
  · simp only [buildSigmaStruct, List.getD_cons_succ, List.getD_cons_zero,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at htup
    rcases htup with ⟨p, hp, rfl⟩ | ⟨i, hi, s, hs, p, hp, rfl⟩
    · refine ⟨rfl, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have hpv : p.1 ∈ G.vertices := by
          simp only [List.mem_filter, List.any_eq_true, beq_iff_eq] at hp
          obtain ⟨_, u, hu, rfl⟩ := hp; exact hu
        exact hovert_mem p.1 hpv
      · exact hoval_mem p hp
    · refine ⟨rfl, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hdvert_mem i hi s hs p hp
      · exact hdval_mem i hi s hs p hp
  · simp only [buildSigmaStruct, List.getD_cons_succ, List.getD_cons_zero,
      List.mem_flatMap, List.mem_map, List.mem_filter] at htup
    rcases htup with ⟨p, hp, q, ⟨hq, _⟩, rfl⟩
    refine ⟨rfl, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hoval_mem p (List.mem_filter.mpr hp)
    · exact hoval_mem q (List.mem_filter.mpr hq)

/-! ### Part 4: Clean Strategy Characterization and Semantic Equivalence -/

public theorem evalQuantBlock_exists_of_witness (A : FinRelStruct) (vs : List ℕ)
    (P : (ℕ → ℕ) → Prop) (val f : ℕ → ℕ)
    (hmem : ∀ v ∈ vs, f v ∈ A.univ)
    (hP : P (fun x => if x ∈ vs then f x else val x)) :
    evalQuantBlock A true vs P val := by
  induction vs generalizing val with
  | nil => simpa [evalQuantBlock_nil, evalQuantBlock_cons] using hP
  | cons v vs ih =>
    refine ⟨f v, hmem v (List.mem_cons_self ..), ih (Function.update val v (f v))
      (fun w hw => hmem w (List.mem_cons_of_mem _ hw)) ?_⟩
    convert hP using 1
    funext x
    by_cases hvs : x ∈ vs
    · simp [hvs]
    · by_cases hxv : x = v
      · subst hxv; simp [hvs]
      · simp [hvs, hxv, Function.update]

public theorem evalQuantBlock_exists_elim (A : FinRelStruct) (vs : List ℕ)
    (P : (ℕ → ℕ) → Prop) (val : ℕ → ℕ) (h : evalQuantBlock A true vs P val) :
    ∃ f : ℕ → ℕ, (∀ v ∈ vs, f v ∈ A.univ) ∧
      P (fun x => if x ∈ vs then f x else val x) := by
  induction vs generalizing val with
  | nil =>
    exact ⟨fun _ => 0, (fun _ h => nomatch h), by simpa [evalQuantBlock_nil,
      evalQuantBlock_cons] using h⟩
  | cons v vs ih =>
    rcases h with ⟨a, ha, hrest⟩
    obtain ⟨f, hfm, hP⟩ := ih (Function.update val v a) hrest
    refine ⟨Function.update f v (if v ∈ vs then f v else a), fun w hw => ?_, ?_⟩
    · rcases List.mem_cons.mp hw with hw' | hw'
      · rw [hw']
        by_cases hv : v ∈ vs
        · simp only [Function.update_self, hv, ↓reduceIte]; exact hfm v hv
        · simp only [Function.update_self, hv, ↓reduceIte]; exact ha
      · by_cases hwv : w = v
        · rw [hwv]; simp only [Function.update_self, show v ∈ vs from hwv ▸ hw', ↓reduceIte]
          exact hfm v (hwv ▸ hw')
        · simp only [Function.update_of_ne hwv]; exact hfm w hw'
    · convert hP using 1
      funext x
      by_cases hvs : x ∈ vs
      · by_cases hxv : x = v
        · subst hxv; simp [hvs]
        · simp [hvs, hxv]
      · by_cases hxv : x = v
        · subst hxv; simp [hvs]
        · simp [hvs, hxv, Function.update]

/-- Update a variable valuation at level `l` with tree node `x` and bag/value arrays `y, z`. -/
@[expose] public def applyLevel (d k' l : ℕ) (x : ℕ) (y z : ℕ → ℕ) (val : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v = sVarX l then x
  else if v ≥ d ∧ (v - d) / 2 ≥ l * k' ∧ (v - d) / 2 < (l + 1) * k' then
    let i := (v - d) / 2 - l * k'
    if (v - d) % 2 = 0 then y i else z i
  else val v

public theorem applyLevel_eq_update_blk (d k' l : ℕ) (hl : l < d) (x : ℕ) (f val : ℕ → ℕ) :
    applyLevel d k' l x (fun i => f (sVarY d k' l i)) (fun i => f (sVarZ d k' l i)) val =
      (fun v =>
        if v ∈ (List.range k').flatMap (fun i => [sVarY d k' l i, sVarZ d k' l i]) then f v
        else Function.update val (sVarX l) x v) := by
  funext v
  dsimp only [applyLevel]
  by_cases hvx : v = sVarX l
  · rw [hvx]
    have hnb : sVarX l ∉ (List.range k').flatMap (fun i => [sVarY d k' l i, sVarZ d k' l i]) := by
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
        not_exists, not_and]
      intro i _; dsimp only [sVarX, sVarY, sVarZ]; omega
    simp only [↓reduceIte, hnb, Function.update_self]
  · simp only [hvx, ↓reduceIte, Function.update_of_ne hvx]
    by_cases hcond : v ≥ d ∧ (v - d) / 2 ≥ l * k' ∧ (v - d) / 2 < (l + 1) * k'
    · simp only [hcond, and_self, ↓reduceIte]
      set i := (v - d) / 2 - l * k'
      have hi : i < k' := by
        have : (l + 1) * k' = l * k' + k' := by ring
        omega
      by_cases hmod : (v - d) % 2 = 0
      · have hvy : v = sVarY d k' l i := by dsimp only [sVarY, i]; omega
        have hmem : v ∈ (List.range k').flatMap (fun i => [sVarY d k' l i, sVarZ d k' l i]) := by
          rw [List.mem_flatMap, hvy]
          exact ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩
        simp only [hmod, ↓reduceIte, hmem, ← hvy]
      · have hvz : v = sVarZ d k' l i := by dsimp only [sVarZ, i]; omega
        have hmem : v ∈ (List.range k').flatMap (fun i => [sVarY d k' l i, sVarZ d k' l i]) := by
          rw [List.mem_flatMap, hvz]
          exact ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
        simp only [hmod, ↓reduceIte, hmem, ← hvz]
    · simp only [hcond, ↓reduceIte]
      have hnb : v ∉ (List.range k').flatMap (fun i => [sVarY d k' l i, sVarZ d k' l i]) := by
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
          not_exists, not_and]
        intro i hi hmem
        apply hcond
        have hl1 : (l + 1) * k' = l * k' + k' := by ring
        rcases hmem with rfl | rfl <;> (dsimp only [sVarY, sVarZ]; omega)
      simp [hnb]

public theorem applyLevel_sVarX_self (d k' l x : ℕ) (y z val : ℕ → ℕ) :
    applyLevel d k' l x y z val (sVarX l) = x := by
  simp [applyLevel]

public theorem applyLevel_sVarX_ne {d k' l l' x : ℕ} (hl' : l' < d) (hne : l' ≠ l)
    (y z val : ℕ → ℕ) :
    applyLevel d k' l x y z val (sVarX l') = val (sVarX l') := by
  dsimp only [applyLevel, sVarX]
  simp [hne, show ¬ (l' ≥ d) by omega]

public theorem applyLevel_sVarY_self {d k' l i x : ℕ} (hl : l < d) (hi : i < k')
    (y z val : ℕ → ℕ) :
    applyLevel d k' l x y z val (sVarY d k' l i) = y i := by
  dsimp only [applyLevel, sVarX, sVarY]
  have h1 : d + 2 * (l * k' + i) ≠ l := by omega
  have h2 : (d + 2 * (l * k' + i) - d) / 2 = l * k' + i := by omega
  have h3 : (l + 1) * k' = l * k' + k' := by ring
  have h4 : (d + 2 * (l * k' + i) - d) % 2 = 0 := by omega
  have h5 : l * k' + i - l * k' = i := by omega
  simp only [h1, ↓reduceIte, ge_iff_le, Nat.le_add_right, h2, h3, Nat.add_lt_add_iff_left, hi,
    and_self, h4, h5]

public theorem applyLevel_sVarZ_self {d k' l i x : ℕ} (hl : l < d) (hi : i < k')
    (y z val : ℕ → ℕ) :
    applyLevel d k' l x y z val (sVarZ d k' l i) = z i := by
  dsimp only [applyLevel, sVarX, sVarZ]
  have h0 : d ≤ d + 2 * (l * k' + i) + 1 := by omega
  have h1 : d + 2 * (l * k' + i) + 1 ≠ l := by omega
  have h2 : (d + 2 * (l * k' + i) + 1 - d) / 2 = l * k' + i := by omega
  have h3 : (l + 1) * k' = l * k' + k' := by ring
  have h4 : (d + 2 * (l * k' + i) + 1 - d) % 2 ≠ 0 := by omega
  have h5 : l * k' + i - l * k' = i := by omega
  simp only [h1, ↓reduceIte, ge_iff_le, h0, Nat.le_add_right, h2, h3, Nat.add_lt_add_iff_left, hi,
    and_self, h4, h5]

public theorem applyLevel_sVarY_ne {d k' l l' i x : ℕ} (hl : l < d) (hne : l' ≠ l) (hi : i < k')
    (y z val : ℕ → ℕ) :
    applyLevel d k' l x y z val (sVarY d k' l' i) = val (sVarY d k' l' i) := by
  dsimp only [applyLevel, sVarX, sVarY]
  have h1 : d + 2 * (l' * k' + i) ≠ l := by omega
  have h2 : (d + 2 * (l' * k' + i) - d) / 2 = l' * k' + i := by omega
  have h3 : ¬ (l * k' ≤ l' * k' + i ∧ l' * k' + i < (l + 1) * k') := by
    intro ⟨ha, hb⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (l' + 1) * k' ≤ l * k' := Nat.mul_le_mul_right k' hlt
      have : (l' + 1) * k' = l' * k' + k' := by ring
      omega
    · have : (l + 1) * k' ≤ l' * k' := Nat.mul_le_mul_right k' hgt
      omega
  have h4 : ¬ (d + 2 * (l' * k' + i) ≥ d ∧ l' * k' + i ≥ l * k' ∧ l' * k' + i < (l + 1) * k') :=
    fun hcond => h3 ⟨hcond.2.1, hcond.2.2⟩
  simp only [h1, ↓reduceIte, h2, h4]

public theorem applyLevel_sVarZ_ne {d k' l l' i x : ℕ} (hl : l < d) (hne : l' ≠ l) (hi : i < k')
    (y z val : ℕ → ℕ) :
    applyLevel d k' l x y z val (sVarZ d k' l' i) = val (sVarZ d k' l' i) := by
  dsimp only [applyLevel, sVarX, sVarZ]
  have h1 : d + 2 * (l' * k' + i) + 1 ≠ l := by omega
  have h2 : (d + 2 * (l' * k' + i) + 1 - d) / 2 = l' * k' + i := by omega
  have h3 : ¬ (l * k' ≤ l' * k' + i ∧ l' * k' + i < (l + 1) * k') := by
    intro ⟨ha, hb⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (l' + 1) * k' ≤ l * k' := Nat.mul_le_mul_right k' hlt
      have : (l' + 1) * k' = l' * k' + k' := by ring
      omega
    · have : (l + 1) * k' ≤ l' * k' := Nat.mul_le_mul_right k' hgt
      omega
  have h4 : ¬ (d + 2 * (l' * k' + i) + 1 ≥ d ∧ l' * k' + i ≥ l * k' ∧
      l' * k' + i < (l + 1) * k') :=
    fun hcond => h3 ⟨hcond.2.1, hcond.2.2⟩
  simp only [h1, ↓reduceIte, h2, h4]

/-- Fold a prefix-dependent strategy `(stratY, stratZ)` along a path `xs` starting at level `j`
with accumulated prefix `pref`. -/
@[expose] public def applyStrat (d k' : ℕ) (stratY stratZ : List ℕ → ℕ → ℕ) :
    ℕ → List ℕ → List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | _, _, [], val => val
  | j, pref, a :: xs, val =>
    let pref' := pref ++ [a]
    applyStrat d k' stratY stratZ (j + 1) pref' xs
      (applyLevel d k' j a (stratY pref') (stratZ pref') val)

public theorem applyStrat_sVarX_lt {d k' : ℕ} (stratY stratZ : List ℕ → ℕ → ℕ) :
    ∀ (xs : List ℕ) (j l : ℕ) (pref : List ℕ) (val : ℕ → ℕ), l < j → l < d →
      applyStrat d k' stratY stratZ j pref xs val (sVarX l) = val (sVarX l) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _; rfl
  | cons a xs ih =>
    intro j l pref val hlt hld
    dsimp only [applyStrat]
    rw [ih (j + 1) l (pref ++ [a]) _ (by omega) hld, applyLevel_sVarX_ne hld (by omega)]

public theorem applyStrat_sVarY_lt {d k' : ℕ} (stratY stratZ : List ℕ → ℕ → ℕ) :
    ∀ (xs : List ℕ) (j l i : ℕ) (pref : List ℕ) (val : ℕ → ℕ), j + xs.length ≤ d → l < j → i < k' →
      applyStrat d k' stratY stratZ j pref xs val (sVarY d k' l i) = val (sVarY d k' l i) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _ _; rfl
  | cons a xs ih =>
    intro j l i pref val hjd hlt hi
    simp only [List.length_cons] at hjd
    dsimp only [applyStrat]
    rw [ih (j + 1) l i (pref ++ [a]) _ (by omega) (by omega) hi,
      applyLevel_sVarY_ne (by omega) (by omega) hi]

public theorem applyStrat_sVarZ_lt {d k' : ℕ} (stratY stratZ : List ℕ → ℕ → ℕ) :
    ∀ (xs : List ℕ) (j l i : ℕ) (pref : List ℕ) (val : ℕ → ℕ), j + xs.length ≤ d → l < j → i < k' →
      applyStrat d k' stratY stratZ j pref xs val (sVarZ d k' l i) = val (sVarZ d k' l i) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _ _; rfl
  | cons a xs ih =>
    intro j l i pref val hjd hlt hi
    simp only [List.length_cons] at hjd
    dsimp only [applyStrat]
    rw [ih (j + 1) l i (pref ++ [a]) _ (by omega) (by omega) hi,
      applyLevel_sVarZ_ne (by omega) (by omega) hi]

public theorem applyStrat_sVarX_at {d k' : ℕ} (stratY stratZ : List ℕ → ℕ → ℕ) :
    ∀ (xs : List ℕ) (j t : ℕ) (pref : List ℕ) (val : ℕ → ℕ),
      j + xs.length ≤ d → (ht : t < xs.length) →
      applyStrat d k' stratY stratZ j pref xs val (sVarX (j + t)) = xs[t] := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ ht; simp at ht
  | cons a xs ih =>
    intro j t pref val hjd ht
    simp only [List.length_cons] at hjd ht
    dsimp only [applyStrat]
    cases t with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [applyStrat_sVarX_lt stratY stratZ xs (j + 1) j (pref ++ [a]) _ (by omega) (by omega),
        applyLevel_sVarX_self]
    | succ t' =>
      have hadd : j + (t' + 1) = (j + 1) + t' := by omega
      rw [hadd]
      exact ih (j + 1) t' (pref ++ [a]) _ (by omega) (by omega)

public theorem applyStrat_sVarY_at {d k' : ℕ} (stratY stratZ : List ℕ → ℕ → ℕ) :
    ∀ (xs : List ℕ) (j t i : ℕ) (pref : List ℕ) (val : ℕ → ℕ),
      j + xs.length ≤ d → t < xs.length → i < k' →
      applyStrat d k' stratY stratZ j pref xs val (sVarY d k' (j + t) i) =
        stratY (pref ++ xs.take (t + 1)) i := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ ht _; simp at ht
  | cons a xs ih =>
    intro j t i pref val hjd ht hi
    simp only [List.length_cons] at hjd ht
    dsimp only [applyStrat]
    cases t with
    | zero =>
      simp only [Nat.add_zero, List.take_succ_cons, List.take_zero]
      rw [applyStrat_sVarY_lt stratY stratZ xs (j + 1) j i (pref ++ [a]) _
        (by omega) (by omega) hi, applyLevel_sVarY_self (by omega) hi]
    | succ t' =>
      have hadd : j + (t' + 1) = (j + 1) + t' := by omega
      rw [hadd, ih (j + 1) t' i (pref ++ [a]) _ (by omega) (by omega) hi]
      simp [List.append_assoc]

public theorem applyStrat_sVarZ_at {d k' : ℕ} (stratY stratZ : List ℕ → ℕ → ℕ) :
    ∀ (xs : List ℕ) (j t i : ℕ) (pref : List ℕ) (val : ℕ → ℕ),
      j + xs.length ≤ d → t < xs.length → i < k' →
      applyStrat d k' stratY stratZ j pref xs val (sVarZ d k' (j + t) i) =
        stratZ (pref ++ xs.take (t + 1)) i := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ ht _; simp at ht
  | cons a xs ih =>
    intro j t i pref val hjd ht hi
    simp only [List.length_cons] at hjd ht
    dsimp only [applyStrat]
    cases t with
    | zero =>
      simp only [Nat.add_zero, List.take_succ_cons, List.take_zero]
      rw [applyStrat_sVarZ_lt stratY stratZ xs (j + 1) j i (pref ++ [a]) _
        (by omega) (by omega) hi, applyLevel_sVarZ_self (by omega) hi]
    | succ t' =>
      have hadd : j + (t' + 1) = (j + 1) + t' := by omega
      rw [hadd, ih (j + 1) t' i (pref ++ [a]) _ (by omega) (by omega) hi]
      simp [List.append_assoc]

/-- Exact Skolemization of the alternating quantifier blocks of `mkSigmaFormula d k'`. -/
public theorem evalBlocks_strat_iff (A : FinRelStruct) (d k' : ℕ) (m : QFFormula) :
    ∀ (rem j : ℕ), j + rem ≤ d → ∀ (pref : List ℕ) (val : ℕ → ℕ), evalBlocks A false
        (((List.range rem).map (fun r => r + j)).flatMap fun l =>
          [[sVarX l], (List.range k').flatMap fun i => [sVarY d k' l i, sVarZ d k' l i]])
        m val ↔
      (∃ stratY stratZ : List ℕ → ℕ → ℕ,
        (∀ p : List ℕ, 1 ≤ p.length → p.length ≤ rem → (∀ a ∈ p, a ∈ A.univ) →
          ∀ i < k', stratY (pref ++ p) i ∈ A.univ ∧ stratZ (pref ++ p) i ∈ A.univ) ∧
        ∀ xs : List ℕ, xs.length = rem → (∀ a ∈ xs, a ∈ A.univ) →
          m.eval A (applyStrat d k' stratY stratZ j pref xs val)) := by
  intro rem
  induction rem with
  | zero =>
    intro j _ pref val
    simp only [List.range_zero, List.map_nil, List.flatMap_nil, evalBlocks_nil]
    constructor
    · intro hm
      refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ h1 h2 => by omega, fun xs hlen _ => ?_⟩
      cases xs with
      | nil => exact hm
      | cons _ _ => simp at hlen
    · rintro ⟨_, _, _, h⟩
      exact h [] rfl (fun _ h => nomatch h)
  | succ rem ih =>
    intro j hjd pref val
    have hrange : (List.range (rem + 1)).map (fun r => r + j) =
        j :: (List.range rem).map (fun r => r + (j + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · omega
      · apply List.map_congr_left; intro r _; dsimp only [Function.comp_apply]; omega
    rw [hrange, List.flatMap_cons, List.cons_append, List.singleton_append]
    simp only [evalBlocks_cons, Bool.not_false, Bool.not_true, evalQuantBlock_nil,
      evalQuantBlock_cons, ↓reduceIte, Bool.false_eq_true]
    set blk := (List.range k').flatMap fun i => [sVarY d k' j i, sVarZ d k' j i]
    have h_blk_mem : ∀ v, v ∈ blk ↔
        ∃ i < k', v = sVarY d k' j i ∨ v = sVarZ d k' j i := fun v => by
      simp only [blk, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      have hstep : ∀ a ∈ A.univ, ∃ (y0 z0 : ℕ → ℕ) (sY sZ : List ℕ → ℕ → ℕ),
            (∀ i < k', y0 i ∈ A.univ ∧ z0 i ∈ A.univ) ∧
            (∀ p, 1 ≤ p.length → p.length ≤ rem → (∀ x ∈ p, x ∈ A.univ) →
              ∀ i < k', sY ((pref ++ [a]) ++ p) i ∈ A.univ ∧
                sZ ((pref ++ [a]) ++ p) i ∈ A.univ) ∧
            ∀ xs, xs.length = rem → (∀ x ∈ xs, x ∈ A.univ) →
              m.eval A (applyStrat d k' sY sZ (j + 1) (pref ++ [a]) xs
                (applyLevel d k' j a y0 z0 val)) := by
        intro a ha
        obtain ⟨f, hfm, hrest⟩ := evalQuantBlock_exists_elim A blk _ _ (h a ha)
        rw [← applyLevel_eq_update_blk d k' j (by omega) a f val] at hrest
        obtain ⟨sY, sZ, hsm, hse⟩ := (ih (j + 1) (by omega) (pref ++ [a]) _).mp hrest
        refine ⟨fun i => f (sVarY d k' j i), fun i => f (sVarZ d k' j i), sY, sZ,
          fun i hi => ⟨hfm _ ((h_blk_mem _).mpr ⟨i, hi, Or.inl rfl⟩),
            hfm _ ((h_blk_mem _).mpr ⟨i, hi, Or.inr rfl⟩)⟩, hsm, hse⟩
      classical
      choose y0 z0 sY sZ hyz hsm hse using fun a : {x // x ∈ A.univ} => hstep a.1 a.2
      let stratY : List ℕ → ℕ → ℕ := fun path i =>
        match path.drop pref.length with
        | [a] => if ha : a ∈ A.univ then y0 ⟨a, ha⟩ i else 0
        | a :: b :: rest => if ha : a ∈ A.univ then sY ⟨a, ha⟩ path i else 0
        | _ => 0
      let stratZ : List ℕ → ℕ → ℕ := fun path i =>
        match path.drop pref.length with
        | [a] => if ha : a ∈ A.univ then z0 ⟨a, ha⟩ i else 0
        | a :: b :: rest => if ha : a ∈ A.univ then sZ ⟨a, ha⟩ path i else 0
        | _ => 0
      have hdrop : ∀ p : List ℕ, (pref ++ p).drop pref.length = p := fun p => by simp
      have hstrat_eq : ∀ (a : ℕ) (ha : a ∈ A.univ) (xs : List ℕ) (v : ℕ),
          applyStrat d k' stratY stratZ (j + 1) (pref ++ [a]) xs
            (applyLevel d k' j a (stratY (pref ++ [a])) (stratZ (pref ++ [a])) val) v =
          applyStrat d k' (sY ⟨a, ha⟩) (sZ ⟨a, ha⟩) (j + 1) (pref ++ [a]) xs
            (applyLevel d k' j a (y0 ⟨a, ha⟩) (z0 ⟨a, ha⟩) val) v := by
        intro a ha xs
        have hstep_base :
            applyLevel d k' j a (stratY (pref ++ [a])) (stratZ (pref ++ [a])) val =
              applyLevel d k' j a (y0 ⟨a, ha⟩) (z0 ⟨a, ha⟩) val := by
          congr 1 <;> (funext i; dsimp only [stratY, stratZ]; rw [hdrop [a]]; simp [ha])
        rw [hstep_base]
        have hgen : ∀ (zs q : List ℕ) (j' : ℕ) (val' : ℕ → ℕ),
            applyStrat d k' stratY stratZ j' (pref ++ (a :: q)) zs val' =
              applyStrat d k' (sY ⟨a, ha⟩) (sZ ⟨a, ha⟩) j' (pref ++ (a :: q)) zs val' := by
          intro zs
          induction zs with
          | nil => intro _ _ _; rfl
          | cons b zs' ihz =>
            intro q j' val'
            dsimp only [applyStrat]
            have hpath : (pref ++ a :: q) ++ [b] = pref ++ a :: (q ++ [b]) := by
              simp [List.append_assoc]
            rw [hpath]
            have hY : stratY (pref ++ a :: (q ++ [b])) = sY ⟨a, ha⟩ (pref ++ a :: (q ++ [b])) := by
              funext i
              dsimp only [stratY]
              rw [hdrop (a :: (q ++ [b]))]
              cases hqb : q ++ [b] with
              | nil => exact absurd (congrArg List.length hqb) (by simp)
              | cons c cs => simp [ha]
            have hZ : stratZ (pref ++ a :: (q ++ [b])) = sZ ⟨a, ha⟩ (pref ++ a :: (q ++ [b])) := by
              funext i
              dsimp only [stratZ]
              rw [hdrop (a :: (q ++ [b]))]
              cases hqb : q ++ [b] with
              | nil => exact absurd (congrArg List.length hqb) (by simp)
              | cons c cs => simp [ha]
            rw [hY, hZ]
            exact ihz (q ++ [b]) (j' + 1) _
        intro v
        exact congrFun (hgen xs [] (j + 1) _) v
      refine ⟨stratY, stratZ, fun p hp1 hpr hpall i hi => ?_, fun xs hlen hall => ?_⟩
      · cases p with
        | nil => simp at hp1
        | cons a rest =>
          have ha : a ∈ A.univ := hpall a (List.mem_cons_self ..)
          cases rest with
          | nil =>
            dsimp only [stratY, stratZ]
            rw [hdrop [a]]
            simp only [ha, ↓reduceDIte]
            exact hyz ⟨a, ha⟩ i hi
          | cons b rest' =>
            dsimp only [stratY, stratZ]
            rw [hdrop (a :: b :: rest')]
            simp only [ha, ↓reduceDIte]
            have heq : pref ++ a :: b :: rest' = (pref ++ [a]) ++ (b :: rest') := by
              simp [List.append_assoc]
            rw [heq]
            exact hsm ⟨a, ha⟩ (b :: rest') (by simp)
              (by simp only [List.length_cons] at hpr ⊢; omega)
              (fun x hx => hpall x (List.mem_cons_of_mem _ hx)) i hi
      · cases xs with
        | nil => simp at hlen
        | cons a xs' =>
          have ha : a ∈ A.univ := hall a (List.mem_cons_self ..)
          dsimp only [applyStrat]
          have hfn : applyStrat d k' stratY stratZ (j + 1) (pref ++ [a]) xs'
              (applyLevel d k' j a (stratY (pref ++ [a])) (stratZ (pref ++ [a])) val) =
            applyStrat d k' (sY ⟨a, ha⟩) (sZ ⟨a, ha⟩) (j + 1) (pref ++ [a]) xs'
              (applyLevel d k' j a (y0 ⟨a, ha⟩) (z0 ⟨a, ha⟩) val) :=
            funext (hstrat_eq a ha xs')
          rw [hfn]
          exact hse ⟨a, ha⟩ xs' (by simp at hlen; omega)
            (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    · rintro ⟨stratY, stratZ, hsm, hse⟩ a ha
      let f : ℕ → ℕ := fun v =>
        if v ≥ d ∧ (v - d) / 2 ≥ j * k' ∧ (v - d) / 2 < (j + 1) * k' then
          let i := (v - d) / 2 - j * k'
          if (v - d) % 2 = 0 then stratY (pref ++ [a]) i else stratZ (pref ++ [a]) i
        else 0
      refine evalQuantBlock_exists_of_witness A blk _ _ f (fun w hw => ?_) ?_
      · obtain ⟨i, hi, rfl | rfl⟩ := (h_blk_mem w).mp hw
        · have h1 : (d + 2 * (j * k' + i) - d) / 2 = j * k' + i := by omega
          have h2 : (j + 1) * k' = j * k' + k' := by ring
          have h3 : (d + 2 * (j * k' + i) - d) % 2 = 0 := by omega
          have h4 : j * k' + i - j * k' = i := by omega
          dsimp only [f, sVarY]
          simp only [ge_iff_le, Nat.le_add_right, h1, h2, h3, h4, true_and,
            Nat.add_lt_add_iff_left, hi, ↓reduceIte]
          exact (hsm [a] (by simp) (by simp) (by simp [ha]) i hi).1
        · have h1 : (d + 2 * (j * k' + i) + 1 - d) / 2 = j * k' + i := by omega
          have h2 : (j + 1) * k' = j * k' + k' := by ring
          have h3 : (d + 2 * (j * k' + i) + 1 - d) % 2 ≠ 0 := by omega
          have h4 : j * k' + i - j * k' = i := by omega
          dsimp only [f, sVarZ]
          simp only [ge_iff_le, show d ≤ d + 2 * (j * k' + i) + 1 by omega, h1, h2, h3, h4,
            true_and, Nat.le_add_right, Nat.add_lt_add_iff_left, hi, ↓reduceIte]
          exact (hsm [a] (by simp) (by simp) (by simp [ha]) i hi).2
      · rw [← applyLevel_eq_update_blk d k' j (by omega) a f val]
        have hlv_eq : applyLevel d k' j a (fun i => f (sVarY d k' j i))
            (fun i => f (sVarZ d k' j i)) val =
            applyLevel d k' j a (stratY (pref ++ [a])) (stratZ (pref ++ [a])) val := by
          funext v
          dsimp only [applyLevel]
          split_ifs with h1 h2 h3
          · rfl
          · set i := (v - d) / 2 - j * k'
            have hi : i < k' := by
              have : (j + 1) * k' = j * k' + k' := by ring
              omega
            have h1' : (d + 2 * (j * k' + i) - d) / 2 = j * k' + i := by omega
            have h2' : (j + 1) * k' = j * k' + k' := by ring
            have h3' : (d + 2 * (j * k' + i) - d) % 2 = 0 := by omega
            have h4' : j * k' + i - j * k' = i := by omega
            dsimp only [f, sVarY]
            simp only [ge_iff_le, Nat.le_add_right, h1', h2', h3', h4', true_and,
              Nat.add_lt_add_iff_left, hi, ↓reduceIte]
          · set i := (v - d) / 2 - j * k'
            have hi : i < k' := by
              have : (j + 1) * k' = j * k' + k' := by ring
              omega
            have h1' : (d + 2 * (j * k' + i) + 1 - d) / 2 = j * k' + i := by omega
            have h2' : (j + 1) * k' = j * k' + k' := by ring
            have h3' : (d + 2 * (j * k' + i) + 1 - d) % 2 ≠ 0 := by omega
            have h4' : j * k' + i - j * k' = i := by omega
            dsimp only [f, sVarZ]
            simp only [ge_iff_le, show d ≤ d + 2 * (j * k' + i) + 1 by omega, h1', h2', h3', h4',
              true_and, Nat.le_add_right, Nat.add_lt_add_iff_left, hi, ↓reduceIte]
          · rfl
        rw [hlv_eq, ih (j + 1) (by omega) (pref ++ [a])]
        refine ⟨stratY, stratZ, fun p hp1 hpr hpall i hi => ?_, fun xs hlen hall => ?_⟩
        · have heq : (pref ++ [a]) ++ p = pref ++ (a :: p) := by simp [List.append_assoc]
          rw [heq]
          exact hsm (a :: p) (by simp) (by simp; omega)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ha
              · exact hpall x hx') i hi
        · exact hse (a :: xs) (by simp [hlen])
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ha
              · exact hall x hx')

/-- Full Skolemization of `SigmaFormula.eval A (mkSigmaFormula d k')` for `d ≥ 1`. -/
public theorem eval_mkSigmaFormula_iff (A : FinRelStruct) {d : ℕ} (hd : 1 ≤ d) (k' : ℕ) :
    (mkSigmaFormula d k').eval A ↔
      ∃ (x0 : ℕ) (y0 z0 : ℕ → ℕ) (stratY stratZ : List ℕ → ℕ → ℕ), x0 ∈ A.univ ∧
        (∀ i < k', y0 i ∈ A.univ ∧ z0 i ∈ A.univ) ∧
        (∀ p : List ℕ, 1 ≤ p.length → p.length ≤ d - 1 → (∀ a ∈ p, a ∈ A.univ) →
          ∀ i < k', stratY (x0 :: p) i ∈ A.univ ∧ stratZ (x0 :: p) i ∈ A.univ) ∧
        ∀ xs : List ℕ, xs.length = d - 1 → (∀ a ∈ xs, a ∈ A.univ) →
          (mkSigmaFormula d k').matrix.eval A
            (applyStrat d k' stratY stratZ 1 [x0] xs
              (applyLevel d k' 0 x0 y0 z0 (fun _ => 0))) := by
  have hblocks : mkSigmaBlocks d k' =
      (sVarX 0 :: ((List.range k').flatMap fun i => [sVarY d k' 0 i, sVarZ d k' 0 i])) ::
      (((List.range (d - 1)).map (fun r => r + 1)).flatMap fun l =>
        [[sVarX l], (List.range k').flatMap fun i => [sVarY d k' l i, sVarZ d k' l i]]) := by
    dsimp only [mkSigmaBlocks]
    rw [List.flatMap_map]
  simp only [SigmaFormula.eval_eq, mkSigmaFormula, hblocks, evalBlocks_cons, Bool.not_true,
    evalQuantBlock_cons, ↓reduceIte]
  set blk0 := (List.range k').flatMap fun i => [sVarY d k' 0 i, sVarZ d k' 0 i]
  have h_blk0 : ∀ v, v ∈ blk0 ↔ ∃ i < k', v = sVarY d k' 0 i ∨ v = sVarZ d k' 0 i := fun v => by
    simp only [blk0, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨x0, hx0, hrest⟩
    obtain ⟨f, hfm, hblocks'⟩ := evalQuantBlock_exists_elim A blk0 _ _ hrest
    rw [← applyLevel_eq_update_blk d k' 0 (by omega) x0 f (fun _ => 0)] at hblocks'
    obtain ⟨sY, sZ, hsm, hse⟩ :=
      (evalBlocks_strat_iff A d k' _ (d - 1) 1 (by omega) [x0] _).mp hblocks'
    exact ⟨x0, fun i => f (sVarY d k' 0 i), fun i => f (sVarZ d k' 0 i), sY, sZ, hx0,
      fun i hi => ⟨hfm _ ((h_blk0 _).mpr ⟨i, hi, Or.inl rfl⟩),
        hfm _ ((h_blk0 _).mpr ⟨i, hi, Or.inr rfl⟩)⟩,
      fun p hp1 hpr hpall i hi => hsm p hp1 hpr hpall i hi, hse⟩
  · rintro ⟨x0, y0, z0, sY, sZ, hx0, hyz0, hsm, hse⟩
    refine ⟨x0, hx0, ?_⟩
    let f : ℕ → ℕ := fun v =>
      if v ≥ d ∧ (v - d) / 2 < k' then
        let i := (v - d) / 2
        if (v - d) % 2 = 0 then y0 i else z0 i
      else 0
    refine evalQuantBlock_exists_of_witness A blk0 _ _ f (fun w hw => ?_) ?_
    · obtain ⟨i, hi, rfl | rfl⟩ := (h_blk0 w).mp hw
      · dsimp only [f, sVarY]
        simp only [Nat.zero_mul, Nat.zero_add]
        have h1 : (d + 2 * i - d) / 2 = i := by omega
        have h2 : (d + 2 * i - d) % 2 = 0 := by omega
        simp only [ge_iff_le, Nat.le_add_right, h1, hi, and_self, ↓reduceIte, h2]
        exact (hyz0 i hi).1
      · dsimp only [f, sVarZ]
        simp only [Nat.zero_mul, Nat.zero_add]
        have h0 : d ≤ d + 2 * i + 1 := by omega
        have h1 : (d + 2 * i + 1 - d) / 2 = i := by omega
        have h2 : (d + 2 * i + 1 - d) % 2 ≠ 0 := by omega
        simp only [ge_iff_le, h0, h1, hi, and_self, ↓reduceIte, h2]
        exact (hyz0 i hi).2
    · rw [← applyLevel_eq_update_blk d k' 0 (by omega) x0 f (fun _ => 0)]
      have hlv : applyLevel d k' 0 x0 (fun i => f (sVarY d k' 0 i))
          (fun i => f (sVarZ d k' 0 i)) (fun _ => 0) =
          applyLevel d k' 0 x0 y0 z0 (fun _ => 0) := by
        funext v
        dsimp only [applyLevel]
        split_ifs with h1 h2 h3
        · rfl
        · set i := (v - d) / 2 - 0 * k'
          have hi : i < k' := by omega
          dsimp only [f, sVarY]
          simp only [Nat.zero_mul, Nat.zero_add]
          have h1' : (d + 2 * i - d) / 2 = i := by omega
          have h2' : (d + 2 * i - d) % 2 = 0 := by omega
          simp only [ge_iff_le, Nat.le_add_right, h1', hi, and_self, ↓reduceIte, h2']
        · set i := (v - d) / 2 - 0 * k'
          have hi : i < k' := by omega
          dsimp only [f, sVarZ]
          simp only [Nat.zero_mul, Nat.zero_add]
          have h0' : d ≤ d + 2 * i + 1 := by omega
          have h1' : (d + 2 * i + 1 - d) / 2 = i := by omega
          have h2' : (d + 2 * i + 1 - d) % 2 ≠ 0 := by omega
          simp only [ge_iff_le, h0', h1', hi, and_self, ↓reduceIte, h2']
        · rfl
      rw [hlv, evalBlocks_strat_iff A d k' _ (d - 1) 1 (by omega) [x0]]
      exact ⟨sY, sZ, fun p hp1 hpr hpall i hi => hsm p hp1 hpr hpall i hi, hse⟩

/-- Path from root `0` to node `i` in `T₀` (length `≤ d`). -/
@[expose] public def rootPathNodes (T₀ : FatElimData) : ℕ → ℕ → List ℕ
  | 0, i => [i]
  | fuel + 1, i => if i == 0 then [0] else rootPathNodes T₀ fuel (T₀.parentOf i) ++ [i]

public theorem rootPathNodes_zero (T₀ : FatElimData) (i : ℕ) :
    rootPathNodes T₀ 0 i = [i] := rfl

public theorem rootPathNodes_succ (T₀ : FatElimData) (fuel i : ℕ) :
    rootPathNodes T₀ (fuel + 1) i =
      (if i == 0 then [0] else rootPathNodes T₀ fuel (T₀.parentOf i) ++ [i]) := rfl

public theorem rootPathNodes_spec {T₀ : FatElimData}
    (h0 : 0 < T₀.length)
    (hpar : ∀ i < T₀.length, 0 < i → T₀.parentOf i < i) :
    ∀ (m i : ℕ), i < T₀.length → (T₀.parentOf)^[m] i = 0 →
      (rootPathNodes T₀ m i).length ≤ m + 1 ∧
      (rootPathNodes T₀ m i).head? = some 0 ∧
      (rootPathNodes T₀ m i).getLast? = some i ∧
      (∀ x ∈ rootPathNodes T₀ m i, x < T₀.length) ∧
      (∀ t (ht : t + 1 < (rootPathNodes T₀ m i).length), 0 < (rootPathNodes T₀ m i)[t + 1] ∧
        T₀.parentOf ((rootPathNodes T₀ m i)[t + 1]) = (rootPathNodes T₀ m i)[t]) := by
  intro m
  induction m with
  | zero =>
    intro i hi hm0
    simp only [Function.iterate_zero, id_eq] at hm0
    subst hm0
    refine ⟨le_rfl, rfl, rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact h0,
      fun t ht => by simp [rootPathNodes] at ht⟩
  | succ m ih =>
    intro i hi hm0
    by_cases hi0 : i = 0
    · subst hi0
      simp only [rootPathNodes, beq_self_eq_true, ↓reduceIte]
      refine ⟨by simp, rfl, rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact h0,
        fun t ht => by simp at ht⟩
    · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      have hp_lt : T₀.parentOf i < T₀.length := (hpar i hi hipos).trans hi
      have hm0' : (T₀.parentOf)^[m] (T₀.parentOf i) = 0 := by
        simpa [Function.iterate_succ_apply] using hm0
      obtain ⟨hlen, hhd, hlast, hall, hstep⟩ := ih (T₀.parentOf i) hp_lt hm0'
      have hne_p : rootPathNodes T₀ m (T₀.parentOf i) ≠ [] := by
        intro hemp; rw [hemp] at hhd; simp at hhd
      have hbeq : (i == 0) = false := beq_false_of_ne hi0
      simp only [rootPathNodes, hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp; omega, ?_, by simp, fun x hx => ?_, fun t ht => ?_⟩
      · rw [List.head?_append_of_ne_nil _ hne_p]; exact hhd
      · rcases List.mem_append.mp hx with hx' | hx'
        · exact hall x hx'
        · rw [List.mem_singleton.mp hx']; exact hi
      · let P := rootPathNodes T₀ m (T₀.parentOf i)
        change t + 1 < (P ++ [i]).length at ht
        change 0 < (P ++ [i])[t + 1] ∧ T₀.parentOf (P ++ [i])[t + 1] = (P ++ [i])[t]
        simp only [List.length_append, List.length_singleton] at ht
        by_cases hlt : t + 1 < P.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
          exact hstep t hlt
        · have ht_eq : t + 1 = P.length := by omega
          have ht_lt : t < P.length := by omega
          rw [List.getElem_append_right (by omega), List.getElem_append_left ht_lt]
          simp only [List.getElem_singleton]
          refine ⟨hipos, ?_⟩
          have hlast_eq : P[P.length - 1]'(by omega) = T₀.parentOf i := by
            have hgl : P.getLast? = P[P.length - 1]? := List.getLast?_eq_getElem?
            rw [hlast, List.getElem?_eq_getElem (by omega)] at hgl
            exact Option.some.inj hgl.symm
          have ht_eq' : t = P.length - 1 := by omega
          subst ht_eq'
          exact hlast_eq.symm


end Papers.arxiv_2208_12543

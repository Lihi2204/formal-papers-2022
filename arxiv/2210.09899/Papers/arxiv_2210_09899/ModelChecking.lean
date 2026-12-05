module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.PolyTimeKernel
public import Papers.arxiv_2210_09899.BoundedDegreeFO
public import PaperLib.Computability.Complexity.ElementaryFPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Theorem 1: Elementary-FPT First-Order Model Checking on Bounded Pathwidth

This module proves the headline theorem of Lampis (, `fopathwidth.tex:1616–1635`)
under standard Lean axioms alone (`propext`, `Classical.choice`, `Quot.sound`), together with
public non-degenerate joint non-vacuity witnesses on the 6-vertex path `path6Graph` (pathwidth `1`).

## Main results

* `foModelChecking_pathwidth_elementary`: for every fixed `p : ℕ`, there exist an elementary
  function `f : ℕ → ℕ`, an exponent `c : ℕ`, and a deterministic multi-tape Turing machine decider
  `decideFO : Graph × GraphSentence → Bool` running in time and space
  `O(f (quantifierRank φ.toSentence) * (|enc (G, φ)| + 1) ^ c)` such that for every graph `G` with
  `G.induced.pathwidth ≤ p` and every graph FO sentence `φ`,
  `decideFO (G, φ) = true ↔ modelsSentence G.induced φ.toSentence`.
* `foModelChecking_pathwidth_elementary_quantifierCount`: specialization parameterized by total
  quantifier count `quantifierCount φ.toSentence`.
* `foModelChecking_pathwidth_elementary_formulaLength`: verbatim Theorem
  (`fopathwidth.tex:1616–1618`) running in separated time and space
  `O(F |enc φ| * (|enc G| + 1) ^ c)` with `IsElementary F`, deciding `modelsSentence G.induced φ`
  for every graph `G` of pathwidth at most `p` and every FO sentence `φ` (including arbitrary
  `FirstOrder.Language.graph.Sentence` via `GraphFormula.equivBoundedFormula 0`).
* `foModelCheckingDecomp_mem_ElementaryFPT`, `foModelCheckingDecomp_mem_FPT`: membership of the
  total pathwidth-`≤ p` FO model-checking decision language in `PaperLib.Complexity.ElementaryFPT`
  and `Cslib.Complexity.FPT` under quantifier-rank, quantifier-count, and formula-length
  parameterizations.
* `theorem1_nonvacuous_on_path6`: concrete non-degenerate joint non-vacuity witness on the 6-vertex
  path `path6Graph` (`pathwidth = 1`, `6` vertices), distinguishing a satisfied existential
  2-quantifier sentence from a refuted universal 2-quantifier sentence.
-/

public section

namespace Papers.arxiv_2210_09899

open PaperLib PaperLib.Complexity Cslib.Complexity Turing.MultiTapeTM FirstOrder Language
  Cslib.Logic.FO

/-! ### Padded end-to-end decider combining kernelization and bounded-degree evaluation -/

/-- Padded FO model checker for graphs of pathwidth at most `p`: reduces `G` to bounded degree via
`kernelizePathwidth p` and evaluates `φ` on the resulting graph with unary `budget`. -/
def decidePathwidthFOPad (p : ℕ) (inst : (Graph × GraphSentence) × ℕ) : Bool :=
  let G := inst.1.1
  let φ := inst.1.2
  let q := quantifierRank φ.toSentence
  let Gstar := kernelizePathwidth p G q
  evalBoundedDegreePad Gstar φ inst.2

/-- For every fixed `p : ℕ`, `decidePathwidthFOPad p` is computable in deterministic polynomial
time on multi-tape Turing machines (with `budget` encoded in unary). -/
theorem computableInPolyTime_decidePathwidthFOPad (p : ℕ) :
    ComputableInPolyTime (decidePathwidthFOPad p)
      (encPair (encPair encGraph encGraphSentence) encUnary) encBool := by
  let encGS := encPair encGraph encGraphSentence
  have hGS := ComputableInPolyTime.fst encGS encUnary
  have hG := (ComputableInPolyTime.fst encGraph encGraphSentence).comp hGS
  have hφ := (ComputableInPolyTime.snd encGraph encGraphSentence).comp hGS
  have hbud := ComputableInPolyTime.snd encGS encUnary
  have hq := computableInPolyTime_quantifierRank.comp hφ
  have hGs := (computableInPolyTime_kernelizePathwidth p).comp (hG.prod hq)
  exact (computableInPolyTime_evalBoundedDegreePad.comp ((hGs.prod hφ).prod hbud)).of_enc_eq
    fun _ ↦ by unfold decidePathwidthFOPad; simp only [Function.comp_apply]

/-- Exact soundness of `decidePathwidthFOPad p` on any graph `G` with `G.induced.pathwidth ≤ p`
once `budget ≥ seeseBudget (kernelDegreeBound (approxBagBound p) q) q`. -/
theorem decidePathwidthFOPad_eq_true_iff (p : ℕ) {G : Graph} (hpw : G.induced.pathwidth ≤ p)
    (φ : GraphSentence) {budget : ℕ}
    (hbud : seeseBudget (kernelDegreeBound (approxBagBound p) (quantifierRank φ.toSentence))
      (quantifierRank φ.toSentence) ≤ budget) :
    decidePathwidthFOPad p ((G, φ), budget) = true ↔ modelsSentence G.induced φ.toSentence := by
  obtain ⟨hfo, hdeg⟩ := kernelizePathwidth_spec p hpw (quantifierRank φ.toSentence)
  exact (evalBoundedDegreePad_eq_true_iff hdeg φ hbud).trans (hfo φ.toSentence le_rfl).symm

/-! ### Theorem 1 (, `fopathwidth.tex:1616–1618`) -/

/-- **Theorem 1 (, `fopathwidth.tex:1616–1618`, quantifier-rank form)**:
For every fixed `p : ℕ`, there exist an elementary function `f : ℕ → ℕ`, a polynomial exponent
`c : ℕ`, and a deterministic multi-tape Turing machine algorithm
`decideFO : Graph × GraphSentence → Bool` running in time and space
`O(f (quantifierRank φ.toSentence) * (|enc (G, φ)| + 1) ^ c)` that correctly decides
`G.induced ⊨ φ.toSentence` for every graph `G` of pathwidth at most `p` and every first-order
graph sentence `φ`. -/
theorem foModelChecking_pathwidth_elementary (p : ℕ) :
    ∃ (f : ℕ → ℕ) (c : ℕ) (decideFO : Graph × GraphSentence → Bool),
      IsElementary f ∧
      ComputableInO decideFO (encPair encGraph encGraphSentence) encBool
        (fun x ↦ f (quantifierRank x.2.toSentence) *
          ((encPair encGraph encGraphSentence x).length + 1) ^ c)
        (fun x ↦ f (quantifierRank x.2.toSentence) *
          ((encPair encGraph encGraphSentence x).length + 1) ^ c) ∧
      ∀ (G : Graph) (φ : GraphSentence), G.induced.pathwidth ≤ p →
        (decideFO (G, φ) = true ↔ modelsSentence G.induced φ.toSentence) := by
  obtain ⟨H, hH⟩ := isElementaryBounded_iff.mp
    (isElementary_seeseBudget (isElementary_kernelDegreeBound (approxBagBound p)))
  have hν : ComputableInPolyTime (fun x : Graph × GraphSentence ↦ quantifierRank x.2.toSentence)
      (encPair encGraph encGraphSentence) encUnary :=
    (computableInPolyTime_quantifierRank.comp (ComputableInPolyTime.snd _ _)).of_enc_eq
      fun _ ↦ by simp only [Function.comp_apply]
  obtain ⟨f, c, hf, hO⟩ :=
    exists_computableInO_expTower_pad (computableInPolyTime_decidePathwidthFOPad p) hν H
  exact ⟨f, c, fun x ↦ decidePathwidthFOPad p (x, expTower H (quantifierRank x.2.toSentence)),
    hf, hO, fun G φ hpw ↦ decidePathwidthFOPad_eq_true_iff p hpw φ (hH _)⟩

/-- **Theorem 1 (, quantifier-count form)**: elementary-FPT multi-tape Turing
machine decider for first-order model checking on graphs of pathwidth at most `p`, parameterized
by total quantifier count `quantifierCount φ.toSentence`. -/
theorem foModelChecking_pathwidth_elementary_quantifierCount (p : ℕ) :
    ∃ (f : ℕ → ℕ) (c : ℕ) (decideFO : Graph × GraphSentence → Bool),
      IsElementary f ∧
      ComputableInO decideFO (encPair encGraph encGraphSentence) encBool
        (fun x ↦ f (quantifierCount x.2.toSentence) *
          ((encPair encGraph encGraphSentence x).length + 1) ^ c)
        (fun x ↦ f (quantifierCount x.2.toSentence) *
          ((encPair encGraph encGraphSentence x).length + 1) ^ c) ∧
      ∀ (G : Graph) (φ : GraphSentence), G.induced.pathwidth ≤ p →
        (decideFO (G, φ) = true ↔ modelsSentence G.induced φ.toSentence) := by
  obtain ⟨g, c, decideFO, hg, hO, hspec⟩ := foModelChecking_pathwidth_elementary p
  obtain ⟨i, hi⟩ := isElementaryBounded_iff.mp hg
  refine ⟨expTower i, c, decideFO, isElementaryBounded_expTower i,
    hO.mono_le (fun x ↦ ?_) (fun x ↦ ?_), hspec⟩
  all_goals
    exact Nat.mul_le_mul_right _ ((hi _).trans
      (expTower_mono_right i (quantifierRank_le_quantifierCount x.2.toSentence)))

/-- **Theorem 1 (, `fopathwidth.tex:1616–1618`, verbatim `f(|φ|) · n^{O(1)}`
form)**: for every fixed `p : ℕ`, there exist an elementary function `F : ℕ → ℕ`, a constant
`c : ℕ`, and a deterministic multi-tape Turing machine algorithm
`decideFO : Graph × GraphSentence → Bool` running in time and space
`O(F (|enc φ|) * (|enc G| + 1) ^ c)` such that for every graph `G` of pathwidth at most `p` and
every first-order sentence `φ : Language.graph.Sentence` (encoded via
`φ₀ = (GraphFormula.equivBoundedFormula 0).symm φ`), `decideFO (G, φ₀) = true ↔ G.induced ⊨ φ`. -/
theorem foModelChecking_pathwidth_elementary_formulaLength (p : ℕ) :
    ∃ (F : ℕ → ℕ) (c : ℕ) (decideFO : Graph × GraphSentence → Bool),
      IsElementary F ∧
      ComputableInO decideFO (encPair encGraph encGraphSentence) encBool
        (fun x ↦ F (encGraphSentence x.2).length * ((encGraph x.1).length + 1) ^ c)
        (fun x ↦ F (encGraphSentence x.2).length * ((encGraph x.1).length + 1) ^ c) ∧
      (∀ (G : Graph) (φ : GraphSentence), G.induced.pathwidth ≤ p →
        (decideFO (G, φ) = true ↔ modelsSentence G.induced φ.toSentence)) ∧
      (∀ (G : Graph) (ψ : Language.graph.Sentence), G.induced.pathwidth ≤ p →
        (decideFO (G, GraphFormula.ofBoundedFormula ψ) = true ↔ modelsSentence G.induced ψ)) := by
  obtain ⟨g, c, decideFO, hg, hO, hspec⟩ := foModelChecking_pathwidth_elementary p
  obtain ⟨i, hi⟩ := isElementaryBounded_iff.mp hg
  let F (m : ℕ) : ℕ := expTower i m * (3 * m + 3) ^ c
  have hF : IsElementary F :=
    (isElementaryBounded_expTower i).mul
      ((((IsElementaryBounded.const 3).mul .id).add (.const 3)).pow_const c)
  have hsep (x : Graph × GraphSentence) :
      g (quantifierRank x.2.toSentence) * ((encPair encGraph encGraphSentence x).length + 1) ^ c ≤
        F (encGraphSentence x.2).length * ((encGraph x.1).length + 1) ^ c := by
    have hg : g (quantifierRank x.2.toSentence) ≤ expTower i (encGraphSentence x.2).length :=
      (hi _).trans (expTower_mono_right i (quantifierRank_le_length_encGraphSentence x.2))
    have hpair : (encPair encGraph encGraphSentence x).length + 1 ≤
        (3 * (encGraphSentence x.2).length + 3) * ((encGraph x.1).length + 1) := by
      simp only [length_encPair]; nlinarith
    calc g (quantifierRank x.2.toSentence) *
          ((encPair encGraph encGraphSentence x).length + 1) ^ c
        ≤ expTower i (encGraphSentence x.2).length *
            ((3 * (encGraphSentence x.2).length + 3) * ((encGraph x.1).length + 1)) ^ c :=
          Nat.mul_le_mul hg (Nat.pow_le_pow_left hpair c)
      _ = F (encGraphSentence x.2).length * ((encGraph x.1).length + 1) ^ c := by
          dsimp [F]; rw [Nat.mul_pow, Nat.mul_assoc]
  exact ⟨F, c, decideFO, hF, hO.mono_le hsep hsep, hspec, fun G ψ hpw ↦ by
    have hinv : GraphSentence.toSentence (GraphFormula.ofBoundedFormula ψ) = ψ :=
      (GraphFormula.equivBoundedFormula 0).right_inv ψ
    have h := hspec G (GraphFormula.ofBoundedFormula ψ) hpw
    rwa [hinv] at h⟩

/-! ### Total decision language membership in `ElementaryFPT` and `Cslib.Complexity.FPT` -/

/-- Instance `(G, bags, φ)` of first-order model checking equipped with a path decomposition. -/
@[ext]
structure FODecompInstance where
  /-- Input graph. -/
  graph : Graph
  /-- Candidate path-decomposition bag list. -/
  bags : List (List ℕ)
  /-- Input first-order graph sentence. -/
  sentence : GraphSentence
  deriving DecidableEq, Repr

/-- Binary encoding of `FODecompInstance`. -/
enc_structure encFODecompInstance : FODecompInstance where
  graph : encGraph,
  bags : encBags,
  sentence : encGraphSentence

attribute [local fun_prop] encFODecompInstance_graph_polyTime encFODecompInstance_bags_polyTime
  encFODecompInstance_sentence_polyTime encFODecompInstance_mk_polyTime

/-- Total decision language of first-order model checking on graphs equipped with a width-`≤ p`
path decomposition (`bags` has bag size `≤ p + 1` and `G.induced ⊨ φ.toSentence`). -/
def foModelCheckingDecompLang (p : ℕ) : Set FODecompInstance :=
  {x | isValidBagsBool x.graph (p + 1) x.graph.distinctVertices x.bags = true ∧
       modelsSentence x.graph.induced x.sentence.toSentence}

/-- **ElementaryFPT membership**: for every fixed pathwidth `p : ℕ`,
`foModelCheckingDecompLang p` belongs to `PaperLib.Complexity.ElementaryFPT` parameterized by
quantifier rank. -/
theorem foModelCheckingDecomp_mem_ElementaryFPT (p : ℕ) :
    foModelCheckingDecompLang p ∈
      ElementaryFPT encFODecompInstance (fun x ↦ quantifierRank x.sentence.toSentence) := by
  obtain ⟨H, hH⟩ := isElementaryBounded_iff.mp
    (isElementary_seeseBudget (isElementary_kernelDegreeBound (p + 1)))
  let encIn := encPair encFODecompInstance encUnary
  let Ψ (y : FODecompInstance × ℕ) : Bool :=
    isValidBagsBool y.1.graph (p + 1) y.1.graph.distinctVertices y.1.bags &&
    evalBoundedDegreePad
      (kernelizeFromBags (p + 1) y.1.graph y.1.bags (quantifierRank y.1.sentence.toSentence))
      y.1.sentence y.2
  have hΨ : ComputableInPolyTime Ψ encIn encBool := by
    have hy1 := ComputableInPolyTime.fst encFODecompInstance encUnary
    have hG := encFODecompInstance_graph_polyTime hy1
    have hB := encFODecompInstance_bags_polyTime hy1
    have hS := encFODecompInstance_sentence_polyTime hy1
    have hq := computableInPolyTime_quantifierRank.comp hS
    have hv := (computableInPolyTime_isValidBagsBool (p + 1)).comp
      ((hG.prod (Graph.computableInPolyTime_distinctVertices.comp hG)).prod hB)
    have hGs := (computableInPolyTime_kernelizeFromBags (p + 1)).comp ((hG.prod hB).prod hq)
    exact (ComputableInPolyTime.bool_and' hv (computableInPolyTime_evalBoundedDegreePad.comp
      ((hGs.prod hS).prod (ComputableInPolyTime.snd encFODecompInstance encUnary)))).of_enc_eq
      fun _ ↦ by dsimp only [Ψ]; simp only [Function.comp_apply]
  have hν : ComputableInPolyTime
      (fun x : FODecompInstance ↦ quantifierRank x.sentence.toSentence)
      encFODecompInstance encUnary :=
    (computableInPolyTime_quantifierRank.comp
      (encFODecompInstance_sentence_polyTime ComputableInPolyTime.id')).of_enc_eq
      fun _ ↦ by simp only [Function.comp_apply]
  refine mem_elementaryFPT_of_computableInPolyTime_expTower_pad H hΨ hν .id (fun _ ↦ le_rfl)
    fun x ↦ ?_
  simp only [foModelCheckingDecompLang, Set.mem_ofPred_eq, Ψ, Bool.and_eq_true]
  refine and_congr_right fun hv ↦ ?_
  obtain ⟨hfo, hdeg⟩ := kernelizeFromBags_spec (by omega) hv (quantifierRank x.sentence.toSentence)
  exact (hfo _ le_rfl).trans (evalBoundedDegreePad_eq_true_iff hdeg x.sentence (hH _)).symm

/-- `foModelCheckingDecompLang p` lies in `ElementaryFPT` parameterized by quantifier count. -/
theorem foModelCheckingDecomp_mem_ElementaryFPT_quantifierCount (p : ℕ) :
    foModelCheckingDecompLang p ∈
      ElementaryFPT encFODecompInstance (fun x ↦ quantifierCount x.sentence.toSentence) :=
  elementaryFPT_subset_of_elementary_le .id
    (fun (x : FODecompInstance) ↦ quantifierRank_le_quantifierCount x.sentence.toSentence)
    (foModelCheckingDecomp_mem_ElementaryFPT p)

/-- `foModelCheckingDecompLang p` lies in `ElementaryFPT` parameterized by encoded formula
length. -/
theorem foModelCheckingDecomp_mem_ElementaryFPT_formulaLength (p : ℕ) :
    foModelCheckingDecompLang p ∈
      ElementaryFPT encFODecompInstance (fun x ↦ (encGraphSentence x.sentence).length) :=
  elementaryFPT_subset_of_elementary_le .id
    (fun (x : FODecompInstance) ↦ quantifierRank_le_length_encGraphSentence x.sentence)
    (foModelCheckingDecomp_mem_ElementaryFPT p)

/-- `foModelCheckingDecompLang p` belongs to upstream `Cslib.Complexity.FPT`. -/
theorem foModelCheckingDecomp_mem_FPT (p : ℕ) :
    foModelCheckingDecompLang p ∈
      Cslib.Complexity.FPT encFODecompInstance (fun x ↦ (encGraphSentence x.sentence).length) :=
  elementaryFPT_subset_FPT (foModelCheckingDecomp_mem_ElementaryFPT_formulaLength p)

/-! ### Non-degenerate joint non-vacuity witness on the 6-vertex path (`pathwidth = 1`) -/

/-- Explicit 6-vertex path graph `P₆` on `{0, 1, 2, 3, 4, 5}` (pathwidth `1`, not a clique,
containing `5` edges). -/
def path6Graph : Graph where
  vertices := [0, 1, 2, 3, 4, 5]
  edges := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]

private lemma mem_path6Graph_of_lt {n : ℕ} (hn : n < 6) : n ∈ path6Graph.vertices := by
  simp only [path6Graph, List.mem_cons]; omega

/-- Graph isomorphism between `path6Graph.induced` and Mathlib's `SimpleGraph.pathGraph 6`. -/
def path6GraphIso : path6Graph.induced ≃g _root_.SimpleGraph.pathGraph 6 where
  toFun x := ⟨min x.val 5, by omega⟩
  invFun i := ⟨i.val, mem_path6Graph_of_lt i.isLt⟩
  left_inv := fun ⟨vx, hx⟩ ↦ Subtype.ext <| by
    simp only [path6Graph, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv i := Fin.ext <| by have := i.isLt; simp; omega
  map_rel_iff' := by
    rintro ⟨va, ha⟩ ⟨vb, hb⟩
    change (_root_.SimpleGraph.pathGraph 6).Adj ⟨min va 5, by omega⟩ ⟨min vb 5, by omega⟩ ↔
      path6Graph.induced.Adj ⟨va, ha⟩ ⟨vb, hb⟩
    have hadj : (_root_.SimpleGraph.pathGraph 6).Adj ⟨min va 5, by omega⟩ ⟨min vb 5, by omega⟩ ↔
        min va 5 + 1 = min vb 5 ∨ min vb 5 + 1 = min va 5 := by
      rw [_root_.SimpleGraph.pathGraph_adj]
    rw [hadj]
    simp only [path6Graph, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Graph.induced_adj, Graph.toSimpleGraph_adj, path6Graph]

/-- `path6Graph` has exact pathwidth `1`. -/
theorem path6Graph_pathwidth : path6Graph.induced.pathwidth = 1 :=
  (_root_.SimpleGraph.Iso.pathwidth_eq path6GraphIso).trans
    (_root_.SimpleGraph.pathwidth_pathGraph_of_two_le (by omega))

/-- Concrete 2-quantifier FO graph sentence `¬ ∀ x ∀ y, ¬ adj(x, y)` ("`G` has an edge"). -/
def existsEdgeSentence : GraphSentence :=
  .imp (.all (.all (.imp (.adj 0 1) .falsum))) .falsum

/-- Concrete 2-quantifier FO graph sentence `∀ x ∀ y, (¬ (x = y)) → adj(x, y)` ("`G` is a
clique"). -/
def isCliqueSentence : GraphSentence :=
  .all (.all (.imp (.imp (.equal 0 1) .falsum) (.adj 0 1)))

/-- **Joint non-vacuity witness for Theorem 1 and Lemma **:
`path6Graph` is a concrete 6-vertex graph of exact pathwidth `1` admitting a normalized ranked path
decomposition (`IsNormalizedPathDecomp`), on which the certified elementary-FPT multi-tape Turing
machine decider for `p = 1` returns `true` for the 2-quantifier sentence `existsEdgeSentence` and
`false` for the 2-quantifier sentence `isCliqueSentence`. -/
theorem theorem1_nonvacuous_on_path6 :
    Fintype.card {v // v ∈ path6Graph.vertices} = 6 ∧
    path6Graph.induced.pathwidth = 1 ∧
    quantifierRank existsEdgeSentence.toSentence = 2 ∧
    quantifierRank isCliqueSentence.toSentence = 2 ∧
    (∃ (ℓ : ℕ) (X : Fin ℓ → Set {v // v ∈ path6Graph.vertices})
       (ρ : {v // v ∈ path6Graph.vertices} → Fin 16),
       IsNormalizedPathDecomp path6Graph.induced X ρ) ∧
    (∃ (F : ℕ → ℕ) (c : ℕ) (decideFO : Graph × GraphSentence → Bool),
       IsElementary F ∧
       ComputableInO decideFO (encPair encGraph encGraphSentence) encBool
         (fun x ↦ F (encGraphSentence x.2).length * ((encGraph x.1).length + 1) ^ c)
         (fun x ↦ F (encGraphSentence x.2).length * ((encGraph x.1).length + 1) ^ c) ∧
       decideFO (path6Graph, existsEdgeSentence) = true ∧
       decideFO (path6Graph, isCliqueSentence) = false) := by
  have hcard : Fintype.card {v // v ∈ path6Graph.vertices} = 6 :=
    (Fintype.card_congr path6GraphIso.toEquiv).trans (Fintype.card_fin 6)
  have hpw : path6Graph.induced.pathwidth ≤ 1 := path6Graph_pathwidth.le
  obtain ⟨m₀, X₀, hW⟩ :=
    _root_.SimpleGraph.hasPathwidthLe_iff.mp (_root_.SimpleGraph.pathwidth_le_iff.mp hpw)
  obtain ⟨hPD₀, hbags₀⟩ := _root_.SimpleGraph.isPathDecompositionOfWidthLe_iff.mp hW
  obtain ⟨ℓ, X, ρ, _, _, hN⟩ := exists_isNormalizedPathDecomp path6Graph.induced X₀ hPD₀
    fun j ↦ (hbags₀ j).2
  obtain ⟨F, c, decideFO, hF, hO, hspec, _⟩ := foModelChecking_pathwidth_elementary_formulaLength 1
  have hs0 (u w : {v // v ∈ path6Graph.vertices}) :
      (Fin.snoc (Fin.snoc Fin.elim0 u) w : Fin 2 → {v // v ∈ path6Graph.vertices}) 0 = u := by
    change (Fin.snoc (Fin.snoc Fin.elim0 u) w : Fin 2 → _) (Fin.castSucc (Fin.last 0)) = u
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hs1 (u w : {v // v ∈ path6Graph.vertices}) :
      (Fin.snoc (Fin.snoc Fin.elim0 u) w : Fin 2 → {v // v ∈ path6Graph.vertices}) 1 = w := by
    change (Fin.snoc (Fin.snoc Fin.elim0 u) w : Fin 2 → _) (Fin.last 1) = w
    rw [Fin.snoc_last]
  let v0 : {v // v ∈ path6Graph.vertices} := ⟨0, mem_path6Graph_of_lt (by omega)⟩
  let v1 : {v // v ∈ path6Graph.vertices} := ⟨1, mem_path6Graph_of_lt (by omega)⟩
  let v2 : {v // v ∈ path6Graph.vertices} := ⟨2, mem_path6Graph_of_lt (by omega)⟩
  have htrue : modelsSentence path6Graph.induced existsEdgeSentence.toSentence := by
    rw [GraphSentence.modelsSentence_toSentence_iff]
    simp only [existsEdgeSentence, GraphFormula.toBoundedFormula_imp,
      GraphFormula.toBoundedFormula_falsum, GraphFormula.toBoundedFormula_all,
      GraphFormula.toBoundedFormula_adj, models_imp, models_falsum, models_all, models_adj]
    intro hall
    have h01 := hall v0 v1
    rw [hs0, hs1] at h01
    have hadj : path6Graph.induced.Adj v0 v1 := by
      simp [Graph.induced_adj, Graph.toSimpleGraph_adj, path6Graph, v0, v1]
    exact h01 hadj
  have hfalse : ¬ modelsSentence path6Graph.induced isCliqueSentence.toSentence := by
    rw [GraphSentence.modelsSentence_toSentence_iff]
    simp only [isCliqueSentence, GraphFormula.toBoundedFormula_all,
      GraphFormula.toBoundedFormula_imp, GraphFormula.toBoundedFormula_equal,
      GraphFormula.toBoundedFormula_falsum, GraphFormula.toBoundedFormula_adj,
      models_all, models_imp, models_equal, models_falsum, models_adj]
    intro hall
    have h02 := hall v0 v2
    rw [hs0, hs1] at h02
    have hne : v0 ≠ v2 := fun h ↦ by have := congrArg Subtype.val h; simp [v0, v2] at this
    have hnot : ¬ path6Graph.induced.Adj v0 v2 := by
      simp [Graph.induced_adj, Graph.toSimpleGraph_adj, path6Graph, v0, v2]
    exact hnot (h02 hne)
  exact ⟨hcard, path6Graph_pathwidth,
    by rw [← GraphFormula.qrank_eq_quantifierRank]; rfl,
    by rw [← GraphFormula.qrank_eq_quantifierRank]; rfl,
    ⟨ℓ, X, ρ, hN⟩,
    ⟨F, c, decideFO, hF, hO, (hspec path6Graph existsEdgeSentence hpw).mpr htrue,
      Bool.eq_false_iff.mpr fun h ↦ hfalse ((hspec path6Graph isCliqueSentence hpw).mp h)⟩⟩

end Papers.arxiv_2210_09899

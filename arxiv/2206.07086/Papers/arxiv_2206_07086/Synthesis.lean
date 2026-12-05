module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Briggs, Pavel Panchekha, "Synthesizing
   Mathematical Identities with E-Graphs", arXiv:2206.07086, https://arxiv.org/abs/2206.07086.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07086.Defs
public import Papers.arxiv_2206_07086.EGraph

/-!
# `thefunc` Synthesis Cost Model and All-ENode Root Extraction

Formalizes the `thefunc`-based identity synthesis cost model and custom all-enode root extractor
of Ian Briggs and Pavel Panchekha, *Synthesizing Mathematical Identities with E-Graphs*
(`arXiv:2206.07086`, `main.tex`, §3.2):

- **Zero-cost `thefunc` synthesis cost model (`§3.2`, `main.tex:511-524, 550`)**: `CostModel` and
  `synthesisCostModel` (`thefuncCost = 0`, all other operators cost `1`), showing that `thefunc`
  is strictly cheaper than any unary or binary operator wrapper
  (`synthesisCostModel_unary_gt_thefunc`, `synthesisCostModel_binary_gt_thefunc`).
- **All-enode root extraction (`§3.2`, `main.tex:541-554`)**: `reconstructNode` and
  `extractAllRootENodes`, proved representation-faithful (`extractAllRootENodes_represents`) and
  semantically sound under domain-preserving saturation with `thefunc(a) ↔ body[x := a]`
  (`synthesis_extractAllRootENodes_sound`).
- **Concrete non-vacuity witness (`§3.2`, `main.tex:504-507`)**: `synthesis_tanSubSin_nonvacuity`
  instantiates `synthesis_extractAllRootENodes_sound` on `body = tan(x) - sin(x)` after a 1-step
  `thefuncDefForward` rewrite, extracting at least two distinct valid root expressions.
-/

public section

namespace Papers.arxiv_2206_07086

namespace EGraph

/-! ### `thefunc` Cost Model and All-ENode Root Extraction (§3.2) -/

/-- Additive AST cost model for e-graph extraction (`main.tex:511-524, 550`). -/
@[ext]
structure CostModel where
  /-- Cost of a constant node. -/
  constCost : ℕ
  /-- Cost of the variable `x`. -/
  varCost : ℕ
  /-- Cost of a `thefunc` node (`0` in the paper's synthesis extractor, `main.tex:523`). -/
  thefuncCost : ℕ
  /-- Cost of each unary operator node. -/
  unaryCost : UnaryOp → ℕ
  /-- Cost of each binary operator node. -/
  binaryCost : BinaryOp → ℕ

/-- The paper's synthesis cost model (`main.tex:522-523, 550`): `thefunc` has cost `0`,
while every other operator and leaf has unit cost `1`. -/
def synthesisCostModel : CostModel where
  constCost := 1
  varCost := 1
  thefuncCost := 0
  unaryCost := fun _ ↦ 1
  binaryCost := fun _ ↦ 1

/-- Total extraction cost of an expression under cost model `cm`. -/
def CostModel.exprCost (cm : CostModel) : Expr → ℕ
  | .const _ => cm.constCost
  | .var => cm.varCost
  | .thefunc arg => cm.thefuncCost + cm.exprCost arg
  | .unary op arg => cm.unaryCost op + cm.exprCost arg
  | .binary op l r => cm.binaryCost op + cm.exprCost l + cm.exprCost r

@[simp]
theorem synthesisCostModel_thefunc_cost (u : Expr) :
    synthesisCostModel.exprCost (.thefunc u) = synthesisCostModel.exprCost u := by
  rw [CostModel.exprCost, synthesisCostModel]
  simp

/-- Under `synthesisCostModel`, every non-`thefunc` expression has strictly positive cost, and
wrapping `u` in `thefunc` costs `0` extra (`main.tex:522-524, 550`). -/
theorem synthesisCostModel_unary_gt_thefunc (op : UnaryOp) (u : Expr) :
    synthesisCostModel.exprCost (.thefunc u) < synthesisCostModel.exprCost (.unary op u) := by
  rw [synthesisCostModel_thefunc_cost, CostModel.exprCost]
  have h1 : synthesisCostModel.unaryCost op = 1 := rfl
  omega

/-- Under `synthesisCostModel`, any binary expression containing `u` as either operand costs
strictly more than `thefunc(u)` (`main.tex:522-524`). -/
theorem synthesisCostModel_binary_gt_thefunc (op : BinaryOp) (l r : Expr) :
    synthesisCostModel.exprCost (.thefunc l) < synthesisCostModel.exprCost (.binary op l r) ∧
    synthesisCostModel.exprCost (.thefunc r) < synthesisCostModel.exprCost (.binary op l r) := by
  rw [synthesisCostModel_thefunc_cost, synthesisCostModel_thefunc_cost, CostModel.exprCost]
  have h1 : synthesisCostModel.binaryCost op = 1 := rfl
  constructor <;> omega

/-- Reconstruct an expression from a single e-node using a per-class best-extraction table
`best : Fin G.numClasses → Expr` (`main.tex:541-548`). -/
def reconstructNode {n : ℕ} (best : Fin n → Expr) : ENode n → Expr
  | .const r => .const r
  | .var => .var
  | .thefunc a => .thefunc (best a)
  | .unary op a => .unary op (best a)
  | .binary op l r => .binary op (best l) (best r)

/-- The paper's custom all-enode root extractor (`main.tex:541-548`): extracts one expression
for every e-node in the root e-class, using `best` to extract each argument e-class. -/
def extractAllRootENodes (G : EGraph) (root : Fin G.numClasses)
    (best : Fin G.numClasses → Expr) : List Expr :=
  (G.nodes.filter (fun p ↦ G.uf.rel root p.1)).map (fun p ↦ reconstructNode best p.2)

/-- Every expression returned by `extractAllRootENodes` is represented by `root` in `G`
(`main.tex:541-548`). -/
theorem extractAllRootENodes_represents {G : EGraph} {root : Fin G.numClasses}
    {best : Fin G.numClasses → Expr} (hbest : ∀ c, G.Represents c (best c))
    {e : Expr} (he : e ∈ G.extractAllRootENodes root best) :
    G.Represents root e := by
  rw [extractAllRootENodes, List.mem_map] at he
  rcases he with ⟨⟨c, nd⟩, hfilt, rfl⟩
  rw [List.mem_filter] at hfilt
  rcases hfilt with ⟨hmem, hrel⟩
  have heq : G.Equiv root c := (equiv_iff G root c).mpr hrel
  cases nd with
  | const r => exact .const hmem heq
  | var => exact .var hmem heq
  | thefunc a => exact .thefunc hmem heq (hbest a)
  | unary op a => exact .unary hmem heq (hbest a)
  | binary op l r => exact .binary hmem heq (hbest l) (hbest r)

/-- **End-to-End Synthesis & All-ENode Extraction Soundness (`§3.2`, `main.tex:499-554`)**:
given a `thefunc`-free compound expression `body` with `body.hasVar = true` defining
`f_body y := body.evalPartial (fun _ ↦ none) y`, saturate `thefunc(x)` using universally
domain-preserving rules `R` together with `thefunc(a) ↔ body[x := a]`. Then every expression
extracted by `extractAllRootENodes` from the root e-class is defined on `body.dom f_body`
and equals `f_body x` for all `x ∈ body.dom f_body`. -/
theorem synthesis_extractAllRootENodes_sound
    {body : Expr} (hfree : body.hasThefunc = false) (hvar : body.hasVar = true)
    {R : Set RewriteRule} (hR : ∀ r ∈ R, r.IsDomainPreserving)
    {G : EGraph}
    {emb : Fin (EGraph.empty.addExpr (.thefunc .var)).graph.numClasses → Fin G.numClasses}
    (hsat : SatRel (R ∪ {RewriteRule.thefuncDefForward body, RewriteRule.thefuncDefBackward body})
      (EGraph.empty.addExpr (.thefunc .var)).graph G emb)
    {best : Fin G.numClasses → Expr} (hbest : ∀ c, G.Represents c (best c))
    {e : Expr} (he : e ∈ G.extractAllRootENodes (emb (EGraph.empty.addExpr (.thefunc .var)).root)
      best) :
    let f_body : ℝ → Option ℝ := fun y ↦ body.evalPartial (fun _ ↦ none) y
    ∀ x ∈ body.dom f_body, e.evalPartial f_body x = f_body x := by
  intro f_body x hx
  have hR' : ∀ r ∈ R ∪ {RewriteRule.thefuncDefForward body, RewriteRule.thefuncDefBackward body},
      r.IsDomainPreservingFor f_body := by
    intro r hr
    rcases hr with hrR | hrDef
    · exact (hR r hrR).for_interp f_body
    · rcases hrDef with rfl | rfl
      · exact RewriteRule.thefuncDefForward_isDomainPreservingFor hfree
      · exact RewriteRule.thefuncDefBackward_isDomainPreservingFor hfree hvar
  have hx' : x ∈ (Expr.thefunc .var).dom f_body := by
    rw [Expr.mem_dom_iff] at hx ⊢
    rcases hx with ⟨v, hv⟩
    rw [Expr.evalPartial_eq_of_hasThefunc_eq_false hfree f_body (fun _ ↦ none) x] at hv
    exact ⟨v, by simpa only [Expr.evalPartial_thefunc, Expr.evalPartial_var,
      Option.bind_some] using hv⟩
  have hrep := extractAllRootENodes_represents hbest he
  have hsound := (saturation_domain_preservation hR' (.thefunc .var) hsat).2.2.1 e hrep x hx'
  simpa only [Expr.evalPartial_thefunc, Expr.evalPartial_var, Option.bind_some] using hsound

/-- Concrete joint-hypothesis non-vacuity witness for `synthesis_extractAllRootENodes_sound`
and `saturation_domain_preservation` (`main.tex:504-507`): starting from `thefunc(x)` with
`body = tan(x) - sin(x)`, a 1-step rewrite via `thefuncDefForward body` produces a saturated
e-graph and extraction table `best` whose `extractAllRootENodes` output contains at least two
distinct expressions (one `thefunc` call and one subtraction node) that both evaluate identically
to `f_body` on `body.dom f_body` (with `0 ∈ body.dom f_body` and `f_body 0 = some 0`). -/
theorem synthesis_tanSubSin_nonvacuity :
    let body : Expr := .binary .sub (.unary .tan .var) (.unary .sin .var)
    let f_body : ℝ → Option ℝ := fun y ↦ body.evalPartial (fun _ ↦ none) y
    body.hasThefunc = false ∧ body.hasVar = true ∧
    0 ∈ body.dom f_body ∧ f_body 0 = some 0 ∧
    ∃ (G : EGraph)
      (emb : Fin (EGraph.empty.addExpr (.thefunc .var)).graph.numClasses → Fin G.numClasses)
      (best : Fin G.numClasses → Expr),
      SatRel ((∅ : Set RewriteRule) ∪
          {RewriteRule.thefuncDefForward body, RewriteRule.thefuncDefBackward body})
        (EGraph.empty.addExpr (.thefunc .var)).graph G emb ∧
      (∀ c, G.Represents c (best c)) ∧
      (∃ e₁ ∈ G.extractAllRootENodes (emb (EGraph.empty.addExpr (.thefunc .var)).root) best,
        ∃ e₂ ∈ G.extractAllRootENodes (emb (EGraph.empty.addExpr (.thefunc .var)).root) best,
          e₁ ≠ e₂) ∧
      ∀ e ∈ G.extractAllRootENodes (emb (EGraph.empty.addExpr (.thefunc .var)).root) best,
        ∀ x ∈ body.dom f_body, e.evalPartial f_body x = f_body x := by
  intro body f_body
  have hfree : body.hasThefunc = false := by simp [body]
  have hvar : body.hasVar = true := by simp [body]
  have hf0 : f_body 0 = some 0 := by
    change (Expr.binary .sub (.unary .tan .var) (.unary .sin .var)).evalPartial
      (fun _ ↦ none) 0 = some 0
    simp only [Expr.evalPartial_binary, Expr.evalPartial_unary, Expr.evalPartial_var,
      Option.bind_some, UnaryOp.evalPartial_sin, Real.sin_zero]
    have htan0 : UnaryOp.tan.evalPartial 0 = some 0 := by
      rw [UnaryOp.evalPartial_tan_eq_some_iff]
      exact ⟨by simp, Real.tan_zero⟩
    rw [htan0, Option.bind_some, BinaryOp.evalPartial_sub]
    simp
  have hdom0 : 0 ∈ body.dom f_body := by
    rw [Expr.mem_dom_iff, Expr.evalPartial_eq_of_hasThefunc_eq_false hfree f_body (fun _ ↦ none) 0]
    exact ⟨0, hf0⟩
  let ext₀ := EGraph.empty.addExpr (.thefunc .var)
  have hrep₀ : ext₀.graph.Represents ext₀.root (.thefunc .var) :=
    represents_addExpr EGraph.empty (.thefunc .var)
  cases hrep₀ with
  | @thefunc _ c₀ a₀ _ hmem₀ heq₀ _ =>
      let r : RewriteRule :=
        ⟨.thefunc (.pvar 0), .binary .sub (.unary .tan (.pvar 0)) (.unary .sin (.pvar 0))⟩
      have hr_eq : r = RewriteRule.thefuncDefForward body := by
        ext <;> simp [r, body]
      have hmatch : ext₀.graph.Matches ext₀.root r.lhs (fun _ ↦ a₀) :=
        .thefunc hmem₀ heq₀ (.pvar (equiv_refl ext₀.graph a₀))
      let ext₁ := ext₀.graph.applyRule r ext₀.root (fun _ ↦ a₀)
      have hsat : SatRel ((∅ : Set RewriteRule) ∪
          {RewriteRule.thefuncDefForward body, RewriteRule.thefuncDefBackward body})
          ext₀.graph ext₁.graph ext₁.embed := by
        have hr_mem : r ∈ (∅ : Set RewriteRule) ∪
            {RewriteRule.thefuncDefForward body, RewriteRule.thefuncDefBackward body} :=
          Or.inr (Or.inl hr_eq)
        have hstep := SatRel.step (R := (∅ : Set RewriteRule) ∪
            {RewriteRule.thefuncDefForward body, RewriteRule.thefuncDefBackward body})
          (G₀ := ext₀.graph) SatRel.refl hr_mem hmatch
        simpa only [Function.comp_id] using hstep
      rcases hsat.exists_best with ⟨best, hbest⟩
      have hmem_tf : (ext₁.embed c₀, (ENode.thefunc a₀).map ext₁.embed) ∈ ext₁.graph.nodes :=
        hsat.extPreserves.mem_nodes hmem₀
      have heq_tf : ext₁.graph.Equiv (ext₁.embed ext₀.root) (ext₁.embed c₀) :=
        hsat.extPreserves.equiv heq₀
      have hin₁ : reconstructNode best ((ENode.thefunc a₀).map ext₁.embed) ∈
          ext₁.graph.extractAllRootENodes (ext₁.embed ext₀.root) best := by
        rw [extractAllRootENodes, List.mem_map]
        exact ⟨(ext₁.embed c₀, (ENode.thefunc a₀).map ext₁.embed),
          List.mem_filter.mpr ⟨hmem_tf, (equiv_iff _ _ _).mp heq_tf⟩, rfl⟩
      rcases applyRule_binary_mem_nodes ext₀.graph (.thefunc (.pvar 0)) .sub
          (.unary .tan (.pvar 0)) (.unary .sin (.pvar 0)) ext₀.root (fun _ ↦ a₀) with
        ⟨l₁, r₁, hmem_bin⟩
      have heq_bin : ext₁.graph.Equiv (ext₁.embed ext₀.root) ext₁.root :=
        applyRule_equiv_root ext₀.graph r ext₀.root (fun _ ↦ a₀)
      have hin₂ : reconstructNode best (ENode.binary .sub l₁ r₁) ∈
          ext₁.graph.extractAllRootENodes (ext₁.embed ext₀.root) best := by
        rw [extractAllRootENodes, List.mem_map]
        exact ⟨(ext₁.root, ENode.binary .sub l₁ r₁),
          List.mem_filter.mpr ⟨hmem_bin, (equiv_iff _ _ _).mp heq_bin⟩, rfl⟩
      have hne : reconstructNode best ((ENode.thefunc a₀).map ext₁.embed) ≠
          reconstructNode best (ENode.binary .sub l₁ r₁) := by
        simp [reconstructNode]
      have hR_empty : ∀ r' ∈ (∅ : Set RewriteRule), r'.IsDomainPreserving :=
        fun _ h ↦ False.elim h
      exact ⟨hfree, hvar, hdom0, hf0, ext₁.graph, ext₁.embed, best, hsat, hbest,
        ⟨_, hin₁, _, hin₂, hne⟩,
        fun e he ↦ synthesis_extractAllRootENodes_sound hfree hvar hR_empty hsat hbest he⟩

end EGraph

end Papers.arxiv_2206_07086

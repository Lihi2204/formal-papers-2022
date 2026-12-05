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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2206_07086.Defs
public import Papers.arxiv_2206_07086.EGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abstract-`thefunc` Deduplication, Composition, and Definitional Identities

Formalizes the Phase-1 deduplication soundness, syntactic identity composition examples, and
definitional-identity criteria of Ian Briggs and Pavel Panchekha,
*Synthesizing Mathematical Identities with E-Graphs* (`arXiv:2206.07086`,
`main.tex`, §§4–5):

- **Phase-1 abstract-`thefunc` deduplication (`§4`, `main.tex:568-604`)**: inserting all
  candidate identities into a secondary e-graph and saturating under universally
  domain-preserving rules (withholding `thefunc(x) = f(x)`) only merges candidates that are
  equal for *every* possible interpretation `g : ℝ → Option ℝ` on the common domain
  (`abstract_dedup_sound`). Any candidate merged with `thefunc(x)` is a universal tautology
  (`abstract_dedup_tautology`), while non-tautologies such as `|thefunc(x)|` remain distinct
  (`abs_thefunc_not_universallyEquiv`).
- **Identity composition examples (`§4`, `main.tex:605-635`; `§5`, `main.tex:737-743`)**:
  `thefunc(x + 2π)` composed with itself equals `thefunc(x + 4π)` while being non-equivalent
  for arbitrary `g`; and `-thefunc(-x)` composed with itself reduces universally to the
  trivial identity `thefunc(x)`.
- **Definitional identities (`§5`, `main.tex:753-803`)**: formalizes the duality between
  universal tautologies and definitional identities, proves soundness of both detection
  criteria (RHS universal equivalence to a `thefunc`-free expression and equation-solving
  via `thefunc(x) - e = 0` or `thefunc(x) / e = 1`), verifies both paper examples
  (`1 + cos x` and `sin x / 2`, including proving that Method 1 cannot detect `sin x - f(x)`),
  and establishes strict separation from useful identities (`-f(-x)` and `|f(x)|`).
-/

public section

namespace Papers.arxiv_2206_07086

/-! ### Phase-1 Abstract-`thefunc` Deduplication (§4) -/

/-- Common domain of definition of a list of candidate expressions under interpretation `g`. -/
def commonDom (cands : List Expr) (g : ℝ → Option ℝ) : Set ℝ :=
  {x : ℝ | ∀ e ∈ cands, x ∈ e.dom g}

theorem mem_commonDom_iff {cands : List Expr} {g : ℝ → Option ℝ} {x : ℝ} :
    x ∈ commonDom cands g ↔ ∀ e ∈ cands, x ∈ e.dom g :=
  Iff.rfl

/-- Two expressions are universally equivalent if they evaluate identically at every real input
`x` under every possible partial interpretation `g` of `thefunc` (`main.tex:580-599`). -/
def UniversallyEquiv (e₁ e₂ : Expr) : Prop :=
  ∀ (g : ℝ → Option ℝ) (x : ℝ), e₁.evalPartial g x = e₂.evalPartial g x

/-- Two expressions are universally equivalent on the common domain of a candidate list `cands`
(`main.tex:587-604`). -/
def UniversallyEquivOnCommonDom (cands : List Expr) (e₁ e₂ : Expr) : Prop :=
  ∀ (g : ℝ → Option ℝ) (x : ℝ), x ∈ commonDom cands g → e₁.evalPartial g x = e₂.evalPartial g x

theorem universallyEquiv_iff (e₁ e₂ : Expr) :
    UniversallyEquiv e₁ e₂ ↔
      ∀ (g : ℝ → Option ℝ) (x : ℝ), e₁.evalPartial g x = e₂.evalPartial g x :=
  Iff.rfl

theorem universallyEquivOnCommonDom_iff (cands : List Expr) (e₁ e₂ : Expr) :
    UniversallyEquivOnCommonDom cands e₁ e₂ ↔
      ∀ (g : ℝ → Option ℝ) (x : ℝ), x ∈ commonDom cands g →
        e₁.evalPartial g x = e₂.evalPartial g x :=
  Iff.rfl

/-- **Soundness of Phase-1 Abstract-`thefunc` Deduplication (`§4`, `main.tex:587-604`)**:
insert all candidate identities `cands` into a fresh secondary e-graph and saturate using ONLY
universally domain-preserving rules `R` (withholding the rule `thefunc(x) = f(x)`). Then any
two candidates whose e-classes are merged in the saturated e-graph are equal for *every*
possible function `g : ℝ → Option ℝ` at every point of `commonDom cands g`. -/
theorem abstract_dedup_sound
    {R : Set RewriteRule} (hR : ∀ r ∈ R, r.IsDomainPreserving)
    (cands : List Expr)
    {G : EGraph}
    {emb : Fin (EGraph.empty.addExprList cands).graph.numClasses → Fin G.numClasses}
    (hsat : EGraph.SatRel R (EGraph.empty.addExprList cands).graph G emb)
    {i j : ℕ} (hi : i < cands.length) (hj : j < cands.length)
    (heq : G.Equiv
      (emb ((EGraph.empty.addExprList cands).roots[i]'(by
        rw [EGraph.addExprList_length]; exact hi)))
      (emb ((EGraph.empty.addExprList cands).roots[j]'(by
        rw [EGraph.addExprList_length]; exact hj)))) :
    UniversallyEquivOnCommonDom cands (cands[i]'hi) (cands[j]'hj) := by
  intro g x hx
  have hdom : ∀ e ∈ cands, commonDom cands g ⊆ e.dom g :=
    fun e he y hy ↦ hy e he
  rcases (EGraph.isSemanticModel_empty g (commonDom cands g)).addExprList hdom with
    ⟨val₀, hmod₀, _⟩
  have hRg : ∀ r ∈ R, r.IsDomainPreservingFor g := fun r hr ↦ (hR r hr).for_interp g
  rcases hsat.isSemanticModel hRg hmod₀ with ⟨val, hmod, _⟩
  have hrepi : G.Represents
      (emb ((EGraph.empty.addExprList cands).roots[i]'(by
        rw [EGraph.addExprList_length]; exact hi)))
      (cands[i]'hi) :=
    hsat.extPreserves.represents (EGraph.addExprList_represents EGraph.empty cands i hi)
  have hrepj : G.Represents
      (emb ((EGraph.empty.addExprList cands).roots[j]'(by
        rw [EGraph.addExprList_length]; exact hj)))
      (cands[j]'hj) :=
    hsat.extPreserves.represents (EGraph.addExprList_represents EGraph.empty cands j hj)
  rw [hmod.evalPartial_of_represents hrepi hx, hmod.evalPartial_of_represents hrepj hx,
    ((EGraph.isSemanticModel_iff _ _ _ _).mp hmod).1 _ _ heq x hx]

/-- **Tautology Elimination Corollary (`§4`, `main.tex:580-603`)**: if `cands[i] = thefunc(x)`
is merged with `cands[j]` in the abstract-`thefunc` secondary e-graph, then `cands[j]` holds
identically for every function `g` on `commonDom cands g` (it carries no function-specific
information). -/
theorem abstract_dedup_tautology
    {R : Set RewriteRule} (hR : ∀ r ∈ R, r.IsDomainPreserving)
    (cands : List Expr)
    {G : EGraph}
    {emb : Fin (EGraph.empty.addExprList cands).graph.numClasses → Fin G.numClasses}
    (hsat : EGraph.SatRel R (EGraph.empty.addExprList cands).graph G emb)
    {i j : ℕ} (hi : i < cands.length) (hj : j < cands.length)
    (htriv : cands[i]'hi = .thefunc .var)
    (heq : G.Equiv
      (emb ((EGraph.empty.addExprList cands).roots[i]'(by
        rw [EGraph.addExprList_length]; exact hi)))
      (emb ((EGraph.empty.addExprList cands).roots[j]'(by
        rw [EGraph.addExprList_length]; exact hj)))) :
    ∀ (g : ℝ → Option ℝ) (x : ℝ), x ∈ commonDom cands g →
      (cands[j]'hj).evalPartial g x = g x := by
  intro g x hx
  have h := abstract_dedup_sound hR cands hsat hi hj heq g x hx
  rw [htriv, Expr.evalPartial_thefunc, Expr.evalPartial_var, Option.bind_some] at h
  exact h.symm

/-- **Semantic Preservation of Representative Deduplication (`§4`, `main.tex:599-604`)**: if
`kept ⊆ cands` retains at least one representative from every equivalence class of `G` among
`cands`, then a function `g` satisfies all identities in `cands` on `commonDom cands g` if and
only if it satisfies all identities in `kept` on `commonDom cands g`. -/
theorem abstract_dedup_preserves_satisfied_set
    {R : Set RewriteRule} (hR : ∀ r ∈ R, r.IsDomainPreserving)
    (cands : List Expr)
    {G : EGraph}
    {emb : Fin (EGraph.empty.addExprList cands).graph.numClasses → Fin G.numClasses}
    (hsat : EGraph.SatRel R (EGraph.empty.addExprList cands).graph G emb)
    (kept : Set ℕ)
    (hkept_sub : ∀ k ∈ kept, k < cands.length)
    (hrep : ∀ i (hi : i < cands.length), ∃ j ∈ kept,
      ∃ (hj : j < cands.length), G.Equiv
        (emb ((EGraph.empty.addExprList cands).roots[i]'(by
          rw [EGraph.addExprList_length]; exact hi)))
        (emb ((EGraph.empty.addExprList cands).roots[j]'(by
          rw [EGraph.addExprList_length]; exact hj))))
    (g : ℝ → Option ℝ) :
    (∀ i (hi : i < cands.length), ∀ x ∈ commonDom cands g, (cands[i]'hi).evalPartial g x = g x) ↔
    (∀ j (hj : j ∈ kept), ∀ x ∈ commonDom cands g,
      (cands[j]'(hkept_sub j hj)).evalPartial g x = g x) := by
  constructor
  · intro hall j hj x hx
    exact hall j (hkept_sub j hj) x hx
  · intro hkept i hi x hx
    rcases hrep i hi with ⟨j, hj_mem, hj_lt, heqv⟩
    have heval := abstract_dedup_sound hR cands hsat hi hj_lt heqv g x hx
    rw [heval]
    exact hkept j hj_mem x hx

/-- Concrete joint-hypothesis non-vacuity witness for `abstract_dedup_tautology` and
`abstract_dedup_preserves_satisfied_set` (`§4`, `main.tex:571-604`): inserting
`[thefunc(x), 0 + thefunc(x)]` into the secondary e-graph and applying the single universally
domain-preserving rule `0 + a ⇝ a` merges both candidates by congruence closure, witnesses that
`0 + thefunc(x)` is a universal tautology on `commonDom`, and shows that retaining `kept = {0}`
preserves the exact satisfied function set. -/
theorem abstract_dedup_nonvacuity :
    let cands : List Expr := [.thefunc .var, .binary .add (.const 0) (.thefunc .var)]
    let r : RewriteRule := ⟨.binary .add (.const 0) (.pvar 0), .pvar 0⟩
    r.IsDomainPreserving ∧
    ∃ (G : EGraph)
      (emb : Fin (EGraph.empty.addExprList cands).graph.numClasses → Fin G.numClasses),
      EGraph.SatRel {r} (EGraph.empty.addExprList cands).graph G emb ∧
      G.Equiv
        (emb ((EGraph.empty.addExprList cands).roots[0]'(by
          rw [EGraph.addExprList_length]; decide)))
        (emb ((EGraph.empty.addExprList cands).roots[1]'(by
          rw [EGraph.addExprList_length]; decide))) ∧
      (∀ (g : ℝ → Option ℝ) (x : ℝ), x ∈ commonDom cands g →
        (cands[1]'(by decide)).evalPartial g x = g x) ∧
      (∀ g : ℝ → Option ℝ,
        (∀ i (hi : i < cands.length), ∀ x ∈ commonDom cands g,
          (cands[i]'hi).evalPartial g x = g x) ↔
        (∀ x ∈ commonDom cands g, (cands[0]'(by decide)).evalPartial g x = g x)) := by
  intro cands r
  have hr : r.IsDomainPreserving := by
    rw [RewriteRule.isDomainPreserving_iff]
    intro f
    rw [RewriteRule.isDomainPreservingFor_iff]
    intro x ρ v hlhs
    simp only [r, Pat.evalPartial_binary, Pat.evalPartial_const, Pat.evalPartial_pvar,
      Option.bind_some, Option.bind_eq_some_iff, BinaryOp.evalPartial_add,
      Option.some.injEq] at hlhs ⊢
    rcases hlhs with ⟨a, ha, hv⟩
    rw [ha, ← hv, zero_add]
  have hR : ∀ r' ∈ ({r} : Set RewriteRule), r'.IsDomainPreserving := by
    rintro _ rfl; exact hr
  let ext₀ := EGraph.empty.addExprList cands
  let root₀ : Fin ext₀.graph.numClasses :=
    ext₀.roots[0]'(by rw [EGraph.addExprList_length]; decide)
  let root₁ : Fin ext₀.graph.numClasses :=
    ext₀.roots[1]'(by rw [EGraph.addExprList_length]; decide)
  have hrep₀ : ext₀.graph.Represents root₀ (.thefunc .var) :=
    EGraph.addExprList_represents EGraph.empty cands 0 (by decide)
  have hrep₁ : ext₀.graph.Represents root₁ (.binary .add (.const 0) (.thefunc .var)) :=
    EGraph.addExprList_represents EGraph.empty cands 1 (by decide)
  rcases hrep₁ with _ | _ | _ | _ | ⟨hbin, heq₁, hrep_zero, hrep_tf⟩
  rename_i c₁ l₁ r₁
  rcases hrep_zero with ⟨hzero, heq_zero⟩ | _ | _ | _ | _
  have hmatch : ext₀.graph.Matches root₁ r.lhs (fun _ ↦ r₁) :=
    .binary hbin heq₁ (.const hzero heq_zero) (.pvar (EGraph.equiv_refl ext₀.graph r₁))
  let ext₁ := ext₀.graph.applyRule r root₁ (fun _ ↦ r₁)
  have hsat : EGraph.SatRel {r} ext₀.graph ext₁.graph ext₁.embed := by
    have hstep := EGraph.SatRel.step (R := ({r} : Set RewriteRule)) (G₀ := ext₀.graph)
      EGraph.SatRel.refl rfl hmatch
    simpa only [Function.comp_id] using hstep
  have heq_rule : ext₁.graph.Equiv (ext₁.embed root₁) (ext₁.embed r₁) :=
    EGraph.applyRule_pvar_equiv ext₀.graph (.binary .add (.const 0) (.pvar 0)) 0 root₁ (fun _ ↦ r₁)
  have hcong : ext₁.graph.IsCongruent :=
    EGraph.isCongruent_applyRule ext₀.graph r root₁ (fun _ ↦ r₁)
  have heq_tf : ext₁.graph.Equiv (ext₁.embed root₀) (ext₁.embed r₁) :=
    hcong.equiv_of_represents (hsat.extPreserves.represents hrep₀)
      (hsat.extPreserves.represents hrep_tf)
  have heq₀₁ : ext₁.graph.Equiv (ext₁.embed root₀) (ext₁.embed root₁) :=
    heq_tf.trans heq_rule.symm
  have htaut := abstract_dedup_tautology hR cands hsat (i := 0) (j := 1)
    (by decide) (by decide) rfl heq₀₁
  refine ⟨hr, ext₁.graph, ext₁.embed, hsat, heq₀₁, htaut, fun g ↦ ?_⟩
  have hkept_sub : ∀ k ∈ ({0} : Set ℕ), k < cands.length := by
    rintro k rfl; decide
  have hrep_kept : ∀ i (hi : i < cands.length), ∃ j ∈ ({0} : Set ℕ),
      ∃ (hj : j < cands.length), ext₁.graph.Equiv
        (ext₁.embed (ext₀.roots[i]'(by rw [EGraph.addExprList_length]; exact hi)))
        (ext₁.embed (ext₀.roots[j]'(by rw [EGraph.addExprList_length]; exact hj))) := by
    intro i hi
    have hi2 : i = 0 ∨ i = 1 := by
      have : i < 2 := hi
      omega
    rcases hi2 with rfl | rfl
    · exact ⟨0, rfl, by decide, EGraph.equiv_refl ext₁.graph _⟩
    · exact ⟨0, rfl, by decide, heq₀₁.symm⟩
  have hiff := abstract_dedup_preserves_satisfied_set hR cands hsat {0} hkept_sub hrep_kept g
  rw [hiff]
  constructor
  · intro h x hx; exact h 0 rfl x hx
  · rintro h j rfl x hx; exact h x hx

/-! ### Concrete Tautology, Non-Tautology, and Composition Examples (§4–§5) -/

/-- `0 + thefunc(x)` is universally equivalent to `thefunc(x)` (`main.tex:571-584`). -/
theorem zero_add_thefunc_universallyEquiv :
    UniversallyEquiv (.binary .add (.const 0) (.thefunc .var)) (.thefunc .var) := by
  rw [universallyEquiv_iff]
  intro g x
  simp only [Expr.evalPartial_binary, Expr.evalPartial_const, Expr.evalPartial_thefunc,
    Expr.evalPartial_var, Option.bind_some]
  cases g x with
  | none => rfl
  | some v =>
      simp only [Option.bind_some, BinaryOp.evalPartial_add, zero_add]

/-- `|thefunc(x)|` is NOT universally equivalent to `thefunc(x)` (`main.tex:575-584`):
witnessed by the constant function `g _ = some (-1)` at `x = 0`. -/
theorem abs_thefunc_not_universallyEquiv :
    ¬ UniversallyEquiv (.unary .abs (.thefunc .var)) (.thefunc .var) := by
  intro h
  have h0 := h (fun _ ↦ some (-1)) 0
  simp only [Expr.evalPartial_unary, Expr.evalPartial_thefunc, Expr.evalPartial_var,
    Option.bind_some, UnaryOp.evalPartial_abs, abs_neg, abs_one, Option.some.injEq] at h0
  linarith

/-- For a real-valued function `f : ℝ → ℝ`, satisfying `f(x) = |f(x)|` characterizes
uniform nonnegativity `0 ≤ f(x)` (`main.tex:576-578`). -/
theorem abs_identity_iff_nonneg (f : ℝ → ℝ) :
    (∀ x : ℝ, (Expr.unary .abs (.thefunc .var)).evalPartial (fun y ↦ some (f y)) x =
      some (f x)) ↔ ∀ x : ℝ, 0 ≤ f x := by
  constructor
  · intro h x
    have hx := h x
    simp only [Expr.evalPartial_unary, Expr.evalPartial_thefunc, Expr.evalPartial_var,
      Option.bind_some, UnaryOp.evalPartial_abs, Option.some.injEq] at hx
    rw [← hx]
    exact abs_nonneg _
  · intro h x
    simp only [Expr.evalPartial_unary, Expr.evalPartial_thefunc, Expr.evalPartial_var,
      Option.bind_some, UnaryOp.evalPartial_abs, abs_of_nonneg (h x)]

/-- The period-`2π` candidate expression `thefunc(x + 2π)` (`main.tex:608`). -/
noncomputable def exprShiftTwoPi : Expr :=
  .thefunc (.binary .add .var (.const (2 * Real.pi)))

/-- The period-`4π` candidate expression `thefunc(x + 4π)` (`main.tex:608`). -/
noncomputable def exprShiftFourPi : Expr :=
  .thefunc (.binary .add .var (.const (4 * Real.pi)))

@[simp]
theorem evalPartial_exprShiftTwoPi (g : ℝ → Option ℝ) (x : ℝ) :
    exprShiftTwoPi.evalPartial g x = g (x + 2 * Real.pi) := by
  simp [exprShiftTwoPi]

@[simp]
theorem evalPartial_exprShiftFourPi (g : ℝ → Option ℝ) (x : ℝ) :
    exprShiftFourPi.evalPartial g x = g (x + 4 * Real.pi) := by
  simp [exprShiftFourPi]

/-- `thefunc(x + 2π)` and `thefunc(x + 4π)` are NOT equivalent for arbitrary functions `g`
(`main.tex:610-611`), yet composing `thefunc(x + 2π)` with itself is universally equivalent
to `thefunc(x + 4π)` (`main.tex:612-613, 628`). -/
theorem shiftTwoPi_compose_and_separate :
    ¬ UniversallyEquiv exprShiftTwoPi exprShiftFourPi ∧
    UniversallyEquiv (exprShiftTwoPi.composeThefunc exprShiftTwoPi) exprShiftFourPi := by
  constructor
  · intro h
    have h0 := h (fun y ↦ some y) 0
    simp only [exprShiftTwoPi, exprShiftFourPi, Expr.evalPartial_thefunc,
      Expr.evalPartial_binary, Expr.evalPartial_var, Expr.evalPartial_const, Option.bind_some,
      BinaryOp.evalPartial_add, Option.some.injEq] at h0
    linarith [Real.pi_pos]
  · rw [universallyEquiv_iff]
    intro g x
    simp only [exprShiftTwoPi, exprShiftFourPi, Expr.composeThefunc_thefunc,
      Expr.composeThefunc_binary, Expr.composeThefunc_var, Expr.composeThefunc_const,
      Expr.substVar_thefunc, Expr.substVar_binary, Expr.substVar_var, Expr.substVar_const,
      Expr.evalPartial_thefunc, Expr.evalPartial_binary, Expr.evalPartial_var,
      Expr.evalPartial_const, Option.bind_some, BinaryOp.evalPartial_add]
    congr 1
    ring

/-- The oddness candidate expression `-thefunc(-x)` (`main.tex:507, 740`). -/
def exprOdd : Expr :=
  .unary .neg (.thefunc (.unary .neg .var))

/-- Composing the oddness identity `I = [f(x) = -f(-x)]` with itself simplifies universally
to the trivial identity `[f(x) = f(x)]` (`§5`, `main.tex:740-743`). -/
theorem odd_compose_self_universallyEquiv_trivial :
    UniversallyEquiv (exprOdd.composeThefunc exprOdd) (.thefunc .var) := by
  rw [universallyEquiv_iff]
  intro g x
  simp only [exprOdd, Expr.composeThefunc_unary, Expr.composeThefunc_thefunc,
    Expr.composeThefunc_var, Expr.substVar_unary, Expr.substVar_thefunc, Expr.substVar_var,
    Expr.evalPartial_unary, Expr.evalPartial_thefunc, Expr.evalPartial_var,
    Option.bind_some, UnaryOp.evalPartial_neg, neg_neg]
  cases g x with
  | none => rfl
  | some v =>
      simp only [Option.bind_some, neg_neg]

/-! ### Definitional Identities and Detection Criteria (§5) -/

/-- A candidate identity `e` is *definitional* for a real-valued function `f : ℝ → ℝ` on
domain `D` (`§5`, `main.tex:766-767`) if `f` satisfies `e` on `D` and *every* real-valued
function `g : ℝ → ℝ` satisfying `e` on `D` must agree with `f` on `D`. -/
def IsDefinitionalOn (e : Expr) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  (∀ x ∈ D, e.evalPartial (fun y ↦ some (f y)) x = some (f x)) ∧
  (∀ g : ℝ → ℝ,
    (∀ x ∈ D, e.evalPartial (fun y ↦ some (g y)) x = some (g x)) →
    ∀ x ∈ D, g x = f x)

theorem isDefinitionalOn_iff (e : Expr) (f : ℝ → ℝ) (D : Set ℝ) :
    IsDefinitionalOn e f D ↔
      (∀ x ∈ D, e.evalPartial (fun y ↦ some (f y)) x = some (f x)) ∧
      (∀ g : ℝ → ℝ,
        (∀ x ∈ D, e.evalPartial (fun y ↦ some (g y)) x = some (g x)) →
        ∀ x ∈ D, g x = f x) :=
  Iff.rfl

/-- **Definitional-Identity Detection Method 1 (`§5`, `main.tex:768-775`)**: if `e` is
equivalent (for all total `g : ℝ → ℝ`) on `D` to a `thefunc`-free expression `e'` whose value
equals `f` on `D`, then `e` is definitional for `f` on `D`. -/
theorem isDefinitionalOn_of_equiv_thefuncFree {e e' : Expr} {f : ℝ → ℝ} {D : Set ℝ}
    (hfree : e'.hasThefunc = false)
    (hequiv : ∀ (g : ℝ → ℝ) (x : ℝ), x ∈ D →
      e.evalPartial (fun y ↦ some (g y)) x = e'.evalPartial (fun y ↦ some (g y)) x)
    (hf : ∀ x ∈ D, e'.evalPartial (fun _ ↦ none) x = some (f x)) :
    IsDefinitionalOn e f D := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hequiv f x hx,
      Expr.evalPartial_eq_of_hasThefunc_eq_false hfree (fun y ↦ some (f y)) (fun _ ↦ none) x,
      hf x hx]
  · intro g hg x hx
    have h1 := hg x hx
    rw [hequiv g x hx,
      Expr.evalPartial_eq_of_hasThefunc_eq_false hfree (fun y ↦ some (g y)) (fun _ ↦ none) x,
      hf x hx] at h1
    exact (Option.some.inj h1).symm

/-- **Definitional-Identity Detection Method 2a (Additive Equation Solving, `§5`,
`main.tex:789-793`)**: if `f` satisfies `e` on `D` and adding the equation
`thefunc(x) - e = 0` forces `thefunc(x)` to equal a `thefunc`-free expression `e'` evaluating
to `f` on `D`, then `e` is definitional for `f` on `D`. -/
theorem isDefinitionalOn_of_sub_eq_zero_entails {e e' : Expr} {f : ℝ → ℝ} {D : Set ℝ}
    (hfree : e'.hasThefunc = false)
    (hf_sat : ∀ x ∈ D, e.evalPartial (fun y ↦ some (f y)) x = some (f x))
    (hf_val : ∀ x ∈ D, e'.evalPartial (fun _ ↦ none) x = some (f x))
    (hentails : ∀ (g : ℝ → ℝ) (x : ℝ), x ∈ D →
      (Expr.binary .sub (.thefunc .var) e).evalPartial (fun y ↦ some (g y)) x = some 0 →
      some (g x) = e'.evalPartial (fun y ↦ some (g y)) x) :
    IsDefinitionalOn e f D := by
  refine ⟨hf_sat, ?_⟩
  intro g hg x hx
  have hsub : (Expr.binary .sub (.thefunc .var) e).evalPartial (fun y ↦ some (g y)) x = some 0 := by
    simp only [Expr.evalPartial_binary, Expr.evalPartial_thefunc, Expr.evalPartial_var,
      Option.bind_some, hg x hx, BinaryOp.evalPartial_sub, sub_self]
  have hsol := hentails g x hx hsub
  rw [Expr.evalPartial_eq_of_hasThefunc_eq_false hfree (fun y ↦ some (g y)) (fun _ ↦ none) x,
    hf_val x hx] at hsol
  exact Option.some.inj hsol

/-- **Definitional-Identity Detection Method 2b (Multiplicative Equation Solving, `§5`,
`main.tex:798`)**: if `f` satisfies `e` on `D`, `g(x) ≠ 0` whenever `g` satisfies `e` on `D`,
and adding `thefunc(x) / e = 1` forces `thefunc(x)` to equal a `thefunc`-free expression `e'`
evaluating to `f` on `D`, then `e` is definitional for `f` on `D`. -/
theorem isDefinitionalOn_of_div_eq_one_entails {e e' : Expr} {f : ℝ → ℝ} {D : Set ℝ}
    (hfree : e'.hasThefunc = false)
    (hf_sat : ∀ x ∈ D, e.evalPartial (fun y ↦ some (f y)) x = some (f x))
    (hf_val : ∀ x ∈ D, e'.evalPartial (fun _ ↦ none) x = some (f x))
    (hne : ∀ (g : ℝ → ℝ), (∀ x ∈ D, e.evalPartial (fun y ↦ some (g y)) x = some (g x)) →
      ∀ x ∈ D, g x ≠ 0)
    (hentails : ∀ (g : ℝ → ℝ) (x : ℝ), x ∈ D →
      (Expr.binary .div (.thefunc .var) e).evalPartial (fun y ↦ some (g y)) x = some 1 →
      some (g x) = e'.evalPartial (fun y ↦ some (g y)) x) :
    IsDefinitionalOn e f D := by
  refine ⟨hf_sat, ?_⟩
  intro g hg x hx
  have hgx0 : g x ≠ 0 := hne g hg x hx
  have hdiv : (Expr.binary .div (.thefunc .var) e).evalPartial (fun y ↦ some (g y)) x = some 1 := by
    simp only [Expr.evalPartial_binary, Expr.evalPartial_thefunc, Expr.evalPartial_var,
      Option.bind_some, hg x hx]
    rw [BinaryOp.evalPartial_div_of_ne_zero hgx0, div_self hgx0]
  have hsol := hentails g x hx hdiv
  rw [Expr.evalPartial_eq_of_hasThefunc_eq_false hfree (fun y ↦ some (g y)) (fun _ ↦ none) x,
    hf_val x hx] at hsol
  exact Option.some.inj hsol

/-- Paper §5 Example 1 (`main.tex:755-760`): for `f(x) = 1 + cos(x)`, the generated identity
`e = (1 - thefunc(x)) - (-thefunc(x) - cos(x))` reduces for every `g : ℝ → ℝ` to the
`thefunc`-free expression `1 + cos(x)` and is therefore definitional via Method 1. -/
theorem one_add_cos_definitional :
    let e : Expr :=
      .binary .sub
        (.binary .sub (.const 1) (.thefunc .var))
        (.binary .sub (.unary .neg (.thefunc .var)) (.unary .cos .var))
    IsDefinitionalOn e (fun x ↦ 1 + Real.cos x) Set.univ := by
  intro e
  let e' : Expr := .binary .add (.const 1) (.unary .cos .var)
  apply isDefinitionalOn_of_equiv_thefuncFree (e' := e')
  · simp [e']
  · intro g x _
    simp only [e, e', Expr.evalPartial_binary, Expr.evalPartial_unary, Expr.evalPartial_const,
      Expr.evalPartial_thefunc, Expr.evalPartial_var, Option.bind_some, UnaryOp.evalPartial_neg,
      UnaryOp.evalPartial_cos, BinaryOp.evalPartial_sub, BinaryOp.evalPartial_add,
      Option.some.injEq]
    ring
  · intro x _
    simp [e']

/-- Paper §5 Example 2 (`main.tex:778-784`): for `f(x) = sin(x) / 2`, the generated identity
`e = sin(x) - thefunc(x)` is NOT equivalent to any `thefunc`-free expression (Method 1 cannot
detect it), yet IS definitional via Method 2a (`thefunc(x) - (sin(x) - thefunc(x)) = 0`
implies `thefunc(x) = sin(x) / 2`). -/
theorem sin_div_two_definitional_and_method1_incomplete :
    let e : Expr := .binary .sub (.unary .sin .var) (.thefunc .var)
    (¬ ∃ e' : Expr, e'.hasThefunc = false ∧
        ∀ (g : ℝ → ℝ) (x : ℝ),
          e.evalPartial (fun y ↦ some (g y)) x = e'.evalPartial (fun y ↦ some (g y)) x) ∧
    IsDefinitionalOn e (fun x ↦ Real.sin x / 2) Set.univ := by
  intro e
  constructor
  · rintro ⟨e', hfree, heq⟩
    have h0 := heq (fun _ ↦ 0) 0
    have h1 := heq (fun _ ↦ 1) 0
    rw [Expr.evalPartial_eq_of_hasThefunc_eq_false hfree (fun _ ↦ some 0) (fun _ ↦ none) 0] at h0
    rw [Expr.evalPartial_eq_of_hasThefunc_eq_false hfree (fun _ ↦ some 1) (fun _ ↦ none) 0] at h1
    have h01 := h0.trans h1.symm
    simp only [e, Expr.evalPartial_binary, Expr.evalPartial_unary, Expr.evalPartial_thefunc,
      Expr.evalPartial_var, Option.bind_some, UnaryOp.evalPartial_sin, BinaryOp.evalPartial_sub,
      Real.sin_zero, Option.some.injEq] at h01
    linarith
  · let e' : Expr := .binary .div (.unary .sin .var) (.const 2)
    apply isDefinitionalOn_of_sub_eq_zero_entails (e' := e')
    · simp [e']
    · intro x _
      simp only [e, Expr.evalPartial_binary, Expr.evalPartial_unary, Expr.evalPartial_thefunc,
        Expr.evalPartial_var, Option.bind_some, UnaryOp.evalPartial_sin, BinaryOp.evalPartial_sub,
        Option.some.injEq]
      ring
    · intro x _
      simp only [e', Expr.evalPartial_binary, Expr.evalPartial_unary, Expr.evalPartial_const,
        Expr.evalPartial_var, Option.bind_some, UnaryOp.evalPartial_sin]
      rw [BinaryOp.evalPartial_div_of_ne_zero (by norm_num)]
    · intro g x _ hsub
      simp only [e, e', Expr.evalPartial_binary, Expr.evalPartial_unary, Expr.evalPartial_const,
        Expr.evalPartial_thefunc, Expr.evalPartial_var, Option.bind_some, UnaryOp.evalPartial_sin,
        BinaryOp.evalPartial_sub, Option.some.injEq] at hsub ⊢
      rw [BinaryOp.evalPartial_div_of_ne_zero (by norm_num), Option.some.injEq]
      linarith

/-- Strict separation (`§4`–`§5`, `main.tex:575-584, 763-767`): the oddness identity
`-thefunc(-x)` is neither a universal tautology nor definitional for `sin`, and `|thefunc(x)|`
is neither a universal tautology nor definitional for `|·|`. -/
theorem useful_identities_neither_tautological_nor_definitional :
    (¬ UniversallyEquiv exprOdd (.thefunc .var) ∧ ¬ IsDefinitionalOn exprOdd Real.sin Set.univ) ∧
    (¬ UniversallyEquiv (.unary .abs (.thefunc .var)) (.thefunc .var) ∧
      ¬ IsDefinitionalOn (.unary .abs (.thefunc .var)) (fun x ↦ |x|) Set.univ) := by
  refine ⟨⟨?_, ?_⟩, abs_thefunc_not_universallyEquiv, ?_⟩
  · intro h
    have h0 := h (fun _ ↦ some 1) 0
    simp only [exprOdd, Expr.evalPartial_unary, Expr.evalPartial_thefunc, Expr.evalPartial_var,
      Option.bind_some, UnaryOp.evalPartial_neg, Option.some.injEq] at h0
    linarith
  · intro hdef
    have hzero_sat : ∀ x ∈ (Set.univ : Set ℝ),
        exprOdd.evalPartial (fun _ ↦ some (0 : ℝ)) x = some 0 := by
      intro x _
      simp [exprOdd]
    have hpi2 := hdef.2 (fun _ ↦ 0) hzero_sat (Real.pi / 2) trivial
    rw [Real.sin_pi_div_two] at hpi2
    linarith
  · intro hdef
    have hzero_sat : ∀ x ∈ (Set.univ : Set ℝ),
        (Expr.unary .abs (.thefunc .var)).evalPartial (fun _ ↦ some (0 : ℝ)) x = some 0 := by
      intro x _
      simp
    have h1 := hdef.2 (fun _ ↦ 0) hzero_sat 1 trivial
    simp only [abs_one] at h1
    linarith

end Papers.arxiv_2206_07086

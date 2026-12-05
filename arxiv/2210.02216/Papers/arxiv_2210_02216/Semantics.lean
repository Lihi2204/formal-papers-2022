module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_02216.SemanticAlgebras
public import Papers.arxiv_2210_02216.Syntax

/-!
# Modal Fairtlough–Mendler Models, Satisfaction Semantics, and Polarity Monotonicity

This module formalizes modal Fairtlough–Mendler models $\mathbb{M} = (\mathbb{F}, V)$, the
relational satisfaction relation $\mathbb{M}, w \Vdash \varphi$ for $\mathcal{L}$ and
$\mathcal{L}^{+}$, its equivalence with algebraic evaluation in $\mathbb{H}_{\mathsf{RO}_{12}}$,
the implication-to-inequality reduction (`aprop:inequalities`), and substitution/polarity
monotonicity lemmas used in the soundness proof of the right-handed Ackermann rule
(`arXiv:2210.02216`, Sections 3.2, 5.1, 7, and 9).

## Main declarations

- `Papers.arxiv_2210_02216.Valuation`, `Papers.arxiv_2210_02216.FMModel`: modal FM models
  $\mathbb{M} = (\mathbb{F}, V)$ assigning refined regular open sets $V(p) \in
  \mathsf{RO}_{12}(X)$ to propositional variables and world points $i \in X$ (representing
  $c(\{i\}) \in \mathsf{Nom}(\mathbb{H}_{\mathsf{RO}_{12}})$) to nominals.
- `Papers.arxiv_2210_02216.Formula.evalRO12`, `Papers.arxiv_2210_02216.Formula.Satisfies`,
  `Papers.arxiv_2210_02216.Formula.truthSet`, `Papers.arxiv_2210_02216.Formula.GloballyTrue`,
  `Papers.arxiv_2210_02216.Formula.ValidOn`: relational satisfaction and algebraic evaluation,
  coinciding via `Formula.satisfies_iff_mem_evalRO12`.
- `Papers.arxiv_2210_02216.Formula.evalRO12_subst`,
  `Papers.arxiv_2210_02216.Formula.evalRO12_polarity`,
  `Papers.arxiv_2210_02216.Formula.evalRO12_subst_le_of_isPosIn`,
  `Papers.arxiv_2210_02216.Formula.le_evalRO12_subst_of_isNegIn`: coincidence, substitution,
  and polarity monotonicity lemmas.
- `Papers.arxiv_2210_02216.Inequality.GloballyTrue`,
  `Papers.arxiv_2210_02216.Inequality.ValidOn`,
  `Papers.arxiv_2210_02216.QuasiInequality.GloballyTrue`,
  `Papers.arxiv_2210_02216.QuasiInequality.ValidOn`,
  `Papers.arxiv_2210_02216.BasicFormula.Satisfies`,
  `Papers.arxiv_2210_02216.BasicFormula.ValidOn`: global truth and frame validity for
  inequalities, quasi-inequalities, and basic formulas, plus
  `FMModel.globallyTrue_imp_iff_ineq`, `FMModalFrame.validOn_imp_iff_ineq`, and
  `BasicFormula.validOn_imp_iff_ineq`.

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 3.2 (lines 234–274): `Valuation`, `FMModel`, `Formula.Satisfies`, `Formula.truthSet`,
  `Formula.GloballyTrue`, `Formula.ValidOn`, `BasicFormula.Satisfies`, `BasicFormula.ValidOn`,
  `FMModel.globallyTrue_imp_iff_ineq`, `FMModalFrame.validOn_imp_iff_ineq`, and
  `BasicFormula.validOn_imp_iff_ineq`.
- Section 5.1 (lines 398–412): nominal and $\Diamondblack$ satisfaction clauses.
- Section 7 (lines 570–578) & Section 9 (lines 762–777): substitution and polarity monotonicity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02216

universe u v w

/-! ### Modal FM models and valuations -/

/-- A valuation on a modal FM frame `F` assigns a refined regular open set $V(p) \in
\mathsf{RO}_{12}(X)$ to each propositional variable $p \in P$ and an element $i \in X$ (representing
$V(\nomi) = c(\{i\}) \in \mathsf{Nom}(\mathbb{H}_{\mathsf{RO}_{12}})$) to each nominal
$\nomi \in N$. -/
@[ext]
structure Valuation {X : Type w} (F : FMModalFrame X) (P : Type u) (N : Type v) where
  /-- Assignment of refined regular open sets to propositional variables. -/
  propVal : P → F.toFMFrame.RO12
  /-- Assignment of points $i \in X$ to nominals, generating $c(\{i\})$. -/
  nomPoint : N → X

namespace Valuation

variable {X : Type w} {F : FMModalFrame X} {P : Type u} {N : Type v}

/-- The refined regular open interpretation $V(\nomi) = c(\{i\}) \in
\mathsf{Nom}(\mathbb{H}_{\mathsf{RO}_{12}})$ of a nominal $\nomi \in N$. -/
def nomVal (V : Valuation F P N) (i : N) : F.toFMFrame.RO12 :=
  F.ro12Closure {V.nomPoint i}

/-- Definitional expansion of `Valuation.nomVal`. -/
lemma nomVal_def (V : Valuation F P N) (i : N) :
    V.nomVal i = F.ro12Closure {V.nomPoint i} := by rfl

@[simp, grind =]
lemma nomVal_apply (V : Valuation F P N) (i : N) :
    V.nomVal i = F.ro12Closure {V.nomPoint i} := by rfl

/-- Update the valuation at a single propositional variable `p` to `Y`. -/
def updateProp [DecidableEq P] (V : Valuation F P N) (p : P) (Y : F.toFMFrame.RO12) :
    Valuation F P N where
  propVal q := if q = p then Y else V.propVal q
  nomPoint := V.nomPoint

/-- Update the valuation at a single nominal `i` to point `x`. -/
def updateNom [DecidableEq N] (V : Valuation F P N) (i : N) (x : X) :
    Valuation F P N where
  propVal := V.propVal
  nomPoint j := if j = i then x else V.nomPoint j

@[simp, grind =]
lemma updateProp_self [DecidableEq P] (V : Valuation F P N) (p : P) (Y : F.toFMFrame.RO12) :
    (V.updateProp p Y).propVal p = Y := by simp [updateProp]

@[simp, grind =]
lemma updateProp_ne [DecidableEq P] (V : Valuation F P N) {p q : P} (h : q ≠ p)
    (Y : F.toFMFrame.RO12) :
    (V.updateProp p Y).propVal q = V.propVal q := by simp [updateProp, h]

@[simp, grind =]
lemma updateProp_nomPoint [DecidableEq P] (V : Valuation F P N) (p : P)
    (Y : F.toFMFrame.RO12) :
    (V.updateProp p Y).nomPoint = V.nomPoint := by rfl

@[simp, grind =]
lemma updateNom_self [DecidableEq N] (V : Valuation F P N) (i : N) (x : X) :
    (V.updateNom i x).nomPoint i = x := by simp [updateNom]

@[simp, grind =]
lemma updateNom_ne [DecidableEq N] (V : Valuation F P N) {i j : N} (h : j ≠ i) (x : X) :
    (V.updateNom i x).nomPoint j = V.nomPoint j := by simp [updateNom, h]

@[simp, grind =]
lemma updateNom_propVal [DecidableEq N] (V : Valuation F P N) (i : N) (x : X) :
    (V.updateNom i x).propVal = V.propVal := by rfl

end Valuation

/-- A *modal FM model* is a pair $\mathbb{M} = (\mathbb{F}, V)$ consisting of a modal FM frame and
a valuation on it. -/
@[ext]
structure FMModel (X : Type w) (P : Type u) (N : Type v) where
  /-- Underlying modal FM frame. -/
  frame : FMModalFrame X
  /-- Valuation on `frame`. -/
  val : Valuation frame P N

/-! ### Algebraic evaluation and relational satisfaction in $\mathbb{M}$ -/

namespace Formula

variable {X : Type w} {P : Type u} {N : Type v}

/-- Algebraic evaluation $\llbracket \varphi \rrbracket^{\mathbb{M}} \in
\mathbb{H}_{\mathsf{RO}_{12}}$ of an $\mathcal{L}^{+}$-formula in a modal FM model. -/
def evalRO12 (M : FMModel X P N) : Formula P N → M.frame.toFMFrame.RO12
  | .prop p => M.val.propVal p
  | .bot => ⊥
  | .top => ⊤
  | .nom i => M.val.nomVal i
  | .and φ ψ => φ.evalRO12 M ⊓ ψ.evalRO12 M
  | .or φ ψ => φ.evalRO12 M ⊔ ψ.evalRO12 M
  | .imp φ ψ => φ.evalRO12 M ⇨ ψ.evalRO12 M
  | .box φ => M.frame.boxRO12 (φ.evalRO12 M)
  | .blackDia φ => M.frame.blackDiamondRO12 (φ.evalRO12 M)

@[simp, grind =] lemma evalRO12_prop (M : FMModel X P N) (p : P) :
    (Formula.prop p : Formula P N).evalRO12 M = M.val.propVal p := by rfl
@[simp, grind =] lemma evalRO12_bot (M : FMModel X P N) :
    (Formula.bot : Formula P N).evalRO12 M = ⊥ := by rfl
@[simp, grind =] lemma evalRO12_top (M : FMModel X P N) :
    (Formula.top : Formula P N).evalRO12 M = ⊤ := by rfl
@[simp, grind =] lemma evalRO12_nom (M : FMModel X P N) (i : N) :
    (Formula.nom i : Formula P N).evalRO12 M = M.val.nomVal i := by rfl
@[simp, grind =] lemma evalRO12_and (M : FMModel X P N) (φ ψ : Formula P N) :
    (φ.and ψ).evalRO12 M = φ.evalRO12 M ⊓ ψ.evalRO12 M := by rfl
@[simp, grind =] lemma evalRO12_or (M : FMModel X P N) (φ ψ : Formula P N) :
    (φ.or ψ).evalRO12 M = φ.evalRO12 M ⊔ ψ.evalRO12 M := by rfl
@[simp, grind =] lemma evalRO12_imp (M : FMModel X P N) (φ ψ : Formula P N) :
    (φ.imp ψ).evalRO12 M = φ.evalRO12 M ⇨ ψ.evalRO12 M := by rfl
@[simp, grind =] lemma evalRO12_box (M : FMModel X P N) (φ : Formula P N) :
    φ.box.evalRO12 M = M.frame.boxRO12 (φ.evalRO12 M) := by rfl
@[simp, grind =] lemma evalRO12_blackDia (M : FMModel X P N) (φ : Formula P N) :
    φ.blackDia.evalRO12 M = M.frame.blackDiamondRO12 (φ.evalRO12 M) := by rfl

/-- Relational satisfaction relation $\mathbb{M}, w \Vdash \varphi$ defined directly by structural
recursion on $\mathcal{L}^{+}$. -/
def Satisfies (M : FMModel X P N) : X → Formula P N → Prop
  | w, .prop p => w ∈ (M.val.propVal p).1
  | _, .bot => False
  | _, .top => True
  | w, .nom i =>
      ∀ v, M.frame.le1 w v → ∃ u, M.frame.le2 v u ∧ M.frame.le1 (M.val.nomPoint i) u
  | w, .and φ ψ => φ.Satisfies M w ∧ ψ.Satisfies M w
  | w, .or φ ψ =>
      ∀ v, M.frame.le1 w v → ∃ u, M.frame.le2 v u ∧ (φ.Satisfies M u ∨ ψ.Satisfies M u)
  | w, .imp φ ψ =>
      ∀ v, M.frame.le1 w v → φ.Satisfies M v → ψ.Satisfies M v
  | w, .box φ =>
      ∀ v, (w, v) ∈ M.frame.rel → φ.Satisfies M v
  | w, .blackDia φ =>
      ∀ v, M.frame.le1 w v → ∃ u, M.frame.le2 v u ∧
        ∃ t, M.frame.le1 t u ∧ ∃ s, (s, t) ∈ M.frame.rel ∧ φ.Satisfies M s

@[simp, grind =] lemma satisfies_prop (M : FMModel X P N) (w : X) (p : P) :
    (Formula.prop p : Formula P N).Satisfies M w ↔ w ∈ (M.val.propVal p).1 := Iff.rfl
@[simp, grind =] lemma satisfies_bot (M : FMModel X P N) (w : X) :
    (Formula.bot : Formula P N).Satisfies M w ↔ False := Iff.rfl
@[simp, grind =] lemma satisfies_top (M : FMModel X P N) (w : X) :
    (Formula.top : Formula P N).Satisfies M w ↔ True := Iff.rfl
@[simp, grind =] lemma satisfies_nom (M : FMModel X P N) (w : X) (i : N) :
    (Formula.nom i : Formula P N).Satisfies M w ↔
      ∀ v, M.frame.le1 w v → ∃ u, M.frame.le2 v u ∧ M.frame.le1 (M.val.nomPoint i) u := Iff.rfl
@[simp, grind =] lemma satisfies_and (M : FMModel X P N) (w : X) (φ ψ : Formula P N) :
    (φ.and ψ).Satisfies M w ↔ φ.Satisfies M w ∧ ψ.Satisfies M w := Iff.rfl
@[simp, grind =] lemma satisfies_or (M : FMModel X P N) (w : X) (φ ψ : Formula P N) :
    (φ.or ψ).Satisfies M w ↔
      ∀ v, M.frame.le1 w v → ∃ u, M.frame.le2 v u ∧ (φ.Satisfies M u ∨ ψ.Satisfies M u) :=
  Iff.rfl
@[simp, grind =] lemma satisfies_imp (M : FMModel X P N) (w : X) (φ ψ : Formula P N) :
    (φ.imp ψ).Satisfies M w ↔ ∀ v, M.frame.le1 w v → φ.Satisfies M v → ψ.Satisfies M v := Iff.rfl
@[simp, grind =] lemma satisfies_box (M : FMModel X P N) (w : X) (φ : Formula P N) :
    φ.box.Satisfies M w ↔ ∀ v, (w, v) ∈ M.frame.rel → φ.Satisfies M v := Iff.rfl
@[simp, grind =] lemma satisfies_blackDia (M : FMModel X P N) (w : X) (φ : Formula P N) :
    φ.blackDia.Satisfies M w ↔
      ∀ v, M.frame.le1 w v → ∃ u, M.frame.le2 v u ∧
        ∃ t, M.frame.le1 t u ∧ ∃ s, (s, t) ∈ M.frame.rel ∧ φ.Satisfies M s := Iff.rfl

/-- Truth set $\llbracket \varphi \rrbracket^{\mathbb{M}} = \{w \in X \mid \mathbb{M}, w \Vdash
\varphi\}$. -/
def truthSet (M : FMModel X P N) (φ : Formula P N) : Set X :=
  {w | φ.Satisfies M w}

/-- Definitional expansion of `Formula.truthSet`. -/
lemma truthSet_def (M : FMModel X P N) (φ : Formula P N) :
    φ.truthSet M = {w | φ.Satisfies M w} := by rfl

@[simp, grind =]
lemma mem_truthSet (M : FMModel X P N) (φ : Formula P N) (w : X) :
    w ∈ φ.truthSet M ↔ φ.Satisfies M w := Iff.rfl

/-- Relational satisfaction coincides pointwise with algebraic evaluation in
$\mathbb{H}_{\mathsf{RO}_{12}}$: $\mathbb{M}, w \Vdash \varphi \iff
w \in \llbracket \varphi \rrbracket_{\mathsf{RO}_{12}}^{\mathbb{M}}$. -/
theorem satisfies_iff_mem_evalRO12 (M : FMModel X P N) (φ : Formula P N) (w : X) :
    φ.Satisfies M w ↔ w ∈ (φ.evalRO12 M).1 := by
  induction φ generalizing w with
  | prop p => rfl
  | bot => rfl
  | top => simp [Satisfies, evalRO12]
  | nom i =>
    simp only [Satisfies, evalRO12, Valuation.nomVal]
    exact (M.frame.mem_ro12Closure_singleton_iff (M.val.nomPoint i) w).symm
  | and φ ψ ihφ ihψ =>
    simp only [Satisfies, evalRO12, FMFrame.RO12.inf_val, Set.mem_inter_iff, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [Satisfies, evalRO12, FMFrame.RO12.sup_val, M.frame.toFMFrame.mem_ro12Op_iff,
      Set.mem_union]
    exact ⟨fun h v hv ↦ let ⟨u, hvu, hu⟩ := h v hv; ⟨u, hvu, hu.elim (Or.inl ∘ (ihφ u).mp)
        (Or.inr ∘ (ihψ u).mp)⟩,
      fun h v hv ↦ let ⟨u, hvu, hu⟩ := h v hv; ⟨u, hvu, hu.elim (Or.inl ∘ (ihφ u).mpr)
        (Or.inr ∘ (ihψ u).mpr)⟩⟩
  | imp φ ψ ihφ ihψ =>
    simp only [Satisfies, evalRO12, FMFrame.RO12.himp_val, FMFrame.RO12.mem_himpSet_iff]
    exact ⟨fun h v hv hφ ↦ (ihψ v).mp (h v hv ((ihφ v).mpr hφ)),
      fun h v hv hφ ↦ (ihψ v).mpr (h v hv ((ihφ v).mp hφ))⟩
  | box φ ih =>
    simp only [Satisfies, evalRO12, FMModalFrame.mem_boxRO12]
    exact ⟨fun h v hv ↦ (ih v).mp (h v hv), fun h v hv ↦ (ih v).mpr (h v hv)⟩
  | blackDia φ ih =>
    simp only [Satisfies, evalRO12, M.frame.mem_blackDiamondRO12_iff]
    constructor
    · intro h v hv
      obtain ⟨u, hvu, t, htu, s, hst, hs⟩ := h v hv
      exact ⟨u, hvu, t, htu, s, hst, (ih s).mp hs⟩
    · intro h v hv
      obtain ⟨u, hvu, t, htu, s, hst, hs⟩ := h v hv
      exact ⟨u, hvu, t, htu, s, hst, (ih s).mpr hs⟩

/-- Truth set equals the underlying set of `evalRO12`. -/
theorem truthSet_eq_evalRO12 (M : FMModel X P N) (φ : Formula P N) :
    φ.truthSet M = (φ.evalRO12 M).1 := by
  ext w; exact φ.satisfies_iff_mem_evalRO12 M w

/-- Every formula's truth set is refined regular open. -/
theorem isRO12_truthSet (M : FMModel X P N) (φ : Formula P N) :
    M.frame.toFMFrame.toRefinedBitopSpace.IsRO12 (φ.truthSet M) := by
  rw [φ.truthSet_eq_evalRO12]
  exact (φ.evalRO12 M).2

/-- Global truth $\mathbb{M} \Vdash \varphi$: $\mathbb{M}, w \Vdash \varphi$ for all $w \in X$. -/
def GloballyTrue (M : FMModel X P N) (φ : Formula P N) : Prop :=
  ∀ w : X, φ.Satisfies M w

/-- Definitional expansion of `Formula.GloballyTrue`. -/
lemma globallyTrue_def (M : FMModel X P N) (φ : Formula P N) :
    φ.GloballyTrue M = (∀ w : X, φ.Satisfies M w) := by rfl

@[simp, grind =]
lemma globallyTrue_iff (M : FMModel X P N) (φ : Formula P N) :
    φ.GloballyTrue M ↔ ∀ w : X, φ.Satisfies M w := Iff.rfl

/-- Global truth is equivalent to `evalRO12 M φ = ⊤`. -/
theorem globallyTrue_iff_evalRO12_eq_top (M : FMModel X P N) (φ : Formula P N) :
    φ.GloballyTrue M ↔ φ.evalRO12 M = ⊤ := by
  constructor
  · intro h
    apply FMFrame.RO12.ext
    ext w
    simp [(φ.satisfies_iff_mem_evalRO12 M w).mp (h w)]
  · intro h w
    rw [φ.satisfies_iff_mem_evalRO12, h]
    trivial

/-- Frame validity $\mathbb{F} \Vdash \varphi$: globally true under every valuation $V$ on
$\mathbb{F}$. -/
def ValidOn (F : FMModalFrame X) (φ : Formula P N) : Prop :=
  ∀ V : Valuation F P N, φ.GloballyTrue ⟨F, V⟩

/-- Definitional expansion of `Formula.ValidOn`. -/
lemma validOn_def (F : FMModalFrame X) (φ : Formula P N) :
    φ.ValidOn F = (∀ V : Valuation F P N, φ.GloballyTrue ⟨F, V⟩) := by rfl

@[simp, grind =]
lemma validOn_iff (F : FMModalFrame X) (φ : Formula P N) :
    φ.ValidOn F ↔ ∀ V : Valuation F P N, φ.GloballyTrue ⟨F, V⟩ := Iff.rfl

/-- Evaluation of `bigOr l` equals the list fold of `⊔`. -/
lemma evalRO12_bigOr (M : FMModel X P N) (l : List (Formula P N)) :
    (bigOr l).evalRO12 M = l.foldr (fun φ acc ↦ φ.evalRO12 M ⊔ acc) ⊥ := by
  match l with
  | [] => simp
  | [φ] => simp
  | φ :: ψ :: rest =>
    simp only [bigOr_cons_cons, evalRO12_or, List.foldr_cons]
    rw [evalRO12_bigOr M (ψ :: rest)]
    rfl

/-- Evaluation of `bigOr l` lies below `Y` iff every element of `l` evaluates below `Y`. -/
theorem evalRO12_bigOr_le_iff (M : FMModel X P N) (l : List (Formula P N))
    (Y : M.frame.toFMFrame.RO12) :
    (bigOr l).evalRO12 M ≤ Y ↔ ∀ θ ∈ l, θ.evalRO12 M ≤ Y := by
  rw [evalRO12_bigOr]
  induction l with
  | nil => simp
  | cons φ rest ih =>
    simp only [List.foldr_cons, sup_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Coincidence lemma: evaluations agree when valuations agree on all occurring propositional
variables and nominals. -/
theorem evalRO12_congr {F : FMModalFrame X} {V₁ V₂ : Valuation F P N} {φ : Formula P N}
    (hp : ∀ p, φ.HasProp p → V₁.propVal p = V₂.propVal p)
    (hn : ∀ i, φ.HasNom i → V₁.nomPoint i = V₂.nomPoint i) :
    φ.evalRO12 ⟨F, V₁⟩ = φ.evalRO12 ⟨F, V₂⟩ := by
  induction φ with
  | prop p => exact hp p ((hasProp_prop p p).mpr rfl)
  | bot => rfl
  | top => rfl
  | nom i =>
    simp only [evalRO12, Valuation.nomVal]
    rw [hn i ((hasNom_nom i i).mpr rfl)]
  | and φ ψ ihφ ihψ =>
    simp only [evalRO12]
    rw [ihφ (fun p h ↦ hp p ((hasProp_and p φ ψ).mpr (Or.inl h)))
        (fun i h ↦ hn i ((hasNom_and i φ ψ).mpr (Or.inl h))),
      ihψ (fun p h ↦ hp p ((hasProp_and p φ ψ).mpr (Or.inr h)))
        (fun i h ↦ hn i ((hasNom_and i φ ψ).mpr (Or.inr h)))]
  | or φ ψ ihφ ihψ =>
    simp only [evalRO12]
    rw [ihφ (fun p h ↦ hp p ((hasProp_or p φ ψ).mpr (Or.inl h)))
        (fun i h ↦ hn i ((hasNom_or i φ ψ).mpr (Or.inl h))),
      ihψ (fun p h ↦ hp p ((hasProp_or p φ ψ).mpr (Or.inr h)))
        (fun i h ↦ hn i ((hasNom_or i φ ψ).mpr (Or.inr h)))]
  | imp φ ψ ihφ ihψ =>
    simp only [evalRO12]
    rw [ihφ (fun p h ↦ hp p ((hasProp_imp p φ ψ).mpr (Or.inl h)))
        (fun i h ↦ hn i ((hasNom_imp i φ ψ).mpr (Or.inl h))),
      ihψ (fun p h ↦ hp p ((hasProp_imp p φ ψ).mpr (Or.inr h)))
        (fun i h ↦ hn i ((hasNom_imp i φ ψ).mpr (Or.inr h)))]
  | box φ ih =>
    simp only [evalRO12]
    rw [ih (fun p h ↦ hp p ((hasProp_box p φ).mpr h))
      (fun i h ↦ hn i ((hasNom_box i φ).mpr h))]
  | blackDia φ ih =>
    simp only [evalRO12]
    rw [ih (fun p h ↦ hp p ((hasProp_blackDia p φ).mpr h))
      (fun i h ↦ hn i ((hasNom_blackDia i φ).mpr h))]

/-- Updating an unused nominal does not change the evaluation of `φ`. -/
lemma evalRO12_updateNom_of_not_hasNom [DecidableEq N] {F : FMModalFrame X} (V : Valuation F P N)
    {i : N} {x : X} {φ : Formula P N} (h : ¬ φ.HasNom i) :
    φ.evalRO12 ⟨F, V.updateNom i x⟩ = φ.evalRO12 ⟨F, V⟩ :=
  evalRO12_congr (fun _ _ ↦ rfl) (fun j hj ↦ by
    have hne : j ≠ i := fun heq ↦ h (heq ▸ hj)
    exact V.updateNom_ne hne x)

/-- Substitution lemma: evaluating `φ.subst p θ` under `V` equals evaluating `φ` under
`V.updateProp p (θ.evalRO12 ⟨F, V⟩)`. -/
theorem evalRO12_subst [DecidableEq P] {F : FMModalFrame X} (V : Valuation F P N)
    (p : P) (θ φ : Formula P N) :
    (φ.subst p θ).evalRO12 ⟨F, V⟩ = φ.evalRO12 ⟨F, V.updateProp p (θ.evalRO12 ⟨F, V⟩)⟩ := by
  induction φ with
  | prop q =>
    simp only [subst_prop, evalRO12_prop]
    by_cases h : q = p
    · subst h; simp
    · simp [h]
  | bot => simp only [subst_bot, evalRO12_bot]
  | top => simp only [subst_top, evalRO12_top]
  | nom i =>
    simp only [subst_nom, evalRO12_nom, Valuation.nomVal_apply, Valuation.updateProp_nomPoint]
  | and φ ψ ihφ ihψ => simp only [subst_and, evalRO12_and, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [subst_or, evalRO12_or, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp only [subst_imp, evalRO12_imp, ihφ, ihψ]
  | box φ ih => simp only [subst_box, evalRO12_box, ih]
  | blackDia φ ih => simp only [subst_blackDia, evalRO12_blackDia, ih]

/-- Polarity monotonicity and antitonicity: if `Y₁ ≤ Y₂`, then updating `p` from `Y₁` to `Y₂`
increases every `p`-positive formula and decreases every `p`-negative formula. -/
theorem evalRO12_polarity [DecidableEq P] {F : FMModalFrame X} (V : Valuation F P N)
    (p : P) {Y₁ Y₂ : F.toFMFrame.RO12} (hY : Y₁ ≤ Y₂) (φ : Formula P N) :
    (φ.IsPosIn p → φ.evalRO12 ⟨F, V.updateProp p Y₁⟩ ≤ φ.evalRO12 ⟨F, V.updateProp p Y₂⟩) ∧
      (φ.IsNegIn p → φ.evalRO12 ⟨F, V.updateProp p Y₂⟩ ≤ φ.evalRO12 ⟨F, V.updateProp p Y₁⟩) := by
  induction φ with
  | prop q =>
    constructor
    · intro _
      simp only [evalRO12]
      by_cases h : q = p
      · subst h; simpa using hY
      · simp [h]
    · intro hne
      simp only [isNegIn_prop] at hne
      simp [evalRO12, hne]
  | bot => exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | top => exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | nom _ => exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | and φ ψ ihφ ihψ =>
    simp only [isPosIn_and, isNegIn_and, evalRO12_and]
    exact ⟨fun ⟨hφ, hψ⟩ ↦ inf_le_inf (ihφ.1 hφ) (ihψ.1 hψ),
      fun ⟨hφ, hψ⟩ ↦ inf_le_inf (ihφ.2 hφ) (ihψ.2 hψ)⟩
  | or φ ψ ihφ ihψ =>
    simp only [isPosIn_or, isNegIn_or, evalRO12_or]
    exact ⟨fun ⟨hφ, hψ⟩ ↦ sup_le_sup (ihφ.1 hφ) (ihψ.1 hψ),
      fun ⟨hφ, hψ⟩ ↦ sup_le_sup (ihφ.2 hφ) (ihψ.2 hψ)⟩
  | imp φ ψ ihφ ihψ =>
    simp only [isPosIn_imp, isNegIn_imp, evalRO12_imp]
    exact ⟨fun ⟨hφ, hψ⟩ ↦ himp_le_himp (ihφ.2 hφ) (ihψ.1 hψ),
      fun ⟨hφ, hψ⟩ ↦ himp_le_himp (ihφ.1 hφ) (ihψ.2 hψ)⟩
  | box φ ih =>
    simp only [isPosIn_box, isNegIn_box, evalRO12_box, ← FMModalFrame.toHeytingAlgebraWithOp_box]
    exact ⟨fun h ↦ F.toHeytingAlgebraWithOp.box_mono (ih.1 h),
      fun h ↦ F.toHeytingAlgebraWithOp.box_mono (ih.2 h)⟩
  | blackDia φ ih =>
    simp only [isPosIn_blackDia, isNegIn_blackDia, evalRO12_blackDia]
    exact ⟨fun h ↦ F.galoisConnection_blackDiamondRO12_boxRO12.monotone_l (ih.1 h),
      fun h ↦ F.galoisConnection_blackDiamondRO12_boxRO12.monotone_l (ih.2 h)⟩

/-- Substitution monotonicity for `p`-positive formulas when `θ.evalRO12 M ≤ V.propVal p`. -/
theorem evalRO12_subst_le_of_isPosIn [DecidableEq P] {F : FMModalFrame X} (V : Valuation F P N)
    {p : P} {θ φ : Formula P N} (hpos : φ.IsPosIn p)
    (hle : θ.evalRO12 ⟨F, V⟩ ≤ V.propVal p) :
    (φ.subst p θ).evalRO12 ⟨F, V⟩ ≤ φ.evalRO12 ⟨F, V⟩ := by
  rw [evalRO12_subst]
  have hV : V.updateProp p (V.propVal p) = V := by
    ext q
    · by_cases h : q = p <;> simp [Valuation.updateProp, h]
    · rfl
  have hmono := (evalRO12_polarity V p hle φ).1 hpos
  rwa [hV] at hmono

/-- Substitution antitonicity for `p`-negative formulas when `θ.evalRO12 M ≤ V.propVal p`. -/
theorem le_evalRO12_subst_of_isNegIn [DecidableEq P] {F : FMModalFrame X} (V : Valuation F P N)
    {p : P} {θ φ : Formula P N} (hneg : φ.IsNegIn p)
    (hle : θ.evalRO12 ⟨F, V⟩ ≤ V.propVal p) :
    φ.evalRO12 ⟨F, V⟩ ≤ (φ.subst p θ).evalRO12 ⟨F, V⟩ := by
  rw [evalRO12_subst]
  have hV : V.updateProp p (V.propVal p) = V := by
    ext q
    · by_cases h : q = p <;> simp [Valuation.updateProp, h]
    · rfl
  have hanti := (evalRO12_polarity V p hle φ).2 hneg
  rwa [hV] at hanti

end Formula

/-! ### Global truth and frame validity for inequalities and quasi-inequalities -/

namespace Inequality

variable {X : Type w} {P : Type u} {N : Type v}

/-- Global truth of an inequality $\mathbb{M} \Vdash \varphi \le \psi$:
$\forall w \in X,\ (\mathbb{M}, w \Vdash \varphi \to \mathbb{M}, w \Vdash \psi)$. -/
def GloballyTrue (M : FMModel X P N) (ineq : Inequality P N) : Prop :=
  ∀ w : X, ineq.lhs.Satisfies M w → ineq.rhs.Satisfies M w

/-- Definitional expansion of `Inequality.GloballyTrue`. -/
lemma globallyTrue_def (M : FMModel X P N) (ineq : Inequality P N) :
    ineq.GloballyTrue M = (∀ w : X, ineq.lhs.Satisfies M w → ineq.rhs.Satisfies M w) := by rfl

@[simp, grind =]
lemma globallyTrue_iff (M : FMModel X P N) (ineq : Inequality P N) :
    ineq.GloballyTrue M ↔ ∀ w : X, ineq.lhs.Satisfies M w → ineq.rhs.Satisfies M w := Iff.rfl

/-- Global truth of an inequality is equivalent to inclusion of truth sets and to order in
$\mathbb{H}_{\mathsf{RO}_{12}}$. -/
theorem globallyTrue_iff_evalRO12_le (M : FMModel X P N) (ineq : Inequality P N) :
    ineq.GloballyTrue M ↔ ineq.lhs.evalRO12 M ≤ ineq.rhs.evalRO12 M := by
  constructor
  · intro h w hw
    exact (ineq.rhs.satisfies_iff_mem_evalRO12 M w).mp
      (h w ((ineq.lhs.satisfies_iff_mem_evalRO12 M w).mpr hw))
  · intro h w hw
    exact (ineq.rhs.satisfies_iff_mem_evalRO12 M w).mpr
      (h ((ineq.lhs.satisfies_iff_mem_evalRO12 M w).mp hw))

/-- Frame validity $\mathbb{F} \Vdash \varphi \le \psi$. -/
def ValidOn (F : FMModalFrame X) (ineq : Inequality P N) : Prop :=
  ∀ V : Valuation F P N, ineq.GloballyTrue ⟨F, V⟩

/-- Definitional expansion of `Inequality.ValidOn`. -/
lemma validOn_def (F : FMModalFrame X) (ineq : Inequality P N) :
    ineq.ValidOn F = (∀ V : Valuation F P N, ineq.GloballyTrue ⟨F, V⟩) := by rfl

@[simp, grind =]
lemma validOn_iff (F : FMModalFrame X) (ineq : Inequality P N) :
    ineq.ValidOn F ↔ ∀ V : Valuation F P N, ineq.GloballyTrue ⟨F, V⟩ := Iff.rfl

end Inequality

namespace QuasiInequality

variable {X : Type w} {P : Type u} {N : Type v}

/-- Global truth of a quasi-inequality in a modal FM model:
$(\forall \mathsf{I} \in \mathsf{S},\ \mathbb{M} \Vdash \mathsf{I}) \to \mathbb{M} \Vdash
(\varphi \le \psi)$. -/
def GloballyTrue (M : FMModel X P N) (q : QuasiInequality P N) : Prop :=
  (∀ ineq ∈ q.premises, ineq.GloballyTrue M) → q.concl.GloballyTrue M

/-- Definitional expansion of `QuasiInequality.GloballyTrue`. -/
lemma globallyTrue_def (M : FMModel X P N) (q : QuasiInequality P N) :
    q.GloballyTrue M =
      ((∀ ineq ∈ q.premises, ineq.GloballyTrue M) → q.concl.GloballyTrue M) := by rfl

@[simp, grind =]
lemma globallyTrue_iff (M : FMModel X P N) (q : QuasiInequality P N) :
    q.GloballyTrue M ↔
      ((∀ ineq ∈ q.premises, ineq.GloballyTrue M) → q.concl.GloballyTrue M) :=
  Iff.rfl

/-- Frame validity $\mathbb{F} \Vdash \mathsf{Quasi}$. -/
def ValidOn (F : FMModalFrame X) (q : QuasiInequality P N) : Prop :=
  ∀ V : Valuation F P N, q.GloballyTrue ⟨F, V⟩

/-- Definitional expansion of `QuasiInequality.ValidOn`. -/
lemma validOn_def (F : FMModalFrame X) (q : QuasiInequality P N) :
    q.ValidOn F = (∀ V : Valuation F P N, q.GloballyTrue ⟨F, V⟩) := by rfl

@[simp, grind =]
lemma validOn_iff (F : FMModalFrame X) (q : QuasiInequality P N) :
    q.ValidOn F ↔ ∀ V : Valuation F P N, q.GloballyTrue ⟨F, V⟩ := Iff.rfl

end QuasiInequality

/-! ### Basic-language $\mathcal{L}$ satisfaction and frame validity -/

namespace BasicFormula

variable {X : Type w} {P : Type u}

/-- Satisfaction of a basic modal formula $\varphi \in \mathcal{L}$ at world $w$ under a
valuation $V : P \to \mathsf{RO}_{12}(X)$ on a modal FM frame $\mathbb{F}$. -/
def Satisfies (F : FMModalFrame X) (V : P → F.toFMFrame.RO12) (w : X)
    (φ : BasicFormula P) : Prop :=
  (φ.toFormula (N := Empty)).Satisfies ⟨F, ⟨V, Empty.elim⟩⟩ w

/-- Definitional expansion of `BasicFormula.Satisfies`. -/
lemma satisfies_def (F : FMModalFrame X) (V : P → F.toFMFrame.RO12) (w : X)
    (φ : BasicFormula P) :
    φ.Satisfies F V w =
      (φ.toFormula (N := Empty)).Satisfies ⟨F, ⟨V, Empty.elim⟩⟩ w := by rfl

@[simp, grind =]
lemma satisfies_iff (F : FMModalFrame X) (V : P → F.toFMFrame.RO12) (w : X)
    (φ : BasicFormula P) :
    φ.Satisfies F V w ↔ (φ.toFormula (N := Empty)).Satisfies ⟨F, ⟨V, Empty.elim⟩⟩ w := Iff.rfl

/-- Global truth of a basic modal formula $\varphi \in \mathcal{L}$ on $(F, V)$. -/
def GloballyTrue (F : FMModalFrame X) (V : P → F.toFMFrame.RO12) (φ : BasicFormula P) : Prop :=
  ∀ w : X, φ.Satisfies F V w

/-- Definitional expansion of `BasicFormula.GloballyTrue`. -/
lemma globallyTrue_def (F : FMModalFrame X) (V : P → F.toFMFrame.RO12) (φ : BasicFormula P) :
    φ.GloballyTrue F V = (∀ w : X, φ.Satisfies F V w) := by rfl

@[simp, grind =]
lemma globallyTrue_iff (F : FMModalFrame X) (V : P → F.toFMFrame.RO12) (φ : BasicFormula P) :
    φ.GloballyTrue F V ↔ ∀ w : X, φ.Satisfies F V w := Iff.rfl

/-- Frame validity $\mathbb{F} \Vdash \varphi$ for a basic modal formula
$\varphi \in \mathcal{L}$: globally true under every valuation $V : P \to \mathsf{RO}_{12}(X)$. -/
def ValidOn (F : FMModalFrame X) (φ : BasicFormula P) : Prop :=
  ∀ V : P → F.toFMFrame.RO12, φ.GloballyTrue F V

/-- Definitional expansion of `BasicFormula.ValidOn`. -/
lemma validOn_def (F : FMModalFrame X) (φ : BasicFormula P) :
    φ.ValidOn F = (∀ V : P → F.toFMFrame.RO12, ∀ w : X, φ.Satisfies F V w) := by rfl

@[simp, grind =]
lemma validOn_iff (F : FMModalFrame X) (φ : BasicFormula P) :
    φ.ValidOn F ↔ ∀ V : P → F.toFMFrame.RO12, φ.GloballyTrue F V := Iff.rfl

/-- Frame validity of a basic formula $\varphi \in \mathcal{L}$ coincides with frame validity of
its embedding `φ.toFormula` into $\mathcal{L}^{+}$ for every nominal index type `N`. -/
theorem validOn_iff_toFormula_validOn (F : FMModalFrame X) (φ : BasicFormula P) (N : Type v) :
    φ.ValidOn F ↔ (φ.toFormula (N := N)).ValidOn F := by
  constructor
  · intro h V w
    have hcongr : (φ.toFormula (N := N)).evalRO12 ⟨F, V⟩ =
        (φ.toFormula (N := Empty)).evalRO12 ⟨F, ⟨V.propVal, Empty.elim⟩⟩ := by
      clear h w
      induction φ with
      | prop _ | bot | top => rfl
      | and _ _ ih1 ih2 => simp only [toFormula_and, Formula.evalRO12_and, ih1, ih2]
      | or _ _ ih1 ih2 => simp only [toFormula_or, Formula.evalRO12_or, ih1, ih2]
      | imp _ _ ih1 ih2 => simp only [toFormula_imp, Formula.evalRO12_imp, ih1, ih2]
      | box _ ih => simp only [toFormula_box, Formula.evalRO12_box, ih]
    rw [Formula.satisfies_iff_mem_evalRO12, hcongr, ← Formula.satisfies_iff_mem_evalRO12]
    exact h V.propVal w
  · intro h V w
    have hV : (φ.toFormula (N := Empty)).evalRO12 ⟨F, ⟨V, Empty.elim⟩⟩ =
        (φ.toFormula (N := N)).evalRO12 ⟨F, ⟨V, fun _ ↦ w⟩⟩ := by
      clear h
      induction φ with
      | prop _ | bot | top => rfl
      | and _ _ ih1 ih2 => simp only [toFormula_and, Formula.evalRO12_and, ih1, ih2]
      | or _ _ ih1 ih2 => simp only [toFormula_or, Formula.evalRO12_or, ih1, ih2]
      | imp _ _ ih1 ih2 => simp only [toFormula_imp, Formula.evalRO12_imp, ih1, ih2]
      | box _ ih => simp only [toFormula_box, Formula.evalRO12_box, ih]
    rw [satisfies_def, Formula.satisfies_iff_mem_evalRO12, hV,
      ← Formula.satisfies_iff_mem_evalRO12]
    exact h ⟨V, fun _ ↦ w⟩ w

end BasicFormula

/-! ### Global implication vs. inequality correspondence -/

/-- In any modal FM model $\mathbb{M}$,
$\mathbb{M} \Vdash \varphi \to \psi \iff \llbracket \varphi \rrbracket^{\mathbb{M}} \subseteq
\llbracket \psi \rrbracket^{\mathbb{M}} \iff \mathbb{M} \Vdash \varphi \le \psi$. -/
theorem FMModel.globallyTrue_imp_iff_ineq {X : Type w} {P : Type u} {N : Type v}
    (M : FMModel X P N) (φ ψ : Formula P N) :
    (φ.imp ψ).GloballyTrue M ↔
      (φ.truthSet M ⊆ ψ.truthSet M) ∧ (Inequality.mk φ ψ).GloballyTrue M := by
  have h1 : (φ.imp ψ).GloballyTrue M ↔ (Inequality.mk φ ψ).GloballyTrue M := by
    rw [Formula.globallyTrue_iff_evalRO12_eq_top, Inequality.globallyTrue_iff_evalRO12_le]
    simp only [Formula.evalRO12, himp_eq_top_iff]
  have h2 : φ.truthSet M ⊆ ψ.truthSet M ↔ (Inequality.mk φ ψ).GloballyTrue M :=
    ⟨fun h w hw ↦ h hw, fun h _ hw ↦ h _ hw⟩
  exact ⟨fun h ↦ ⟨h2.mpr (h1.mp h), h1.mp h⟩, fun ⟨_, h⟩ ↦ h1.mpr h⟩

/-- On any modal FM frame $\mathbb{F}$,
$\mathbb{F} \Vdash \varphi \to \psi \iff \mathbb{F} \Vdash \varphi \le \psi$. -/
theorem FMModalFrame.validOn_imp_iff_ineq {X : Type w} {P : Type u} {N : Type v}
    (F : FMModalFrame X) (φ ψ : Formula P N) :
    (φ.imp ψ).ValidOn F ↔ (Inequality.mk φ ψ).ValidOn F := by
  constructor
  · intro h V
    exact ((FMModel.globallyTrue_imp_iff_ineq ⟨F, V⟩ φ ψ).mp (h V)).2
  · intro h V
    exact (FMModel.globallyTrue_imp_iff_ineq ⟨F, V⟩ φ ψ).mpr ⟨h V, h V⟩

/-- For basic modal formulas $\varphi, \psi \in \mathcal{L}$ and any modal FM frame $\mathbb{F}$,
$\mathbb{F} \Vdash \varphi \to \psi \iff \mathbb{F} \Vdash \varphi \le \psi$ (embedded into
$\mathcal{L}^{+}$ over nominal index type `N`). -/
theorem BasicFormula.validOn_imp_iff_ineq {X : Type w} {P : Type u}
    (F : FMModalFrame X) (φ ψ : BasicFormula P) (N : Type v) :
    (BasicFormula.imp φ ψ).ValidOn F ↔
      (Inequality.mk (φ.toFormula (N := N)) (ψ.toFormula (N := N))).ValidOn F := by
  rw [BasicFormula.validOn_iff_toFormula_validOn F _ N, BasicFormula.toFormula_imp]
  exact F.validOn_imp_iff_ineq _ _

end Papers.arxiv_2210_02216

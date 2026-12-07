module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Papers.arxiv_2210_17139.FormalGrammars

/-!
# Labeled Sequent Calculi, Propagation Graphs, and Refined Calculi

This module formalizes the core syntactic and semantic carriers of Sections 3 and 4 (labeled
sequents, the labeled calculus $\mathbf{L}_\Sigma(\mathcal{A})$, sequent semantics, relational
forests, propagation graphs and paths, and the refined labeled calculus
$\mathbf{L}^*_\Sigma(\mathcal{A})$) from Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar
Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.LabeledFormula`, `Papers.arxiv_2210_17139.RelAtom`,
  `Papers.arxiv_2210_17139.LabeledSequent`: Labeled formulas, relational atoms, and labeled
  sequents $\mathcal{R}, \Gamma \vdash w : A$.
* `Papers.arxiv_2210_17139.LCalcDerivAt`, `Papers.arxiv_2210_17139.LCalcDeriv`:
  Height-indexed and unindexed derivability in $\mathbf{L}_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.SequentSat`, `Papers.arxiv_2210_17139.SequentValid`,
  `Papers.arxiv_2210_17139.IsRelForest`: Bi-relational sequent semantics and relational forests.
* `Papers.arxiv_2210_17139.PropGraph`, `Papers.arxiv_2210_17139.propGraph`,
  `Papers.arxiv_2210_17139.PropPath`, `Papers.arxiv_2210_17139.HasPropPath`:
  Propagation graphs $PG(\mathcal{R})$ and grammar-recognized propagation paths.
* `Papers.arxiv_2210_17139.RCalcDerivAt`, `Papers.arxiv_2210_17139.RCalcDeriv`,
  `Papers.arxiv_2210_17139.LRCalcDerivAt`: Refined labeled calculus
  $\mathbf{L}^*_\Sigma(\mathcal{A})$ and combined system
  $\mathbf{L}_\Sigma(\mathcal{A}) \cup \mathbf{L}^*_\Sigma(\mathcal{A})$.

## Source correspondence

* `fig:labeled-calculi` (`body-3.tex:10`) -> `LabeledFormula`, `RelAtom`, `LabeledSequent`,
  `RelChain`, `LCalcDerivAt`, `LCalcDeriv`
* `def:sequent-semantics-kms` (`body-3.tex:169`) -> `SequentSat`, `SequentValid`
* `def:propagation-graph` (`body-4.tex:15`) -> `PropGraph`, `propGraph`
* `def:propagation-path` (`body-4.tex:34`) -> `PropPath`, `PropPath.conv`, `PropPath.toStr`,
  `HasPropPath`
* `ex:propagation-graph-path` (`body-4.tex:58`) -> `example1_propBox_step`
* `fig:propagation-rules` (`body-4.tex:83`), `rem:diar-boxl-propagation-rule-instances`
  (`body-4.tex:106`), Refined Labeled Calculus (`body-4.tex:111`) -> `RCalcDerivAt`, `RCalcDeriv`,
  `hasPropPath_of_mem_rels`, `rcalc_diaR_of_mem`, `rcalc_boxL_of_mem`

## Formalization Notes

None in the definitions of this module (for the forest restriction on soundness of $(\supset_r)$
when $\mathcal{R}$ contains cycles, see `Papers.arxiv_2210_17139.LabeledSoundness` and
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

universe u v w

/-! ### Section 3: Labeled Formulas, Relational Atoms, and Labeled Sequents -/

/-- A labeled formula $w : A$ pairing a world label $w \in \mathrm{Lab}$ with a formula
$A \in \mathcal{L}(\Sigma)$. -/
structure LabeledFormula (L P α : Type*) where
  /-- World label $w \in \mathrm{Lab}$. -/
  label : L
  /-- Formula $A \in \mathcal{L}(\Sigma)$. -/
  form : Formula P α
  deriving DecidableEq, Repr

/-- A relational atom $w R_x u$ over world labels $w, u \in \mathrm{Lab}$ and modal character
$x \in \Sigma$. -/
structure RelAtom (L α : Type*) where
  /-- Source label $w$. -/
  src : L
  /-- Indexing modal character $x \in \Sigma$. -/
  char : ModalChar α
  /-- Target label $u$. -/
  tgt : L
  deriving DecidableEq, Repr

/-- Converse $u R_{\overline{x}} w$ of a relational atom $w R_x u$. -/
def RelAtom.conv {L α : Type*} (r : RelAtom L α) : RelAtom L α :=
  ⟨r.tgt, r.char.conv, r.src⟩

@[simp] theorem RelAtom.conv_conv {L α : Type*} (r : RelAtom L α) : r.conv.conv = r := by
  cases r; simp [RelAtom.conv]

/-- Apply a label renaming $f : L \to L'$ to a relational atom. -/
def RelAtom.mapLabel {L L' α : Type*} (f : L → L') (r : RelAtom L α) : RelAtom L' α :=
  ⟨f r.src, r.char, f r.tgt⟩

/-- Apply a label renaming $f : L \to L'$ to a labeled formula. -/
def LabeledFormula.mapLabel {L L' P α : Type*} (f : L → L')
    (lf : LabeledFormula L P α) : LabeledFormula L' P α :=
  ⟨f lf.label, lf.form⟩

/-- A labeled sequent $\mathcal{R}, \Gamma \vdash w : A$ in intuitionistic grammar logic. -/
structure LabeledSequent (L P α : Type*) where
  /-- Multiset $\mathcal{R}$ of relational atoms on the left of $\vdash$. -/
  rels : Multiset (RelAtom L α)
  /-- Multiset $\Gamma$ of labeled antecedent formulas on the left of $\vdash$. -/
  ctx : Multiset (LabeledFormula L P α)
  /-- Consequent world label $w$. -/
  conclLabel : L
  /-- Consequent formula $A$. -/
  conclForm : Formula P α

/-- Apply a label renaming $f : L \to L'$ across a labeled sequent. -/
def LabeledSequent.mapLabel {L L' P α : Type*} (f : L → L')
    (Λ : LabeledSequent L P α) : LabeledSequent L' P α :=
  ⟨Λ.rels.map (RelAtom.mapLabel f), Λ.ctx.map (LabeledFormula.mapLabel f),
    f Λ.conclLabel, Λ.conclForm⟩

/-- Substitute label $u$ for label $v$ (`(u/v)`), mapping $v \mapsto u$ and fixing all other
labels. -/
def substLabel {L : Type*} [DecidableEq L] (u v : L) (z : L) : L :=
  if z = v then u else z

/-- Label substitution $\Lambda(u/v)$ on a labeled sequent. -/
def LabeledSequent.subst {L P α : Type*} [DecidableEq L] (u v : L)
    (Λ : LabeledSequent L P α) : LabeledSequent L P α :=
  Λ.mapLabel (substLabel u v)

/-- Set $\mathrm{Lab}(\mathcal{R})$ of labels occurring in a multiset of relational atoms. -/
def labelsRel {L α : Type*} (R : Multiset (RelAtom L α)) : Set L :=
  {z | ∃ r ∈ R, z = r.src ∨ z = r.tgt}

/-- Set $\mathrm{Lab}(\Gamma)$ of labels occurring in a multiset of labeled formulas. -/
def labelsCtx {L P α : Type*} (Γ : Multiset (LabeledFormula L P α)) : Set L :=
  {z | ∃ lf ∈ Γ, z = lf.label}

/-- Set $\mathrm{Lab}(\Lambda)$ of labels occurring in a labeled sequent $\Lambda$. -/
def LabeledSequent.labels {L P α : Type*} (Λ : LabeledSequent L P α) : Set L :=
  labelsRel Λ.rels ∪ labelsCtx Λ.ctx ∪ {Λ.conclLabel}

@[simp] theorem labelsRel_zero {L α : Type*} : labelsRel (0 : Multiset (RelAtom L α)) = ∅ := by
  ext z; simp [labelsRel]

@[simp] theorem labelsRel_cons {L α : Type*} (r : RelAtom L α) (R : Multiset (RelAtom L α)) :
    labelsRel (r ::ₘ R) = {r.src, r.tgt} ∪ labelsRel R := by
  ext z; simp [labelsRel, or_assoc]

@[simp] theorem labelsRel_add {L α : Type*} (R₁ R₂ : Multiset (RelAtom L α)) :
    labelsRel (R₁ + R₂) = labelsRel R₁ ∪ labelsRel R₂ := by
  ext z; simp only [labelsRel, Multiset.mem_add, Set.mem_ofPred_eq, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, h₁₂, hz⟩
    exact h₁₂.elim (fun h₁ => Or.inl ⟨r, h₁, hz⟩) (fun h₂ => Or.inr ⟨r, h₂, hz⟩)
  · rintro (⟨r, h₁, hz⟩ | ⟨r, h₂, hz⟩)
    · exact ⟨r, Or.inl h₁, hz⟩
    · exact ⟨r, Or.inr h₂, hz⟩

@[simp] theorem labelsCtx_zero {L P α : Type*} :
    labelsCtx (0 : Multiset (LabeledFormula L P α)) = ∅ := by
  ext z; simp [labelsCtx]

@[simp] theorem labelsCtx_cons {L P α : Type*} (lf : LabeledFormula L P α)
    (Γ : Multiset (LabeledFormula L P α)) :
    labelsCtx (lf ::ₘ Γ) = {lf.label} ∪ labelsCtx Γ := by
  ext z; simp [labelsCtx]

@[simp] theorem labelsCtx_add {L P α : Type*}
    (Γ₁ Γ₂ : Multiset (LabeledFormula L P α)) :
    labelsCtx (Γ₁ + Γ₂) = labelsCtx Γ₁ ∪ labelsCtx Γ₂ := by
  ext z; simp only [labelsCtx, Multiset.mem_add, Set.mem_ofPred_eq, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨lf, h₁₂, hz⟩
    exact h₁₂.elim (fun h₁ => Or.inl ⟨lf, h₁, hz⟩) (fun h₂ => Or.inr ⟨lf, h₂, hz⟩)
  · rintro (⟨lf, h₁, hz⟩ | ⟨lf, h₂, hz⟩)
    · exact ⟨lf, Or.inl h₁, hz⟩
    · exact ⟨lf, Or.inr h₂, hz⟩

/-- The set of labels in a multiset of relational atoms is finite. -/
theorem labelsRel_finite {L α : Type*} (R : Multiset (RelAtom L α)) : (labelsRel R).Finite := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons r R ih => simp only [labelsRel_cons]; exact (Set.toFinite _).union ih

/-- The set of labels in a multiset of labeled formulas is finite. -/
theorem labelsCtx_finite {L P α : Type*} (Γ : Multiset (LabeledFormula L P α)) :
    (labelsCtx Γ).Finite := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | cons lf Γ ih => simp only [labelsCtx_cons]; exact (Set.toFinite _).union ih

/-- The set of labels occurring in any labeled sequent is finite. -/
theorem LabeledSequent.labels_finite {L P α : Type*} (Λ : LabeledSequent L P α) :
    Λ.labels.Finite :=
  ((labelsRel_finite Λ.rels).union (labelsCtx_finite Λ.ctx)).union (Set.finite_singleton _)

/-- Labeled restriction $\Gamma \upharpoonright w := \{A \mid w : A \in \Gamma\}$. -/
noncomputable def restrictLabel {L P α : Type*}
    (Γ : Multiset (LabeledFormula L P α)) (w : L) : Multiset (Formula P α) := by
  classical
  exact (Γ.filter fun lf => lf.label = w).map LabeledFormula.form

@[simp] theorem mem_restrictLabel_iff {L P α : Type*}
    {Γ : Multiset (LabeledFormula L P α)} {w : L} {A : Formula P α} :
    A ∈ restrictLabel Γ w ↔ LabeledFormula.mk w A ∈ Γ := by
  classical
  simp only [restrictLabel, Multiset.mem_map, Multiset.mem_filter]
  constructor
  · rintro ⟨⟨u, B⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨⟨w, A⟩, ⟨h, rfl⟩, rfl⟩

/-- Restriction to a label absent from $\mathrm{Lab}(\Gamma)$ is empty. -/
theorem restrictLabel_eq_zero_of_notMem {L P α : Type*}
    {Γ : Multiset (LabeledFormula L P α)} {w : L} (hw : w ∉ labelsCtx Γ) :
    restrictLabel Γ w = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro A hA
  exact hw ⟨⟨w, A⟩, mem_restrictLabel_iff.mp hA, rfl⟩

/-- Relational atom chain $w R_s u$ witnessing a string $s \in \Sigma^*$ between labels $w$ and
$u$: for $s = \varepsilon$, $w = u$ with empty multiset `0`; for $s = x :: s'$, an atom
$w R_x v$ followed by a chain $v R_{s'} u$. -/
inductive RelChain {L α : Type*} :
    List (ModalChar α) → L → L → Multiset (RelAtom L α) → Prop
  | nil (w : L) : RelChain [] w w 0
  | cons {x : ModalChar α} {s : List (ModalChar α)} {w v u : L} {R : Multiset (RelAtom L α)} :
      RelChain s v u R → RelChain (x :: s) w u (⟨w, x, v⟩ ::ₘ R)

@[simp] theorem relChain_nil_iff {L α : Type*} {w₀ u : L} {R : Multiset (RelAtom L α)} :
    RelChain ([] : List (ModalChar α)) w₀ u R ↔ u = w₀ ∧ R = 0 := by
  constructor
  · rintro ⟨⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .nil u

/-- A relational chain is preserved under any label renaming $f : L \to L'$. -/
theorem RelChain.mapLabel {L L' α : Type*} (f : L → L') {s : List (ModalChar α)} {w₀ u : L}
    {R : Multiset (RelAtom L α)} (h : RelChain s w₀ u R) :
    RelChain s (f w₀) (f u) (R.map (RelAtom.mapLabel f)) := by
  induction h with
  | nil z => rw [Multiset.map_zero]; exact .nil (f z)
  | cons _ ih => rw [Multiset.map_cons]; exact .cons ih

/-- Height-indexed derivability in the labeled sequent calculus $\mathbf{L}_\Sigma(\mathcal{A})$.
Initial rules have height $0$, unary inferences have height $h + 1$, and binary inferences have
height $\max(h_1, h_2) + 1$. -/
inductive LCalcDerivAt {L P α : Type*} (𝒜 : Set (AxiomSchema α)) :
    ℕ → LabeledSequent L P α → Prop
  | id (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α)) (w : L) (p : P) :
      LCalcDerivAt 𝒜 0 ⟨R, ⟨w, .atom p⟩ ::ₘ Γ, w, .atom p⟩
  | botL (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α))
      (w u : L) (A : Formula P α) :
      LCalcDerivAt 𝒜 0 ⟨R, ⟨w, .bot⟩ ::ₘ Γ, u, A⟩
  | serD {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A : Formula P α}
      (hser : AxiomSchema.ser x ∈ 𝒜)
      (hfresh : u ∉ (LabeledSequent.mk R Γ v A).labels) :
      LCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, v, A⟩
  | orL {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {A B C : Formula P α} :
      LCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A⟩ ::ₘ Γ, u, C⟩ →
      LCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      LCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, ⟨w, A.or B⟩ ::ₘ Γ, u, C⟩
  | orR₁ {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} {A₁ : Formula P α} (A₂ : Formula P α) :
      LCalcDerivAt 𝒜 h ⟨R, Γ, w, A₁⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A₁.or A₂⟩
  | orR₂ {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} (A₁ : Formula P α) {A₂ : Formula P α} :
      LCalcDerivAt 𝒜 h ⟨R, Γ, w, A₂⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A₁.or A₂⟩
  | andL {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {A B C : Formula P α} :
      LCalcDerivAt 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.and B⟩ ::ₘ Γ, u, C⟩
  | andR {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} {A B : Formula P α} :
      LCalcDerivAt 𝒜 h₁ ⟨R, Γ, w, A⟩ →
      LCalcDerivAt 𝒜 h₂ ⟨R, Γ, w, B⟩ →
      LCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, Γ, w, A.and B⟩
  | impL {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {A B C : Formula P α} :
      LCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, w, A⟩ →
      LCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      LCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, u, C⟩
  | impR {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} {A B : Formula P α} :
      LCalcDerivAt 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ Γ, w, B⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A.imp B⟩
  | diaL {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A B : Formula P α}
      (hfresh : u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels) :
      LCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ, v, B⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, v, B⟩
  | diaR {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {x : ModalChar α} {A : Formula P α} :
      LCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, u, A⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨⟨w, x, u⟩ ::ₘ R, Γ, w, A.dia x⟩
  | boxR {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {x : ModalChar α} {A : Formula P α}
      (hfresh : u ∉ (LabeledSequent.mk R Γ w (A.box x)).labels) :
      LCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, u, A⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A.box x⟩
  | boxL {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A C : Formula P α} :
      LCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ, v, C⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨⟨w, x, u⟩ ::ₘ R, ⟨w, A.box x⟩ ::ₘ Γ, v, C⟩
  | ipaR {h : ℕ} {R R_s : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {s : List (ModalChar α)} {x : ModalChar α} {w u v : L} {A : Formula P α}
      (hipa : AxiomSchema.ipa s x ∈ 𝒜) (hchain : RelChain s w u R_s)
      (hsub : ∀ r ∈ R_s, r ∈ R) :
      LCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, v, A⟩
  | convR {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A : Formula P α} :
      LCalcDerivAt 𝒜 h ⟨⟨u, x.conv, w⟩ ::ₘ ⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ →
      LCalcDerivAt 𝒜 (h + 1) ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩

/-- Derivability of a labeled sequent in $\mathbf{L}_\Sigma(\mathcal{A})$ with height at most
$h$. -/
def LCalcDerivLe {L P α : Type*} (𝒜 : Set (AxiomSchema α)) (h : ℕ)
    (Λ : LabeledSequent L P α) : Prop :=
  ∃ h' ≤ h, LCalcDerivAt 𝒜 h' Λ

/-- Derivability of a labeled sequent in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
def LCalcDeriv {L P α : Type*} (𝒜 : Set (AxiomSchema α))
    (Λ : LabeledSequent L P α) : Prop :=
  ∃ h, LCalcDerivAt 𝒜 h Λ

/-! ### Sequent Semantics and Relational Forests -/

/-- Satisfaction $M, I \models \mathcal{R}$ of a multiset of relational atoms under a label
interpretation $I : \mathrm{Lab} \to W$. -/
def RelsSat {W P α L : Type*} [Preorder W] (M : BiRelModel W P α) (I : L → W)
    (R : Multiset (RelAtom L α)) : Prop :=
  ∀ r ∈ R, M.rel r.char (I r.src) (I r.tgt)

/-- Satisfaction $M, I \models \Gamma$ of a multiset of labeled formulas under $I$. -/
def CtxSat {W P α L : Type*} [Preorder W] (M : BiRelModel W P α) (I : L → W)
    (Γ : Multiset (LabeledFormula L P α)) : Prop :=
  ∀ lf ∈ Γ, Forces M (I lf.label) lf.form

/-- Satisfaction $M, I \models (\mathcal{R}, \Gamma \vdash w : B)$ of a labeled sequent in a
bi-relational model $M$ under label interpretation $I$. -/
def SequentSat {W P α L : Type*} [Preorder W] (M : BiRelModel W P α) (I : L → W)
    (Λ : LabeledSequent L P α) : Prop :=
  RelsSat M I Λ.rels → CtxSat M I Λ.ctx → Forces M (I Λ.conclLabel) Λ.conclForm

/-- Validity $\models_{\mathcal{A}}^{\Sigma} \Lambda$ of a labeled sequent across all bi-relational
$(\Sigma, \mathcal{A})$-models $M$ and label interpretations $I$. -/
def SequentValid {L : Type w} {P : Type u} {α : Type v}
    (𝒜 : Set (AxiomSchema α)) (Λ : LabeledSequent L P α) : Prop :=
  ∀ (W : Type (max u (max v w))) [Preorder W] (M : BiRelModel W P α),
    IsExtModel 𝒜 M → ∀ I : L → W, SequentSat M I Λ

/-- A multiset $\mathcal{R}$ of relational atoms forms a relational forest (acyclic undirected
skeleton up to exact/converse atom duplication), ensuring that Kripke monotonicity shifts
$I(w) \leq u$ propagate uniquely along $\mathcal{R}$ via (F1) and (F2). -/
inductive IsRelForest {L α : Type*} : Multiset (RelAtom L α) → Prop
  | empty : IsRelForest 0
  | add_leaf_tgt {R : Multiset (RelAtom L α)} {w u : L} {x : ModalChar α} :
      IsRelForest R → u ∉ labelsRel R → w ≠ u → IsRelForest (⟨w, x, u⟩ ::ₘ R)
  | add_leaf_src {R : Multiset (RelAtom L α)} {w u : L} {x : ModalChar α} :
      IsRelForest R → w ∉ labelsRel R → w ≠ u → IsRelForest (⟨w, x, u⟩ ::ₘ R)
  | dup {R : Multiset (RelAtom L α)} {r : RelAtom L α} :
      r ∈ R → IsRelForest R → IsRelForest (r ::ₘ R)
  | conv_dup {R : Multiset (RelAtom L α)} {r : RelAtom L α} :
      r ∈ R → IsRelForest R → IsRelForest (r.conv ::ₘ R)

/-! ### Section 4: Propagation Graphs, Paths, and Refined Labeled Calculi -/

/-- A propagation graph $(V, E)$ with vertex labels $V \subseteq \mathrm{Lab}$ and directed
character-labeled edges $E \subseteq \mathrm{Lab} \times \Sigma \times \mathrm{Lab}$. -/
@[ext]
structure PropGraph (L α : Type*) where
  /-- Set of vertices $V$. -/
  verts : Set L
  /-- Set of directed labeled edges $E$. -/
  edges : Set (L × ModalChar α × L)

/-- The propagation graph $PG(\mathcal{R})$ of a multiset of relational atoms $\mathcal{R}$. -/
def propGraph {L α : Type*} (R : Multiset (RelAtom L α)) : PropGraph L α where
  verts := labelsRel R
  edges := {e | ∃ r ∈ R, e = (r.src, r.char, r.tgt) ∨ e = (r.tgt, r.char.conv, r.src)}

@[simp] theorem propGraph_zero {L α : Type*} :
    propGraph (0 : Multiset (RelAtom L α)) = ⟨∅, ∅⟩ := by
  ext <;> simp [propGraph]

@[simp] theorem propGraph_cons {L α : Type*} (r : RelAtom L α) (R : Multiset (RelAtom L α)) :
    propGraph (r ::ₘ R) =
      ⟨{r.src, r.tgt} ∪ (propGraph R).verts,
        {(r.src, r.char, r.tgt), (r.tgt, r.char.conv, r.src)} ∪ (propGraph R).edges⟩ := by
  ext <;> simp [propGraph, or_assoc]

@[simp] theorem propGraph_singleton {L α : Type*} (w u : L) (x : ModalChar α) :
    propGraph ({⟨w, x, u⟩} : Multiset (RelAtom L α)) =
      ⟨{w, u}, {(w, x, u), (u, x.conv, w)}⟩ := by
  ext z <;> simp [propGraph, labelsRel]

@[simp] theorem propGraph_add {L α : Type*} (R₁ R₂ : Multiset (RelAtom L α)) :
    propGraph (R₁ + R₂) =
      ⟨(propGraph R₁).verts ∪ (propGraph R₂).verts,
        (propGraph R₁).edges ∪ (propGraph R₂).edges⟩ := by
  ext z
  · simp [propGraph]
  · simp only [propGraph, Multiset.mem_add, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, h₁₂, he⟩
      exact h₁₂.elim (fun h₁ => Or.inl ⟨r, h₁, he⟩) (fun h₂ => Or.inr ⟨r, h₂, he⟩)
    · rintro (⟨r, h₁, he⟩ | ⟨r, h₂, he⟩)
      · exact ⟨r, Or.inl h₁, he⟩
      · exact ⟨r, Or.inr h₂, he⟩

/-- Adding the converse atom $u R_{\overline{x}} w$ alongside $w R_x u$ leaves the propagation
graph unchanged. -/
theorem propGraph_conv_cons_eq {L α : Type*} (w u : L) (x : ModalChar α)
    (R : Multiset (RelAtom L α)) :
    propGraph (⟨u, x.conv, w⟩ ::ₘ ⟨w, x, u⟩ ::ₘ R) = propGraph (⟨w, x, u⟩ ::ₘ R) := by
  rw [propGraph_cons, propGraph_cons]
  ext z <;> simp [or_comm, or_left_comm, or_assoc]

/-- Formal vertex sequence $\pi(w, u) = w_1, x_1, w_2, \dots, x_{n-1}, w_n$ between labels $w$
and $u$, including the empty path $\varepsilon(w, w)$. -/
inductive PropPath (L α : Type*) : L → L → Type _
  | emp (w : L) : PropPath L α w w
  | step {w v u : L} (x : ModalChar α) (π : PropPath L α v u) : PropPath L α w u

/-- String $s_\pi(w, u) \in \Sigma^*$ read along a propagation path $\pi(w, u)$. -/
def PropPath.toStr {L α : Type*} : ∀ {w u : L}, PropPath L α w u → List (ModalChar α)
  | _, _, .emp _ => []
  | _, _, .step x π => x :: π.toStr

@[simp] theorem PropPath.toStr_emp {L α : Type*} (w : L) :
    (PropPath.emp w : PropPath L α w w).toStr = [] := rfl

@[simp] theorem PropPath.toStr_step {L α : Type*} {w v u : L} (x : ModalChar α)
    (π : PropPath L α v u) : (PropPath.step (w := w) x π).toStr = x :: π.toStr := rfl

/-- Concatenation of two propagation paths $\pi_1(w, v)$ and $\pi_2(v, u)$. -/
def PropPath.append {L α : Type*} :
    ∀ {w v u : L}, PropPath L α w v → PropPath L α v u → PropPath L α w u
  | _, _, _, .emp _, π₂ => π₂
  | _, _, _, .step x π₁, π₂ => .step x (π₁.append π₂)

@[simp] theorem PropPath.toStr_append {L α : Type*} {w v u : L}
    (π₁ : PropPath L α w v) (π₂ : PropPath L α v u) :
    (π₁.append π₂).toStr = π₁.toStr ++ π₂.toStr := by
  induction π₁ with
  | emp => rfl
  | step x π₁ ih => simp [PropPath.append, ih]

/-- Converse $\overline{\pi}(u, w)$ of a propagation path $\pi(w, u)$. -/
def PropPath.conv {L α : Type*} : ∀ {w u : L}, PropPath L α w u → PropPath L α u w
  | _, _, .emp w => .emp w
  | w, _, .step x π => π.conv.append (.step x.conv (.emp w))

@[simp] theorem PropPath.toStr_conv {L α : Type*} {w u : L} (π : PropPath L α w u) :
    π.conv.toStr = strConv π.toStr := by
  induction π with
  | emp => rfl
  | step x π ih => simp [PropPath.conv, ih]

/-- Predicate asserting that every step of a propagation path $\pi(w, u)$ is a directed edge in
a propagation graph $G$. -/
def PropPath.InGraph {L α : Type*} (G : PropGraph L α) :
    ∀ {w u : L}, PropPath L α w u → Prop
  | _, _, .emp _ => True
  | w, _, .step (v := v) x π => (w, x, v) ∈ G.edges ∧ π.InGraph G

@[simp] theorem PropPath.inGraph_emp {L α : Type*} (G : PropGraph L α) (w : L) :
    (PropPath.emp w : PropPath L α w w).InGraph G := trivial

@[simp] theorem PropPath.inGraph_step {L α : Type*} (G : PropGraph L α) {w v u : L}
    (x : ModalChar α) (π : PropPath L α v u) :
    (PropPath.step (w := w) x π).InGraph G ↔ (w, x, v) ∈ G.edges ∧ π.InGraph G := Iff.rfl

/-- Concatenation of two paths in $G$ remains in $G$. -/
theorem PropPath.InGraph.append {L α : Type*} {G : PropGraph L α} {w v u : L}
    {π₁ : PropPath L α w v} {π₂ : PropPath L α v u}
    (h₁ : π₁.InGraph G) (h₂ : π₂.InGraph G) : (π₁.append π₂).InGraph G := by
  induction π₁ with
  | emp => exact h₂
  | step x π₁ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

/-- Propagation-path side condition
$\exists \pi(w, u) \in G,\; s_\pi(w, u) \in L_{g(\mathcal{A})}(x)$. -/
def HasPropPathInGraph {L α : Type*} (𝒜 : Set (AxiomSchema α)) (G : PropGraph L α)
    (x : ModalChar α) (w u : L) : Prop :=
  ∃ π : PropPath L α w u, π.InGraph G ∧ π.toStr ∈ charLang 𝒜 x

/-- Propagation-path side condition
$\exists \pi(w, u) \in PG(\mathcal{R}),\; s_\pi(w, u) \in L_{g(\mathcal{A})}(x)$ on a multiset of
relational atoms $\mathcal{R}$. -/
def HasPropPath {L α : Type*} (𝒜 : Set (AxiomSchema α)) (R : Multiset (RelAtom L α))
    (x : ModalChar α) (w u : L) : Prop :=
  HasPropPathInGraph 𝒜 (propGraph R) x w u

/-- Any relational atom $w R_x u \in \mathcal{R}$ witnesses `HasPropPath 𝒜 R x w u` via the
1-edge path $w, x, u$. -/
theorem hasPropPath_of_mem_rels {L α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {w u : L} {x : ModalChar α}
    (hmem : RelAtom.mk w x u ∈ R) : HasPropPath 𝒜 R x w u :=
  ⟨.step x (.emp u), ⟨⟨⟨w, x, u⟩, hmem, Or.inl rfl⟩, trivial⟩, singleton_mem_charLang 𝒜 x⟩

/-- Height-indexed derivability in the refined labeled sequent calculus
$\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
inductive RCalcDerivAt {L P α : Type*} (𝒜 : Set (AxiomSchema α)) :
    ℕ → LabeledSequent L P α → Prop
  | id (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α)) (w : L) (p : P) :
      RCalcDerivAt 𝒜 0 ⟨R, ⟨w, .atom p⟩ ::ₘ Γ, w, .atom p⟩
  | botL (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α))
      (w u : L) (A : Formula P α) :
      RCalcDerivAt 𝒜 0 ⟨R, ⟨w, .bot⟩ ::ₘ Γ, u, A⟩
  | serD {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A : Formula P α}
      (hser : AxiomSchema.ser x ∈ 𝒜)
      (hfresh : u ∉ (LabeledSequent.mk R Γ v A).labels) :
      RCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ →
      RCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, v, A⟩
  | orL {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {A B C : Formula P α} :
      RCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A⟩ ::ₘ Γ, u, C⟩ →
      RCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      RCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, ⟨w, A.or B⟩ ::ₘ Γ, u, C⟩
  | orR₁ {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} {A₁ : Formula P α} (A₂ : Formula P α) :
      RCalcDerivAt 𝒜 h ⟨R, Γ, w, A₁⟩ →
      RCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A₁.or A₂⟩
  | orR₂ {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} (A₁ : Formula P α) {A₂ : Formula P α} :
      RCalcDerivAt 𝒜 h ⟨R, Γ, w, A₂⟩ →
      RCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A₁.or A₂⟩
  | andL {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {A B C : Formula P α} :
      RCalcDerivAt 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      RCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.and B⟩ ::ₘ Γ, u, C⟩
  | andR {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} {A B : Formula P α} :
      RCalcDerivAt 𝒜 h₁ ⟨R, Γ, w, A⟩ →
      RCalcDerivAt 𝒜 h₂ ⟨R, Γ, w, B⟩ →
      RCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, Γ, w, A.and B⟩
  | impL {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {A B C : Formula P α} :
      RCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, w, A⟩ →
      RCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      RCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, u, C⟩
  | impR {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} {A B : Formula P α} :
      RCalcDerivAt 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ Γ, w, B⟩ →
      RCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A.imp B⟩
  | diaL {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A B : Formula P α}
      (hfresh : u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels) :
      RCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ, v, B⟩ →
      RCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, v, B⟩
  | boxR {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {x : ModalChar α} {A : Formula P α}
      (hfresh : u ∉ (LabeledSequent.mk R Γ w (A.box x)).labels) :
      RCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, u, A⟩ →
      RCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A.box x⟩
  | propDia {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {x : ModalChar α} {A : Formula P α}
      (hpath : HasPropPath 𝒜 R x w u) :
      RCalcDerivAt 𝒜 h ⟨R, Γ, u, A⟩ →
      RCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A.dia x⟩
  | propBox {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A B : Formula P α}
      (hpath : HasPropPath 𝒜 R x w u) :
      RCalcDerivAt 𝒜 h ⟨R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ, v, B⟩ →
      RCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.box x⟩ ::ₘ Γ, v, B⟩

/-- Derivability in $\mathbf{L}^*_\Sigma(\mathcal{A})$ with height at most $h$. -/
def RCalcDerivLe {L P α : Type*} (𝒜 : Set (AxiomSchema α)) (h : ℕ)
    (Λ : LabeledSequent L P α) : Prop :=
  ∃ h' ≤ h, RCalcDerivAt 𝒜 h' Λ

/-- Derivability in the refined labeled sequent calculus $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
def RCalcDeriv {L P α : Type*} (𝒜 : Set (AxiomSchema α))
    (Λ : LabeledSequent L P α) : Prop :=
  ∃ h, RCalcDerivAt 𝒜 h Λ

/-- Every application of $(\langle x \rangle_r)$ is an instance of $(p_{\langle x \rangle})$. -/
theorem rcalc_diaR_of_mem {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u : L} {x : ModalChar α} {A : Formula P α}
    (hmem : RelAtom.mk w x u ∈ R) (hd : RCalcDerivAt 𝒜 h ⟨R, Γ, u, A⟩) :
    RCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A.dia x⟩ :=
  .propDia (hasPropPath_of_mem_rels hmem) hd

/-- Every application of $([x]_l)$ is an instance of $(p_{[x]})$. -/
theorem rcalc_boxL_of_mem {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u v : L} {x : ModalChar α} {A C : Formula P α}
    (hmem : RelAtom.mk w x u ∈ R)
    (hd : RCalcDerivAt 𝒜 h ⟨R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ, v, C⟩) :
    RCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.box x⟩ ::ₘ Γ, v, C⟩ :=
  .propBox (hasPropPath_of_mem_rels hmem) hd

/-- Concrete propagation step: in $\mathcal{R} = v R_x u, u R_{\overline{y}} w$ under
$\mathcal{A} = \{\mathrm{IPA}(y \overline{x}, z)\}$, the path $w, y, u, \overline{x}, v$ has string
$y \overline{x} \in L_{g(\mathcal{A})}(z)$, licensing an application of $(p_{[z]})$. -/
theorem example1_propBox_step {L P α : Type*} (w u v : L) (x y z : ModalChar α) (p q : P)
    {h : ℕ}
    (hd : RCalcDerivAt ({AxiomSchema.ipa [y, x.conv] z} : Set (AxiomSchema α)) h
      ⟨{⟨v, x, u⟩, ⟨u, y.conv, w⟩},
        ⟨w, (Formula.atom p).box z⟩ ::ₘ ⟨v, .atom p⟩ ::ₘ 0, v, .atom q⟩) :
    RCalcDerivAt ({AxiomSchema.ipa [y, x.conv] z} : Set (AxiomSchema α)) (h + 1)
      ⟨{⟨v, x, u⟩, ⟨u, y.conv, w⟩}, ⟨w, (Formula.atom p).box z⟩ ::ₘ 0, v, .atom q⟩ := by
  refine .propBox ⟨.step (v := u) y (.step (v := v) x.conv (.emp v)), ?_, ?_⟩ hd
  · refine ⟨?_, ?_, trivial⟩
    · simp [propGraph]
    · simp [propGraph]
  · exact .single (OneStepDerives.of_rule (Or.inl (Set.mem_singleton _)))

/-- Height-indexed derivability in the combined calculus
$\mathbf{L}_\Sigma(\mathcal{A}) \cup \mathbf{L}^*_\Sigma(\mathcal{A})$ used during structural
refinement. -/
inductive LRCalcDerivAt {L P α : Type*} (𝒜 : Set (AxiomSchema α)) :
    ℕ → LabeledSequent L P α → Prop
  | id (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α)) (w : L) (p : P) :
      LRCalcDerivAt 𝒜 0 ⟨R, ⟨w, .atom p⟩ ::ₘ Γ, w, .atom p⟩
  | botL (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α))
      (w u : L) (A : Formula P α) :
      LRCalcDerivAt 𝒜 0 ⟨R, ⟨w, .bot⟩ ::ₘ Γ, u, A⟩
  | serD {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A : Formula P α}
      (hser : AxiomSchema.ser x ∈ 𝒜)
      (hfresh : u ∉ (LabeledSequent.mk R Γ v A).labels) :
      LRCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, v, A⟩
  | orL {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {A B C : Formula P α} :
      LRCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A⟩ ::ₘ Γ, u, C⟩ →
      LRCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      LRCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, ⟨w, A.or B⟩ ::ₘ Γ, u, C⟩
  | orR₁ {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} {A₁ : Formula P α} (A₂ : Formula P α) :
      LRCalcDerivAt 𝒜 h ⟨R, Γ, w, A₁⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A₁.or A₂⟩
  | orR₂ {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} (A₁ : Formula P α) {A₂ : Formula P α} :
      LRCalcDerivAt 𝒜 h ⟨R, Γ, w, A₂⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A₁.or A₂⟩
  | andL {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {A B C : Formula P α} :
      LRCalcDerivAt 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.and B⟩ ::ₘ Γ, u, C⟩
  | andR {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} {A B : Formula P α} :
      LRCalcDerivAt 𝒜 h₁ ⟨R, Γ, w, A⟩ →
      LRCalcDerivAt 𝒜 h₂ ⟨R, Γ, w, B⟩ →
      LRCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, Γ, w, A.and B⟩
  | impL {h₁ h₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {A B C : Formula P α} :
      LRCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, w, A⟩ →
      LRCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B⟩ ::ₘ Γ, u, C⟩ →
      LRCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, u, C⟩
  | impR {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w : L} {A B : Formula P α} :
      LRCalcDerivAt 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ Γ, w, B⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A.imp B⟩
  | diaL {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A B : Formula P α}
      (hfresh : u ∉ (LabeledSequent.mk R (⟨w, A.dia x⟩ ::ₘ Γ) v B).labels) :
      LRCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ, v, B⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ, v, B⟩
  | diaR {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {x : ModalChar α} {A : Formula P α} :
      LRCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, u, A⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨⟨w, x, u⟩ ::ₘ R, Γ, w, A.dia x⟩
  | boxR {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {x : ModalChar α} {A : Formula P α}
      (hfresh : u ∉ (LabeledSequent.mk R Γ w (A.box x)).labels) :
      LRCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, u, A⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A.box x⟩
  | boxL {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A C : Formula P α} :
      LRCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ, v, C⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨⟨w, x, u⟩ ::ₘ R, ⟨w, A.box x⟩ ::ₘ Γ, v, C⟩
  | ipaR {h : ℕ} {R R_s : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {s : List (ModalChar α)} {x : ModalChar α} {w u v : L} {A : Formula P α}
      (hipa : AxiomSchema.ipa s x ∈ 𝒜) (hchain : RelChain s w u R_s)
      (hsub : ∀ r ∈ R_s, r ∈ R) :
      LRCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, v, A⟩
  | convR {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A : Formula P α} :
      LRCalcDerivAt 𝒜 h ⟨⟨u, x.conv, w⟩ ::ₘ ⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨⟨w, x, u⟩ ::ₘ R, Γ, v, A⟩
  | propDia {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u : L} {x : ModalChar α} {A : Formula P α}
      (hpath : HasPropPath 𝒜 R x w u) :
      LRCalcDerivAt 𝒜 h ⟨R, Γ, u, A⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w, A.dia x⟩
  | propBox {h : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w u v : L} {x : ModalChar α} {A B : Formula P α}
      (hpath : HasPropPath 𝒜 R x w u) :
      LRCalcDerivAt 𝒜 h ⟨R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ, v, B⟩ →
      LRCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.box x⟩ ::ₘ Γ, v, B⟩

/-- Derivability in $\mathbf{L}_\Sigma(\mathcal{A}) \cup \mathbf{L}^*_\Sigma(\mathcal{A})$. -/
def LRCalcDeriv {L P α : Type*} (𝒜 : Set (AxiomSchema α))
    (Λ : LabeledSequent L P α) : Prop :=
  ∃ h, LRCalcDerivAt 𝒜 h Λ

end Papers.arxiv_2210_17139

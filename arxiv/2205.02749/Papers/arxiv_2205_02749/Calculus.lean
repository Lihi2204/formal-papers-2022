module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02749.Semantics
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Lattice
public import Mathlib.Data.PNat.Basic

/-!
# Nested Sequent Calculi and Soundness for Standpoint Logic

Formalizes the nested sequent systems $\mathsf{NS}(\mathcal{V})$ for propositional standpoint
logic: labeled depth-1 nested sequents $\Gamma \vdash \Sigma_0, (s_1)[\Sigma_1]_{\pi_1}, \dots,
(s_n)[\Sigma_n]_{\pi_n}$, the reflexive-transitive sharpening closure $\preceq^*_\Gamma$ with
universal top $\star$, the formula interpretation $\iota(\Gamma \vdash \Delta)$, the eight-rule
nested calculus $\mathsf{NS}(\mathcal{V})$ and its explicit derivation example, semantic soundness
of $\preceq^*_\Gamma$ and $\mathsf{NS}(\mathcal{V})$ across arbitrary standpoint models, and
analyticity (subformula preservation) of derivations.

## Main declarations

- `Papers.arxiv_2205_02749.Nesting`, `Papers.arxiv_2205_02749.NestedSequent`: labeled depth-1
  nestings and nested sequents, with `NestedSequent.ofImplication`, `NestedSequent.IsFresh`,
  `NestedSequent.freshLabel`, `NestedSequent.HasFormulaInSomeComponent`, and
  `NestedSequent.standpoints`.
- `Papers.arxiv_2205_02749.SharpeningClosure`: reflexive-transitive sharpening relation
  $\preceq^*_\Gamma$ with $s \preceq^*_\Gamma \star$, minimality, monotonicity, and `ReachInGamma`
  characterizations (`sharpeningClosure_iff`, `sharpeningClosure_iff_eq_star_or_reachInGamma`,
  `sharpeningClosure_star_lhs_iff`).
- `Papers.arxiv_2205_02749.Formula.disjMultiset`,
  `Papers.arxiv_2205_02749.NestedSequent.formulaInterpretation`,
  `NestedSequent.ValidInModel`, `NestedSequent.ValidUniv`, `NestedSequent.Valid`: formula
  translation $\iota(\Gamma \vdash \Delta)$ and lifted validity.
- `Papers.arxiv_2205_02749.NSDeriv`, `NestedSequent.Derivable`, `NSDeriv.diaToNesting`:
  inference rules of $\mathsf{NS}(\mathcal{V})$, derivability, and unified $\Diamond_s$ propagation
  helper.
- `Papers.arxiv_2205_02749.example2Deriv`, `example2_validUniv`: explicit five-step nested
  sequent derivation of $s' \preceq s \vdash \Diamond_s \Diamond_\star \neg p \lor \Box_{s'} p$.
- `Papers.arxiv_2205_02749.sharpeningClosure_implies_satisfies`, `NSDeriv.soundUniv`,
  `NestedSequent.Derivable.validUniv`, `NestedSequent.Derivable.valid`, `NSDeriv.analytic`:
  semantic soundness and subformula analyticity of $\mathsf{NS}(\mathcal{V})$.

## Source correspondence

- `calculus.tex` (lines 3--23): `Nesting`, `NestedSequent`,
  `NestedSequent.IsFresh`, `NestedSequent.freshLabel`.
- `calculus.tex` (Definition 5, lines 25--30):
  `SharpeningClosure`, `SharpeningClosure.minimal`,
  `sharpeningClosure_iff_eq_star_or_reachInGamma`.
- `calculus.tex` (Definition 6, lines 40--45):
  `Formula.disjMultiset`, `NestedSequent.formulaInterpretation`, `NestedSequent.Valid`.
- `proofsystemFig.tex` (Figure 2, lines 1--70) and
  `calculus.tex` (lines 51--70): `NSDeriv`, `NestedSequent.Derivable`.
- `calculus.tex` (Example 2, lines 74--90): `example2Implication`,
  `example2Sequent`, `example2Deriv`.
- `calculus.tex` (Lemma 1, lines 96--98):
  `sharpeningClosure_implies_satisfies`.
- `calculus.tex` (Theorem 1, lines 109--111): `NSDeriv.soundUniv`,
  `NestedSequent.Derivable.validUniv`, `NestedSequent.Derivable.valid`.
- `introduction.tex` (lines 72--76): `NSDeriv.premises_subformula`,
  `NSDeriv.analytic`.

## Formalization Notes

None.

-/

public section

namespace Papers.arxiv_2205_02749

universe u v w

/-! ### Nested Sequents and Fresh Labels -/

/-- A labeled nesting $(s)[\Sigma]_\pi$ in the consequent of a nested sequent, consisting of a
standpoint symbol `standpoint`, a multiset of formulae `formulas`, and a positive natural number
label `label`. -/
@[ext]
structure Nesting (P : Type u) (S : Type v) where
  /-- Standpoint symbol $s \in \mathcal{S}$ indexing the modal edge. -/
  standpoint : S
  /-- Multiset $\Sigma$ of formulae in the nesting component. -/
  formulas : Multiset (Formula P S)
  /-- Positive-integer label $\pi \in \mathbb{N}^+$ attached to the nesting. -/
  label : ℕ+
  deriving DecidableEq

/-- A nested sequent $\Gamma \vdash \Sigma_0, (s_1)[\Sigma_1]_{\pi_1}, \dots,
(s_n)[\Sigma_n]_{\pi_n}$ encoding a finite sharpening antecedent $\Gamma$, a root component
multiset $\Sigma_0$, and a multiset of depth-1 labeled nestings. -/
@[ext]
structure NestedSequent (P : Type u) (S : Type v) where
  /-- Finite set $\Gamma$ of sharpening statements in the antecedent. -/
  antecedent : Finset (Sharpening S)
  /-- Multiset $\Sigma_0$ of formulae in the root component. -/
  root : Multiset (Formula P S)
  /-- Multiset of labeled depth-1 nestings $(s_i)[\Sigma_i]_{\pi_i}$. -/
  nestings : Multiset (Nesting P S)
  deriving DecidableEq

namespace NestedSequent

section Basic
variable {P : Type u} {S : Type v}

/-- Embeds a standpoint implication $\bigwedge \Gamma \to \varphi$ as the nested sequent
$\Gamma \vdash \varphi$ with singleton root $\{\varphi\}$ and no nestings. -/
def ofImplication (I : StandpointImplication P S) : NestedSequent P S :=
  ⟨I.antecedent, {I.succedent}, 0⟩

lemma ofImplication_def (I : StandpointImplication P S) :
    ofImplication I = ⟨I.antecedent, {I.succedent}, 0⟩ := by rfl

@[simp, grind =]
lemma ofImplication_antecedent (I : StandpointImplication P S) :
    (ofImplication I).antecedent = I.antecedent := by rfl

@[simp, grind =]
lemma ofImplication_root (I : StandpointImplication P S) :
    (ofImplication I).root = {I.succedent} := by rfl

@[simp, grind =]
lemma ofImplication_nestings (I : StandpointImplication P S) :
    (ofImplication I).nestings = 0 := by rfl

/-- A label `π'` is fresh for `Φ` when no nesting in `Φ.nestings` carries label `π'`. -/
def IsFresh (Φ : NestedSequent P S) (π' : ℕ+) : Prop :=
  ∀ N ∈ Φ.nestings, N.label ≠ π'

lemma isFresh_def (Φ : NestedSequent P S) (π' : ℕ+) :
    Φ.IsFresh π' = ∀ N ∈ Φ.nestings, N.label ≠ π' := by rfl

@[simp, grind =]
lemma isFresh_iff (Φ : NestedSequent P S) (π' : ℕ+) :
    Φ.IsFresh π' ↔ ∀ N ∈ Φ.nestings, N.label ≠ π' := by rfl

/-- Canonical fresh label strictly exceeding every label occurring in `Φ.nestings`. -/
def freshLabel (Φ : NestedSequent P S) : ℕ+ :=
  Nat.succPNat (Φ.nestings.map (fun N ↦ (N.label : ℕ))).sup

lemma freshLabel_def (Φ : NestedSequent P S) :
    Φ.freshLabel = Nat.succPNat (Φ.nestings.map (fun N ↦ (N.label : ℕ))).sup := by rfl

/-- The canonical label `Φ.freshLabel` is always fresh for `Φ`. -/
theorem isFresh_freshLabel (Φ : NestedSequent P S) : Φ.IsFresh Φ.freshLabel := by
  rw [isFresh_iff]
  intro N hN hEq
  have hle : (N.label : ℕ) ≤ (Φ.nestings.map (fun N ↦ (N.label : ℕ))).sup :=
    Multiset.le_sup (Multiset.mem_map_of_mem (fun N ↦ (N.label : ℕ)) hN)
  have hval : (N.label : ℕ) = (Φ.freshLabel : ℕ) := congrArg PNat.val hEq
  rw [freshLabel_def, Nat.succPNat_coe] at hval
  omega

/-- Predicate asserting that `φ` occurs in the root component or in some nesting component of `Φ`.
-/
def HasFormulaInSomeComponent (Φ : NestedSequent P S) (φ : Formula P S) : Prop :=
  φ ∈ Φ.root ∨ ∃ N ∈ Φ.nestings, φ ∈ N.formulas

lemma hasFormulaInSomeComponent_def (Φ : NestedSequent P S) (φ : Formula P S) :
    Φ.HasFormulaInSomeComponent φ = (φ ∈ Φ.root ∨ ∃ N ∈ Φ.nestings, φ ∈ N.formulas) := by rfl

@[simp, grind =]
lemma hasFormulaInSomeComponent_iff (Φ : NestedSequent P S) (φ : Formula P S) :
    Φ.HasFormulaInSomeComponent φ ↔ (φ ∈ Φ.root ∨ ∃ N ∈ Φ.nestings, φ ∈ N.formulas) := by rfl

/-- Finite set of all standpoint symbols occurring anywhere in `Φ` (in its antecedent, root
formulae, nesting labels, or nesting formulae). -/
def standpoints [DecidableEq S] (Φ : NestedSequent P S) : Finset S :=
  Φ.antecedent.biUnion (fun γ ↦ {γ.lhs, γ.rhs}) ∪
    (Φ.root.map Formula.standpoints).sup ∪
    (Φ.nestings.map (fun N ↦ insert N.standpoint (N.formulas.map Formula.standpoints).sup)).sup

lemma standpoints_def [DecidableEq S] (Φ : NestedSequent P S) :
    Φ.standpoints =
      Φ.antecedent.biUnion (fun γ ↦ {γ.lhs, γ.rhs}) ∪
        (Φ.root.map Formula.standpoints).sup ∪
        (Φ.nestings.map
          (fun N ↦ insert N.standpoint (N.formulas.map Formula.standpoints).sup)).sup := by rfl

private lemma mem_multiset_sup_finset {α : Type*} [DecidableEq α]
    (m : Multiset (Finset α)) (x : α) :
    x ∈ m.sup ↔ ∃ A ∈ m, x ∈ A := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.sup_cons]
    simp [ih]

@[simp, grind =]
lemma mem_standpoints_iff [DecidableEq S] (Φ : NestedSequent P S) (s : S) :
    s ∈ Φ.standpoints ↔
      (∃ γ ∈ Φ.antecedent, s = γ.lhs ∨ s = γ.rhs) ∨
      (∃ φ ∈ Φ.root, s ∈ φ.standpoints) ∨
      (∃ N ∈ Φ.nestings, s = N.standpoint ∨ ∃ φ ∈ N.formulas, s ∈ φ.standpoints) := by
  rw [standpoints_def]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    mem_multiset_sup_finset, Multiset.mem_map, exists_exists_and_eq_and, or_assoc]

@[simp, grind =]
lemma standpoints_ofImplication [DecidableEq S] (I : StandpointImplication P S) :
    (ofImplication I).standpoints = I.standpoints := by
  cases I
  ext s
  simp [StandpointImplication.standpoints_def]

end Basic

end NestedSequent

/-! ### Reflexive-Transitive Sharpening Closure (`⪯*_Γ`) -/

/-- The minimal reflexive and transitive relation $\preceq^*_\Gamma$ on `S` containing every
sharpening $s_1 \preceq s_2 \in \Gamma$ as well as $s \preceq^*_\Gamma \star$ for all $s \in S$. -/
inductive SharpeningClosure {S : Type v} (star : S) (Γ : Finset (Sharpening S)) :
    S → S → Prop where
  /-- Inclusion of explicit sharpening statements from `Γ`. -/
  | step {γ : Sharpening S} : γ ∈ Γ → SharpeningClosure star Γ γ.lhs γ.rhs
  /-- Universal standpoint top element $s \preceq^*_\Gamma \star$. -/
  | top (s : S) : SharpeningClosure star Γ s star
  /-- Reflexivity $s \preceq^*_\Gamma s$. -/
  | refl (s : S) : SharpeningClosure star Γ s s
  /-- Transitivity of $\preceq^*_\Gamma$. -/
  | trans {s₁ s₂ s₃ : S} :
      SharpeningClosure star Γ s₁ s₂ → SharpeningClosure star Γ s₂ s₃ →
        SharpeningClosure star Γ s₁ s₃

/-- Minimality of `SharpeningClosure star Γ`: it is contained in every reflexive and transitive
relation on `S` containing `Γ` and `(·, star)`. -/
theorem SharpeningClosure.minimal {S : Type v} {star : S} {Γ : Finset (Sharpening S)}
    (R : S → S → Prop)
    (hstep : ∀ γ ∈ Γ, R γ.lhs γ.rhs)
    (htop : ∀ s : S, R s star)
    (hrefl : ∀ s : S, R s s)
    (htrans : ∀ {a b c : S}, R a b → R b c → R a c)
    {s₁ s₂ : S} (h : SharpeningClosure star Γ s₁ s₂) : R s₁ s₂ := by
  induction h with
  | step hγ => exact hstep _ hγ
  | top s => exact htop s
  | refl s => exact hrefl s
  | trans _ _ ih₁ ih₂ => exact htrans ih₁ ih₂

/-- Monotonicity of `SharpeningClosure` with respect to set inclusion on `Γ`. -/
theorem SharpeningClosure.mono {S : Type v} {star : S} {Γ₁ Γ₂ : Finset (Sharpening S)}
    (hsub : Γ₁ ⊆ Γ₂) {s₁ s₂ : S} (h : SharpeningClosure star Γ₁ s₁ s₂) :
    SharpeningClosure star Γ₂ s₁ s₂ :=
  h.minimal _ (fun _ hγ ↦ .step (hsub hγ)) .top .refl (fun h₁ h₂ ↦ h₁.trans h₂)

/-- Every path in `ReachInGamma Γ` lifts into `SharpeningClosure star Γ`. -/
theorem SharpeningClosure.of_reachInGamma {S : Type v} {star : S}
    {Γ : Finset (Sharpening S)} {s₁ s₂ : S}
    (h : ReachInGamma Γ s₁ s₂) : SharpeningClosure star Γ s₁ s₂ := by
  induction h with
  | refl s => exact .refl s
  | step hγ => exact .step hγ
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Unconditional characterization of `SharpeningClosure star Γ` via `ReachInGamma Γ`. -/
theorem sharpeningClosure_iff {S : Type v} {star : S} {Γ : Finset (Sharpening S)}
    {s₁ s₂ : S} :
    SharpeningClosure star Γ s₁ s₂ ↔
      ReachInGamma Γ s₁ s₂ ∨ s₂ = star ∨ ReachInGamma Γ star s₂ := by
  constructor
  · intro h
    induction h with
    | step hγ => exact Or.inl (.step hγ)
    | top _ => exact Or.inr (Or.inl rfl)
    | refl s => exact Or.inl (.refl s)
    | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with h₁ | rfl | h₁ <;> rcases ih₂ with h₂ | rfl | h₂
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h₂)
      · exact Or.inr (Or.inr h₂)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h₂)
      · exact Or.inr (Or.inr (h₁.trans h₂))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h₂)
  · rintro (h | rfl | h)
    · exact SharpeningClosure.of_reachInGamma h
    · exact .top s₁
    · exact (SharpeningClosure.top s₁).trans (SharpeningClosure.of_reachInGamma h)

private lemma reachInGamma_eq_star_of_star_closed {S : Type v} {star : S}
    {Γ : Finset (Sharpening S)} (hΓ : ∀ γ ∈ Γ, γ.lhs = star → γ.rhs = star)
    {a b : S} (h : ReachInGamma Γ a b) (ha : a = star) : b = star := by
  induction h with
  | refl _ => exact ha
  | step hγ => exact hΓ _ hγ ha
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ ha)

/-- When no sharpening in `Γ` leads from `star` to a non-`star` standpoint (in particular, when
`Γ` omits `star`), `SharpeningClosure star Γ s₁ s₂` holds iff `s₂ = star` or `ReachInGamma Γ s₁ s₂`.
-/
theorem sharpeningClosure_iff_eq_star_or_reachInGamma {S : Type v} {star : S}
    {Γ : Finset (Sharpening S)} (hΓ : ∀ γ ∈ Γ, γ.lhs = star → γ.rhs = star)
    {s₁ s₂ : S} :
    SharpeningClosure star Γ s₁ s₂ ↔ s₂ = star ∨ ReachInGamma Γ s₁ s₂ := by
  rw [sharpeningClosure_iff]
  constructor
  · rintro (h | rfl | h)
    · exact Or.inr h
    · exact Or.inl rfl
    · exact Or.inl (reachInGamma_eq_star_of_star_closed hΓ h rfl)
  · rintro (rfl | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h

/-- When no sharpening in `Γ` leads from `star` to a non-`star` standpoint, `star ⪯*_Γ s` holds iff
`s = star`. -/
theorem sharpeningClosure_star_lhs_iff {S : Type v} {star : S}
    {Γ : Finset (Sharpening S)} (hΓ : ∀ γ ∈ Γ, γ.lhs = star → γ.rhs = star)
    {s : S} :
    SharpeningClosure star Γ star s ↔ s = star := by
  rw [sharpeningClosure_iff_eq_star_or_reachInGamma hΓ]
  exact ⟨fun h ↦ h.elim id (fun hr ↦ reachInGamma_eq_star_of_star_closed hΓ hr rfl), Or.inl⟩

/-! ### Formula Interpretation and Lifted Validity -/

namespace Formula

/-- Finite disjunction $\bigvee \Sigma$ of a multiset of formulae (with $\bigvee \emptyset = \bot$).
-/
noncomputable def disjMultiset {P : Type u} {S : Type v} [Nonempty P]
    (Δ : Multiset (Formula P S)) : Formula P S :=
  Formula.disjList Δ.toList

lemma disjMultiset_def {P : Type u} {S : Type v} [Nonempty P]
    (Δ : Multiset (Formula P S)) :
    Formula.disjMultiset Δ = Formula.disjList Δ.toList := by rfl

@[simp, grind =]
theorem satisfies_disjMultiset {P : Type u} {S : Type v} [Nonempty P] {star : S} {Ω : Type w}
    (Δ : Multiset (Formula P S)) (M : StandpointModel P S star Ω) (π : Ω) :
    (Formula.disjMultiset Δ).Satisfies M π ↔ ∃ φ ∈ Δ, φ.Satisfies M π := by
  rw [disjMultiset_def, Formula.satisfies_disjList _ M]
  simp [Multiset.mem_toList]

end Formula

namespace NestedSequent

/-- Formula interpretation
$\iota(\Gamma \vdash \Sigma_0, (s_1)[\Sigma_1]_{\pi_1}, \dots, (s_n)[\Sigma_n]_{\pi_n}) :=
\bigwedge \Gamma \to \bigvee \Sigma_0 \lor \bigvee_{1 \le i \le n} \Box_{s_i}(\bigvee \Sigma_i)$.
-/
noncomputable def formulaInterpretation {P : Type u} {S : Type v} [Nonempty P]
    (Φ : NestedSequent P S) : StandpointImplication P S :=
  ⟨Φ.antecedent,
    .or (Formula.disjMultiset Φ.root)
      (Formula.disjMultiset
        (Φ.nestings.map fun N ↦ .box N.standpoint (Formula.disjMultiset N.formulas)))⟩

lemma formulaInterpretation_def {P : Type u} {S : Type v} [Nonempty P]
    (Φ : NestedSequent P S) :
    Φ.formulaInterpretation =
      ⟨Φ.antecedent,
        .or (Formula.disjMultiset Φ.root)
          (Formula.disjMultiset
            (Φ.nestings.map fun N ↦ .box N.standpoint (Formula.disjMultiset N.formulas)))⟩ := by
  rfl

@[simp, grind =]
lemma formulaInterpretation_antecedent {P : Type u} {S : Type v} [Nonempty P]
    (Φ : NestedSequent P S) :
    Φ.formulaInterpretation.antecedent = Φ.antecedent := by rfl

/-- Pointwise semantic characterization of `Φ.formulaInterpretation.SatisfiesAt M π`. -/
theorem formulaInterpretation_satisfiesAt_iff {P : Type u} {S : Type v} [Nonempty P]
    {star : S} {Ω : Type w} (Φ : NestedSequent P S) (M : StandpointModel P S star Ω) (π : Ω) :
    Φ.formulaInterpretation.SatisfiesAt M π ↔
      (M.SatisfiesAntecedent Φ.antecedent →
        (∃ φ ∈ Φ.root, φ.Satisfies M π) ∨
        (∃ N ∈ Φ.nestings,
          ∀ π' ∈ M.standpoints N.standpoint, ∃ ψ ∈ N.formulas, ψ.Satisfies M π')) := by
  rw [formulaInterpretation_def, StandpointImplication.satisfiesAt_iff _ M]
  simp only [Formula.satisfies_or, Formula.satisfies_disjMultiset, Multiset.mem_map,
    exists_exists_and_eq_and, Formula.satisfies_box]

/-- Validity of a nested sequent `Φ` in a standpoint model `M` via `Φ.formulaInterpretation`. -/
def ValidInModel {P : Type u} {S : Type v} [Nonempty P] {star : S} {Ω : Type w}
    (Φ : NestedSequent P S) (M : StandpointModel P S star Ω) : Prop :=
  Φ.formulaInterpretation.ValidInModel M

lemma validInModel_def {P : Type u} {S : Type v} [Nonempty P] {star : S} {Ω : Type w}
    (Φ : NestedSequent P S) (M : StandpointModel P S star Ω) :
    Φ.ValidInModel M = Φ.formulaInterpretation.ValidInModel M := by rfl

theorem validInModel_iff {P : Type u} {S : Type v} [Nonempty P] {star : S} {Ω : Type w}
    (Φ : NestedSequent P S) (M : StandpointModel P S star Ω) :
    Φ.ValidInModel M ↔
      ∀ π : Ω, M.SatisfiesAntecedent Φ.antecedent →
        (∃ φ ∈ Φ.root, φ.Satisfies M π) ∨
        (∃ N ∈ Φ.nestings,
          ∀ π' ∈ M.standpoints N.standpoint, ∃ ψ ∈ N.formulas, ψ.Satisfies M π') := by
  rw [validInModel_def, StandpointImplication.validInModel_iff]
  exact forall_congr' fun π ↦ Φ.formulaInterpretation_satisfiesAt_iff M π

/-- Universal validity of a nested sequent `Φ` over standpoint models in `Type w`. -/
def ValidUniv {P : Type u} {S : Type v} [Nonempty P] (star : S)
    (Φ : NestedSequent P S) : Prop :=
  Φ.formulaInterpretation.ValidUniv.{u, v, w} star

lemma validUniv_def {P : Type u} {S : Type v} [Nonempty P] (star : S)
    (Φ : NestedSequent P S) :
    Φ.ValidUniv.{u, v, w} star = Φ.formulaInterpretation.ValidUniv.{u, v, w} star := by rfl

theorem validUniv_iff {P : Type u} {S : Type v} [Nonempty P] (star : S)
    (Φ : NestedSequent P S) :
    Φ.ValidUniv.{u, v, w} star ↔
      ∀ (Ω : Type w) (M : StandpointModel P S star Ω), Φ.ValidInModel M := by
  rw [validUniv_def, StandpointImplication.validUniv_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun M ↦ (validInModel_def Φ M).symm.to_iff

/-- Validity of a nested sequent `Φ` over small standpoint models (`Type 0`). -/
def Valid {P : Type u} {S : Type v} [Nonempty P] (star : S)
    (Φ : NestedSequent P S) : Prop :=
  Φ.formulaInterpretation.Valid star

lemma valid_def {P : Type u} {S : Type v} [Nonempty P] (star : S)
    (Φ : NestedSequent P S) :
    Φ.Valid star = Φ.formulaInterpretation.Valid star := by rfl

theorem valid_iff {P : Type u} {S : Type v} [Nonempty P] (star : S)
    (Φ : NestedSequent P S) :
    Φ.Valid star ↔ Φ.ValidUniv.{u, v, 0} star := by
  rw [valid_def, StandpointImplication.valid_iff, validUniv_def]

/-- Universal validity of `Φ` in any universe `w` implies small-model validity `Φ.Valid star`. -/
theorem valid_of_validUniv {P : Type u} {S : Type v} [Nonempty P] {star : S}
    {Φ : NestedSequent P S} (h : Φ.ValidUniv.{u, v, w} star) : Φ.Valid star := by
  rw [valid_def]
  rw [validUniv_def] at h
  exact StandpointImplication.valid_of_validUniv h

@[simp, grind =]
theorem validInModel_ofImplication_iff {P : Type u} {S : Type v} [Nonempty P]
    {star : S} {Ω : Type w} (I : StandpointImplication P S) (M : StandpointModel P S star Ω) :
    (ofImplication I).ValidInModel M ↔ I.ValidInModel M := by
  rw [validInModel_iff, StandpointImplication.validInModel_iff I]
  refine forall_congr' fun π ↦ ?_
  rw [StandpointImplication.satisfiesAt_iff I]
  simp

/-- Validity of `NestedSequent.ofImplication I` in `Type w` coincides with `I.ValidUniv star`. -/
@[simp, grind =]
theorem validUniv_ofImplication_iff {P : Type u} {S : Type v} [Nonempty P]
    (star : S) (I : StandpointImplication P S) :
    (ofImplication I).ValidUniv.{u, v, w} star ↔ I.ValidUniv.{u, v, w} star := by
  rw [validUniv_iff, StandpointImplication.validUniv_iff star I]
  simp

/-- Small-model validity of `NestedSequent.ofImplication I` coincides with `I.Valid star`. -/
@[simp, grind =]
theorem valid_ofImplication_iff {P : Type u} {S : Type v} [Nonempty P]
    (star : S) (I : StandpointImplication P S) :
    (ofImplication I).Valid star ↔ I.Valid star := by
  rw [valid_iff, StandpointImplication.valid_iff star I, validUniv_ofImplication_iff]

end NestedSequent

/-! ### The Nested Calculus `NS(V)` -/

/-- Derivations in the nested sequent calculus $\mathsf{NS}(\mathcal{V})$ with universal standpoint
`star`. Inference rules retain principal formulae in components when read bottom-up from conclusion
to premise(s). -/
inductive NSDeriv {P : Type u} {S : Type v} (star : S) :
    NestedSequent P S → Type (max u v) where
  /-- Initial rule $\mathsf{id}$ in the root component $\Sigma_0$. -/
  | idRoot {Φ : NestedSequent P S} {p : P} :
      Formula.atom p ∈ Φ.root → Formula.negAtom p ∈ Φ.root → NSDeriv star Φ
  /-- Initial rule $\mathsf{id}$ in a nesting component $(s)[\Sigma]_\pi$. -/
  | idNest {Φ : NestedSequent P S} {N : Nesting P S} {p : P} :
      N ∈ Φ.nestings → Formula.atom p ∈ N.formulas → Formula.negAtom p ∈ N.formulas →
        NSDeriv star Φ
  /-- Disjunction rule $\lor_{\mathsf{r}}$ in the root component $\Sigma_0$. -/
  | orRoot {Φ : NestedSequent P S} {φ ψ : Formula P S} :
      Formula.or φ ψ ∈ Φ.root →
        NSDeriv star ⟨Φ.antecedent, φ ::ₘ ψ ::ₘ Φ.root, Φ.nestings⟩ →
          NSDeriv star Φ
  /-- Disjunction rule $\lor_{\mathsf{r}}$ in a nesting component. -/
  | orNest {Γ : Finset (Sharpening S)} {root : Multiset (Formula P S)}
      {N : Nesting P S} {rest : Multiset (Nesting P S)} {φ ψ : Formula P S} :
      Formula.or φ ψ ∈ N.formulas →
        NSDeriv star ⟨Γ, root, ⟨N.standpoint, φ ::ₘ ψ ::ₘ N.formulas, N.label⟩ ::ₘ rest⟩ →
          NSDeriv star ⟨Γ, root, N ::ₘ rest⟩
  /-- Conjunction rule $\land_{\mathsf{r}}$ in the root component $\Sigma_0$. -/
  | andRoot {Φ : NestedSequent P S} {φ ψ : Formula P S} :
      Formula.and φ ψ ∈ Φ.root →
        NSDeriv star ⟨Φ.antecedent, φ ::ₘ Φ.root, Φ.nestings⟩ →
        NSDeriv star ⟨Φ.antecedent, ψ ::ₘ Φ.root, Φ.nestings⟩ →
          NSDeriv star Φ
  /-- Conjunction rule $\land_{\mathsf{r}}$ in a nesting component. -/
  | andNest {Γ : Finset (Sharpening S)} {root : Multiset (Formula P S)}
      {N : Nesting P S} {rest : Multiset (Nesting P S)} {φ ψ : Formula P S} :
      Formula.and φ ψ ∈ N.formulas →
        NSDeriv star ⟨Γ, root, ⟨N.standpoint, φ ::ₘ N.formulas, N.label⟩ ::ₘ rest⟩ →
        NSDeriv star ⟨Γ, root, ⟨N.standpoint, ψ ::ₘ N.formulas, N.label⟩ ::ₘ rest⟩ →
          NSDeriv star ⟨Γ, root, N ::ₘ rest⟩
  /-- Necessity rule $\Box_s$: appends a fresh nesting $(s)[\varphi]_{\pi'}$ when $\Box_s \varphi$
  occurs in some component. -/
  | box {Φ : NestedSequent P S} {s : S} {φ : Formula P S} {π' : ℕ+} :
      (Formula.box s φ ∈ Φ.root ∨ ∃ N ∈ Φ.nestings, Formula.box s φ ∈ N.formulas) →
        Φ.IsFresh π' →
        NSDeriv star ⟨Φ.antecedent, Φ.root, ⟨s, {φ}, π'⟩ ::ₘ Φ.nestings⟩ →
          NSDeriv star Φ
  /-- Nesting creation rule $\mathsf{n}_s$: appends an empty nesting $(s)[\emptyset]_{\pi'}$ with
  fresh label $\pi'$. -/
  | nest {Φ : NestedSequent P S} (s : S) {π' : ℕ+} :
      Φ.IsFresh π' →
        NSDeriv star ⟨Φ.antecedent, Φ.root, ⟨s, 0, π'⟩ ::ₘ Φ.nestings⟩ →
          NSDeriv star Φ
  /-- Possibility rule $\Diamond^1_s$ propagating $\varphi$ from $\Diamond_s \varphi$ in the root
  component into a nesting `N'` satisfying $s' \preceq^*_\Gamma s$. -/
  | dia₁Root {Γ : Finset (Sharpening S)} {root : Multiset (Formula P S)}
      {N' : Nesting P S} {rest : Multiset (Nesting P S)} {s : S} {φ : Formula P S} :
      Formula.dia s φ ∈ root →
        SharpeningClosure star Γ N'.standpoint s →
        NSDeriv star ⟨Γ, root, ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ rest⟩ →
          NSDeriv star ⟨Γ, root, N' ::ₘ rest⟩
  /-- Possibility rule $\Diamond^1_s$ propagating $\varphi$ from $\Diamond_s \varphi$ in another
  nesting `N₁` into a nesting `N'` satisfying $s' \preceq^*_\Gamma s$. -/
  | dia₁Nest {Γ : Finset (Sharpening S)} {root : Multiset (Formula P S)}
      {N₁ N' : Nesting P S} {rest : Multiset (Nesting P S)} {s : S} {φ : Formula P S} :
      Formula.dia s φ ∈ N₁.formulas →
        SharpeningClosure star Γ N'.standpoint s →
        NSDeriv star ⟨Γ, root, N₁ ::ₘ ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ rest⟩ →
          NSDeriv star ⟨Γ, root, N₁ ::ₘ N' ::ₘ rest⟩
  /-- Possibility rule $\Diamond^2_s$ propagating $\varphi$ within the same nesting `N'` when
  $\Diamond_s \varphi \in \Sigma'$ and $s' \preceq^*_\Gamma s$. -/
  | dia₂ {Γ : Finset (Sharpening S)} {root : Multiset (Formula P S)}
      {N' : Nesting P S} {rest : Multiset (Nesting P S)} {s : S} {φ : Formula P S} :
      Formula.dia s φ ∈ N'.formulas →
        SharpeningClosure star Γ N'.standpoint s →
        NSDeriv star ⟨Γ, root, ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ rest⟩ →
          NSDeriv star ⟨Γ, root, N' ::ₘ rest⟩
  /-- Universal possibility rule $\Diamond_\star$: prepends $\varphi$ to the root component when
  $\Diamond_\star \varphi$ occurs in any component. -/
  | diaStar {Φ : NestedSequent P S} {φ : Formula P S} :
      (Formula.dia star φ ∈ Φ.root ∨ ∃ N ∈ Φ.nestings, Formula.dia star φ ∈ N.formulas) →
        NSDeriv star ⟨Φ.antecedent, φ ::ₘ Φ.root, Φ.nestings⟩ →
          NSDeriv star Φ

/-- Unified $\Diamond_s$ rule application into `N'` combining `dia₁Root`, `dia₂`, and `dia₁Nest`
whenever $\Diamond_s \varphi$ occurs in any component of $\langle \Gamma, \Sigma_0, N' ::ₘ R
\rangle$ and $s' \preceq^*_\Gamma s$. -/
noncomputable def NSDeriv.diaToNesting {P : Type u} {S : Type v} {star : S}
    {Γ : Finset (Sharpening S)} {root : Multiset (Formula P S)}
    {N' : Nesting P S} {rest : Multiset (Nesting P S)} {s : S} {φ : Formula P S}
    (hdia : Formula.dia s φ ∈ root ∨ ∃ N₁ ∈ N' ::ₘ rest, Formula.dia s φ ∈ N₁.formulas)
    (hrel : SharpeningClosure star Γ N'.standpoint s)
    (d : NSDeriv star ⟨Γ, root, ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ rest⟩) :
    NSDeriv star ⟨Γ, root, N' ::ₘ rest⟩ := by
  classical
  by_cases hroot : Formula.dia s φ ∈ root
  · exact .dia₁Root hroot hrel d
  · by_cases hself : Formula.dia s φ ∈ N'.formulas
    · exact .dia₂ hself hrel d
    · have hex : ∃ N₁ ∈ rest, Formula.dia s φ ∈ N₁.formulas := by
        rcases hdia with hr | ⟨N₁, hmem, hφ⟩
        · exact absurd hr hroot
        · rcases Multiset.mem_cons.mp hmem with rfl | hrest
          · exact absurd hφ hself
          · exact ⟨N₁, hrest, hφ⟩
      let N₁ := Classical.choose hex
      have hN₁ : N₁ ∈ rest ∧ Formula.dia s φ ∈ N₁.formulas := Classical.choose_spec hex
      have hsplit : ∃ rest', rest = N₁ ::ₘ rest' := Multiset.exists_cons_of_mem hN₁.1
      let rest' := Classical.choose hsplit
      have hrest' : rest = N₁ ::ₘ rest' := Classical.choose_spec hsplit
      let N'_upd : Nesting P S := ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩
      have hprem :
          (⟨Γ, root, N'_upd ::ₘ rest⟩ : NestedSequent P S) =
            ⟨Γ, root, N₁ ::ₘ N'_upd ::ₘ rest'⟩ := by
        rw [hrest', Multiset.cons_swap]
      have hconc :
          (⟨Γ, root, N₁ ::ₘ N' ::ₘ rest'⟩ : NestedSequent P S) =
            ⟨Γ, root, N' ::ₘ rest⟩ := by
        rw [hrest', Multiset.cons_swap]
      exact hconc ▸ NSDeriv.dia₁Nest hN₁.2 hrel (hprem ▸ d)

/-- Derivability of a nested sequent `Φ` in $\mathsf{NS}(\mathcal{V})$. -/
def NestedSequent.Derivable {P : Type u} {S : Type v} (star : S)
    (Φ : NestedSequent P S) : Prop :=
  Nonempty (NSDeriv star Φ)

lemma NestedSequent.derivable_def {P : Type u} {S : Type v} (star : S)
    (Φ : NestedSequent P S) :
    Φ.Derivable star = Nonempty (NSDeriv star Φ) := by rfl

@[simp, grind =]
lemma NestedSequent.derivable_iff {P : Type u} {S : Type v} (star : S)
    (Φ : NestedSequent P S) :
    Φ.Derivable star ↔ Nonempty (NSDeriv star Φ) := by rfl

/-! ### Explicit Derivation Example (`s' ⪯ s ⊢ ◇_s ◇_* ¬p ∨ □_{s'} p`) -/

/-- Standpoint implication $s' \preceq s \to \Diamond_s \Diamond_\star \neg p \lor \Box_{s'} p$. -/
def example2Implication {P : Type u} {S : Type v} (star s s' : S) (p : P) :
    StandpointImplication P S :=
  ⟨{⟨s', s⟩}, .or (.dia s (.dia star (.negAtom p))) (.box s' (.atom p))⟩

lemma example2Implication_def {P : Type u} {S : Type v} (star s s' : S) (p : P) :
    example2Implication star s s' p =
      ⟨{⟨s', s⟩}, .or (.dia s (.dia star (.negAtom p))) (.box s' (.atom p))⟩ := by rfl

/-- Initial nested sequent $s' \preceq s \vdash \Diamond_s \Diamond_\star \neg p \lor \Box_{s'} p$.
-/
def example2Sequent {P : Type u} {S : Type v} (star s s' : S) (p : P) :
    NestedSequent P S :=
  NestedSequent.ofImplication (example2Implication star s s' p)

lemma example2Sequent_def {P : Type u} {S : Type v} (star s s' : S) (p : P) :
    example2Sequent star s s' p =
      NestedSequent.ofImplication (example2Implication star s s' p) := by rfl

/-- Explicit five-step derivation of
$s' \preceq s \vdash \Diamond_s \Diamond_\star \neg p \lor \Box_{s'} p$ in
$\mathsf{NS}(\mathcal{V})$, applying $\lor_{\mathsf{r}}$, $\Box_{s'}$, $\Diamond^1_s$,
$\Diamond^2_\star$, and $\mathsf{id}$. -/
def example2Deriv {P : Type u} {S : Type v} (star s s' : S) (p : P) :
    NSDeriv star (example2Sequent star s s' p) :=
  .orRoot (φ := .dia s (.dia star (.negAtom p))) (ψ := .box s' (.atom p))
    (by simp [example2Sequent_def, example2Implication_def]) <|
    .box (s := s') (φ := .atom p) (π' := 1)
      (Or.inl (by simp))
      (by simp [example2Sequent_def]) <|
      .dia₁Root (s := s) (φ := .dia star (.negAtom p))
        (by simp)
        (.step (γ := ⟨s', s⟩) (by simp [example2Sequent_def, example2Implication_def])) <|
        .dia₂ (s := star) (φ := .negAtom p)
          (by simp)
          (.top s') <|
          .idNest (N := ⟨s', (.negAtom p) ::ₘ (.dia star (.negAtom p)) ::ₘ {.atom p}, 1⟩)
            (p := p)
            (by simp)
            (by simp)
            (by simp)

/-! ### Soundness of `⪯*_Γ` and `NS(V)` -/

/-- If `M` satisfies all sharpening statements in `Γ` and $s' \preceq^*_\Gamma s$, then `M`
satisfies the sharpening $s' \preceq s$ ($\sigma(s') \subseteq \sigma(s)$). -/
theorem sharpeningClosure_implies_satisfies {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    {Γ : Finset (Sharpening S)} {s' s : S}
    (M : StandpointModel P S star Ω) (hAnt : M.SatisfiesAntecedent Γ)
    (hrel : SharpeningClosure star Γ s' s) :
    (⟨s', s⟩ : Sharpening S).Satisfies M := by
  rw [Sharpening.satisfies_iff]
  induction hrel with
  | step hγ => exact (StandpointModel.satisfiesAntecedent_iff M Γ).mp hAnt _ hγ
  | top _ =>
    intro π _
    exact M.mem_universal π
  | refl _ => exact Set.Subset.rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def ConsequentHoldsAt {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (M : StandpointModel P S star Ω) (π : Ω) (Φ : NestedSequent P S) : Prop :=
  (∃ φ ∈ Φ.root, φ.Satisfies M π) ∨
    (∃ N ∈ Φ.nestings,
      ∀ π' ∈ M.standpoints N.standpoint, ∃ ψ ∈ N.formulas, ψ.Satisfies M π')

private lemma consequentHoldsAt_of_global {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (M : StandpointModel P S star Ω) (π : Ω) {Φ : NestedSequent P S} {χ : Formula P S}
    (hmem : Φ.HasFormulaInSomeComponent χ) (hsat : ∀ π₁ : Ω, χ.Satisfies M π₁) :
    ConsequentHoldsAt M π Φ := by
  rcases hmem with hroot | ⟨N, hN, hform⟩
  · exact Or.inl ⟨χ, hroot, hsat π⟩
  · exact Or.inr ⟨N, hN, fun π' _ ↦ ⟨χ, hform, hsat π'⟩⟩

private lemma consequentHoldsAt_of_add_to_nesting {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (M : StandpointModel P S star Ω) (π : Ω)
    {Γ : Finset (Sharpening S)} {root : Multiset (Formula P S)}
    {N' : Nesting P S} {rest : Multiset (Nesting P S)} {φ : Formula P S}
    (hprem : ConsequentHoldsAt M π
      ⟨Γ, root, ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ rest⟩)
    (hφ : (∃ π'' ∈ M.standpoints N'.standpoint, φ.Satisfies M π'') →
      ConsequentHoldsAt M π ⟨Γ, root, N' ::ₘ rest⟩) :
    ConsequentHoldsAt M π ⟨Γ, root, N' ::ₘ rest⟩ := by
  rcases hprem with hroot | ⟨M_N, hM, hsatN⟩
  · exact Or.inl hroot
  · rcases Multiset.mem_cons.mp hM with hEq | hrest
    · rw [hEq] at hsatN
      by_cases hN' : ∀ π'' ∈ M.standpoints N'.standpoint, ∃ ψ ∈ N'.formulas, ψ.Satisfies M π''
      · exact Or.inr ⟨N', Multiset.mem_cons_self N' rest, hN'⟩
      · push Not at hN'
        obtain ⟨π'', hπ'', hnone⟩ := hN'
        obtain ⟨χ, hχ, hsat⟩ := hsatN π'' hπ''
        rcases Multiset.mem_cons.mp hχ with hEqχ | hχ'
        · rw [hEqχ] at hsat
          exact hφ ⟨π'', hπ'', hsat⟩
        · exact absurd hsat (hnone χ hχ')
    · exact Or.inr ⟨M_N, Multiset.mem_cons_of_mem hrest, hsatN⟩

private lemma consequentHoldsAt_of_nsDeriv {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (M : StandpointModel P S star Ω) (π : Ω) {Φ : NestedSequent P S}
    (d : NSDeriv star Φ) (hAnt : M.SatisfiesAntecedent Φ.antecedent) :
    ConsequentHoldsAt M π Φ := by
  induction d with
  | @idRoot Φ p hatom hneg =>
    by_cases hp : π ∈ M.val p
    · exact Or.inl ⟨.atom p, hatom, hp⟩
    · exact Or.inl ⟨.negAtom p, hneg, hp⟩
  | @idNest Φ N p hN hatom hneg =>
    refine Or.inr ⟨N, hN, fun π' _ ↦ ?_⟩
    by_cases hp : π' ∈ M.val p
    · exact ⟨.atom p, hatom, hp⟩
    · exact ⟨.negAtom p, hneg, hp⟩
  | @orRoot Φ φ ψ hor _ ih =>
    rcases ih hAnt with ⟨χ, hχ, hsat⟩ | hnest
    · simp only [Multiset.mem_cons] at hχ
      rcases hχ with hEq | hEq | hχ
      · exact Or.inl ⟨.or φ ψ, hor, Or.inl (hEq ▸ hsat)⟩
      · exact Or.inl ⟨.or φ ψ, hor, Or.inr (hEq ▸ hsat)⟩
      · exact Or.inl ⟨χ, hχ, hsat⟩
    · exact Or.inr hnest
  | @orNest Γ root N rest φ ψ hor _ ih =>
    rcases ih hAnt with hroot | ⟨M_N, hM, hbox⟩
    · exact Or.inl hroot
    · rcases Multiset.mem_cons.mp hM with hEq | hrest
      · rw [hEq] at hbox
        refine Or.inr ⟨N, Multiset.mem_cons_self N rest, fun π' hπ' ↦ ?_⟩
        obtain ⟨χ, hχ, hsat⟩ := hbox π' hπ'
        simp only [Multiset.mem_cons] at hχ
        rcases hχ with hEqχ | hEqχ | hχ
        · exact ⟨.or φ ψ, hor, Or.inl (hEqχ ▸ hsat)⟩
        · exact ⟨.or φ ψ, hor, Or.inr (hEqχ ▸ hsat)⟩
        · exact ⟨χ, hχ, hsat⟩
      · exact Or.inr ⟨M_N, Multiset.mem_cons_of_mem hrest, hbox⟩
  | @andRoot Φ φ ψ hand _ _ ih₁ ih₂ =>
    by_cases hφ : φ.Satisfies M π
    · by_cases hψ : ψ.Satisfies M π
      · exact Or.inl ⟨.and φ ψ, hand, ⟨hφ, hψ⟩⟩
      · rcases ih₂ hAnt with ⟨χ, hχ, hsat⟩ | hnest
        · rcases Multiset.mem_cons.mp hχ with hEq | hχ'
          · exact absurd (hEq ▸ hsat) hψ
          · exact Or.inl ⟨χ, hχ', hsat⟩
        · exact Or.inr hnest
    · rcases ih₁ hAnt with ⟨χ, hχ, hsat⟩ | hnest
      · rcases Multiset.mem_cons.mp hχ with hEq | hχ'
        · exact absurd (hEq ▸ hsat) hφ
        · exact Or.inl ⟨χ, hχ', hsat⟩
      · exact Or.inr hnest
  | @andNest Γ root N rest φ ψ hand _ _ ih₁ ih₂ =>
    rcases ih₁ hAnt with hroot | ⟨M₁, hM₁, hbox₁⟩
    · exact Or.inl hroot
    · rcases Multiset.mem_cons.mp hM₁ with hEq₁ | hrest₁
      · rw [hEq₁] at hbox₁
        rcases ih₂ hAnt with hroot | ⟨M₂, hM₂, hbox₂⟩
        · exact Or.inl hroot
        · rcases Multiset.mem_cons.mp hM₂ with hEq₂ | hrest₂
          · rw [hEq₂] at hbox₂
            refine Or.inr ⟨N, Multiset.mem_cons_self N rest, fun π' hπ' ↦ ?_⟩
            obtain ⟨χ₁, hχ₁, hsat₁⟩ := hbox₁ π' hπ'
            obtain ⟨χ₂, hχ₂, hsat₂⟩ := hbox₂ π' hπ'
            rcases Multiset.mem_cons.mp hχ₁ with hEqχ₁ | hχ₁'
            · rcases Multiset.mem_cons.mp hχ₂ with hEqχ₂ | hχ₂'
              · exact ⟨.and φ ψ, hand, ⟨hEqχ₁ ▸ hsat₁, hEqχ₂ ▸ hsat₂⟩⟩
              · exact ⟨χ₂, hχ₂', hsat₂⟩
            · exact ⟨χ₁, hχ₁', hsat₁⟩
          · exact Or.inr ⟨M₂, Multiset.mem_cons_of_mem hrest₂, hbox₂⟩
      · exact Or.inr ⟨M₁, Multiset.mem_cons_of_mem hrest₁, hbox₁⟩
  | @box Φ s φ π' hbox _ _ ih =>
    rcases ih hAnt with hroot | ⟨M_N, hM, hsatN⟩
    · exact Or.inl hroot
    · rcases Multiset.mem_cons.mp hM with hEq | hrest
      · rw [hEq] at hsatN
        refine consequentHoldsAt_of_global M π hbox fun _ π'' hπ'' ↦ ?_
        obtain ⟨ψ, hψ, hsat⟩ := hsatN π'' hπ''
        rw [Multiset.mem_singleton] at hψ
        exact hψ ▸ hsat
      · exact Or.inr ⟨M_N, hrest, hsatN⟩
  | @nest Φ s π' _ _ ih =>
    rcases ih hAnt with hroot | ⟨M_N, hM, hsatN⟩
    · exact Or.inl hroot
    · rcases Multiset.mem_cons.mp hM with hEq | hrest
      · rw [hEq] at hsatN
        obtain ⟨π'', hπ''⟩ := M.standpoints_nonempty s
        obtain ⟨ψ, hψ, _⟩ := hsatN π'' hπ''
        simp at hψ
      · exact Or.inr ⟨M_N, hrest, hsatN⟩
  | @dia₁Root Γ root N' rest s φ hdia hrel _ ih =>
    have hsub := (Sharpening.satisfies_iff _ M).mp (sharpeningClosure_implies_satisfies M hAnt hrel)
    refine consequentHoldsAt_of_add_to_nesting M π (ih hAnt) ?_
    rintro ⟨π'', hπ'', hsat⟩
    exact consequentHoldsAt_of_global M π (Or.inl hdia) fun _ ↦ ⟨π'', hsub hπ'', hsat⟩
  | @dia₁Nest Γ root N₁ N' rest s φ hdia hrel _ ih =>
    have hsub := (Sharpening.satisfies_iff _ M).mp (sharpeningClosure_implies_satisfies M hAnt hrel)
    have hprem : ConsequentHoldsAt M π
        ⟨Γ, root, ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ N₁ ::ₘ rest⟩ := by
      simpa only [ConsequentHoldsAt, Multiset.cons_swap] using ih hAnt
    have hconc := consequentHoldsAt_of_add_to_nesting M π hprem fun ⟨π'', hπ'', hsat⟩ ↦
      consequentHoldsAt_of_global M π
        (Or.inr ⟨N₁, Multiset.mem_cons_of_mem (Multiset.mem_cons_self N₁ rest), hdia⟩)
        fun _ ↦ ⟨π'', hsub hπ'', hsat⟩
    simpa only [ConsequentHoldsAt, Multiset.cons_swap] using hconc
  | @dia₂ Γ root N' rest s φ hdia hrel _ ih =>
    have hsub := (Sharpening.satisfies_iff _ M).mp (sharpeningClosure_implies_satisfies M hAnt hrel)
    refine consequentHoldsAt_of_add_to_nesting M π (ih hAnt) ?_
    rintro ⟨π'', hπ'', hsat⟩
    exact consequentHoldsAt_of_global M π
      (Or.inr ⟨N', Multiset.mem_cons_self N' rest, hdia⟩) fun _ ↦ ⟨π'', hsub hπ'', hsat⟩
  | @diaStar Φ φ hdia _ ih =>
    rcases ih hAnt with ⟨χ, hχ, hsat⟩ | hnest
    · rcases Multiset.mem_cons.mp hχ with hEq | hχ'
      · exact consequentHoldsAt_of_global M π hdia fun _ ↦ ⟨π, M.mem_universal π, hEq ▸ hsat⟩
      · exact Or.inl ⟨χ, hχ', hsat⟩
    · exact Or.inr hnest

/-- Soundness of $\mathsf{NS}(\mathcal{V})$: every nested sequent `Φ` with a derivation
`d : NSDeriv star Φ` is universally valid across all standpoint models in `Type w`. -/
theorem NSDeriv.soundUniv {P : Type u} {S : Type v} [Nonempty P] {star : S}
    {Φ : NestedSequent P S} (d : NSDeriv star Φ) : Φ.ValidUniv.{u, v, w} star := by
  rw [NestedSequent.validUniv_iff]
  intro Ω M
  rw [NestedSequent.validInModel_iff]
  intro π hAnt
  exact consequentHoldsAt_of_nsDeriv M π d hAnt

/-- Small-model soundness of `NSDeriv`. -/
theorem NSDeriv.sound {P : Type u} {S : Type v} [Nonempty P] {star : S}
    {Φ : NestedSequent P S} (d : NSDeriv star Φ) : Φ.Valid star :=
  NestedSequent.valid_of_validUniv (d.soundUniv.{u, v, 0})

/-- Every derivable nested sequent is universally valid in `Type w`. -/
theorem NestedSequent.Derivable.validUniv {P : Type u} {S : Type v} [Nonempty P] {star : S}
    {Φ : NestedSequent P S} (h : Φ.Derivable star) : Φ.ValidUniv.{u, v, w} star := by
  rw [NestedSequent.derivable_iff] at h
  obtain ⟨d⟩ := h
  exact d.soundUniv

/-- Every derivable nested sequent is valid over `Type 0` standpoint models. -/
theorem NestedSequent.Derivable.valid {P : Type u} {S : Type v} [Nonempty P] {star : S}
    {Φ : NestedSequent P S} (h : Φ.Derivable star) : Φ.Valid star := by
  rw [NestedSequent.derivable_iff] at h
  obtain ⟨d⟩ := h
  exact d.sound

/-- Universal validity of $s' \preceq s \to \Diamond_s \Diamond_\star \neg p \lor \Box_{s'} p$
obtained via soundness from the explicit derivation `example2Deriv`. -/
theorem example2_validUniv {P : Type u} {S : Type v} [Nonempty P]
    (star s s' : S) (p : P) :
    (example2Implication star s s' p).ValidUniv.{u, v, w} star := by
  rw [← NestedSequent.validUniv_ofImplication_iff, ← example2Sequent_def]
  exact (example2Deriv star s s' p).soundUniv

/-- Consistency of $\mathsf{NS}(\mathcal{V})$: the empty-antecedent falsum sequent
$\emptyset \vdash \bot$ is not derivable whenever `P` is non-empty. -/
theorem bot_not_derivable {P : Type u} {S : Type v} [Nonempty P] (star : S) :
    ¬ (NestedSequent.ofImplication (⟨∅, Formula.bot⟩ : StandpointImplication P S)).Derivable
      star := by
  intro h
  exact bot_not_valid star ((NestedSequent.valid_ofImplication_iff star _).mp h.valid)

/-! ### Analyticity and Subformula Property of `NS(V)` -/

namespace NSDeriv

/-- Immediate premise sequents of the final inference rule in a derivation `d`. -/
def premises {P : Type u} {S : Type v} {star : S} {Φ : NestedSequent P S} :
    NSDeriv star Φ → List (NestedSequent P S)
  | .idRoot _ _ | .idNest _ _ _ => []
  | @orRoot _ _ _ Φ φ ψ _ _ => [⟨Φ.antecedent, φ ::ₘ ψ ::ₘ Φ.root, Φ.nestings⟩]
  | @orNest _ _ _ Γ root N rest φ ψ _ _ =>
      [⟨Γ, root, ⟨N.standpoint, φ ::ₘ ψ ::ₘ N.formulas, N.label⟩ ::ₘ rest⟩]
  | @andRoot _ _ _ Φ φ ψ _ _ _ =>
      [⟨Φ.antecedent, φ ::ₘ Φ.root, Φ.nestings⟩, ⟨Φ.antecedent, ψ ::ₘ Φ.root, Φ.nestings⟩]
  | @andNest _ _ _ Γ root N rest φ ψ _ _ _ =>
      [⟨Γ, root, ⟨N.standpoint, φ ::ₘ N.formulas, N.label⟩ ::ₘ rest⟩,
       ⟨Γ, root, ⟨N.standpoint, ψ ::ₘ N.formulas, N.label⟩ ::ₘ rest⟩]
  | @box _ _ _ Φ s φ π' _ _ _ => [⟨Φ.antecedent, Φ.root, ⟨s, {φ}, π'⟩ ::ₘ Φ.nestings⟩]
  | @nest _ _ _ Φ s π' _ _ => [⟨Φ.antecedent, Φ.root, ⟨s, 0, π'⟩ ::ₘ Φ.nestings⟩]
  | @dia₁Root _ _ _ Γ root N' rest _ φ _ _ _ =>
      [⟨Γ, root, ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ rest⟩]
  | @dia₁Nest _ _ _ Γ root N₁ N' rest _ φ _ _ _ =>
      [⟨Γ, root, N₁ ::ₘ ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ rest⟩]
  | @dia₂ _ _ _ Γ root N' rest _ φ _ _ _ =>
      [⟨Γ, root, ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ rest⟩]
  | @diaStar _ _ _ Φ φ _ _ => [⟨Φ.antecedent, φ ::ₘ Φ.root, Φ.nestings⟩]

/-- Preorder list of all nested sequents occurring anywhere in the derivation tree `d`. -/
def allSequents {P : Type u} {S : Type v} {star : S} {Φ : NestedSequent P S} :
    NSDeriv star Φ → List (NestedSequent P S)
  | .idRoot _ _ | .idNest _ _ _ => [Φ]
  | .orRoot _ d₁ | .orNest _ d₁ | .box _ _ d₁ | .nest _ _ d₁
  | .dia₁Root _ _ d₁ | .dia₁Nest _ _ d₁ | .dia₂ _ _ d₁ | .diaStar _ d₁ =>
      Φ :: d₁.allSequents
  | .andRoot _ d₁ d₂ | .andNest _ d₁ d₂ =>
      Φ :: (d₁.allSequents ++ d₂.allSequents)

private def SubformulaLe {P : Type u} {S : Type v} (Ψ Φ : NestedSequent P S) : Prop :=
  ∀ ⦃ψ : Formula P S⦄, Ψ.HasFormulaInSomeComponent ψ →
    ∃ χ, Φ.HasFormulaInSomeComponent χ ∧ Formula.IsSubformula ψ χ

private lemma subformulaLe_refl {P : Type u} {S : Type v} (Φ : NestedSequent P S) :
    SubformulaLe Φ Φ :=
  fun ψ hψ ↦ ⟨ψ, hψ, .refl ψ⟩

private lemma subformulaLe_trans {P : Type u} {S : Type v} {Φ₁ Φ₂ Φ₃ : NestedSequent P S}
    (h₁₂ : SubformulaLe Φ₁ Φ₂) (h₂₃ : SubformulaLe Φ₂ Φ₃) : SubformulaLe Φ₁ Φ₃ := by
  intro ψ hψ
  obtain ⟨ξ, hξ, hsub₁⟩ := h₁₂ hψ
  obtain ⟨χ, hχ, hsub₂⟩ := h₂₃ hξ
  exact ⟨χ, hχ, hsub₁.trans hsub₂⟩

private lemma subformulaLe_cons_root {P : Type u} {S : Type v}
    {Φ : NestedSequent P S} {φ χ : Formula P S}
    (hχ : Φ.HasFormulaInSomeComponent χ) (hsub : Formula.IsSubformula φ χ) :
    SubformulaLe ⟨Φ.antecedent, φ ::ₘ Φ.root, Φ.nestings⟩ Φ := by
  intro ψ hψ
  rcases (NestedSequent.hasFormulaInSomeComponent_iff _ ψ).mp hψ with hroot | hnest
  · rcases Multiset.mem_cons.mp hroot with rfl | hroot'
    · exact ⟨χ, hχ, hsub⟩
    · exact ⟨ψ, (NestedSequent.hasFormulaInSomeComponent_iff Φ ψ).mpr (Or.inl hroot'), .refl ψ⟩
  · exact ⟨ψ, (NestedSequent.hasFormulaInSomeComponent_iff Φ ψ).mpr (Or.inr hnest), .refl ψ⟩

private lemma subformulaLe_cons_nesting {P : Type u} {S : Type v}
    {Γ : Finset (Sharpening S)} {root : Multiset (Formula P S)}
    {N : Nesting P S} {rest : Multiset (Nesting P S)} {φ χ : Formula P S}
    (hχ : (⟨Γ, root, N ::ₘ rest⟩ : NestedSequent P S).HasFormulaInSomeComponent χ)
    (hsub : Formula.IsSubformula φ χ) :
    SubformulaLe ⟨Γ, root, ⟨N.standpoint, φ ::ₘ N.formulas, N.label⟩ ::ₘ rest⟩
      ⟨Γ, root, N ::ₘ rest⟩ := by
  intro ψ hψ
  rcases (NestedSequent.hasFormulaInSomeComponent_iff _ ψ).mp hψ with hroot | ⟨M_N, hM, hform⟩
  · exact ⟨ψ, (NestedSequent.hasFormulaInSomeComponent_iff _ ψ).mpr (Or.inl hroot), .refl ψ⟩
  · rcases Multiset.mem_cons.mp hM with hEq | hrest
    · rw [hEq] at hform
      rcases Multiset.mem_cons.mp hform with rfl | hform'
      · exact ⟨χ, hχ, hsub⟩
      · exact ⟨ψ, (NestedSequent.hasFormulaInSomeComponent_iff _ ψ).mpr
          (Or.inr ⟨N, Multiset.mem_cons_self N rest, hform'⟩), .refl ψ⟩
    · exact ⟨ψ, (NestedSequent.hasFormulaInSomeComponent_iff _ ψ).mpr
        (Or.inr ⟨M_N, Multiset.mem_cons_of_mem hrest, hform⟩), .refl ψ⟩

/-- Single-step subformula property: every formula occurring in any component of an immediate
premise of `d` is a subformula of some formula occurring in a component of the conclusion `Φ`. -/
theorem premises_subformula {P : Type u} {S : Type v} {star : S}
    {Φ Φ' : NestedSequent P S} (d : NSDeriv star Φ) (hΦ' : Φ' ∈ d.premises)
    {ψ : Formula P S} (hψ : Φ'.HasFormulaInSomeComponent ψ) :
    ∃ χ, Φ.HasFormulaInSomeComponent χ ∧ Formula.IsSubformula ψ χ := by
  revert ψ hψ
  change SubformulaLe Φ' Φ
  cases d with
  | idRoot _ _ | idNest _ _ _ => simp [premises] at hΦ'
  | @orRoot Φ φ₁ φ₂ hor _ =>
    simp only [premises, List.mem_singleton] at hΦ'
    subst hΦ'
    have h₁ : SubformulaLe ⟨Φ.antecedent, φ₂ ::ₘ Φ.root, Φ.nestings⟩ Φ :=
      subformulaLe_cons_root
        ((NestedSequent.hasFormulaInSomeComponent_iff Φ _).mpr (Or.inl hor)) (.orRight (.refl _))
    exact subformulaLe_trans
      (subformulaLe_cons_root (Φ := ⟨Φ.antecedent, φ₂ ::ₘ Φ.root, Φ.nestings⟩)
        ((NestedSequent.hasFormulaInSomeComponent_iff _ _).mpr
          (Or.inl (Multiset.mem_cons_of_mem hor)))
        (.orLeft (.refl _))) h₁
  | @orNest Γ root N rest φ₁ φ₂ hor _ =>
    simp only [premises, List.mem_singleton] at hΦ'
    subst hΦ'
    let N₂ : Nesting P S := ⟨N.standpoint, φ₂ ::ₘ N.formulas, N.label⟩
    have h₁ : SubformulaLe ⟨Γ, root, N₂ ::ₘ rest⟩ ⟨Γ, root, N ::ₘ rest⟩ :=
      subformulaLe_cons_nesting
        ((NestedSequent.hasFormulaInSomeComponent_iff _ _).mpr
          (Or.inr ⟨N, Multiset.mem_cons_self N rest, hor⟩)) (.orRight (.refl _))
    exact subformulaLe_trans
      (subformulaLe_cons_nesting (N := N₂)
        ((NestedSequent.hasFormulaInSomeComponent_iff _ _).mpr
          (Or.inr ⟨N₂, Multiset.mem_cons_self N₂ rest, Multiset.mem_cons_of_mem hor⟩))
        (.orLeft (.refl _))) h₁
  | @andRoot Φ φ₁ φ₂ hand _ _ =>
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hΦ'
    rcases hΦ' with rfl | rfl
    · exact subformulaLe_cons_root
        ((NestedSequent.hasFormulaInSomeComponent_iff Φ _).mpr (Or.inl hand)) (.andLeft (.refl _))
    · exact subformulaLe_cons_root
        ((NestedSequent.hasFormulaInSomeComponent_iff Φ _).mpr (Or.inl hand)) (.andRight (.refl _))
  | @andNest Γ root N rest φ₁ φ₂ hand _ _ =>
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at hΦ'
    rcases hΦ' with rfl | rfl
    · exact subformulaLe_cons_nesting
        ((NestedSequent.hasFormulaInSomeComponent_iff _ _).mpr
          (Or.inr ⟨N, Multiset.mem_cons_self N rest, hand⟩)) (.andLeft (.refl _))
    · exact subformulaLe_cons_nesting
        ((NestedSequent.hasFormulaInSomeComponent_iff _ _).mpr
          (Or.inr ⟨N, Multiset.mem_cons_self N rest, hand⟩)) (.andRight (.refl _))
  | @box Φ s φ π' hbox _ _ =>
    simp only [premises, List.mem_singleton] at hΦ'
    subst hΦ'
    intro ψ hψ
    rcases (NestedSequent.hasFormulaInSomeComponent_iff _ ψ).mp hψ with hroot | ⟨M_N, hM, hform⟩
    · exact ⟨ψ, (NestedSequent.hasFormulaInSomeComponent_iff Φ ψ).mpr (Or.inl hroot), .refl ψ⟩
    · rcases Multiset.mem_cons.mp hM with hEq | hrest
      · rw [hEq, Multiset.mem_singleton] at hform
        subst hform
        exact ⟨.box s ψ, (NestedSequent.hasFormulaInSomeComponent_iff Φ _).mpr hbox,
          .boxSub s (.refl ψ)⟩
      · exact ⟨ψ, (NestedSequent.hasFormulaInSomeComponent_iff Φ ψ).mpr
          (Or.inr ⟨M_N, hrest, hform⟩), .refl ψ⟩
  | @nest Φ s π' _ _ =>
    simp only [premises, List.mem_singleton] at hΦ'
    subst hΦ'
    intro ψ hψ
    rcases (NestedSequent.hasFormulaInSomeComponent_iff _ ψ).mp hψ with hroot | ⟨M_N, hM, hform⟩
    · exact ⟨ψ, (NestedSequent.hasFormulaInSomeComponent_iff Φ ψ).mpr (Or.inl hroot), .refl ψ⟩
    · rcases Multiset.mem_cons.mp hM with hEq | hrest
      · rw [hEq] at hform
        simp at hform
      · exact ⟨ψ, (NestedSequent.hasFormulaInSomeComponent_iff Φ ψ).mpr
          (Or.inr ⟨M_N, hrest, hform⟩), .refl ψ⟩
  | @dia₁Root Γ root N' rest s φ hdia _ _ =>
    simp only [premises, List.mem_singleton] at hΦ'
    subst hΦ'
    exact subformulaLe_cons_nesting
      ((NestedSequent.hasFormulaInSomeComponent_iff _ _).mpr (Or.inl hdia)) (.diaSub s (.refl _))
  | @dia₁Nest Γ root N₁ N' rest s φ hdia _ _ =>
    simp only [premises, List.mem_singleton] at hΦ'
    subst hΦ'
    intro ψ hψ
    have hswap₁ : (⟨Γ, root, N₁ ::ₘ ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ rest⟩ :
        NestedSequent P S).HasFormulaInSomeComponent ψ ↔
      (⟨Γ, root, ⟨N'.standpoint, φ ::ₘ N'.formulas, N'.label⟩ ::ₘ N₁ ::ₘ rest⟩ :
        NestedSequent P S).HasFormulaInSomeComponent ψ := by
      simp [NestedSequent.hasFormulaInSomeComponent_iff, Multiset.cons_swap]
    obtain ⟨χ, hχ, hsub⟩ := subformulaLe_cons_nesting
      ((NestedSequent.hasFormulaInSomeComponent_iff _ _).mpr
        (Or.inr ⟨N₁, Multiset.mem_cons_of_mem (Multiset.mem_cons_self N₁ rest), hdia⟩))
      (.diaSub s (.refl _)) (hswap₁.mp hψ)
    refine ⟨χ, ?_, hsub⟩
    simpa [NestedSequent.hasFormulaInSomeComponent_iff, Multiset.cons_swap] using hχ
  | @dia₂ Γ root N' rest s φ hdia _ _ =>
    simp only [premises, List.mem_singleton] at hΦ'
    subst hΦ'
    exact subformulaLe_cons_nesting
      ((NestedSequent.hasFormulaInSomeComponent_iff _ _).mpr
        (Or.inr ⟨N', Multiset.mem_cons_self N' rest, hdia⟩)) (.diaSub s (.refl _))
  | @diaStar Φ φ hdia _ =>
    simp only [premises, List.mem_singleton] at hΦ'
    subst hΦ'
    exact subformulaLe_cons_root
      ((NestedSequent.hasFormulaInSomeComponent_iff Φ _).mpr hdia) (.diaSub star (.refl _))

private lemma subformulaLe_unary {P : Type u} {S : Type v}
    {Φ Φ₁ Ψ : NestedSequent P S} {rest : List (NestedSequent P S)}
    (hΨ : Ψ ∈ Φ :: rest) (ih : ∀ {Ψ'}, Ψ' ∈ rest → SubformulaLe Ψ' Φ₁)
    (hstep : SubformulaLe Φ₁ Φ) : SubformulaLe Ψ Φ := by
  rcases List.mem_cons.mp hΨ with rfl | hΨ'
  · exact subformulaLe_refl _
  · exact subformulaLe_trans (ih hΨ') hstep

private lemma subformulaLe_binary {P : Type u} {S : Type v}
    {Φ Φ₁ Φ₂ Ψ : NestedSequent P S} {L₁ L₂ : List (NestedSequent P S)}
    (hΨ : Ψ ∈ Φ :: (L₁ ++ L₂))
    (ih₁ : ∀ {Ψ'}, Ψ' ∈ L₁ → SubformulaLe Ψ' Φ₁)
    (ih₂ : ∀ {Ψ'}, Ψ' ∈ L₂ → SubformulaLe Ψ' Φ₂)
    (hstep₁ : SubformulaLe Φ₁ Φ) (hstep₂ : SubformulaLe Φ₂ Φ) : SubformulaLe Ψ Φ := by
  simp only [List.mem_cons, List.mem_append] at hΨ
  rcases hΨ with rfl | hΨ' | hΨ'
  · exact subformulaLe_refl _
  · exact subformulaLe_trans (ih₁ hΨ') hstep₁
  · exact subformulaLe_trans (ih₂ hΨ') hstep₂

/-- Analyticity (subformula property) of $\mathsf{NS}(\mathcal{V})$: every formula occurring in any
component of any nested sequent throughout a derivation `d : NSDeriv star Φ` is a subformula of
some formula occurring in a component of the conclusion `Φ`. -/
theorem analytic {P : Type u} {S : Type v} {star : S}
    {Φ Ψ : NestedSequent P S} (d : NSDeriv star Φ) (hΨ : Ψ ∈ d.allSequents)
    {ψ : Formula P S} (hψ : Ψ.HasFormulaInSomeComponent ψ) :
    ∃ χ, Φ.HasFormulaInSomeComponent χ ∧ Formula.IsSubformula ψ χ := by
  revert ψ hψ
  change SubformulaLe Ψ Φ
  induction d generalizing Ψ with
  | idRoot _ _ | idNest _ _ _ =>
    simp only [allSequents, List.mem_singleton] at hΨ
    exact hΨ ▸ subformulaLe_refl _
  | orRoot hor d₁ ih =>
    exact subformulaLe_unary hΨ ih fun _ ↦
      (NSDeriv.orRoot hor d₁).premises_subformula (by simp [premises])
  | orNest hor d₁ ih =>
    exact subformulaLe_unary hΨ ih fun _ ↦
      (NSDeriv.orNest hor d₁).premises_subformula (by simp [premises])
  | andRoot hand d₁ d₂ ih₁ ih₂ =>
    exact subformulaLe_binary hΨ ih₁ ih₂
      (fun _ ↦ (NSDeriv.andRoot hand d₁ d₂).premises_subformula (by simp [premises]))
      (fun _ ↦ (NSDeriv.andRoot hand d₁ d₂).premises_subformula (by simp [premises]))
  | andNest hand d₁ d₂ ih₁ ih₂ =>
    exact subformulaLe_binary hΨ ih₁ ih₂
      (fun _ ↦ (NSDeriv.andNest hand d₁ d₂).premises_subformula (by simp [premises]))
      (fun _ ↦ (NSDeriv.andNest hand d₁ d₂).premises_subformula (by simp [premises]))
  | box hbox hfresh d₁ ih =>
    exact subformulaLe_unary hΨ ih fun _ ↦
      (NSDeriv.box hbox hfresh d₁).premises_subformula (by simp [premises])
  | nest s hfresh d₁ ih =>
    exact subformulaLe_unary hΨ ih fun _ ↦
      (NSDeriv.nest s hfresh d₁).premises_subformula (by simp [premises])
  | dia₁Root hdia hrel d₁ ih =>
    exact subformulaLe_unary hΨ ih fun _ ↦
      (NSDeriv.dia₁Root hdia hrel d₁).premises_subformula (by simp [premises])
  | dia₁Nest hdia hrel d₁ ih =>
    exact subformulaLe_unary hΨ ih fun _ ↦
      (NSDeriv.dia₁Nest hdia hrel d₁).premises_subformula (by simp [premises])
  | dia₂ hdia hrel d₁ ih =>
    exact subformulaLe_unary hΨ ih fun _ ↦
      (NSDeriv.dia₂ hdia hrel d₁).premises_subformula (by simp [premises])
  | diaStar hdia d₁ ih =>
    exact subformulaLe_unary hΨ ih fun _ ↦
      (NSDeriv.diaStar hdia d₁).premises_subformula (by simp [premises])

/-- In any derivation of an initial implication sequent $\Gamma \vdash \varphi$, every formula in
every component of every sequent in the derivation belongs to $\mathrm{sufo}(\varphi)$. -/
theorem mem_subformulas_of_ofImplication {P : Type u} {S : Type v} [DecidableEq P] [DecidableEq S]
    {star : S} {I : StandpointImplication P S} {Ψ : NestedSequent P S}
    (d : NSDeriv star (NestedSequent.ofImplication I)) (hΨ : Ψ ∈ d.allSequents)
    {ψ : Formula P S} (hψ : Ψ.HasFormulaInSomeComponent ψ) :
    ψ ∈ I.succedent.subformulas := by
  obtain ⟨χ, hχ, hsub⟩ := d.analytic hΨ hψ
  rcases (NestedSequent.hasFormulaInSomeComponent_iff _ χ).mp hχ with hroot | ⟨N, hN, _⟩
  · simp only [NestedSequent.ofImplication_root, Multiset.mem_singleton] at hroot
    subst hroot
    exact (Formula.isSubformula_iff_mem_subformulas ψ I.succedent).mp hsub
  · simp [NestedSequent.ofImplication_nestings] at hN

end NSDeriv

end Papers.arxiv_2205_02749

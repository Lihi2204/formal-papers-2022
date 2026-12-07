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

public import Papers.arxiv_2210_17139.ModalLogic
public import Papers.arxiv_2210_17139.NestedEquivalence

/-!
# Separation and Conservativity over Intuitionistic Modal Logics

Formalizes $x$-extensions, grammar-preserving $x$-extensions, the unconstrained $x$-extension
counterexample, Theorem 11 (`thm:modal-nested-sound-complete`), Separation (`thm:separation`), and
conservativity of $\mathsf{IK_m}(\Sigma, \mathcal{A})$ over $\mathsf{IK}(\mathcal{B})$ (including
Ewald's $\mathsf{IKt}$ over $\mathsf{IK}$) from Section 6.1 of Tim S. Lyon, *"Nested Sequents for
Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard
Lean axioms.

## Main declarations
* `Papers.arxiv_2210_17139.IsXExtension`,
  `Papers.arxiv_2210_17139.IsGrammarPreservingXExtension`,
  `Papers.arxiv_2210_17139.IsXConservativeExtension`: Literal and grammar-preserving
  $x$-extension predicates and conservativity.
* `Papers.arxiv_2210_17139.nikFormulaDeriv_iff_ikModalThm`,
  `Papers.arxiv_2210_17139.nikFormulaDeriv_iff_ikModalEncodedThm`: Soundness and completeness
  of $\mathsf{NIK}(\mathcal{B})$ (`thm:modal-nested-sound-complete`).
* `Papers.arxiv_2210_17139.separation_unconstrained_counterexample`,
  `Papers.arxiv_2210_17139.ncalcFormulaDeriv_iff_nikFormulaDeriv`: Counterexample for
  unconstrained literal $x$-extensions and full Separation (`thm:separation`).
* `Papers.arxiv_2210_17139.ikm_conservative_over_ikModal`,
  `Papers.arxiv_2210_17139.ewald_ikt_conservative_over_ik`: $x$-conservativity and
  conservativity of $\mathsf{IKt}$ over $\mathsf{IK}$ (Corollary 2).

## Source correspondence
* `thm:modal-nested-sound-complete` (`body-6.tex:57-59`) -> `nikFormulaDeriv_iff_ikModalThm`,
  `nikFormulaDeriv_iff_ikModalEncodedThm`
* $x$-extensions & conservativity (`body-6.tex:65-67`) -> `IsXExtension`,
  `IsGrammarPreservingXExtension`, `IsXConservativeExtension`,
  `liftModalAxioms_isGrammarPreservingXExtension`, `isGrammarPreservingXExtension_of_disjoint_heads`
* `thm:separation` (`body-6.tex:71-79`) -> `separation_unconstrained_counterexample`,
  `ncalcFormulaDeriv_iff_nikFormulaDeriv`, `ncalcFormulaDeriv_toFormula_iff_nikFormulaDeriv`
* Corollary 2 (`body-6.tex:82-89`) -> `ikm_conservative_over_ikModal`,
  `ewald_ikt_conservative_over_ik`

## Formalization Notes
In `body-6.tex:65-89`, literal `IsXExtension` constrains only $\mathrm{D}_x$ and HSL axioms
$I^{\overline{x}^n x^k}_x$, leaving non-HSL path axioms with head $x$ (such as
$I^{x\overline{x}}_x$) and $\mathrm{D}_{\overline{x}}$ unconstrained
(`separation_unconstrained_counterexample`). Strengthening to `IsGrammarPreservingXExtension`
restores `thm:separation` and Corollary 2 in full. See `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2210_17139
universe u v w

/-- Literal $x$-extension relation matching $\mathrm{D}_x$ and Horn--Scott--Lemmon axioms. -/
def IsXExtension {α : Type*} (x : ModalChar α) (ℬ : Set ModalAxiomSchema)
    (𝒜 : Set (AxiomSchema α)) : Prop :=
  (ModalAxiomSchema.ser ∈ ℬ ↔ AxiomSchema.ser x ∈ 𝒜) ∧ ∀ n k : ℕ, ModalAxiomSchema.hsl n k ∈ ℬ ↔
    AxiomSchema.ipa (List.replicate n x.conv ++ List.replicate k x) x ∈ 𝒜
@[simp] theorem isXExtension_iff {α : Type*} {x : ModalChar α} {ℬ : Set ModalAxiomSchema}
    {𝒜 : Set (AxiomSchema α)} :
    IsXExtension x ℬ 𝒜 ↔ (ModalAxiomSchema.ser ∈ ℬ ↔ AxiomSchema.ser x ∈ 𝒜) ∧
      ∀ n k : ℕ, ModalAxiomSchema.hsl n k ∈ ℬ ↔
        AxiomSchema.ipa (List.replicate n x.conv ++ List.replicate k x) x ∈ 𝒜 := by rfl
/-- Grammar-preserving $x$-extension: an $x$-extension without $\mathrm{D}_{\overline{x}}$ whose
$x$-propagation language `charLang 𝒜 x` coincides with `charLang (liftModalAxioms x ℬ) x`. -/
def IsGrammarPreservingXExtension {α : Type*} (x : ModalChar α) (ℬ : Set ModalAxiomSchema)
    (𝒜 : Set (AxiomSchema α)) : Prop :=
  IsXExtension x ℬ 𝒜 ∧ AxiomSchema.ser x.conv ∉ 𝒜 ∧ charLang 𝒜 x = charLang (liftModalAxioms x ℬ) x
@[simp] theorem isGrammarPreservingXExtension_iff {α : Type*} {x : ModalChar α}
    {ℬ : Set ModalAxiomSchema} {𝒜 : Set (AxiomSchema α)} :
    IsGrammarPreservingXExtension x ℬ 𝒜 ↔ IsXExtension x ℬ 𝒜 ∧ AxiomSchema.ser x.conv ∉ 𝒜 ∧
      charLang 𝒜 x = charLang (liftModalAxioms x ℬ) x := by rfl
/-- $\mathsf{IK_m}(\Sigma, \mathcal{A})$ is an $x$-conservative extension of
$\mathsf{IK}(\mathcal{B})$ iff every $x$-formula theorem belongs to $\mathsf{IK}(\mathcal{B})$. -/
def IsXConservativeExtension {P : Type u} {α : Type v} (x : ModalChar α)
    (ℬ : Set ModalAxiomSchema) (𝒜 : Set (AxiomSchema α)) : Prop :=
  ∀ F : Formula P α, IsModalCharFormula x F → IKmThm 𝒜 F → IKModalEncodedThm x ℬ F
/-- Equivalent formulation of `IsXConservativeExtension` directly on `ModalFormula P`. -/
theorem isXConservativeExtension_iff_toFormula {P : Type u} {α : Type v} (x : ModalChar α)
    (ℬ : Set ModalAxiomSchema) (𝒜 : Set (AxiomSchema α)) :
    IsXConservativeExtension (P := P) x ℬ 𝒜 ↔
      ∀ A : ModalFormula P, IKmThm 𝒜 (A.toFormula x) → IKModalThm ℬ A := by
  refine ⟨fun h A hA => (ikModalEncodedThm_toFormula_iff x ℬ A).mp
    (h (A.toFormula x) (A.isModalCharFormula_toFormula x) hA), fun h F hF hthm => ?_⟩
  rcases (isModalCharFormula_iff_exists_toFormula x F).mp hF with ⟨A, rfl⟩
  exact (ikModalEncodedThm_toFormula_iff x ℬ A).mpr (h A hthm)
private theorem replicate_conv_append_inj {α : Type*} {x : ModalChar α} :
    ∀ {n k n' k' : ℕ}, List.replicate n x.conv ++ List.replicate k x =
      List.replicate n' x.conv ++ List.replicate k' x → n = n' ∧ k = k'
  | 0, _, 0, _, h => ⟨rfl, by simpa using congrArg List.length h⟩
  | 0, _, _ + 1, _, h => (ModalChar.conv_ne_self x (List.eq_of_mem_replicate
      (by simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append] at h; exact h.symm ▸ List.mem_cons_self))).elim
  | _ + 1, _, 0, _, h => (ModalChar.conv_ne_self x (List.eq_of_mem_replicate
      (by simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append] at h; exact h ▸ List.mem_cons_self))).elim
  | _ + 1, _, _ + 1, _, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact (replicate_conv_append_inj h).imp (congrArg Nat.succ) id
/-- The canonical lifted axiom set `liftModalAxioms x ℬ` is grammar-preserving. -/
theorem liftModalAxioms_isGrammarPreservingXExtension {α : Type*} (x : ModalChar α)
    (ℬ : Set ModalAxiomSchema) : IsGrammarPreservingXExtension x ℬ (liftModalAxioms x ℬ) := by
  rw [isGrammarPreservingXExtension_iff, isXExtension_iff]; simp only [mem_liftModalAxioms_iff]
  refine ⟨⟨⟨fun h => ⟨.ser, h, rfl⟩, ?_⟩, fun n k => ⟨fun h => ⟨.hsl n k, h, rfl⟩, ?_⟩⟩, ?_,
    trivial⟩
  · rintro ⟨b, hb, h⟩; cases b <;> [exact hb; cases h]
  · rintro ⟨b, hb, h⟩; cases b; · cases h
    · injection h with h1 _; rcases replicate_conv_append_inj h1 with ⟨rfl, rfl⟩; exact hb
  · rintro ⟨b, _, h⟩; cases b
    · injection h with h1; exact ModalChar.conv_ne_self x h1.symm
    · cases h
/-- Empty grammar axioms form a grammar-preserving $x$-extension of $\mathsf{IK}(\emptyset)$. -/
theorem empty_isGrammarPreservingXExtension {α : Type*} (x : ModalChar α) :
    IsGrammarPreservingXExtension x ∅ (∅ : Set (AxiomSchema α)) :=
  (show liftModalAxioms x ∅ = ∅ by ext; simp) ▸ liftModalAxioms_isGrammarPreservingXExtension x ∅
/-- Every string in `charLang (liftModalAxioms x ℬ) x` uses only `x` and `x.conv`. -/
theorem mem_pair_of_mem_charLang_liftModalAxioms {α : Type*} {x : ModalChar α}
    {ℬ : Set ModalAxiomSchema} {t : List (ModalChar α)}
    (ht : t ∈ charLang (liftModalAxioms x ℬ) x) : ∀ z ∈ t, z = x ∨ z = x.conv := by
  rw [mem_charLang_iff, grammarDerives_iff_exists_grammarDerivesIn] at ht; rcases ht with ⟨n, hn⟩
  suffices ∀ {m s u}, GrammarDerivesIn (liftModalAxioms x ℬ) m s u →
      (∀ z ∈ s, z = x ∨ z = x.conv) → ∀ z ∈ u, z = x ∨ z = x.conv from
    this hn fun z hz => Or.inl (List.mem_singleton.mp hz)
  intro m s u hder hs; induction hder with
  | zero => exact hs
  | succ _ hstep ih =>
    rcases hstep with ⟨s', t', y, r, hyr, rfl, rfl⟩; intro z hz
    have hr : ∀ w ∈ r, w = x ∨ w = x.conv := by
      rcases mem_grammar_liftModalAxioms_iff.mp hyr with ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
        intro w hw <;> exact (List.mem_append.mp hw).elim (Or.inr ∘ List.eq_of_mem_replicate)
          (Or.inl ∘ List.eq_of_mem_replicate)
    rcases List.mem_append.mp hz with hsr | hzt
    exacts [(List.mem_append.mp hsr).elim (fun h => ih hs z (by simp [h])) (hr z),
      ih hs z (by simp [hzt])]
/-- Under any literal `IsXExtension x ℬ 𝒜`, `grammar (liftModalAxioms x ℬ) ⊆ grammar 𝒜`. -/
theorem IsXExtension.grammar_liftModalAxioms_subset {α : Type*} {x : ModalChar α}
    {ℬ : Set ModalAxiomSchema} {𝒜 : Set (AxiomSchema α)} (hext : IsXExtension x ℬ 𝒜) :
    grammar (liftModalAxioms x ℬ) ⊆ grammar 𝒜 := fun ⟨_, _⟩ hzs => by
  rcases mem_grammar_liftModalAxioms_iff.mp hzs with ⟨n, k, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [mem_grammar_iff.mpr (Or.inl ((hext.2 n k).mp hb)), mem_grammar_iff.mpr (Or.inr
    (by simpa [strConv_append, strConv_replicate, ModalChar.conv_conv] using (hext.2 n k).mp hb))]
/-- Under any literal `IsXExtension x ℬ 𝒜`, `charLang (liftModalAxioms x ℬ) x ⊆ charLang 𝒜 x`. -/
theorem IsXExtension.charLang_liftModalAxioms_subset {α : Type*} {x : ModalChar α}
    {ℬ : Set ModalAxiomSchema} {𝒜 : Set (AxiomSchema α)} (hext : IsXExtension x ℬ 𝒜) :
    charLang (liftModalAxioms x ℬ) x ⊆ charLang 𝒜 x := fun t ht => by
  rw [mem_charLang_iff, grammarDerives_iff_exists_grammarDerivesIn] at ht ⊢
  rcases ht with ⟨n, hn⟩; refine ⟨n, ?_⟩; generalize [x] = s₀ at hn
  induction hn with
  | zero s => exact .zero s
  | succ _ hs ih => rcases hs with ⟨s', t', y, r, hyr, rfl, rfl⟩
                    exact .succ ih ⟨s', t', y, r, hext.grammar_liftModalAxioms_subset hyr, rfl, rfl⟩
/-- Any $x$-extension without $\mathrm{D}_{\overline{x}}$ whose path axioms with head in
$\{x, \overline{x}\}$ all belong to `liftModalAxioms x ℬ` is grammar-preserving. -/
theorem isGrammarPreservingXExtension_of_disjoint_heads {α : Type*} {x : ModalChar α}
    {ℬ : Set ModalAxiomSchema} {𝒜 : Set (AxiomSchema α)} (hext : IsXExtension x ℬ 𝒜)
    (hnser : AxiomSchema.ser x.conv ∉ 𝒜)
    (hheads : ∀ s z, AxiomSchema.ipa s z ∈ 𝒜 → (z = x ∨ z = x.conv) →
      AxiomSchema.ipa s z ∈ liftModalAxioms x ℬ) : IsGrammarPreservingXExtension x ℬ 𝒜 := by
  refine ⟨hext, hnser, Set.Subset.antisymm ?_ hext.charLang_liftModalAxioms_subset⟩
  intro t ht; rw [mem_charLang_iff, grammarDerives_iff_exists_grammarDerivesIn] at ht
  rcases ht with ⟨n, hn⟩
  suffices ∀ {m s u}, GrammarDerivesIn 𝒜 m s u → s = [x] →
      GrammarDerivesIn (liftModalAxioms x ℬ) m s u ∧ ∀ z ∈ u, z = x ∨ z = x.conv from
    mem_charLang_iff.mpr (grammarDerives_iff_exists_grammarDerivesIn.mpr ⟨n, (this hn rfl).1⟩)
  intro m s u hder hs; induction hder with
  | zero => subst hs; exact ⟨.zero [x], fun z hz => Or.inl (List.mem_singleton.mp hz)⟩
  | succ _ hstep ih =>
    rcases ih hs with ⟨ihn, ihmem⟩; rcases hstep with ⟨s', t', y, r, hyr, rfl, rfl⟩
    have hy : y = x ∨ y = x.conv := ihmem y (by simp)
    have hyr' : (y, r) ∈ grammar (liftModalAxioms x ℬ) := (mem_grammar_iff.mp hyr).elim
      (fun h₁ => mem_grammar_iff.mpr (Or.inl (hheads r y h₁ hy))) fun h₂ =>
        mem_grammar_iff.mpr (Or.inr (hheads (strConv r) y.conv h₂ (hy.elim
          (Or.inr ∘ congrArg ModalChar.conv) fun e => Or.inl (by simpa using congrArg (·.conv) e))))
    have hstep' := GrammarDerivesIn.succ ihn ⟨s', t', y, r, hyr', rfl, rfl⟩; subst hs
    exact ⟨hstep', mem_pair_of_mem_charLang_liftModalAxioms
      (mem_charLang_iff.mpr (grammarDerives_iff_exists_grammarDerivesIn.mpr ⟨_, hstep'⟩))⟩
/-- Every derivation in $\mathsf{NIK}(\mathcal{B})$ lifts to $\mathbf{N}^*_\Sigma(\mathcal{A})$
under any literal `IsXExtension x ℬ 𝒜`. -/
theorem NIKDerivAt.toNCalcDerivAt_of_isXExtension {P α : Type*} {ℬ : Set ModalAxiomSchema}
    {𝒜 : Set (AxiomSchema α)} {x : ModalChar α} (hext : IsXExtension x ℬ 𝒜) {h : ℕ}
    {S : FullSeq P α} (hd : NIKDerivAt ℬ x h S) : NCalcDerivAt 𝒜 h S := by
  induction hd with
  | id C p => exact .id C p | botIn C => exact .botIn C | andIn C _ ih => exact .andIn C ih
  | orOut₁ C A₂ _ ih => exact .orOut₁ C A₂ ih | orOut₂ C A₁ _ ih => exact .orOut₂ C A₁ ih
  | orIn C _ _ i₁ i₂ => exact .orIn C i₁ i₂ | diaIn C _ ih => exact .diaIn C ih
  | impOut C _ ih => exact .impOut C ih | serD C hs _ ih => exact .serD C (hext.1.mp hs) ih
  | impIn C _ _ i₁ i₂ => exact .impIn C i₁ i₂ | boxOut C _ ih => exact .boxOut C ih
  | andOut C _ _ i₁ i₂ => exact .andOut C i₁ i₂
  | propDia p₁ p₂ hp _ ih =>
    rcases hp with ⟨π, i, s⟩; exact .propDia p₁ p₂ ⟨π, i, hext.charLang_liftModalAxioms_subset s⟩ ih
  | propBox ha hm hp _ ih =>
    rcases hp with ⟨π, i, s⟩; exact .propBox ha hm ⟨π, i, hext.charLang_liftModalAxioms_subset s⟩ ih

section CounterexampleAndSeparation
private inductive TwoWorld : Type | w0 | w1 deriving DecidableEq
private instance instPreorderTwoWorld : Preorder TwoWorld where
  le := (· = ·); le_refl _ := rfl; le_trans _ _ _ h₁ h₂ := h₁.trans h₂
private def ModalChar.isFwdB {α : Type*} : ModalChar α → Bool | .fwd _ => true | .bwd _ => false
@[simp] private theorem ModalChar.isFwdB_conv {α : Type*} (z : ModalChar α) :
    z.conv.isFwdB = !z.isFwdB := by cases z <;> rfl
@[simp] private theorem ofFormula_eq {P α : Type*} (A : Formula P α) :
    FullSeq.ofFormula A = .here 0 A := rfl
@[simp] private theorem fillOut_eq {P α : Type*} (C : OutputCtx P α) (Δ : LHSSeq P α)
    (A : Formula P α) : C.fillOut Δ A = C.fillFull (.here Δ A) := rfl
@[simp] private theorem fillFull_hole_here {P α : Type*} (Δ₀ Δ : LHSSeq P α) (A : Formula P α) :
    (OutputCtx.hole Δ₀).fillFull (.here Δ A) = .here (Δ₀ + Δ) A := rfl
@[simp] private theorem fill_onSpineOut {P α : Type*} (Δ₀ Δ : LHSSeq P α) (C : Formula P α) :
    (InputCtx.onSpineOut Δ₀ C).fill Δ = .here (Δ₀ + Δ) C := rfl
/-- Unconstrained `IsXExtension` counterexample: for $\mathcal{B} = \emptyset$ and
$\mathcal{A} = \{I^{x\overline{x}}_x\}$, `IsXExtension x ∅ 𝒜` holds, yet
$(\langle x \rangle q \land [x] p) \supset p$ is derivable in $\mathbf{N}^*_\Sigma(\mathcal{A})$
and $\mathsf{IK_m}(\Sigma, \mathcal{A})$ while unprovable in $\mathsf{IK}(\emptyset)$. -/
theorem separation_unconstrained_counterexample {P : Type u} {α : Type v} (x : ModalChar α)
    (p q : P) :
    let 𝒜 : Set (AxiomSchema α) := {AxiomSchema.ipa [x, x.conv] x}
    let A : ModalFormula P :=
      ((ModalFormula.atom q).dia.and (ModalFormula.atom p).box).imp (.atom p)
    IsXExtension x ∅ 𝒜 ∧ NCalcFormulaDeriv 𝒜 (A.toFormula x) ∧ IKmThm 𝒜 (A.toFormula x) ∧
      ¬ IKModalThm ∅ A := by
  intro 𝒜 A; refine ⟨⟨by simp [𝒜], fun n k => ⟨False.elim, fun h => ?_⟩⟩, ?_, ?_, ?_⟩
  · simp only [𝒜, Set.mem_singleton_iff, AxiomSchema.ipa.injEq, and_true] at h
    cases n with
    | zero => exact ModalChar.conv_ne_self x (List.eq_of_mem_replicate
                (by simp only [List.replicate_zero, List.nil_append] at h; rw [h]; simp))
    | succ _ => simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
                exact ModalChar.conv_ne_self x h.1
  · let Fp : Formula P α := .atom p; let Fq : Formula P α := .atom q
    let Δ₁ : LHSSeq P α := .inp (Fp.box x) + .nest x (.inp Fq)
    have hg : IsLHSPropGraph (0 : ℕ) Δ₁ ⟨{0} ∪ ({1} ∪ {0, 1}),
        ∅ ∪ (∅ ∪ {(0, x, 1), (1, x.conv, 0)}), {(0, .inp (Fp.box x))} ∪ {(1, .inp Fq)}⟩ :=
      .comma (.inp 0 (Fp.box x)) (.nest (v := 1) (by decide) (by simp) (.inp 1 Fq)) (by simp)
    have hstr : [x, x.conv] ∈ charLang 𝒜 x := mem_charLang_iff.mpr
      (.single (.of_rule (mem_grammar_iff.mpr (Or.inl (Set.mem_singleton _)))))
    have d1 : NCalcDerivAt 𝒜 1
        ((InputCtx.onSpineOut (.inp (Fp.box x)) Fp).fill (.nest x (.inp Fq))) :=
      .propBox (w := 0) (x := x) (A := Fp) (.inHere (.here hg)) (by simp)
        ⟨.step (v := 1) x (.step (v := 0) x.conv (.emp 0)), by simp, by simpa using hstr⟩
        (.id (.hole Δ₁) p)
    have d2 : NCalcDerivAt 𝒜 2
        ((InputCtx.onSpineOut 0 Fp).fill (.inp (Fq.dia x) + .inp (Fp.box x))) := by
      simpa [add_comm] using NCalcDerivAt.diaIn (.onSpineOut (.inp (Fp.box x)) Fp) d1
    exact ⟨4, by simpa [A, Fp, Fq] using
      NCalcDerivAt.impOut (.hole 0) (NCalcDerivAt.andIn (.onSpineOut 0 Fp) d2)⟩
  · rw [ikmThm_iff_valid]; intro W _ N hN w₀
    refine (forces_imp N w₀ _ _).mpr fun w₁ _ ⟨hdia, hbox⟩ => ?_
    rcases (forces_dia N w₁ x _).mp hdia with ⟨v, hw₁v, _⟩
    exact (forces_box N w₁ x _).mp hbox w₁ w₁ le_rfl
      (hN _ (Set.mem_singleton _) w₁ w₁ ⟨v, hw₁v, ⟨w₁, (N.f3 x w₁ v).mp hw₁v, rfl⟩⟩)
  · intro hthm
    let M2 : BiRelModel TwoWorld P α :=
      { nonempty := ⟨.w0⟩, val := fun a => if a = .w1 then {p, q} else ∅
        rel := fun z a b => if z.isFwdB = x.isFwdB then a = .w0 ∧ b = .w1 else a = .w1 ∧ b = .w0
        f1 := fun _ _ _ _ hr hle => hle ▸ ⟨_, rfl, hr⟩
        f2 := fun _ _ _ _ hle hr => hle ▸ ⟨_, hr, rfl⟩
        f3 := fun z _ _ => by
          rw [ModalChar.isFwdB_conv]; cases z.isFwdB <;> cases x.isFwdB <;> simp [and_comm]
        val_mono := fun _ _ hle _ hp => hle ▸ hp }
    have hvalid := ikmThm_sound (M := M2)
      (by rintro _ h; rw [mem_liftModalAxioms_iff] at h; rcases h with ⟨_, h, _⟩; exact h.elim)
      ((ikModalThm_iff_ikmThm_liftModalAxioms x ∅ A).mp hthm) .w0
    have hp0 : Forces M2 .w0 (.atom p) := (forces_imp M2 .w0 _ _).mp hvalid .w0 le_rfl
      ⟨(forces_dia M2 .w0 x _).mpr ⟨.w1, by simp [M2], by simp [M2]⟩,
       (forces_box M2 .w0 x _).mpr fun w' v' hw' hv' => by
         subst hw'; simp only [M2, ↓reduceIte] at hv'; rcases hv' with ⟨_, rfl⟩; simp [M2]⟩
    simp [M2] at hp0

/-- Denumerable instantiation of `separation_unconstrained_counterexample` over `P = ℕ` and
`α = ℕ`. -/
theorem separation_unconstrained_counterexample_nat :
    let x : ModalChar ℕ := .fwd 0
    let 𝒜 : Set (AxiomSchema ℕ) := {AxiomSchema.ipa [x, x.conv] x}
    let A : ModalFormula ℕ :=
      ((ModalFormula.atom 1).dia.and (ModalFormula.atom 0).box).imp (.atom 0)
    IsXExtension x ∅ 𝒜 ∧ NCalcFormulaDeriv 𝒜 (A.toFormula x) ∧ IKmThm 𝒜 (A.toFormula x) ∧
      ¬ IKModalThm ∅ A :=
  separation_unconstrained_counterexample (.fwd 0) 0 1
variable {P α : Type*}
private theorem fillFull_hole_step (Δ₀ Δ : LHSSeq P α) (x : ModalChar α) (S : FullSeq P α) :
    (OutputCtx.hole Δ₀).fillFull (.step Δ x S) = .step (Δ₀ + Δ) x S := rfl
private theorem fillFull_step (Δ₀ : LHSSeq P α) (x : ModalChar α) (C : OutputCtx P α)
    (S : FullSeq P α) : (OutputCtx.step Δ₀ x C).fillFull S = .step Δ₀ x (C.fillFull S) := rfl
private theorem lhsCtx_fill_hole (Δ₀ Δ : LHSSeq P α) : (LHSCtx.hole Δ₀).fill Δ = Δ₀ + Δ := rfl
private theorem lhsCtx_fill_step (Δ₀ : LHSSeq P α) (x : ModalChar α) (C : LHSCtx P α)
    (Δ : LHSSeq P α) : (LHSCtx.step Δ₀ x C).fill Δ = Δ₀ + .nest x (C.fill Δ) := rfl
private theorem fill_onSpineStep (Δ₀ Δ : LHSSeq P α) (x : ModalChar α) (S : FullSeq P α) :
    (InputCtx.onSpineStep Δ₀ x S).fill Δ = .step (Δ₀ + Δ) x S := rfl
private theorem fill_offSpineOut (Δ₀ Δ : LHSSeq P α) (y : ModalChar α) (lctx : LHSCtx P α)
    (C_out : Formula P α) :
    (InputCtx.offSpineOut Δ₀ y lctx C_out).fill Δ = .here (Δ₀ + .nest y (lctx.fill Δ)) C_out := rfl
private theorem fill_offSpineStep (Δ₀ Δ : LHSSeq P α) (y : ModalChar α) (lctx : LHSCtx P α)
    (x : ModalChar α) (S : FullSeq P α) :
    (InputCtx.offSpineStep Δ₀ y lctx x S).fill Δ = .step (Δ₀ + .nest y (lctx.fill Δ)) x S := rfl
private theorem fill_deeper (Δ₀ Δ : LHSSeq P α) (x : ModalChar α) (sub : InputCtx P α) :
    (InputCtx.deeper Δ₀ x sub).fill Δ = .step Δ₀ x (sub.fill Δ) := rfl
private theorem prune_onSpineStep (Δ₀ : LHSSeq P α) (x : ModalChar α) (S : FullSeq P α) :
    (InputCtx.onSpineStep Δ₀ x S).prune = .hole (Δ₀ + .nest x S.prune) := rfl
private theorem prune_offSpineOut (Δ₀ : LHSSeq P α) (y : ModalChar α) (lctx : LHSCtx P α)
    (C_out : Formula P α) :
    (InputCtx.offSpineOut Δ₀ y lctx C_out).prune = .step Δ₀ y lctx.toOutputCtx := rfl
private theorem prune_offSpineStep (Δ₀ : LHSSeq P α) (y : ModalChar α) (lctx : LHSCtx P α)
    (x : ModalChar α) (S : FullSeq P α) :
    (InputCtx.offSpineStep Δ₀ y lctx x S).prune =
      .step (Δ₀ + .nest x S.prune) y lctx.toOutputCtx := rfl
private theorem prune_deeper (Δ₀ : LHSSeq P α) (x : ModalChar α) (sub : InputCtx P α) :
    (InputCtx.deeper Δ₀ x sub).prune = .step Δ₀ x sub.prune := rfl
@[simp] private def OutputCtx.AllStepsEq (x : ModalChar α) : OutputCtx P α → Prop
  | .hole _ => True
  | .step _ y C => y = x ∧ C.AllStepsEq x
private theorem OutputCtx.allStepsEq_fillFull (x : ModalChar α) (C : OutputCtx P α)
    (S : FullSeq P α) : (C.fillFull S).AllStepsEq x ↔ C.AllStepsEq x ∧ S.AllStepsEq x := by
  induction C with
  | hole _ => cases S <;> simp [OutputCtx.AllStepsEq, fillFull_hole_here, fillFull_hole_step]
  | step _ y C ih => simp [OutputCtx.AllStepsEq, fillFull_step, ih, and_assoc]
@[simp] private theorem OutputCtx.outForm_fillFull (C : OutputCtx P α) (S : FullSeq P α) :
    (C.fillFull S).outForm = S.outForm := by
  induction C with
  | hole _ => cases S <;> rfl
  | step _ _ _ ih => simp [fillFull_step, ih]
private theorem InputCtx.allStepsEq_fill (x : ModalChar α) (C : InputCtx P α)
    (Δ : LHSSeq P α) : (C.fill Δ).AllStepsEq x ↔ (C.fill 0).AllStepsEq x := by
  induction C <;>
    simp [fill_onSpineOut, fill_onSpineStep, fill_offSpineOut, fill_offSpineStep, fill_deeper, *]
private theorem InputCtx.outForm_fill (C : InputCtx P α) (Δ : LHSSeq P α) :
    (C.fill Δ).outForm = (C.fill 0).outForm := by
  induction C <;>
    simp [fill_onSpineOut, fill_onSpineStep, fill_offSpineOut, fill_offSpineStep, fill_deeper, *]
private noncomputable def LHSCtx.pruneNonX (x : ModalChar α) : LHSCtx P α → LHSCtx P α
  | .hole Δ₀ => .hole (LHSSeq.pruneNonX x Δ₀)
  | .step Δ₀ y C => by
      classical exact
        if y = x then .step (LHSSeq.pruneNonX x Δ₀) x (C.pruneNonX x)
        else .hole (LHSSeq.pruneNonX x Δ₀)
private theorem LHSCtx.pruneNonX_fill {x : ModalChar α} {C : LHSCtx P α}
    (hC : C.toOutputCtx.AllStepsEq x) (Δ : LHSSeq P α) :
    LHSSeq.pruneNonX x (C.fill Δ) = (C.pruneNonX x).fill (LHSSeq.pruneNonX x Δ) := by
  induction C with
  | hole Δ₀ => simp [lhsCtx_fill_hole, LHSCtx.pruneNonX]
  | step Δ₀ y C ih =>
    rcases hC with ⟨rfl, hsub⟩
    simp [lhsCtx_fill_step, LHSCtx.pruneNonX, ih hsub]
private theorem LHSCtx.pruneNonX_fill_of_not {x : ModalChar α} {C : LHSCtx P α}
    (hC : ¬ C.toOutputCtx.AllStepsEq x) (Δ : LHSSeq P α) :
    LHSSeq.pruneNonX x (C.fill Δ) = (C.pruneNonX x).fill 0 := by
  induction C with
  | hole _ => exact (hC trivial).elim
  | step Δ₀ y C ih =>
    by_cases hy : y = x
    · subst y
      have hsub : ¬ C.toOutputCtx.AllStepsEq x := fun h => hC ⟨rfl, h⟩
      simp [lhsCtx_fill_step, LHSCtx.pruneNonX, ih hsub]
    · simp [lhsCtx_fill_hole, lhsCtx_fill_step, LHSCtx.pruneNonX, hy, LHSSeq.pruneNonX_nest_ne hy]
private noncomputable def OutputCtx.pruneNonX (x : ModalChar α) : OutputCtx P α → OutputCtx P α
  | .hole Δ₀ => .hole (LHSSeq.pruneNonX x Δ₀)
  | .step Δ₀ y C => .step (LHSSeq.pruneNonX x Δ₀) y (C.pruneNonX x)
@[simp] private theorem OutputCtx.pruneNonX_fillFull (x : ModalChar α) (C : OutputCtx P α)
    (S : FullSeq P α) : (C.fillFull S).pruneNonX x = (C.pruneNonX x).fillFull (S.pruneNonX x) := by
  induction C with
  | hole Δ₀ => cases S <;> simp [fillFull_hole_here, fillFull_hole_step, OutputCtx.pruneNonX]
  | step Δ₀ y C ih => simp [fillFull_step, OutputCtx.pruneNonX, ih]
private theorem OutputCtx.pruneNonX_fillOut (x : ModalChar α) (C : OutputCtx P α)
    (Δ : LHSSeq P α) (A : Formula P α) :
    (C.fillOut Δ A).pruneNonX x = (C.pruneNonX x).fillOut (LHSSeq.pruneNonX x Δ) A :=
  OutputCtx.pruneNonX_fillFull x C (.here Δ A)
private theorem LHSCtx.pruneNonX_toOutputCtx {x : ModalChar α} {C : LHSCtx P α}
    (hC : C.toOutputCtx.AllStepsEq x) :
    (C.pruneNonX x).toOutputCtx = C.toOutputCtx.pruneNonX x := by
  induction C with
  | hole Δ₀ => simp [LHSCtx.pruneNonX, OutputCtx.pruneNonX]
  | step Δ₀ y C ih =>
    rcases hC with ⟨rfl, hsub⟩
    simp [LHSCtx.pruneNonX, OutputCtx.pruneNonX, ih hsub]
private noncomputable def InputCtx.pruneNonX (x : ModalChar α) : InputCtx P α → InputCtx P α
  | .onSpineOut Δ₀ B => .onSpineOut (LHSSeq.pruneNonX x Δ₀) B
  | .onSpineStep Δ₀ w S => .onSpineStep (LHSSeq.pruneNonX x Δ₀) w (S.pruneNonX x)
  | .offSpineOut Δ₀ y lctx B => by
      classical exact
        if y = x then .offSpineOut (LHSSeq.pruneNonX x Δ₀) x (lctx.pruneNonX x) B
        else .onSpineOut (LHSSeq.pruneNonX x Δ₀) B
  | .offSpineStep Δ₀ y lctx w S => by
      classical exact
        if y = x then .offSpineStep (LHSSeq.pruneNonX x Δ₀) x (lctx.pruneNonX x) w (S.pruneNonX x)
        else .onSpineStep (LHSSeq.pruneNonX x Δ₀) w (S.pruneNonX x)
  | .deeper Δ₀ w sub => .deeper (LHSSeq.pruneNonX x Δ₀) w (sub.pruneNonX x)
private theorem InputCtx.pruneNonX_fill {x : ModalChar α} {C : InputCtx P α}
    (hC : C.prune.AllStepsEq x) (Δ : LHSSeq P α) :
    (C.fill Δ).pruneNonX x = (C.pruneNonX x).fill (LHSSeq.pruneNonX x Δ) := by
  induction C with
  | onSpineOut Δ₀ B => simp [fill_onSpineOut, InputCtx.pruneNonX]
  | onSpineStep Δ₀ w S => simp [fill_onSpineStep, InputCtx.pruneNonX]
  | offSpineOut Δ₀ y lctx B =>
    rcases hC with ⟨rfl, hsub⟩
    simp [fill_offSpineOut, InputCtx.pruneNonX, LHSCtx.pruneNonX_fill hsub]
  | offSpineStep Δ₀ y lctx w S =>
    rcases hC with ⟨rfl, hsub⟩
    simp [fill_offSpineStep, InputCtx.pruneNonX, LHSCtx.pruneNonX_fill hsub]
  | deeper Δ₀ w sub ih =>
    rcases hC with ⟨rfl, hsub⟩
    simp [fill_deeper, InputCtx.pruneNonX, ih hsub]
private theorem InputCtx.pruneNonX_fill_of_not {x : ModalChar α} {C : InputCtx P α}
    (hSa : (C.fill 0).AllStepsEq x) (hC : ¬ C.prune.AllStepsEq x) (Δ : LHSSeq P α) :
    (C.fill Δ).pruneNonX x = (C.pruneNonX x).fill 0 := by
  induction C with
  | onSpineOut _ _ | onSpineStep _ _ _ => exact (hC trivial).elim
  | offSpineOut Δ₀ y lctx B =>
    by_cases hy : y = x
    · subst y
      have hsub : ¬ lctx.toOutputCtx.AllStepsEq x := fun h => hC ⟨rfl, h⟩
      simp [fill_offSpineOut, InputCtx.pruneNonX, LHSCtx.pruneNonX_fill_of_not hsub]
    · simp [fill_offSpineOut, fill_onSpineOut, InputCtx.pruneNonX, hy,
        LHSSeq.pruneNonX_nest_ne hy]
  | offSpineStep Δ₀ y lctx w S =>
    by_cases hy : y = x
    · subst y
      have hsub : ¬ lctx.toOutputCtx.AllStepsEq x := fun h => hC ⟨rfl, h⟩
      simp [fill_offSpineStep, InputCtx.pruneNonX, LHSCtx.pruneNonX_fill_of_not hsub]
    · simp [fill_offSpineStep, fill_onSpineStep, InputCtx.pruneNonX, hy,
        LHSSeq.pruneNonX_nest_ne hy]
  | deeper Δ₀ w sub ih =>
    rcases hSa with ⟨hw, hsubS⟩; subst w
    have hsub : ¬ sub.prune.AllStepsEq x := fun h => hC ⟨rfl, h⟩
    simp [fill_deeper, InputCtx.pruneNonX, ih hsubS hsub]
private theorem FullSeq.prune_pruneNonX {x : ModalChar α} {S : FullSeq P α} (hS : S.AllStepsEq x) :
    (S.pruneNonX x).prune = LHSSeq.pruneNonX x S.prune := by
  induction S with
  | here Δ A => rfl
  | step Δ w S ih =>
    rcases hS with ⟨rfl, hsub⟩
    simp [ih hsub]
private theorem InputCtx.pruneNonX_prune {x : ModalChar α} {C : InputCtx P α}
    (hC : C.prune.AllStepsEq x) (hSa : (C.fill 0).AllStepsEq x) :
    (C.pruneNonX x).prune = (C.prune).pruneNonX x := by
  induction C with
  | onSpineOut Δ₀ B => rfl
  | onSpineStep Δ₀ w S =>
    rcases hSa with ⟨rfl, hS⟩
    simp [InputCtx.pruneNonX, prune_onSpineStep, OutputCtx.pruneNonX, FullSeq.prune_pruneNonX hS]
  | offSpineOut Δ₀ y lctx B =>
    rcases hC with ⟨rfl, hsub⟩
    simp [InputCtx.pruneNonX, prune_offSpineOut, OutputCtx.pruneNonX,
      LHSCtx.pruneNonX_toOutputCtx hsub]
  | offSpineStep Δ₀ y lctx w S =>
    rcases hC with ⟨rfl, hsub⟩; rcases hSa with ⟨rfl, hS⟩
    simp [InputCtx.pruneNonX, prune_offSpineStep, OutputCtx.pruneNonX, FullSeq.prune_pruneNonX hS,
      LHSCtx.pruneNonX_toOutputCtx hsub]
  | deeper Δ₀ w sub ih =>
    rcases hC with ⟨rfl, hsub⟩; rcases hSa with ⟨_, hSa'⟩
    simp [InputCtx.pruneNonX, prune_deeper, OutputCtx.pruneNonX, ih hsub hSa']
private def noFormAux : ℕ → LHSSeq P α →+ ℕ
  | 0 => 0 | k + 1 => LHSSeq.fold (fun _ => 1) fun _ sub => noFormAux k sub
private def NoFormulas (Δ : LHSSeq P α) : Prop := ∀ k, noFormAux k Δ = 0
@[simp] private theorem noFormulas_zero : NoFormulas (0 : LHSSeq P α) := fun _ => map_zero _
@[simp] private theorem noFormulas_add (Δ₁ Δ₂ : LHSSeq P α) :
    NoFormulas (Δ₁ + Δ₂) ↔ NoFormulas Δ₁ ∧ NoFormulas Δ₂ := by
  simp [NoFormulas, Nat.add_eq_zero_iff, forall_and]
@[simp] private theorem noFormulas_inp (A : Formula P α) : NoFormulas (.inp A) ↔ False :=
  ⟨fun h => by have h1 := h 1; simp [noFormAux] at h1, False.elim⟩
@[simp] private theorem noFormulas_nest (y : ModalChar α) (sub : LHSSeq P α) :
    NoFormulas (.nest y sub) ↔ NoFormulas sub :=
  ⟨fun h k => by simpa [noFormAux] using h (k + 1),
   fun h k => by cases k with | zero => rfl | succ k => simpa [noFormAux] using h k⟩
private noncomputable def goodAux (x : ModalChar α) : ℕ → LHSSeq P α →+ ℕ
  | 0 => 0
  | k + 1 => LHSSeq.fold (fun A => by classical exact if IsModalCharFormula x A then 0 else 1)
      fun y s => by
        classical exact goodAux x k s + if y = x ∨ (y ≠ x.conv ∧ NoFormulas s) then 0 else 1
private def GoodLHS (x : ModalChar α) (Δ : LHSSeq P α) : Prop := ∀ k, goodAux x k Δ = 0
@[simp] private theorem goodLHS_zero (x : ModalChar α) : GoodLHS x (0 : LHSSeq P α) :=
  fun _ => map_zero _
@[simp] private theorem goodLHS_add (x : ModalChar α) (Δ₁ Δ₂ : LHSSeq P α) :
    GoodLHS x (Δ₁ + Δ₂) ↔ GoodLHS x Δ₁ ∧ GoodLHS x Δ₂ := by
  simp [GoodLHS, Nat.add_eq_zero_iff, forall_and]
@[simp] private theorem goodLHS_inp (x : ModalChar α) (A : Formula P α) :
    GoodLHS x (.inp A) ↔ IsModalCharFormula x A := by
  classical refine ⟨fun h => ?_, fun h k => by cases k <;> simp [goodAux, h]⟩
  have h1 := h 1; simp only [goodAux, LHSSeq.fold_inp] at h1; split_ifs at h1 with hA; exact hA
@[simp] private theorem goodLHS_nest (x y : ModalChar α) (sub : LHSSeq P α) :
    GoodLHS x (.nest y sub) ↔ GoodLHS x sub ∧ (y = x ∨ (y ≠ x.conv ∧ NoFormulas sub)) := by
  classical refine ⟨fun h => ⟨fun k => ?_, ?_⟩, fun ⟨hs, hc⟩ k =>
    by cases k with | zero => rfl | succ k => simp [goodAux, hs k, hc]⟩
  · have hk := h (k + 1); simp only [goodAux, LHSSeq.fold_nest, Nat.add_eq_zero_iff] at hk
    exact hk.1
  · have h1 := h 1; simp only [goodAux, LHSSeq.fold_nest, Nat.add_eq_zero_iff] at h1
    rcases h1 with ⟨_, h1⟩; split_ifs at h1 with hc; exact hc
private theorem noFormulas_fillLHS (C : OutputCtx P α) (Δ : LHSSeq P α) :
    NoFormulas (C.fillLHS Δ) ↔ NoFormulas (C.fillLHS 0) ∧ NoFormulas Δ := by
  induction C with
  | hole Δ₀ => change NoFormulas (Δ₀ + Δ) ↔ NoFormulas (Δ₀ + 0) ∧ _; simp
  | step Δ₀ y sub ih =>
    change NoFormulas (Δ₀ + .nest y (sub.fillLHS Δ)) ↔ NoFormulas (Δ₀ + .nest y (sub.fillLHS 0)) ∧ _
    simp only [noFormulas_add, noFormulas_nest, ih]; tauto
private def GoodOutCtx (x : ModalChar α) (C : OutputCtx P α) : Prop := GoodLHS x (C.fillLHS 0)
private theorem goodLHS_fillLHS_of_allStepsEq {x : ModalChar α} {C : OutputCtx P α}
    (hC : C.AllStepsEq x) (Δ : LHSSeq P α) :
    GoodLHS x (C.fillLHS Δ) ↔ GoodOutCtx x C ∧ GoodLHS x Δ := by
  unfold GoodOutCtx; induction C with
  | hole Δ₀ => change GoodLHS x (Δ₀ + Δ) ↔ GoodLHS x (Δ₀ + 0) ∧ _; simp
  | step Δ₀ y sub ih =>
    rcases hC with ⟨hy, hsub⟩; subst y
    change GoodLHS x (Δ₀ + .nest x (sub.fillLHS Δ)) ↔ GoodLHS x (Δ₀ + .nest x (sub.fillLHS 0)) ∧ _
    simp only [goodLHS_add, goodLHS_nest, true_or, and_true, ih hsub]; tauto
private theorem noFormulas_of_goodLHS_fillLHS_not_allStepsEq {x : ModalChar α} {C : OutputCtx P α}
    {Δ : LHSSeq P α} (hC : ¬ C.AllStepsEq x) (hg : GoodLHS x (C.fillLHS Δ)) : NoFormulas Δ := by
  induction C with
  | hole _ => exact (hC trivial).elim
  | step Δ₀ y sub ih =>
    change GoodLHS x (Δ₀ + .nest y (sub.fillLHS Δ)) at hg; rw [goodLHS_add, goodLHS_nest] at hg
    exact hg.2.2.elim (fun hy => by subst y; exact ih (fun hs => hC ⟨rfl, hs⟩) hg.2.1)
      fun ⟨_, hnf⟩ => ((noFormulas_fillLHS sub Δ).mp hnf).2
private theorem goodLHS_fillLHS_of_noFormulas {x : ModalChar α} {C : OutputCtx P α}
    {Δ : LHSSeq P α} (hC : ¬ C.AllStepsEq x) (hg0 : GoodOutCtx x C) (hgΔ : GoodLHS x Δ)
    (hnf : NoFormulas Δ) : GoodLHS x (C.fillLHS Δ) := by
  unfold GoodOutCtx at hg0; induction C with
  | hole _ => exact (hC trivial).elim
  | step Δ₀ y sub ih =>
    change GoodLHS x (Δ₀ + .nest y (sub.fillLHS 0)) at hg0
    change GoodLHS x (Δ₀ + .nest y (sub.fillLHS Δ)); rw [goodLHS_add, goodLHS_nest] at hg0 ⊢
    refine ⟨hg0.1, ?_, hg0.2.2.elim Or.inl fun ⟨hyc, hnf0⟩ =>
      Or.inr ⟨hyc, (noFormulas_fillLHS sub Δ).mpr ⟨hnf0, hnf⟩⟩⟩
    by_cases hs : sub.AllStepsEq x
    exacts [(goodLHS_fillLHS_of_allStepsEq hs Δ).mpr ⟨hg0.2.1, hgΔ⟩, ih hs hg0.2.1]
private def GoodSeq (x : ModalChar α) (S : FullSeq P α) : Prop :=
  GoodLHS x S.prune ∧ S.AllStepsEq x ∧ IsModalCharFormula x S.outForm
@[simp] private theorem goodSeq_here (x : ModalChar α) (Δ : LHSSeq P α) (A : Formula P α) :
    GoodSeq x (.here Δ A) ↔ GoodLHS x Δ ∧ IsModalCharFormula x A := by simp [GoodSeq]
private theorem allStepsEq_of_goodSeq_inputFill_inp {x : ModalChar α} {C : InputCtx P α}
    {F : Formula P α} (hS : GoodSeq x (C.fill (.inp F))) : C.prune.AllStepsEq x :=
  by_contra fun hnot => (noFormulas_inp F).mp
    (noFormulas_of_goodLHS_fillLHS_not_allStepsEq hnot (by simpa [InputCtx.prune_fill] using hS.1))
private theorem IsLHSPropGraph.empty_of_noFormulas {r : ℕ} {Δ : LHSSeq P α}
    {G : NestedPropGraph ℕ P α} (hg : IsLHSPropGraph r Δ G) (hnf : NoFormulas Δ) :
    G.formAssign = ∅ := by
  induction hg with
  | emp => rfl | inp _ A => exact ((noFormulas_inp A).mp hnf).elim
  | comma _ _ _ i₁ i₂ => rw [noFormulas_add] at hnf; simp [i₁ hnf.1, i₂ hnf.2]
  | nest _ _ _ ih => rw [noFormulas_nest] at hnf; exact ih hnf
private theorem IsNestedPropGraph.root_mem_verts {r : ℕ} {S : FullSeq P α}
    {G : NestedPropGraph ℕ P α} (hg : IsNestedPropGraph r S G) : r ∈ G.verts := by cases hg <;> simp
private theorem PlaceOutAt.info {B : Formula P α} {r w : ℕ} {Δ : LHSSeq P α} {S : FullSeq P α}
    {G : NestedPropGraph ℕ P α} (hp : PlaceOutAt B r w Δ S G) : r ∈ G.verts ∧ w ∈ G.verts ∧
      S.prune = Δ ∧ S.outForm = B ∧ (NoFormulas Δ → G.formAssign = ∅) := by
  induction hp with
  | here hg₀ => exact ⟨by simp, by simp, rfl, rfl, hg₀.empty_of_noFormulas⟩
  | step hg₁ _ _ _ _ ih =>
    refine ⟨by simp, Or.inl (Or.inr ih.2.1), by simp [ih.2.2.1], ih.2.2.2.1, fun hnf => ?_⟩
    rw [noFormulas_add, noFormulas_nest] at hnf
    simp [hg₁.empty_of_noFormulas hnf.1, ih.2.2.2.2 hnf.2]
private theorem AddInpLHS.info {A : Formula P α} {r u : ℕ} {Δ Δ' : LHSSeq P α}
    {G : NestedPropGraph ℕ P α} (ha : AddInpLHS A r u Δ Δ' G) :
    u ∈ G.verts ∪ {r} ∧ (NoFormulas Δ → G.formAssign = ∅) := by
  induction ha with
  | here hg₀ => exact ⟨Or.inr rfl, hg₀.empty_of_noFormulas⟩
  | step hg₂ _ _ _ _ ih =>
    refine ⟨ih.1.elim (Or.inl ∘ Or.inr ∘ Or.inl) (Or.inl ∘ Or.inr ∘ Or.inr ∘ Or.inr), fun hnf => ?_⟩
    rw [noFormulas_add, noFormulas_nest] at hnf; simp [hg₂.empty_of_noFormulas hnf.1, ih.2 hnf.2]
private theorem AddInpAt.root_and_target_mem {A : Formula P α} {r u : ℕ} {S S' : FullSeq P α}
    {G : NestedPropGraph ℕ P α} (ha : AddInpAt A r u S S' G) : r ∈ G.verts ∧ u ∈ G.verts := by
  induction ha with
  | inHere haL => exact ⟨by simp, haL.info.1⟩
  | inStepLHS haL _ _ _ _ => exact ⟨by simp, by rcases haL.info.1 with h₁ | rfl <;> simp [*]⟩
  | inStepSub _ _ _ _ _ ih => exact ⟨by simp, Or.inl (Or.inr ih.2)⟩
private theorem PropPath.inGraph_of_sub {G₁ G₂ : PropGraph ℕ α} (hsub : G₁.edges ⊆ G₂.edges)
    {w u : ℕ} {π : PropPath ℕ α w u} (hIn : π.InGraph G₁) : π.InGraph G₂ := by
  induction π with | emp => trivial | step _ _ ih => exact ⟨hsub hIn.1, ih hIn.2⟩
private def XBiReach (x : ModalChar α) (G : NestedPropGraph ℕ P α) (w u : ℕ) : Prop :=
  ∃ π : PropPath ℕ α w u, π.InGraph ⟨G.verts, G.edges⟩ ∧ ∀ z ∈ π.toStr, z = x ∨ z = x.conv
private theorem XBiReach.refl {x : ModalChar α} {G : NestedPropGraph ℕ P α} (w : ℕ) :
    XBiReach x G w w := ⟨.emp w, trivial, by simp⟩
private theorem XBiReach.mono {x : ModalChar α} {G₁ G₂ : NestedPropGraph ℕ P α}
    (hsub : G₁.edges ⊆ G₂.edges) {w u : ℕ} : XBiReach x G₁ w u → XBiReach x G₂ w u :=
  fun ⟨π, hIn, hstr⟩ => ⟨π, PropPath.inGraph_of_sub hsub hIn, hstr⟩
private theorem XBiReach.step_left {x : ModalChar α} {G : NestedPropGraph ℕ P α} {r v w : ℕ}
    (he : (r, x, v) ∈ G.edges) : XBiReach x G v w → XBiReach x G r w := fun ⟨π, hIn, hstr⟩ =>
  ⟨.step x π, ⟨he, hIn⟩, fun z hz => (List.mem_cons.mp hz).elim Or.inl (hstr z)⟩
private def commaGraph (G₁ G₂ : NestedPropGraph ℕ P α) : NestedPropGraph ℕ P α :=
  ⟨G₁.verts ∪ G₂.verts, G₁.edges ∪ G₂.edges, G₁.formAssign ∪ G₂.formAssign⟩
private def nestGraph (r v : ℕ) (y : ModalChar α) (G : NestedPropGraph ℕ P α) :
    NestedPropGraph ℕ P α := ⟨G.verts ∪ {r, v}, G.edges ∪ {(r, y, v), (v, y.conv, r)}, G.formAssign⟩
private theorem comma_nest_eq (r v : ℕ) (y : ModalChar α) (G₁ G₂ : NestedPropGraph ℕ P α) :
    commaGraph G₁ (nestGraph r v y G₂) = ⟨G₁.verts ∪ G₂.verts ∪ {r, v},
      G₁.edges ∪ G₂.edges ∪ {(r, y, v), (v, y.conv, r)}, G₁.formAssign ∪ G₂.formAssign⟩ := by
  ext <;> simp [commaGraph, nestGraph]
private structure XClosedSubgraph (x : ModalChar α) (r : ℕ)
    (G G' : NestedPropGraph ℕ P α) : Prop where
  edges_verts : ∀ a z b, (a, z, b) ∈ G.edges → a ∈ G.verts ∧ b ∈ G.verts
  inp_modal : ∀ w F, (w, .inp F) ∈ G.formAssign → IsModalCharFormula x F
  verts_sub : G'.verts ⊆ G.verts
  form_eq : G'.formAssign = G.formAssign
  form_verts : ∀ w pf, (w, pf) ∈ G'.formAssign → w ∈ G'.verts ∪ {r}
  reach : ∀ w ∈ G'.verts, XBiReach x G r w
  edges_sub : ∀ a z b, (a, z, b) ∈ G'.edges →
    (a, z, b) ∈ G.edges ∧ a ∈ G'.verts ∪ {r} ∧ (z = x ∨ z = x.conv)
  edges_closed : ∀ a z b, a ∈ G'.verts ∪ {r} → (z = x ∨ z = x.conv) → (a, z, b) ∈ G.edges →
    (a, z, b) ∈ G'.edges ∧ b ∈ G'.verts ∪ {r}
private theorem xClosedSubgraph_emp (x : ModalChar α) (r : ℕ) :
    XClosedSubgraph (P := P) x r ⟨∅, ∅, ∅⟩ ⟨∅, ∅, ∅⟩ :=
  ⟨by simp, by simp, Set.Subset.rfl, rfl, by simp, by simp, by simp, by simp⟩
private theorem XClosedSubgraph.lift_path {x : ModalChar α} {r w u : ℕ}
    {G G' : NestedPropGraph ℕ P α} (hc : XClosedSubgraph x r G G') (hw : w ∈ G'.verts ∪ {r})
    {π : PropPath ℕ α w u} (hIn : π.InGraph ⟨G.verts, G.edges⟩)
    (hstr : ∀ z ∈ π.toStr, z = x ∨ z = x.conv) :
    π.InGraph ⟨G'.verts, G'.edges⟩ ∧ u ∈ G'.verts ∪ {r} := by
  induction π with
  | emp => exact ⟨trivial, hw⟩
  | step z _ ih =>
    rcases hc.edges_closed _ z _ hw (hstr z List.mem_cons_self) hIn.1 with ⟨he', hv'⟩
    exact (ih hv' hIn.2 fun y hy => hstr y (List.mem_cons_of_mem z hy)).imp (⟨he', ·⟩) id
private theorem XClosedSubgraph.mem_verts_iff {x : ModalChar α} {r : ℕ}
    {G G' : NestedPropGraph ℕ P α} (hc : XClosedSubgraph x r G G') (w : ℕ) :
    w ∈ G'.verts ∪ {r} ↔ XBiReach x G r w :=
  ⟨by rintro (hw | rfl); exacts [hc.reach w hw, XBiReach.refl w],
   fun ⟨_π, hIn, hstr⟩ => (hc.lift_path (Or.inr rfl) hIn hstr).2⟩
private theorem XClosedSubgraph.unique {x : ModalChar α} {r : ℕ}
    {G G₁' G₂' : NestedPropGraph ℕ P α} (h₁ : XClosedSubgraph x r G G₁')
    (h₂ : XClosedSubgraph x r G G₂') (hr₁ : r ∈ G₁'.verts) (hr₂ : r ∈ G₂'.verts) : G₁' = G₂' := by
  have hv : G₁'.verts = G₂'.verts := by
    ext w; rw [(⟨Or.inl, fun h => h.elim id (· ▸ hr₁)⟩ : w ∈ G₁'.verts ↔ w ∈ G₁'.verts ∪ {r}),
      h₁.mem_verts_iff, ← h₂.mem_verts_iff,
      ← (⟨Or.inl, fun h => h.elim id (· ▸ hr₂)⟩ : w ∈ G₂'.verts ↔ w ∈ G₂'.verts ∪ {r})]
  ext w; · rw [hv]
  · rcases w with ⟨a, z, b⟩; exact ⟨fun he => let ⟨eg, ha, hz⟩ := h₁.edges_sub a z b he
      (h₂.edges_closed a z b (by simpa [hv] using ha) hz eg).1,
      fun he => let ⟨eg, ha, hz⟩ := h₂.edges_sub a z b he
      (h₁.edges_closed a z b (by simpa [← hv] using ha) hz eg).1⟩
  · rw [h₁.form_eq, h₂.form_eq]
private theorem xClosedSubgraph_here {x : ModalChar α} {r : ℕ} {G₀ G₀' : NestedPropGraph ℕ P α}
    {F_extra : Set (ℕ × PolarizedFormula P α)} (hc₀ : XClosedSubgraph x r G₀ G₀')
    (hf : ∀ w pf, (w, pf) ∈ F_extra → w = r ∧ ∀ F, pf ≠ .inp F) :
    XClosedSubgraph x r ⟨G₀.verts ∪ {r}, G₀.edges, G₀.formAssign ∪ F_extra⟩
      ⟨G₀'.verts ∪ {r}, G₀'.edges, G₀'.formAssign ∪ F_extra⟩ :=
  ⟨fun a z b he => (hc₀.edges_verts a z b he).imp Or.inl Or.inl,
   fun w F hm => hm.elim (hc₀.inp_modal w F) fun h => ((hf w _ h).2 F rfl).elim,
   Set.union_subset_union_left _ hc₀.verts_sub, by rw [hc₀.form_eq],
   fun w pf hm => hm.elim (fun h => by rcases hc₀.form_verts w pf h with hw | rfl <;> simp [*])
     fun h => by simp [(hf w pf h).1],
   by rintro w (hw | rfl); exacts [XBiReach.mono (G₁ := G₀) (G₂ := ⟨G₀.verts ∪ {r}, G₀.edges, _⟩)
        Set.Subset.rfl (hc₀.reach w hw), XBiReach.refl w],
   fun a z b he => let ⟨eg, ha, hz⟩ := hc₀.edges_sub a z b he; ⟨eg, by simpa using ha, hz⟩,
   fun a z b ha hz he => (hc₀.edges_closed a z b (by simpa using ha) hz he).imp id
     fun b' => by simpa using b'⟩
private theorem disj_mem_left {u a : ℕ} {A A' B B' : Set ℕ} (hB : B' ⊆ B)
    (hd : Disjoint (A \ {u}) (B \ {u})) (haA : a ∈ A) (ha : a ∈ (A' ∪ B') ∪ {u}) : a ∈ A' ∪ {u} :=
  if hau : a = u then Or.inr hau else ha.elim
    (·.elim Or.inl fun h₂ => (Set.disjoint_left.mp hd ⟨haA, hau⟩ ⟨hB h₂, hau⟩).elim) Or.inr
private theorem xClosedSubgraph_comma {x : ModalChar α} {u : ℕ}
    {G₁ G₁' G₂ G₂' : NestedPropGraph ℕ P α} (hc₁ : XClosedSubgraph x u G₁ G₁')
    (hc₂ : XClosedSubgraph x u G₂ G₂') (hd : Disjoint (G₁.verts \ {u}) (G₂.verts \ {u})) :
    XClosedSubgraph x u (commaGraph G₁ G₂) (commaGraph G₁' G₂') ∧
      ∀ w, XBiReach x (commaGraph G₁ G₂) u w →
        (w ∈ G₂.verts \ {u} → XBiReach x G₂ u w) ∧ (w ∉ G₂.verts \ {u} → XBiReach x G₁ u w) := by
  have hc : XClosedSubgraph x u (commaGraph G₁ G₂) (commaGraph G₁' G₂') :=
    ⟨fun a z b he => he.elim (fun h => (hc₁.edges_verts a z b h).imp Or.inl Or.inl)
       fun h => (hc₂.edges_verts a z b h).imp Or.inr Or.inr,
     fun w F hm => hm.elim (hc₁.inp_modal w F) (hc₂.inp_modal w F),
     Set.union_subset_union hc₁.verts_sub hc₂.verts_sub,
     by simp [commaGraph, hc₁.form_eq, hc₂.form_eq],
     fun w pf hm => hm.elim
       (fun h => by rcases hc₁.form_verts w pf h with hw | rfl <;> simp [commaGraph, *])
       (fun h => by rcases hc₂.form_verts w pf h with hw | rfl <;> simp [commaGraph, *]),
     fun w hw => hw.elim (fun h => (hc₁.reach w h).mono Set.subset_union_left)
       fun h => (hc₂.reach w h).mono Set.subset_union_right,
     fun a z b he => he.elim
       (fun h => let ⟨e, a', z'⟩ := hc₁.edges_sub a z b h
         ⟨Or.inl e, by rcases a' with a' | rfl <;> simp [commaGraph, *], z'⟩)
       (fun h => let ⟨e, a', z'⟩ := hc₂.edges_sub a z b h
         ⟨Or.inr e, by rcases a' with a' | rfl <;> simp [commaGraph, *], z'⟩),
     fun a z b ha hz he => he.elim
       (fun h₁ => (hc₁.edges_closed a z b
         (disj_mem_left hc₂.verts_sub hd (hc₁.edges_verts a z b h₁).1 ha) hz h₁).imp Or.inl
         fun hb => by rcases hb with hb | rfl <;> simp [commaGraph, *])
       (fun h₂ => (hc₂.edges_closed a z b (disj_mem_left hc₁.verts_sub hd.symm
         (hc₂.edges_verts a z b h₂).1 (by simpa [commaGraph, Set.union_comm] using ha)) hz h₂).imp
         Or.inr fun hb => by rcases hb with hb | rfl <;> simp [commaGraph, *])⟩
  refine ⟨hc, fun w hw => ?_⟩; have hm := (hc.mem_verts_iff w).mpr hw
  exact ⟨fun hw₂ => (hc₂.mem_verts_iff w).mp (disj_mem_left hc₁.verts_sub hd.symm hw₂.1
      (by simpa [commaGraph, Set.union_comm] using hm)),
    fun hwOut => (hc₁.mem_verts_iff w).mp (if hwu : w = u then Or.inr hwu else hm.elim
      (·.elim Or.inl fun h₂ => (hwOut ⟨hc₂.verts_sub h₂, hwu⟩).elim) Or.inr)⟩
private theorem xClosedSubgraph_nest_keep {x : ModalChar α} {r v : ℕ}
    {G₂ G₂' : NestedPropGraph ℕ P α} (hc₂ : XClosedSubgraph x v G₂ G₂') (hv : v ≠ r)
    (hr : r ∉ G₂.verts) : XClosedSubgraph x r (nestGraph r v x G₂) (nestGraph r v x G₂') ∧
      ∀ w ∈ G₂.verts ∪ {v}, XBiReach x (nestGraph r v x G₂) r w → XBiReach x G₂ v w := by
  have he₂ : G₂.edges ⊆ (nestGraph r v x G₂).edges := Set.subset_union_left
  have hrv : (r, x, v) ∈ (nestGraph r v x G₂).edges := by simp [nestGraph]
  have hc : XClosedSubgraph x r (nestGraph r v x G₂) (nestGraph r v x G₂') :=
    ⟨fun a z b he => he.elim (fun h => (hc₂.edges_verts a z b h).imp Or.inl Or.inl)
       fun h => by rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [nestGraph],
     hc₂.inp_modal, Set.union_subset_union_left _ hc₂.verts_sub, hc₂.form_eq,
     fun w pf hm => by rcases hc₂.form_verts w pf hm with hw | rfl <;> simp [nestGraph, *],
     by rintro w (hw₂ | (rfl | rfl))
        exacts [XBiReach.step_left hrv ((hc₂.reach w hw₂).mono he₂), XBiReach.refl w,
          XBiReach.step_left hrv (XBiReach.refl w)],
     fun a z b he => by
       rcases he with he₂' | (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
       · rcases hc₂.edges_sub a z b he₂' with ⟨hg, ha, hz⟩
         exact ⟨he₂ hg, by rcases ha with ha | rfl <;> simp [nestGraph, *], hz⟩
       · exact ⟨hrv, by simp [nestGraph], Or.inl rfl⟩
       · exact ⟨by simp [nestGraph], by simp [nestGraph], Or.inr rfl⟩,
     fun a z b ha hz he => by
       rcases he with hg₂ | (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
       · have ha₂ := (hc₂.edges_verts a z b hg₂).1
         have ha₂' : a ∈ G₂'.verts ∪ {v} := by
           rcases ha with (h | (rfl | rfl)) | rfl
           exacts [Or.inl h, (hr ha₂).elim, Or.inr rfl, (hr ha₂).elim]
         exact (hc₂.edges_closed a z b ha₂' hz hg₂).imp Or.inl
           fun hb' => by rcases hb' with hb' | rfl <;> simp [nestGraph, *]
       · exact ⟨by simp [nestGraph], by simp [nestGraph]⟩
       · exact ⟨by simp [nestGraph], by simp [nestGraph]⟩⟩
  refine ⟨hc, fun w hw₂ hw => (hc₂.mem_verts_iff w).mp ?_⟩
  rcases (hc.mem_verts_iff w).mpr hw with (h | (rfl | rfl)) | rfl
  exacts [Or.inl h, (hw₂.elim hr hv.symm).elim, Or.inr rfl, (hw₂.elim hr hv.symm).elim]
private theorem xClosedSubgraph_nest_drop {x y : ModalChar α} {r v : ℕ}
    {G₂ G₂' : NestedPropGraph ℕ P α} (hc₂ : XClosedSubgraph x v G₂ G₂') (hfe₂ : G₂.formAssign = ∅)
    (hy : y ≠ x) (hyc : y ≠ x.conv) (hv : v ≠ r) (hr : r ∉ G₂.verts) :
    XClosedSubgraph x r (nestGraph r v y G₂) ⟨∅, ∅, ∅⟩ :=
  ⟨fun a z b he => he.elim (fun h => (hc₂.edges_verts a z b h).imp Or.inl Or.inl)
     fun h => by rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [nestGraph],
   hc₂.inp_modal, Set.empty_subset _, hfe₂.symm, by simp, by simp, by simp,
   fun a z b ha hz he => by
     rcases (by simpa using ha : a = r) with rfl
     rcases he with hg₂ | (⟨rfl, rfl, rfl⟩ | ⟨rfl, _, rfl⟩)
     exacts [(hr (hc₂.edges_verts a z b hg₂).1).elim, (hz.elim hy hyc).elim, (hv rfl).elim]⟩
private theorem nestGraph_sdiff {r v : ℕ} {y : ModalChar α} {G₂ : NestedPropGraph ℕ P α}
    (hv : v ≠ r) (hr : r ∉ G₂.verts) : (nestGraph r v y G₂).verts \ {r} = G₂.verts ∪ {v} := by
  ext w; simp only [nestGraph, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hwr⟩ => h.elim Or.inl fun hrv => Or.inr (hrv.resolve_left hwr),
    fun h => h.elim (fun hg => ⟨Or.inl hg, fun e => hr (e ▸ hg)⟩)
      fun hv' => ⟨Or.inr (Or.inr hv'), hv' ▸ hv⟩⟩
private theorem xClosedSubgraph_step {x : ModalChar α} {r v : ℕ}
    {G₁ G₁' G₂ G₂' : NestedPropGraph ℕ P α} (h₁ : XClosedSubgraph x r G₁ G₁')
    (h₂ : XClosedSubgraph x v G₂ G₂') (hvr : v ≠ r) (hr₂ : r ∉ G₂.verts)
    (hdisj : Disjoint (G₁.verts \ {r}) (G₂.verts ∪ {v})) :
    let G := commaGraph G₁ (nestGraph r v x G₂)
    XClosedSubgraph x r G (commaGraph G₁' (nestGraph r v x G₂')) ∧
      ∀ w, XBiReach x G r w →
        (w ∈ G₂.verts ∪ {v} → XBiReach x G₂ v w) ∧ (w ∉ G₂.verts ∪ {v} → XBiReach x G₁ r w) := by
  rcases xClosedSubgraph_nest_keep h₂ hvr hr₂ with ⟨hcN, hreachN⟩
  have hs := nestGraph_sdiff (y := x) hvr hr₂
  rcases xClosedSubgraph_comma h₁ hcN (hs.symm ▸ hdisj) with ⟨hcC, hsplitC⟩
  exact ⟨hcC, fun w hw => ⟨fun hw₂ => hreachN w hw₂ ((hsplitC w hw).1 (hs.symm ▸ hw₂)),
    fun hwOut => (hsplitC w hw).2 (hs.symm ▸ hwOut)⟩⟩
private theorem xClosedSubgraph_step_full {x : ModalChar α} {r v : ℕ}
    {G₁ G₁' G₂ G₂' : NestedPropGraph ℕ P α} (h₁ : XClosedSubgraph x r G₁ G₁')
    (h₂ : XClosedSubgraph x v G₂ G₂') (hvG₂ : v ∈ G₂.verts) (hvr : v ≠ r) (hr₂ : r ∉ G₂.verts)
    (hd : Disjoint (G₁.verts \ {r}) G₂.verts) :
    let G : NestedPropGraph ℕ P α := ⟨G₁.verts ∪ G₂.verts ∪ {r, v},
      G₁.edges ∪ G₂.edges ∪ {(r, x, v), (v, x.conv, r)}, G₁.formAssign ∪ G₂.formAssign⟩
    XClosedSubgraph x r G ⟨G₁'.verts ∪ G₂'.verts ∪ {r, v},
      G₁'.edges ∪ G₂'.edges ∪ {(r, x, v), (v, x.conv, r)}, G₁'.formAssign ∪ G₂'.formAssign⟩ ∧
      ∀ w, XBiReach x G r w →
        (w ∈ G₂.verts ∪ {v} → XBiReach x G₂ v w) ∧ (w ∉ G₂.verts ∪ {v} → XBiReach x G₁ r w) := by
  rcases xClosedSubgraph_step h₁ h₂ hvr hr₂
    (by rwa [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hvG₂)]) with ⟨hcS, hsplit⟩
  rw [comma_nest_eq, comma_nest_eq] at hcS; rw [comma_nest_eq] at hsplit; exact ⟨hcS, hsplit⟩
private theorem xClosedSubgraph_drop {x y : ModalChar α} {r v : ℕ}
    {G₁ G₁' G₂ G₂' : NestedPropGraph ℕ P α} (hc₁ : XClosedSubgraph x r G₁ G₁')
    (hc₂ : XClosedSubgraph x v G₂ G₂') (hfe₂ : G₂.formAssign = ∅) (hy : y ≠ x)
    (hyc : y ≠ x.conv) (hv : v ≠ r) (hr : r ∉ G₂.verts)
    (hd : Disjoint (G₁.verts \ {r}) (G₂.verts ∪ {v})) :
    let G := commaGraph G₁ (nestGraph r v y G₂)
    XClosedSubgraph x r G G₁' ∧ ∀ t ∈ G₂.verts ∪ {v}, ¬ XBiReach x G r t := by
  have hs := nestGraph_sdiff (y := y) hv hr
  rcases xClosedSubgraph_comma hc₁ (xClosedSubgraph_nest_drop hc₂ hfe₂ hy hyc hv hr)
    (hs.symm ▸ hd) with ⟨hcC, hsplitC⟩
  have hG₁' : commaGraph G₁' ⟨∅, ∅, ∅⟩ = G₁' := by ext <;> simp [commaGraph]
  rw [hG₁'] at hcC; refine ⟨hcC, fun t ht hreach => ?_⟩
  have hm := ((xClosedSubgraph_nest_drop hc₂ hfe₂ hy hyc hv hr).mem_verts_iff t).mpr
    ((hsplitC t hreach).1 (hs.symm ▸ ht))
  exact (by simpa using hm : t = r) ▸ ht |>.elim hr hv.symm

private theorem isLHSPropGraph_pruneNonX {x : ModalChar α} {r : ℕ} {Δ : LHSSeq P α}
    {G : NestedPropGraph ℕ P α} (hg : IsLHSPropGraph r Δ G) (hΔ : GoodLHS x Δ) :
    ∃ G', IsLHSPropGraph r (LHSSeq.pruneNonX x Δ) G' ∧ XClosedSubgraph x r G G' := by
  induction hg with
  | emp u => exact ⟨⟨∅, ∅, ∅⟩, (by rw [map_zero]; exact .emp u), xClosedSubgraph_emp x u⟩
  | inp u A =>
    exact ⟨⟨{u}, ∅, {(u, .inp A)}⟩, (by rw [LHSSeq.pruneNonX_inp]; exact .inp u A),
      ⟨by simp, fun _ F hm => by
         rcases (by simpa using hm : _ ∧ F = A) with ⟨_, rfl⟩; exact (goodLHS_inp x F).mp hΔ,
       Set.Subset.rfl, rfl, by simp,
       fun w hw => by rcases (by simpa using hw : w = u) with rfl; exact XBiReach.refl w,
       by simp, by simp⟩⟩
  | @comma u Δ₁ Δ₂ G₁ G₂ _ _ hd ih₁ ih₂ =>
    rw [goodLHS_add] at hΔ; rcases ih₁ hΔ.1 with ⟨G₁', hg₁', hc₁⟩
    rcases ih₂ hΔ.2 with ⟨G₂', hg₂', hc₂⟩
    refine ⟨commaGraph G₁' G₂', ?_, (xClosedSubgraph_comma hc₁ hc₂ hd).1⟩; rw [map_add]
    exact .comma hg₁' hg₂' (hd.mono (Set.sdiff_subset_sdiff_left hc₁.verts_sub)
      (Set.sdiff_subset_sdiff_left hc₂.verts_sub))
  | @nest u v y sub G₀ hv hu hg₀ ih =>
    rw [goodLHS_nest] at hΔ; rcases ih hΔ.1 with ⟨G₀', hg₀', hc₀⟩
    by_cases hy : y = x
    · subst y; refine ⟨nestGraph u v x G₀', ?_, (xClosedSubgraph_nest_keep hc₀ hv hu).1⟩
      rw [LHSSeq.pruneNonX_nest_self]; exact .nest hv (fun h => hu (hc₀.verts_sub h)) hg₀'
    · rcases hΔ.2.resolve_left hy with ⟨hyc, hnf⟩
      exact ⟨⟨∅, ∅, ∅⟩, (by rw [LHSSeq.pruneNonX_nest_ne hy]; exact .emp u),
        xClosedSubgraph_nest_drop hc₀ (hg₀.empty_of_noFormulas hnf) hy hyc hv hu⟩
private theorem isNestedPropGraph_pruneNonX {x : ModalChar α} {r : ℕ} {S : FullSeq P α}
    {G : NestedPropGraph ℕ P α} (hg : IsNestedPropGraph r S G) (hS : GoodSeq x S) :
    ∃ G', IsNestedPropGraph r (S.pruneNonX x) G' ∧ XClosedSubgraph x r G G' := by
  rcases hS with ⟨hSp, hSa, hSo⟩; induction hg with
  | here hg₀ =>
    rcases isLHSPropGraph_pruneNonX hg₀ hSp with ⟨G₀', hg₀', hc₀⟩
    exact ⟨_, .here hg₀', xClosedSubgraph_here hc₀ fun _ _ h => by
      rcases (by simpa using h : _ ∧ _) with ⟨rfl, rfl⟩; simp⟩
  | @step u v Δ y S₂ G₁ G₂ hg₁ hg₂ hv hu hd ih =>
    rcases hSa with ⟨hy, hSa₂⟩; subst y; rw [FullSeq.prune_step, goodLHS_add, goodLHS_nest] at hSp
    rcases isLHSPropGraph_pruneNonX hg₁ hSp.1 with ⟨G₁', hg₁', hc₁⟩
    rcases ih hSp.2.1 hSa₂ hSo with ⟨G₂', hg₂', hc₂⟩
    exact ⟨_, .step hg₁' hg₂' hv (fun h => hu (hc₂.verts_sub h))
        (hd.mono (Set.sdiff_subset_sdiff_left hc₁.verts_sub) hc₂.verts_sub),
      (xClosedSubgraph_step_full hc₁ hc₂ hg₂.root_mem_verts hv hu hd).1⟩
private theorem PlaceOutAt.xBiReach_of_allStepsEq {x : ModalChar α} {B : Formula P α} {r w : ℕ}
    {Δ : LHSSeq P α} {S : FullSeq P α} {G : NestedPropGraph ℕ P α} (hp : PlaceOutAt B r w Δ S G)
    (hS : S.AllStepsEq x) : XBiReach x G r w := by
  induction hp with
  | here _ => exact XBiReach.refl _
  | @step _ _ _ _ _ y _ _ _ _ _ _ _ _ ih =>
    rcases hS with ⟨hy, hS₂⟩; subst y
    exact XBiReach.step_left (by simp) ((ih hS₂).mono fun _ h => Or.inl (Or.inr h))
private theorem placeOutAt_pruneNonX {x : ModalChar α} {B : Formula P α} {r w : ℕ}
    {Δ : LHSSeq P α} {S : FullSeq P α} {G : NestedPropGraph ℕ P α} (hp : PlaceOutAt B r w Δ S G)
    (hΔ : GoodLHS x Δ) :
    ∃ G', r ∈ G'.verts ∧ XClosedSubgraph x r G G' ∧ (XBiReach x G r w →
      PlaceOutAt B r w (LHSSeq.pruneNonX x Δ) (S.pruneNonX x) G' ∧ S.AllStepsEq x) := by
  induction hp with
  | here hg₀ =>
    rcases isLHSPropGraph_pruneNonX hg₀ hΔ with ⟨G₀', hg₀', hc₀⟩
    have hc := xClosedSubgraph_here (F_extra := ∅) hc₀ (by simp); simp only [Set.union_empty] at hc
    exact ⟨_, by simp, hc, fun _ => ⟨.here hg₀', trivial⟩⟩
  | @step r v w Δ₁ Δ₂ y S₂ G₁ G₂ hg₁ hp₂ hv hr hd ih =>
    rw [goodLHS_add, goodLHS_nest] at hΔ
    rcases isLHSPropGraph_pruneNonX hg₁ hΔ.1 with ⟨G₁', hg₁', hc₁⟩
    rcases ih hΔ.2.1 with ⟨G₂', _, hc₂, hact₂⟩; rcases hp₂.info with ⟨hvG₂, hwG₂, _, _, hfe₂⟩
    by_cases hy : y = x
    · subst y; rcases xClosedSubgraph_step_full hc₁ hc₂ hvG₂ hv hr hd with ⟨hcS, hsplit⟩
      refine ⟨_, by simp, hcS, fun hw => ?_⟩
      rcases hact₂ ((hsplit w hw).1 (Or.inl hwG₂)) with ⟨hp₂', hS₂a⟩
      have hpRaw := PlaceOutAt.step (y := x) hg₁' hp₂' hv (fun h => hr (hc₂.verts_sub h))
        (hd.mono (Set.sdiff_subset_sdiff_left hc₁.verts_sub) hc₂.verts_sub)
      rw [← LHSSeq.pruneNonX_nest_self, ← map_add] at hpRaw; exact ⟨hpRaw, ⟨rfl, hS₂a⟩⟩
    · rcases hΔ.2.2.resolve_left hy with ⟨hyc, hnf⟩
      have hcH := xClosedSubgraph_here (F_extra := ∅) hc₁ (by simp)
      simp only [Set.union_empty] at hcH
      have hd2 : Disjoint (G₁.verts \ {r}) (G₂.verts ∪ {v}) := by
        rwa [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hvG₂)]
      rcases xClosedSubgraph_drop hcH hc₂ (hfe₂ hnf) hy hyc hv hr
        (by simpa [Set.union_sdiff_cancel_right] using hd2) with ⟨hcD, hunr⟩
      have hGeq : commaGraph ⟨G₁.verts ∪ {r}, G₁.edges, G₁.formAssign⟩ (nestGraph r v y G₂) =
          ⟨G₁.verts ∪ G₂.verts ∪ {r, v}, G₁.edges ∪ G₂.edges ∪ {(r, y, v), (v, y.conv, r)},
            G₁.formAssign ∪ G₂.formAssign⟩ := by ext <;> simp [commaGraph, nestGraph]; tauto
      rw [hGeq] at hcD hunr; exact ⟨_, by simp, hcD, fun hw => (hunr w (Or.inl hwG₂) hw).elim⟩
private theorem addInpLHS_pruneNonX {x : ModalChar α} {A : Formula P α} {r u : ℕ}
    {Δ Δ' : LHSSeq P α} {G : NestedPropGraph ℕ P α} (ha : AddInpLHS A r u Δ Δ' G)
    (hΔ : GoodLHS x Δ) :
    ∃ G', XClosedSubgraph x r G G' ∧ (XBiReach x G r u → IsModalCharFormula x A →
      AddInpLHS A r u (LHSSeq.pruneNonX x Δ) (LHSSeq.pruneNonX x Δ') G' ∧ GoodLHS x Δ') := by
  induction ha with
  | here hg₀ =>
    rcases isLHSPropGraph_pruneNonX hg₀ hΔ with ⟨G₀', hg₀', hc₀⟩
    refine ⟨G₀', hc₀, fun _ hA => ⟨?_, by simp [hΔ, hA]⟩⟩
    have haRaw := AddInpLHS.here (A := A) hg₀'; rwa [← LHSSeq.pruneNonX_inp x A, ← map_add] at haRaw
  | @step r v u Δ₂ Δ₁ Δ₁' y G₂ G₁ hg₂ ha₁ hv hr hd ih =>
    rw [goodLHS_add, goodLHS_nest] at hΔ
    rcases isLHSPropGraph_pruneNonX hg₂ hΔ.1 with ⟨G₂', hg₂', hc₂⟩
    rcases ih hΔ.2.1 with ⟨G₁', hc₁, hact₁⟩; rcases ha₁.info with ⟨huG₁, hfe₁⟩
    by_cases hy : y = x
    · subst y; rcases xClosedSubgraph_step hc₂ hc₁ hv hr hd with ⟨hcS, hsplit⟩
      refine ⟨_, hcS, fun hru hA => ?_⟩
      rcases hact₁ ((hsplit u hru).1 huG₁) hA with ⟨ha₁', hΔ₁'⟩
      have haRaw := AddInpLHS.step (y := x) hg₂' ha₁' hv (fun h => hr (hc₁.verts_sub h))
        (hd.mono (Set.sdiff_subset_sdiff_left hc₂.verts_sub)
          (Set.union_subset_union_left _ hc₁.verts_sub))
      rw [← LHSSeq.pruneNonX_nest_self, ← map_add, ← LHSSeq.pruneNonX_nest_self, ← map_add] at haRaw
      exact ⟨haRaw, by simp [hΔ.1, hΔ₁']⟩
    · rcases hΔ.2.2.resolve_left hy with ⟨hyc, hnf⟩
      rcases xClosedSubgraph_drop hc₂ hc₁ (hfe₁ hnf) hy hyc hv hr hd with ⟨hcD, hunr⟩
      exact ⟨G₂', hcD, fun hru _ => (hunr u huG₁ hru).elim⟩
private theorem addInpAt_pruneNonX {x : ModalChar α} {A : Formula P α} {r u : ℕ}
    {S S' : FullSeq P α} {G : NestedPropGraph ℕ P α} (ha : AddInpAt A r u S S' G)
    (hS : GoodSeq x S) :
    ∃ G', r ∈ G'.verts ∧ XClosedSubgraph x r G G' ∧ (XBiReach x G r u → IsModalCharFormula x A →
      AddInpAt A r u (S.pruneNonX x) (S'.pruneNonX x) G' ∧ GoodSeq x S') := by
  rcases hS with ⟨hSp, hSa, hSo⟩; induction ha with
  | @inHere r u Δ Δ' C G₀ haL =>
    rcases addInpLHS_pruneNonX haL hSp with ⟨G₀', hc₀, hact₀⟩
    refine ⟨_, by simp, xClosedSubgraph_here hc₀ (fun _ _ h => by
        rcases (by simpa using h : _ ∧ _) with ⟨rfl, rfl⟩; simp),
      fun ⟨π, hIn, hstr⟩ hA => ?_⟩
    rcases hact₀ ⟨π, PropPath.inGraph_of_sub (G₁ := ⟨G₀.verts ∪ {r}, G₀.edges⟩)
      (G₂ := ⟨G₀.verts, G₀.edges⟩) Set.Subset.rfl hIn, hstr⟩ hA with ⟨haL', hΔ'⟩
    exact ⟨.inHere haL', ⟨hΔ', trivial, hSo⟩⟩
  | @inStepLHS r v u Δ Δ' y S₂ G₁ G₂ haL hg₂ hv hr hd =>
    rcases hSa with ⟨hy, hSa₂⟩; subst y; rw [FullSeq.prune_step, goodLHS_add, goodLHS_nest] at hSp
    rcases addInpLHS_pruneNonX haL hSp.1 with ⟨G₁', hc₁, hact₁⟩
    rcases isNestedPropGraph_pruneNonX hg₂ ⟨hSp.2.1, hSa₂, hSo⟩ with ⟨G₂', hg₂', hc₂⟩
    rcases xClosedSubgraph_step_full hc₁ hc₂ hg₂.root_mem_verts hv hr hd with ⟨hcS, hsplit⟩
    refine ⟨_, by simp, hcS, fun hru hA => ?_⟩
    have huOut : u ∉ G₂.verts ∪ {v} := fun hu₂ =>
      have huG₂ : u ∈ G₂.verts := hu₂.elim id (· ▸ hg₂.root_mem_verts)
      haL.info.1.elim (fun hu₁ => if hur : u = r then hr (hur ▸ huG₂)
        else Set.disjoint_left.mp hd ⟨hu₁, hur⟩ huG₂) fun e => hr (e ▸ huG₂)
    rcases hact₁ ((hsplit u hru).2 huOut) hA with ⟨haL', hΔ'⟩
    exact ⟨.inStepLHS haL' hg₂' hv (fun h => hr (hc₂.verts_sub h))
        (hd.mono (Set.sdiff_subset_sdiff_left hc₁.verts_sub) hc₂.verts_sub),
      ⟨by simp [hΔ', hSp.2.1], ⟨rfl, hSa₂⟩, hSo⟩⟩
  | @inStepSub r v u Δ y S₂ S₂' G₁ G₂ hg₁ ha₂ hv hr hd ih =>
    rcases hSa with ⟨hy, hSa₂⟩; subst y; rw [FullSeq.prune_step, goodLHS_add, goodLHS_nest] at hSp
    rcases isLHSPropGraph_pruneNonX hg₁ hSp.1 with ⟨G₁', hg₁', hc₁⟩
    rcases ih hSp.2.1 hSa₂ hSo with ⟨G₂', _, hc₂, hact₂⟩
    rcases ha₂.root_and_target_mem with ⟨hvG₂, huG₂⟩
    rcases xClosedSubgraph_step_full hc₁ hc₂ hvG₂ hv hr hd with ⟨hcS, hsplit⟩
    refine ⟨_, by simp, hcS, fun hru hA => ?_⟩
    rcases hact₂ ((hsplit u hru).1 (Or.inl huG₂)) hA with ⟨ha₂', hS₂'⟩
    exact ⟨.inStepSub hg₁' ha₂' hv (fun h => hr (hc₂.verts_sub h))
        (hd.mono (Set.sdiff_subset_sdiff_left hc₁.verts_sub) hc₂.verts_sub),
      ⟨by simp [hSp.1, hS₂'.1], ⟨rfl, hS₂'.2.1⟩, hS₂'.2.2⟩⟩
private theorem goodSeq_fillFull {x : ModalChar α} (C : OutputCtx P α) (S : FullSeq P α) :
    GoodSeq x (C.fillFull S) ↔ GoodOutCtx x C ∧ C.AllStepsEq x ∧ GoodSeq x S := by
  refine ⟨fun ⟨hp, ha, ho⟩ => ?_, fun ⟨hc, hca, hs⟩ => ?_⟩
  · rcases (OutputCtx.allStepsEq_fillFull x C S).mp ha with ⟨hca, hsa⟩
    rw [OutputCtx.prune_fillFull, goodLHS_fillLHS_of_allStepsEq hca] at hp
    rw [OutputCtx.outForm_fillFull] at ho; exact ⟨hp.1, hca, hp.2, hsa, ho⟩
  · refine ⟨?_, (OutputCtx.allStepsEq_fillFull x C S).mpr ⟨hca, hs.2.1⟩,
      OutputCtx.outForm_fillFull C S ▸ hs.2.2⟩
    rw [OutputCtx.prune_fillFull, goodLHS_fillLHS_of_allStepsEq hca]; exact ⟨hc, hs.1⟩
private theorem goodSeq_fillOut {x : ModalChar α} (C : OutputCtx P α) (Δ : LHSSeq P α)
    (A : Formula P α) : GoodSeq x (C.fillOut Δ A) ↔
      GoodOutCtx x C ∧ C.AllStepsEq x ∧ GoodLHS x Δ ∧ IsModalCharFormula x A :=
  (goodSeq_fillFull (x := x) C (.here Δ A)).trans (by simp)
private theorem goodSeq_inputFill_of_allStepsEq {x : ModalChar α} {C : InputCtx P α}
    (hC : C.prune.AllStepsEq x) (Δ : LHSSeq P α) : GoodSeq x (C.fill Δ) ↔
      (GoodOutCtx x C.prune ∧ (C.fill 0).AllStepsEq x ∧ IsModalCharFormula x (C.fill 0).outForm) ∧
        GoodLHS x Δ := by
  simp only [GoodSeq, InputCtx.prune_fill, goodLHS_fillLHS_of_allStepsEq hC,
    InputCtx.allStepsEq_fill, InputCtx.outForm_fill]; tauto
private theorem nik_in₁ {x : ModalChar α} {ℬ : Set ModalAxiomSchema} {C : InputCtx P α}
    {F : Formula P α} {Δ' : LHSSeq P α} {h : ℕ} (hS : GoodSeq x (C.fill (.inp F)))
    (hΔ' : IsModalCharFormula x F → GoodLHS x Δ')
    (ih : GoodSeq x (C.fill Δ') → NIKDerivLe ℬ x h ((C.fill Δ').pruneNonX x))
    (rule : ∀ {h'}, NIKDerivAt ℬ x h' ((C.pruneNonX x).fill (LHSSeq.pruneNonX x Δ')) →
      NIKDerivAt ℬ x (h' + 1) ((C.pruneNonX x).fill (.inp F))) :
    NIKDerivLe ℬ x (h + 1) ((C.fill (.inp F)).pruneNonX x) := by
  have hC := allStepsEq_of_goodSeq_inputFill_inp hS
  rcases (goodSeq_inputFill_of_allStepsEq hC _).mp hS with ⟨h₀, hF⟩
  rcases ih ((goodSeq_inputFill_of_allStepsEq hC _).mpr ⟨h₀, hΔ' ((goodLHS_inp x F).mp hF)⟩)
    with ⟨h', hh', d⟩
  rw [InputCtx.pruneNonX_fill hC] at d ⊢; rw [LHSSeq.pruneNonX_inp]
  exact ⟨h' + 1, Nat.add_le_add_right hh' 1, rule d⟩
private theorem nik_out₁ {x : ModalChar α} {ℬ : Set ModalAxiomSchema} {C : OutputCtx P α}
    {F : Formula P α} {S₀ : FullSeq P α} {h : ℕ} (hS : GoodSeq x (C.fillOut 0 F))
    (hS₀ : IsModalCharFormula x F → GoodSeq x S₀)
    (ih : GoodSeq x (C.fillFull S₀) → NIKDerivLe ℬ x h ((C.fillFull S₀).pruneNonX x))
    (rule : ∀ {h'}, NIKDerivAt ℬ x h' ((C.pruneNonX x).fillFull (S₀.pruneNonX x)) →
      NIKDerivAt ℬ x (h' + 1) ((C.pruneNonX x).fillOut 0 F)) :
    NIKDerivLe ℬ x (h + 1) ((C.fillOut 0 F).pruneNonX x) := by
  rcases (goodSeq_fillOut C 0 F).mp hS with ⟨hc, hca, _, hF⟩
  rcases ih ((goodSeq_fillFull C S₀).mpr ⟨hc, hca, hS₀ hF⟩) with ⟨h', hh', d⟩
  simp only [OutputCtx.pruneNonX_fillFull, OutputCtx.pruneNonX_fillOut, map_zero] at d ⊢
  exact ⟨h' + 1, Nat.add_le_add_right hh' 1, rule d⟩
private theorem ncalcDerivAt_to_nikDerivLe {x : ModalChar α} {ℬ : Set ModalAxiomSchema}
    {𝒜 : Set (AxiomSchema α)} (hext : IsGrammarPreservingXExtension x ℬ 𝒜) {h : ℕ}
    {S : FullSeq P α} (hd : NCalcDerivAt 𝒜 h S) (hS : GoodSeq x S) :
    NIKDerivLe ℬ x h (S.pruneNonX x) := by
  induction hd with
  | id C p => exact ⟨0, le_rfl, by simpa using NIKDerivAt.id (C.pruneNonX x) p⟩
  | botIn C =>
    rw [InputCtx.pruneNonX_fill (allStepsEq_of_goodSeq_inputFill_inp hS), LHSSeq.pruneNonX_inp]
    exact ⟨0, le_rfl, .botIn (C.pruneNonX x)⟩
  | andIn C _ ih =>
    exact nik_in₁ hS (fun h => by simp [h.1, h.2]) ih fun d => .andIn _ (by simpa using d)
  | orOut₁ _ A₂ _ ih =>
    exact nik_out₁ (S₀ := .here 0 _) hS (fun h => by simp [h.1]) ih fun d =>
      .orOut₁ _ A₂ (by simpa using d)
  | orOut₂ _ A₁ _ ih =>
    exact nik_out₁ (S₀ := .here 0 _) hS (fun h => by simp [h.2]) ih fun d =>
      .orOut₂ _ A₁ (by simpa using d)
  | orIn C _ _ i₁ i₂ =>
    have hC := allStepsEq_of_goodSeq_inputFill_inp hS
    rcases (goodSeq_inputFill_of_allStepsEq hC _).mp hS with ⟨h₀, hAB⟩
    rcases (goodLHS_inp x _).mp hAB with ⟨hA, hB⟩
    rcases i₁ ((goodSeq_inputFill_of_allStepsEq hC _).mpr ⟨h₀, by simp [hA]⟩) with ⟨h₁', hh₁', d₁⟩
    rcases i₂ ((goodSeq_inputFill_of_allStepsEq hC _).mpr ⟨h₀, by simp [hB]⟩) with ⟨h₂', hh₂', d₂⟩
    rw [InputCtx.pruneNonX_fill hC, LHSSeq.pruneNonX_inp] at d₁ d₂ ⊢
    exact ⟨max h₁' h₂' + 1, Nat.add_le_add_right (max_le_max hh₁' hh₂') 1, .orIn _ d₁ d₂⟩
  | @diaIn _ C y A _ ih =>
    have hC := allStepsEq_of_goodSeq_inputFill_inp hS
    rcases (goodLHS_inp x _).mp ((goodSeq_inputFill_of_allStepsEq hC _).mp hS).2 with ⟨hy, _⟩
    subst y; exact nik_in₁ hS (fun h => by simp [h.2]) ih fun d => .diaIn _ (by simpa using d)
  | impOut _ _ ih =>
    exact nik_out₁ (S₀ := .here (.inp _) _) hS (fun h => by simp [h.1, h.2]) ih fun d =>
      .impOut _ (by simpa using d)
  | @serD _ C y hser _ ih =>
    have hyc : y ≠ x.conv := fun e => hext.2.1 (e ▸ hser)
    have hny : GoodLHS x (.nest y (0 : LHSSeq P α)) := by simp [hyc]
    by_cases hC : C.prune.AllStepsEq x
    · rcases (goodSeq_inputFill_of_allStepsEq hC 0).mp hS with ⟨h₀, _⟩
      rcases ih ((goodSeq_inputFill_of_allStepsEq hC _).mpr ⟨h₀, hny⟩) with ⟨h', hh', d⟩
      by_cases hy : y = x
      · subst y; rw [InputCtx.pruneNonX_fill hC, LHSSeq.pruneNonX_nest_self, map_zero] at d
        rw [InputCtx.pruneNonX_fill hC, map_zero]
        exact ⟨h' + 1, Nat.add_le_add_right hh' 1, .serD (C.pruneNonX x) (hext.1.1.mpr hser) d⟩
      · rw [InputCtx.pruneNonX_fill hC, LHSSeq.pruneNonX_nest_ne hy] at d
        rw [InputCtx.pruneNonX_fill hC, map_zero]; exact ⟨h', le_trans hh' (Nat.le_succ _), d⟩
    · have hS' : GoodSeq x (C.fill (.nest y 0)) :=
        ⟨by rw [InputCtx.prune_fill]; exact goodLHS_fillLHS_of_noFormulas hC
              (by simpa [GoodOutCtx, InputCtx.prune_fill] using hS.1) hny (by simp),
         (InputCtx.allStepsEq_fill x C _).mpr hS.2.1, (InputCtx.outForm_fill C _).symm ▸ hS.2.2⟩
      rcases ih hS' with ⟨h', hh', d⟩; rw [InputCtx.pruneNonX_fill_of_not hS.2.1 hC] at d ⊢
      exact ⟨h', le_trans hh' (Nat.le_succ _), d⟩
  | impIn C _ _ i₁ i₂ =>
    have hC := allStepsEq_of_goodSeq_inputFill_inp hS
    rcases (goodSeq_inputFill_of_allStepsEq hC _).mp hS with ⟨⟨hc, hSa, hSo⟩, hAB⟩
    rcases (goodLHS_inp x _).mp hAB with ⟨hA, hB⟩
    rcases i₁ ((goodSeq_fillOut C.prune _ _).mpr ⟨hc, hC, by simp [hA, hB], hA⟩) with ⟨h₁', l₁, d₁⟩
    rcases i₂ ((goodSeq_inputFill_of_allStepsEq hC _).mpr ⟨⟨hc, hSa, hSo⟩, by simp [hB]⟩) with
      ⟨h₂', l₂, d₂⟩
    simp only [OutputCtx.pruneNonX_fillOut, LHSSeq.pruneNonX_inp,
      ← InputCtx.pruneNonX_prune hC hSa] at d₁
    rw [InputCtx.pruneNonX_fill hC, LHSSeq.pruneNonX_inp] at d₂ ⊢
    exact ⟨max h₁' h₂' + 1, Nat.add_le_add_right (max_le_max l₁ l₂) 1, .impIn _ d₁ d₂⟩
  | @boxOut _ C y A _ ih =>
    rcases (goodSeq_fillOut C 0 _).mp hS with ⟨_, _, _, hy, _⟩; subst y
    exact nik_out₁ (S₀ := .step 0 x (.here 0 A)) hS (fun h => ⟨by simp, ⟨rfl, trivial⟩, h.2⟩)
      ih fun d => .boxOut _ (by simpa using d)
  | andOut C _ _ i₁ i₂ =>
    rcases (goodSeq_fillOut C 0 _).mp hS with ⟨hc, hca, h0, hAB⟩
    rcases i₁ ((goodSeq_fillOut C 0 _).mpr ⟨hc, hca, h0, hAB.1⟩) with ⟨h₁', hh₁', d₁⟩
    rcases i₂ ((goodSeq_fillOut C 0 _).mpr ⟨hc, hca, h0, hAB.2⟩) with ⟨h₂', hh₂', d₂⟩
    simp only [OutputCtx.pruneNonX_fillOut, map_zero] at d₁ d₂ ⊢
    exact ⟨max h₁' h₂' + 1, Nat.add_le_add_right (max_le_max hh₁' hh₂') 1, .andOut _ d₁ d₂⟩
  | @propDia _ _ _ _ _ _ _ _ y A hp₁ hp₂ hpath _ ih =>
    rcases hp₁.info with ⟨_, _, hp₁p, hp₁o, _⟩; rcases hp₂.info with ⟨_, _, hp₂p, hp₂o, _⟩
    have hΔ : GoodLHS x _ := hp₁p ▸ hS.1
    rcases (by simpa [hp₁o] using hS.2.2 : _ ∧ _) with ⟨hy, hA⟩; subst y
    have hw : XBiReach x _ _ _ := hp₁.xBiReach_of_allStepsEq hS.2.1
    rcases placeOutAt_pruneNonX hp₁ hΔ with ⟨G₁', hr₁', hc₁, hact₁⟩
    rcases hact₁ hw with ⟨hp₁', _⟩; rcases hpath with ⟨π, hIn, hstr⟩; rw [hext.2.2] at hstr
    rcases hc₁.lift_path ((hc₁.mem_verts_iff _).mpr hw) hIn
      (mem_pair_of_mem_charLang_liftModalAxioms hstr) with ⟨hπ', hu'⟩
    rcases placeOutAt_pruneNonX hp₂ hΔ with ⟨G₂', hr₂', hc₂, hact₂⟩
    rcases hact₂ ((hc₁.mem_verts_iff _).mp hu') with ⟨hp₂', hS'a⟩
    rcases ih ⟨hp₂p ▸ hΔ, hS'a, hp₂o ▸ hA⟩ with ⟨h', hh', d⟩
    exact ⟨h' + 1, Nat.add_le_add_right hh' 1,
      .propDia hp₁' (XClosedSubgraph.unique hc₁ hc₂ hr₁' hr₂' ▸ hp₂') ⟨π, hπ', hstr⟩ d⟩
  | @propBox _ _ _ _ _ _ _ y A hadd hmem hpath _ ih =>
    rcases addInpAt_pruneNonX hadd hS with ⟨G', _, hc, hact⟩
    rcases hc.inp_modal _ _ hmem with ⟨hy, hA⟩; subst y
    rcases hpath with ⟨π, hIn, hstr⟩; rw [hext.2.2] at hstr
    rcases hc.lift_path (hc.form_verts _ _ (hc.form_eq.symm ▸ hmem)) hIn
      (mem_pair_of_mem_charLang_liftModalAxioms hstr) with ⟨hπ', hu'⟩
    rcases hact ((hc.mem_verts_iff _).mp hu') hA with ⟨hadd', hS'⟩
    rcases ih hS' with ⟨h', hh', d⟩
    exact ⟨h' + 1, Nat.add_le_add_right hh' 1,
      .propBox hadd' (hc.form_eq.symm ▸ hmem) ⟨π, hπ', hstr⟩ d⟩
end CounterexampleAndSeparation

/-- Separation property: for any grammar-preserving $x$-extension and any $x$-formula $F$, $F$ is
derivable in $\mathbf{N}^*_\Sigma(\mathcal{A})$ iff $F$ is derivable in $\mathsf{NIK}(\mathcal{B})$.
-/
theorem ncalcFormulaDeriv_iff_nikFormulaDeriv {P α : Type*} {ℬ : Set ModalAxiomSchema}
    {𝒜 : Set (AxiomSchema α)} {x : ModalChar α} (hext : IsGrammarPreservingXExtension x ℬ 𝒜)
    {F : Formula P α} (hF : IsModalCharFormula x F) :
    NCalcFormulaDeriv 𝒜 F ↔ NIKFormulaDeriv ℬ x F := by
  refine ⟨fun ⟨h, hd⟩ => ?_, fun ⟨h, hd⟩ => ⟨h, hd.toNCalcDerivAt_of_isXExtension hext.1⟩⟩
  rcases ncalcDerivAt_to_nikDerivLe hext hd ⟨goodLHS_zero x, trivial, hF⟩ with ⟨h', _, hd'⟩
  exact ⟨h', by simpa using hd'⟩

/-- Encoded mono-modal Separation property on `ModalFormula P`. -/
theorem ncalcFormulaDeriv_toFormula_iff_nikFormulaDeriv {P α : Type*} {ℬ : Set ModalAxiomSchema}
    {𝒜 : Set (AxiomSchema α)} {x : ModalChar α} (hext : IsGrammarPreservingXExtension x ℬ 𝒜)
    (A : ModalFormula P) :
    NCalcFormulaDeriv 𝒜 (A.toFormula x) ↔ NIKFormulaDeriv ℬ x (A.toFormula x) :=
  ncalcFormulaDeriv_iff_nikFormulaDeriv hext (A.isModalCharFormula_toFormula x)

/-- Soundness and completeness of $\mathsf{NIK}(\mathcal{B})$:
for any $x \in \Sigma$ and modal formula $A \in \mathcal{L}$, $A$ is derivable in
$\mathsf{NIK}(\mathcal{B})$ iff $A \in \mathsf{IK}(\mathcal{B})$. -/
theorem nikFormulaDeriv_iff_ikModalThm {P : Type u} {α : Type v} {x : ModalChar α}
    {ℬ : Set ModalAxiomSchema} (A : ModalFormula P) :
    NIKFormulaDeriv ℬ x (A.toFormula x) ↔ IKModalThm ℬ A :=
  (ncalcFormulaDeriv_iff_nikFormulaDeriv (liftModalAxioms_isGrammarPreservingXExtension x ℬ)
    (A.isModalCharFormula_toFormula x)).symm.trans
    (ncalcFormulaDeriv_iff_ikmThm.trans (ikModalThm_iff_ikmThm_liftModalAxioms x ℬ A).symm)

/-- Encoded $x$-formula soundness and completeness of $\mathsf{NIK}(\mathcal{B})$ for any
$x$-formula $F \in \mathcal{L}(\Sigma)$. -/
theorem nikFormulaDeriv_iff_ikModalEncodedThm {P : Type u} {α : Type v} {x : ModalChar α}
    {ℬ : Set ModalAxiomSchema} {F : Formula P α} (hF : IsModalCharFormula x F) :
    NIKFormulaDeriv ℬ x F ↔ IKModalEncodedThm x ℬ F := by
  rcases (isModalCharFormula_iff_exists_toFormula x F).mp hF with ⟨A, rfl⟩
  exact (nikFormulaDeriv_iff_ikModalThm A).trans (ikModalEncodedThm_toFormula_iff x ℬ A).symm

/-- If $\mathsf{IK_m}(\Sigma, \mathcal{A})$ is a grammar-preserving $x$-extension of
$\mathsf{IK}(\mathcal{B})$, then $\mathsf{IK_m}(\Sigma, \mathcal{A})$ is an $x$-conservative
extension of $\mathsf{IK}(\mathcal{B})$. -/
theorem ikm_conservative_over_ikModal {P : Type u} {α : Type v} {x : ModalChar α}
    {ℬ : Set ModalAxiomSchema} {𝒜 : Set (AxiomSchema α)}
    (hext : IsGrammarPreservingXExtension x ℬ 𝒜) :
    IsXConservativeExtension (P := P) x ℬ 𝒜 :=
  (isXConservativeExtension_iff_toFormula x ℬ 𝒜).mpr fun _ =>
    ikModalThm_of_ikmThm_of_charLang_subset x hext.1.1.mpr hext.2.1 hext.2.2.le

/-- Ewald's intuitionistic tense logic $\mathsf{IKt} = \mathsf{IK_m}(\Sigma, \emptyset)$ is a
conservative extension of the base intuitionistic modal logic $\mathsf{IK}$. -/
theorem ewald_ikt_conservative_over_ik {P : Type u} {α : Type v} (x : ModalChar α)
    (A : ModalFormula P) : IKmBaseThm (A.toFormula x) ↔ IKModalBaseThm A := by
  rw [ikModalBaseThm_iff]; change IKmThm ∅ (A.toFormula x) ↔ IKModalThm ∅ A
  refine ⟨(isXConservativeExtension_iff_toFormula x ∅ ∅).mp
    (ikm_conservative_over_ikModal (empty_isGrammarPreservingXExtension x)) A, fun h => ?_⟩
  have hlift := (ikModalThm_iff_ikmThm_liftModalAxioms x ∅ A).mp h
  rwa [show liftModalAxioms x ∅ = ∅ by ext; simp] at hlift

end Papers.arxiv_2210_17139

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouko Väänänen, "The Strategic Balance of
   Games in Logic", arXiv:2212.01658 (2022-12-03; no local arxiv_metadata.json version suffix),
   https://arxiv.org/abs/2212.01658. Original paper copyright (c) 2022 Jouko Väänänen, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import TauCeti.ModelTheory.Sublanguage
public import Papers.arxiv_2212_01658.DistinguishingFormula

/-!
# Sublanguage, Existential, and Universal Refinements of Theorems 4 and 5

This module formalizes the sublanguage, existential, and universal syntactic refinements in
Section 4 of Jouko Väänänen's *The Strategic Balance of Games in Logic* (`arXiv:2212.01658`,
`Vaananen_for_Abramsky_final.tex:418-423`):

1. **Sublanguage Refinements (`ef_and_eval_to_eval_sublanguage`,
   `ef_abelard_to_eval_distinguishing_sublanguage`)**: when the non-logical symbols of $\phi$ lie
   in $L' \subseteq L$, Theorem 4 requires only an Eloise strategy in
   $\mathrm{EF}_m(M \restriction L', N \restriction L')$, and conversely a winning Abelard strategy
   in $\mathrm{EF}_m(M \restriction L', N \restriction L')$ yields a separating sentence over $L'$.
2. **Existential Refinement (`EFForthEloiseStrategy`, `isWinning_efEvalThetaForth`,
   `distExSentence`, `ef_abelard_left_to_eval_existential_sentence`)**: when $\phi$ is existential,
   Theorem 4 requires only the one-sided forth EF game where Abelard moves in $M$; conversely,
   when Abelard's winning strategy $\tau$ moves only in $M$, the distinguishing sentence $\phi$ can
   be chosen existential.
3. **Universal Refinement (`EFBackEloiseStrategy`, `isWinning_efEvalThetaBack`, `distAllSentence`,
   `ef_abelard_right_to_eval_universal_sentence`)**: when $\phi$ is universal, Theorem 4 requires
   only the one-sided back EF game where Abelard moves in $N$; conversely, when Abelard's winning
   strategy $\tau$ moves only in $N$, the distinguishing sentence $\phi$ can be chosen universal.
4. **Non-vacuity witnesses (`exists_nontrivial_ef_refinements`)**: explicit inhabitation of the
   sublanguage, existential, and universal refinements on nontrivial `Fin 2` structures.
-/

public section

universe u v u' v' uκ w w' w''

namespace Papers.arxiv_2212_01658

open FirstOrder Language Structure

/-! ### Sublanguage refinements of Theorems 4 and 5 -/

/-- Pull an Evaluation Game strategy for Eloise on `LHom.onInfNNF g ψ` back to `ψ`. -/
def EvalEloiseStrategy.ofOnInfNNF {L' : Language.{u', v'}} {L : Language.{u, v}}
    (g : L' →ᴸ L) {κ : Type uκ} {M : Type w} {n : ℕ} {a : Fin n → M} :
    ∀ {ψ : InfNNF L' κ Empty n},
      EvalEloiseStrategy M (LHom.onInfNNF g ψ) a → EvalEloiseStrategy M ψ a
  | .falsum, σ => by cases σ; exact .falsum
  | .verum, σ => by cases σ; exact .verum
  | .equal _ _, σ => by cases σ; exact .equal
  | .notEqual _ _, σ => by cases σ; exact .notEqual
  | .rel _ _, σ => by cases σ; exact .rel
  | .notRel _ _, σ => by cases σ; exact .notRel
  | .inf _ _, σ => by
      cases σ with
      | inf σ₀ σ₁ => exact .inf (ofOnInfNNF g σ₀) (ofOnInfNNF g σ₁)
  | .sup _ _, σ => by
      cases σ with
      | sup choice σc =>
        cases choice
        · exact .sup false (ofOnInfNNF g σc)
        · exact .sup true (ofOnInfNNF g σc)
  | .iInf _, σ => by
      cases σ with
      | iInf σs => exact .iInf fun i ↦ ofOnInfNNF g (σs i)
  | .iSup _, σ => by
      cases σ with
      | iSup c σc => exact .iSup c (ofOnInfNNF g σc)
  | .all _, σ => by
      cases σ with
      | all σa => exact .all fun x ↦ ofOnInfNNF g (σa x)
  | .ex _, σ => by
      cases σ with
      | ex x σx => exact .ex x (ofOnInfNNF g σx)

/-- Push an Evaluation Game strategy for Eloise on `ψ` forward along `g : L' →ᴸ L` to
`LHom.onInfNNF g ψ`. -/
def EvalEloiseStrategy.toOnInfNNF {L' : Language.{u', v'}} {L : Language.{u, v}}
    (g : L' →ᴸ L) {κ : Type uκ} {M : Type w} {n : ℕ} {a : Fin n → M} :
    ∀ {ψ : InfNNF L' κ Empty n},
      EvalEloiseStrategy M ψ a → EvalEloiseStrategy M (LHom.onInfNNF g ψ) a
  | .falsum, .falsum => .falsum
  | .verum, .verum => .verum
  | .equal _ _, .equal => .equal
  | .notEqual _ _, .notEqual => .notEqual
  | .rel R ts, σ => by
      cases σ
      exact .rel
  | .notRel R ts, σ => by
      cases σ
      exact .notRel
  | .inf _ _, .inf σ₀ σ₁ => .inf (toOnInfNNF g σ₀) (toOnInfNNF g σ₁)
  | .sup _ _, .sup false σc => .sup false (toOnInfNNF g σc)
  | .sup _ _, .sup true σc => .sup true (toOnInfNNF g σc)
  | .iInf _, .iInf σs => .iInf fun i ↦ toOnInfNNF g (σs i)
  | .iSup _, .iSup c σc => .iSup c (toOnInfNNF g σc)
  | .all _, .all σa => .all fun x ↦ toOnInfNNF g (σa x)
  | .ex _, .ex x σx => .ex x (toOnInfNNF g σx)

/-- Push an Evaluation Game strategy for Abelard on `ψ` forward along `g : L' →ᴸ L` to
`LHom.onInfNNF g ψ`. -/
def EvalAbelardStrategy.toOnInfNNF {L' : Language.{u', v'}} {L : Language.{u, v}}
    (g : L' →ᴸ L) {κ : Type uκ} {M : Type w} {n : ℕ} {a : Fin n → M} :
    ∀ {ψ : InfNNF L' κ Empty n},
      EvalAbelardStrategy M ψ a → EvalAbelardStrategy M (LHom.onInfNNF g ψ) a
  | .falsum, .falsum => .falsum
  | .verum, .verum => .verum
  | .equal _ _, .equal => .equal
  | .notEqual _ _, .notEqual => .notEqual
  | .rel R ts, σ => by
      cases σ
      exact .rel
  | .notRel R ts, σ => by
      cases σ
      exact .notRel
  | .inf _ _, .inf false σc => .inf false (toOnInfNNF g σc)
  | .inf _ _, .inf true σc => .inf true (toOnInfNNF g σc)
  | .sup _ _, .sup σ₀ σ₁ => .sup (toOnInfNNF g σ₀) (toOnInfNNF g σ₁)
  | .iInf _, .iInf c σc => .iInf c (toOnInfNNF g σc)
  | .iSup _, .iSup σs => .iSup fun i ↦ toOnInfNNF g (σs i)
  | .all _, .all x σx => .all x (toOnInfNNF g σx)
  | .ex _, .ex σa => .ex fun x ↦ toOnInfNNF g (σa x)

private lemma eq_realize_onTerm_iff {L' : Language.{u', v'}} {L : Language.{u, v}}
    (g : L' →ᴸ L) {M : Type w} [instM : L.Structure M] {n : ℕ}
    (t₁ t₂ : L'.Term (Empty ⊕ Fin n)) (a : Fin n → M) :
    @Term.realize L M instM (Empty ⊕ Fin n) (Sum.elim Empty.elim a) (g.onTerm t₁) =
        @Term.realize L M instM (Empty ⊕ Fin n) (Sum.elim Empty.elim a) (g.onTerm t₂) ↔
      @Term.realize L' M (g.reduct M) (Empty ⊕ Fin n) (Sum.elim Empty.elim a) t₁ =
        @Term.realize L' M (g.reduct M) (Empty ⊕ Fin n) (Sum.elim Empty.elim a) t₂ := by
  let _ : L'.Structure M := g.reduct M
  have _ : FirstOrder.Language.LHom.IsExpansionOn g M := g.isExpansionOn_reduct M
  rw [FirstOrder.Language.LHom.realize_onTerm g t₁,
    FirstOrder.Language.LHom.realize_onTerm g t₂]

private lemma relMap_onRelation_iff {L' : Language.{u', v'}} {L : Language.{u, v}}
    (g : L' →ᴸ L) {M : Type w} [instM : L.Structure M] {n l : ℕ}
    (R : L'.Relations l) (ts : Fin l → L'.Term (Empty ⊕ Fin n)) (a : Fin n → M) :
    @RelMap L M instM l (g.onRelation R)
        (fun i ↦ @Term.realize L M instM (Empty ⊕ Fin n) (Sum.elim Empty.elim a)
          (g.onTerm (ts i))) ↔
      @RelMap L' M (g.reduct M) l R
        (fun i ↦ @Term.realize L' M (g.reduct M) (Empty ⊕ Fin n) (Sum.elim Empty.elim a)
          (ts i)) := by
  let _ : L'.Structure M := g.reduct M
  have _ : FirstOrder.Language.LHom.IsExpansionOn g M := g.isExpansionOn_reduct M
  have hts :
      (fun i ↦ @Term.realize L M instM (Empty ⊕ Fin n) (Sum.elim Empty.elim a) (g.onTerm (ts i))) =
      fun i ↦ @Term.realize L' M (g.reduct M) (Empty ⊕ Fin n) (Sum.elim Empty.elim a) (ts i) :=
    funext fun i ↦ FirstOrder.Language.LHom.realize_onTerm g (ts i) (Sum.elim Empty.elim a)
  rw [hts, g.map_onRelation R]

theorem EvalEloiseStrategy.isWinning_ofOnInfNNF_iff {L' : Language.{u', v'}}
    {L : Language.{u, v}} (g : L' →ᴸ L) {κ : Type uκ} {M : Type w}
    [instM : L.Structure M] {n : ℕ} {a : Fin n → M} :
    ∀ {ψ : InfNNF L' κ Empty n} (σ : EvalEloiseStrategy M (LHom.onInfNNF g ψ) a),
      @EvalEloiseStrategy.IsWinning L' κ M (g.reduct M) n ψ a (σ.ofOnInfNNF g) ↔
        @EvalEloiseStrategy.IsWinning L κ M instM n (LHom.onInfNNF g ψ) a σ
  | .falsum, σ => by cases σ; exact Iff.rfl
  | .verum, σ => by cases σ; exact Iff.rfl
  | .equal t₁ t₂, σ => by cases σ; exact (eq_realize_onTerm_iff g t₁ t₂ a).symm
  | .notEqual t₁ t₂, σ => by cases σ; exact (eq_realize_onTerm_iff g t₁ t₂ a).not.symm
  | .rel R ts, σ => by cases σ; exact (relMap_onRelation_iff g R ts a).symm
  | .notRel R ts, σ => by cases σ; exact (relMap_onRelation_iff g R ts a).not.symm
  | .inf _ _, σ => by
      cases σ with
      | inf σ₀ σ₁ =>
        exact and_congr (isWinning_ofOnInfNNF_iff g σ₀) (isWinning_ofOnInfNNF_iff g σ₁)
  | .sup _ _, σ => by
      cases σ with
      | sup choice σc =>
        cases choice
        · exact isWinning_ofOnInfNNF_iff g σc
        · exact isWinning_ofOnInfNNF_iff g σc
  | .iInf _, σ => by
      cases σ with
      | iInf σs => exact forall_congr' fun i ↦ isWinning_ofOnInfNNF_iff g (σs i)
  | .iSup _, σ => by
      cases σ with
      | iSup _ σc => exact isWinning_ofOnInfNNF_iff g σc
  | .all _, σ => by
      cases σ with
      | all σa => exact forall_congr' fun x ↦ isWinning_ofOnInfNNF_iff g (σa x)
  | .ex _, σ => by
      cases σ with
      | ex _ σx => exact isWinning_ofOnInfNNF_iff g σx

theorem EvalEloiseStrategy.isWinning_toOnInfNNF_iff {L' : Language.{u', v'}}
    {L : Language.{u, v}} (g : L' →ᴸ L) {κ : Type uκ} {M : Type w}
    [instM : L.Structure M] {n : ℕ} {a : Fin n → M} :
    ∀ {ψ : InfNNF L' κ Empty n} (σ : EvalEloiseStrategy M ψ a),
      @EvalEloiseStrategy.IsWinning L κ M instM n (LHom.onInfNNF g ψ) a (σ.toOnInfNNF g) ↔
        @EvalEloiseStrategy.IsWinning L' κ M (g.reduct M) n ψ a σ
  | .falsum, .falsum => Iff.rfl
  | .verum, .verum => Iff.rfl
  | .equal t₁ t₂, .equal => eq_realize_onTerm_iff g t₁ t₂ a
  | .notEqual t₁ t₂, .notEqual => (eq_realize_onTerm_iff g t₁ t₂ a).not
  | .rel R ts, .rel => relMap_onRelation_iff g R ts a
  | .notRel R ts, .notRel => (relMap_onRelation_iff g R ts a).not
  | .inf _ _, .inf σ₀ σ₁ =>
      and_congr (isWinning_toOnInfNNF_iff g σ₀) (isWinning_toOnInfNNF_iff g σ₁)
  | .sup _ _, .sup false σc => isWinning_toOnInfNNF_iff g σc
  | .sup _ _, .sup true σc => isWinning_toOnInfNNF_iff g σc
  | .iInf _, .iInf σs => forall_congr' fun i ↦ isWinning_toOnInfNNF_iff g (σs i)
  | .iSup _, .iSup _ σc => isWinning_toOnInfNNF_iff g σc
  | .all _, .all σa => forall_congr' fun x ↦ isWinning_toOnInfNNF_iff g (σa x)
  | .ex _, .ex _ σx => isWinning_toOnInfNNF_iff g σx

theorem EvalAbelardStrategy.isWinning_toOnInfNNF_iff {L' : Language.{u', v'}}
    {L : Language.{u, v}} (g : L' →ᴸ L) {κ : Type uκ} {M : Type w}
    [instM : L.Structure M] {n : ℕ} {a : Fin n → M} :
    ∀ {ψ : InfNNF L' κ Empty n} (σ : EvalAbelardStrategy M ψ a),
      @EvalAbelardStrategy.IsWinning L κ M instM n (LHom.onInfNNF g ψ) a (σ.toOnInfNNF g) ↔
        @EvalAbelardStrategy.IsWinning L' κ M (g.reduct M) n ψ a σ
  | .falsum, .falsum => Iff.rfl
  | .verum, .verum => Iff.rfl
  | .equal t₁ t₂, .equal => (eq_realize_onTerm_iff g t₁ t₂ a).not
  | .notEqual t₁ t₂, .notEqual => eq_realize_onTerm_iff g t₁ t₂ a
  | .rel R ts, .rel => (relMap_onRelation_iff g R ts a).not
  | .notRel R ts, .notRel => relMap_onRelation_iff g R ts a
  | .inf _ _, .inf false σc => isWinning_toOnInfNNF_iff g σc
  | .inf _ _, .inf true σc => isWinning_toOnInfNNF_iff g σc
  | .sup _ _, .sup σ₀ σ₁ =>
      and_congr (isWinning_toOnInfNNF_iff g σ₀) (isWinning_toOnInfNNF_iff g σ₁)
  | .iInf _, .iInf _ σc => isWinning_toOnInfNNF_iff g σc
  | .iSup _, .iSup σs => forall_congr' fun i ↦ isWinning_toOnInfNNF_iff g (σs i)
  | .all _, .all _ σx => isWinning_toOnInfNNF_iff g σx
  | .ex _, .ex σa => forall_congr' fun x ↦ isWinning_toOnInfNNF_iff g (σa x)

/-- **Sublanguage refinement of Theorem 4** (`Vaananen_for_Abramsky_final.tex:418`): if the
non-logical symbols of `g.onInfNNF φ` come from `L'` via `g : L' →ᴸ L`, then an Eloise strategy
`τ` in $\mathrm{EF}_m(M \restriction L', N \restriction L')$ and an Eloise strategy `σ` in
$G(M, \phi)$ combine into an Eloise strategy in $G(N, \phi)$ preserving winning strategies. -/
theorem ef_and_eval_to_eval_sublanguage {L' : Language.{u', v'}} {L : Language.{u, v}}
    (g : L' →ᴸ L) {κ : Type uκ} (M : Type w) (N : Type w')
    [instM : L.Structure M] [instN : L.Structure N] {m : ℕ}
    (φ : InfNNFSentence L' κ) (hqr : φ.qrank ≤ (m : Ordinal.{uκ})) :
    ∃ Θ_sub : EvalEloiseStrategy M (LHom.onInfNNF g φ) Fin.elim0 →
        EFEloiseStrategy M N m Fin.elim0 Fin.elim0 →
        EvalEloiseStrategy N (LHom.onInfNNF g φ) Fin.elim0,
      ∀ (σ : EvalEloiseStrategy M (LHom.onInfNNF g φ) Fin.elim0)
        (τ : EFEloiseStrategy M N m Fin.elim0 Fin.elim0),
        @EvalEloiseStrategy.IsWinning L κ M instM 0 (LHom.onInfNNF g φ) Fin.elim0 σ →
        @EFEloiseStrategy.IsWinning L' M N (g.reduct M) (g.reduct N) m 0 Fin.elim0 Fin.elim0 τ →
        @EvalEloiseStrategy.IsWinning L κ N instN 0 (LHom.onInfNNF g φ) Fin.elim0
          (Θ_sub σ τ) := by
  refine ⟨fun σ τ ↦ (efEvalTheta τ hqr (σ.ofOnInfNNF g)).toOnInfNNF g, fun σ τ hσ hτ ↦ ?_⟩
  let _ : L'.Structure M := g.reduct M
  let _ : L'.Structure N := g.reduct N
  rw [EvalEloiseStrategy.isWinning_toOnInfNNF_iff]
  exact isWinning_efEvalTheta (hqr := hqr) hτ
    ((EvalEloiseStrategy.isWinning_ofOnInfNNF_iff g σ).mpr hσ)

/-- **Sublanguage refinement of Theorem 5** (`Vaananen_for_Abramsky_final.tex:422`): given
`g : L' →ᴸ L`, there is an $L'$-sentence `φ₀` of quantifier rank at most `m` (whose image
`φ := LHom.onInfNNF g φ₀` uses only symbols from `L'`) and strategy translations `Ξ_E`, `Ξ_A`
taking any Abelard strategy `τ` in $\mathrm{EF}_m(M \restriction L', N \restriction L')$ to
strategies in $G(M, \phi)$ and $G(N, \phi)$ preserving winning strategies. -/
theorem ef_abelard_to_eval_distinguishing_sublanguage {L' : Language.{u', v'}}
    {L : Language.{u, v}} (g : L' →ᴸ L) (M : Type w) (N : Type w')
    [instM : L.Structure M] [instN : L.Structure N] (m : ℕ) :
    ∃ (κ : Type (max u' v' w)) (φ₀ : InfNNFSentence L' κ)
      (Ξ_E : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        EvalEloiseStrategy M (LHom.onInfNNF g φ₀) Fin.elim0)
      (Ξ_A : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        EvalAbelardStrategy N (LHom.onInfNNF g φ₀) Fin.elim0),
      (LHom.onInfNNF g φ₀).qrank ≤ (m : Ordinal.{max u' v' w}) ∧
      ∀ τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
        @EvalEloiseStrategy.IsWinning L κ M instM 0 (LHom.onInfNNF g φ₀) Fin.elim0 (Ξ_E τ) ∧
        (@EFAbelardStrategy.IsWinning L' M N (g.reduct M) (g.reduct N) m 0
          Fin.elim0 Fin.elim0 τ →
          @EvalAbelardStrategy.IsWinning L κ N instN 0 (LHom.onInfNNF g φ₀) Fin.elim0
            (Ξ_A τ)) := by
  let _ : L'.Structure M := g.reduct M
  let _ : L'.Structure N := g.reduct N
  refine ⟨DistKappa L' M, @distSentence L' M (g.reduct M) m,
    fun τ ↦ EvalEloiseStrategy.toOnInfNNF g (@distinguishingEloiseStrategy L' M N (g.reduct M) m τ),
    fun τ ↦ EvalAbelardStrategy.toOnInfNNF g
      (@distinguishingAbelardStrategy L' M N (g.reduct M) (g.reduct N) m τ),
    ?_, fun τ ↦ ⟨?_, fun hτ ↦ ?_⟩⟩
  · rw [LHom.qrank_onInfNNF]
    exact @qrank_distSentence_le L' M (g.reduct M) m
  · rw [EvalEloiseStrategy.isWinning_toOnInfNNF_iff]
    exact @isWinning_distinguishingEloiseStrategy L' M N (g.reduct M) m τ
  · rw [EvalAbelardStrategy.isWinning_toOnInfNNF_iff]
    exact @isWinning_distinguishingAbelardStrategy L' M N (g.reduct M) (g.reduct N) m τ hτ

/-! ### Existential and universal refinements of Theorems 4 and 5 -/

/-- Predicate asserting that Abelard's strategy `τ` in $\mathrm{EF}_k(M, N)$ only chooses elements
in the left structure `M` (`left` moves). -/
@[expose] def EFAbelardStrategy.OnlyLeft {M : Type w} {N : Type w'} :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, EFAbelardStrategy M N k a b → Prop
  | _, _, _, _, .zero => True
  | _, _, _, _, .left _ cont => ∀ y : N, OnlyLeft (cont y)
  | _, _, _, _, .right _ _ => False

/-- Predicate asserting that Abelard's strategy `τ` in $\mathrm{EF}_k(M, N)$ only chooses elements
in the right structure `N` (`right` moves). -/
@[expose] def EFAbelardStrategy.OnlyRight {M : Type w} {N : Type w'} :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, EFAbelardStrategy M N k a b → Prop
  | _, _, _, _, .zero => True
  | _, _, _, _, .left _ _ => False
  | _, _, _, _, .right _ cont => ∀ x : M, OnlyRight (cont x)

/-- Eloise's strategy in the one-sided forth EF game $\mathrm{EF}^{\exists}_k(M, N)$ where Abelard
only moves in `M`. -/
inductive EFForthEloiseStrategy (M : Type w) (N : Type w') :
    ℕ → {n : ℕ} → (Fin n → M) → (Fin n → N) → Type (max w w') where
  | zero {n : ℕ} {a : Fin n → M} {b : Fin n → N} : EFForthEloiseStrategy M N 0 a b
  | succ {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (forth : M → N)
      (forth_cont : ∀ x : M, EFForthEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b (forth x))) :
      EFForthEloiseStrategy M N (k + 1) a b

/-- Winning predicate for Eloise in the one-sided forth EF game. -/
@[expose] def EFForthEloiseStrategy.IsWinning {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, EFForthEloiseStrategy M N k a b → Prop
  | _, _, a, b, .zero => SameLiterals L a b
  | _, _, a, b, .succ _ forth_cont =>
      SameLiterals L a b ∧ ∀ x : M, IsWinning (L := L) (forth_cont x)

@[simp, grind =] theorem EFForthEloiseStrategy.isWinning_zero {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    (.zero : EFForthEloiseStrategy M N 0 a b).IsWinning (L := L) ↔ SameLiterals L a b :=
  Iff.rfl

@[simp, grind =] theorem EFForthEloiseStrategy.isWinning_succ {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (forth : M → N)
    (forth_cont : ∀ x : M, EFForthEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b (forth x))) :
    (EFForthEloiseStrategy.succ forth forth_cont).IsWinning (L := L) ↔
      SameLiterals L a b ∧ ∀ x : M, (forth_cont x).IsWinning (L := L) :=
  Iff.rfl

/-- Forget `back` moves to restrict a full `EFEloiseStrategy` to `EFForthEloiseStrategy`. -/
def EFEloiseStrategy.toForth {M : Type w} {N : Type w'} :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N},
      EFEloiseStrategy M N k a b → EFForthEloiseStrategy M N k a b
  | _, _, _, _, .zero => .zero
  | _, _, _, _, .succ forth _ forth_cont _ =>
      .succ forth fun x ↦ (forth_cont x).toForth

theorem EFEloiseStrategy.isWinning_toForth {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {τ : EFEloiseStrategy M N k a b},
      τ.IsWinning (L := L) → τ.toForth.IsWinning (L := L)
  | _, _, _, _, .zero, h => h
  | _, _, _, _, .succ _ _ fc bc, h => by
      rw [EFEloiseStrategy.isWinning_succ] at h
      rw [EFEloiseStrategy.toForth, EFForthEloiseStrategy.isWinning_succ]
      exact ⟨h.1, fun x ↦ isWinning_toForth (h.2.1 x)⟩

/-- Eloise's strategy in the one-sided back EF game $\mathrm{EF}^{\forall}_k(M, N)$ where Abelard
only moves in `N`. -/
inductive EFBackEloiseStrategy (M : Type w) (N : Type w') :
    ℕ → {n : ℕ} → (Fin n → M) → (Fin n → N) → Type (max w w') where
  | zero {n : ℕ} {a : Fin n → M} {b : Fin n → N} : EFBackEloiseStrategy M N 0 a b
  | succ {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (back : N → M)
      (back_cont : ∀ y : N, EFBackEloiseStrategy M N k (Fin.snoc a (back y)) (Fin.snoc b y)) :
      EFBackEloiseStrategy M N (k + 1) a b

/-- Winning predicate for Eloise in the one-sided back EF game. -/
@[expose] def EFBackEloiseStrategy.IsWinning {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, EFBackEloiseStrategy M N k a b → Prop
  | _, _, a, b, .zero => SameLiterals L a b
  | _, _, a, b, .succ _ back_cont =>
      SameLiterals L a b ∧ ∀ y : N, IsWinning (L := L) (back_cont y)

@[simp, grind =] theorem EFBackEloiseStrategy.isWinning_zero {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    (.zero : EFBackEloiseStrategy M N 0 a b).IsWinning (L := L) ↔ SameLiterals L a b :=
  Iff.rfl

@[simp, grind =] theorem EFBackEloiseStrategy.isWinning_succ {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (back : N → M)
    (back_cont : ∀ y : N, EFBackEloiseStrategy M N k (Fin.snoc a (back y)) (Fin.snoc b y)) :
    (EFBackEloiseStrategy.succ back back_cont).IsWinning (L := L) ↔
      SameLiterals L a b ∧ ∀ y : N, (back_cont y).IsWinning (L := L) :=
  Iff.rfl

/-- Forget `forth` moves to restrict a full `EFEloiseStrategy` to `EFBackEloiseStrategy`. -/
def EFEloiseStrategy.toBack {M : Type w} {N : Type w'} :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N},
      EFEloiseStrategy M N k a b → EFBackEloiseStrategy M N k a b
  | _, _, _, _, .zero => .zero
  | _, _, _, _, .succ _ back _ back_cont =>
      .succ back fun y ↦ (back_cont y).toBack

theorem EFEloiseStrategy.isWinning_toBack {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {τ : EFEloiseStrategy M N k a b},
      τ.IsWinning (L := L) → τ.toBack.IsWinning (L := L)
  | _, _, _, _, .zero, h => h
  | _, _, _, _, .succ _ _ fc bc, h => by
      rw [EFEloiseStrategy.isWinning_succ] at h
      rw [EFEloiseStrategy.toBack, EFBackEloiseStrategy.isWinning_succ]
      exact ⟨h.1, fun y ↦ isWinning_toBack (h.2.2 y)⟩

/-- **Existential refinement of Theorem 4** (`Vaananen_for_Abramsky_final.tex:418`): for an
existential $L_{\infty\omega}$-formula `ψ` (`ψ.IsExistential`) of quantifier rank at most `m`,
a one-sided forth EF strategy `τ : EFForthEloiseStrategy M N m a b` suffices to translate
`EvalEloiseStrategy M ψ a` to `EvalEloiseStrategy N ψ b`. -/
def efEvalThetaForth {L : Language.{u, v}} {κ : Type uκ} {M : Type w} {N : Type w'} :
    ∀ {m n : ℕ} {a : Fin n → M} {b : Fin n → N},
      EFForthEloiseStrategy M N m a b → {ψ : InfNNF L κ Empty n} →
      ψ.IsExistential → ψ.qrank ≤ (m : Ordinal.{uκ}) →
      EvalEloiseStrategy M ψ a → EvalEloiseStrategy N ψ b
  | _, _, _, _, _, .falsum, _, _, .falsum => .falsum
  | _, _, _, _, _, .verum, _, _, .verum => .verum
  | _, _, _, _, _, .equal _ _, _, _, .equal => .equal
  | _, _, _, _, _, .notEqual _ _, _, _, .notEqual => .notEqual
  | _, _, _, _, _, .rel _ _, _, _, .rel => .rel
  | _, _, _, _, _, .notRel _ _, _, _, .notRel => .notRel
  | _, _, _, _, τ, .inf _ _, hex, hqr, .inf σ₀ σ₁ =>
      .inf (efEvalThetaForth τ hex.1 (max_le_iff.mp hqr).1 σ₀)
        (efEvalThetaForth τ hex.2 (max_le_iff.mp hqr).2 σ₁)
  | _, _, _, _, τ, .sup ψ₀ ψ₁, hex, hqr, .sup false cont =>
      .sup false (efEvalThetaForth τ hex.1 (le_trans (le_max_left ψ₀.qrank ψ₁.qrank) hqr) cont)
  | _, _, _, _, τ, .sup ψ₀ ψ₁, hex, hqr, .sup true cont =>
      .sup true (efEvalThetaForth τ hex.2 (le_trans (le_max_right ψ₀.qrank ψ₁.qrank) hqr) cont)
  | _, _, _, _, τ, .iInf ψs, hex, hqr, .iInf σs =>
      .iInf fun i ↦ efEvalThetaForth τ (hex i)
        (le_trans (Ordinal.le_iSup (fun j ↦ (ψs j).qrank) i) hqr) (σs i)
  | _, _, _, _, τ, .iSup ψs, hex, hqr, .iSup c σc =>
      .iSup c (efEvalThetaForth τ (hex c)
        (le_trans (Ordinal.le_iSup (fun j ↦ (ψs j).qrank) c) hqr) σc)
  | _, _, _, _, _, .all _, hex, _, _ => False.elim hex
  | 0, _, _, _, _, .ex θ, _, hqr, _ => False.elim (not_succ_qrank_le_zero θ hqr)
  | _ + 1, _, _, _, .succ forth forth_cont, .ex _, hex, hqr, .ex x σ_ex =>
      .ex (forth x) (efEvalThetaForth (forth_cont x) hex
        (Order.succ_le_succ_iff.mp (by simpa using hqr)) σ_ex)

/-- Winning-strategy preservation for `efEvalThetaForth`. -/
theorem isWinning_efEvalThetaForth {L : Language.{u, v}} {κ : Type uκ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {a : Fin n → M} {b : Fin n → N}
      {τ : EFForthEloiseStrategy M N m a b} {ψ : InfNNF L κ Empty n}
      {hex : ψ.IsExistential} {hqr : ψ.qrank ≤ (m : Ordinal.{uκ})}
      {σ : EvalEloiseStrategy M ψ a},
      τ.IsWinning (L := L) → σ.IsWinning → (efEvalThetaForth τ hex hqr σ).IsWinning
  | 0, _, _, _, .zero, .equal t₁ t₂, _, _, .equal, hτ, hσ => (hτ.equal_iff t₁ t₂).mp hσ
  | _ + 1, _, _, _, .succ _ _, .equal t₁ t₂, _, _, .equal, hτ, hσ => (hτ.1.equal_iff t₁ t₂).mp hσ
  | 0, _, _, _, .zero, .notEqual t₁ t₂, _, _, .notEqual, hτ, hσ => (hτ.notEqual_iff t₁ t₂).mp hσ
  | _ + 1, _, _, _, .succ _ _, .notEqual t₁ t₂, _, _, .notEqual, hτ, hσ =>
      (hτ.1.notEqual_iff t₁ t₂).mp hσ
  | 0, _, _, _, .zero, .rel R ts, _, _, .rel, hτ, hσ => (hτ.rel_iff R ts).mp hσ
  | _ + 1, _, _, _, .succ _ _, .rel R ts, _, _, .rel, hτ, hσ => (hτ.1.rel_iff R ts).mp hσ
  | 0, _, _, _, .zero, .notRel R ts, _, _, .notRel, hτ, hσ => (hτ.notRel_iff R ts).mp hσ
  | _ + 1, _, _, _, .succ _ _, .notRel R ts, _, _, .notRel, hτ, hσ => (hτ.1.notRel_iff R ts).mp hσ
  | _, _, _, _, _, .falsum, _, _, .falsum, _, hσ => hσ
  | _, _, _, _, _, .verum, _, _, .verum, _, _ => trivial
  | _, _, _, _, _, .inf _ _, hex, _, .inf _ _, hτ, hσ =>
      ⟨isWinning_efEvalThetaForth (hex := hex.1) hτ hσ.1,
        isWinning_efEvalThetaForth (hex := hex.2) hτ hσ.2⟩
  | _, _, _, _, _, .sup _ _, hex, _, .sup false cont, hτ, hσ =>
      isWinning_efEvalThetaForth (hex := hex.1) (σ := cont) hτ hσ
  | _, _, _, _, _, .sup _ _, hex, _, .sup true cont, hτ, hσ =>
      isWinning_efEvalThetaForth (hex := hex.2) (σ := cont) hτ hσ
  | _, _, _, _, _, .iInf _, hex, _, .iInf _, hτ, hσ =>
      fun i ↦ isWinning_efEvalThetaForth (hex := hex i) hτ (hσ i)
  | _, _, _, _, _, .iSup _, hex, _, .iSup c σc, hτ, hσ =>
      isWinning_efEvalThetaForth (hex := hex c) (σ := σc) hτ hσ
  | _, _, _, _, _, .all _, hex, _, _, _, _ => False.elim hex
  | 0, _, _, _, _, .ex θ, _, hqr, _, _, _ => False.elim (not_succ_qrank_le_zero θ hqr)
  | _ + 1, _, _, _, .succ _ fc, .ex _, hex, _, .ex x σ_ex, hτ, hσ =>
      isWinning_efEvalThetaForth (τ := fc x) (hex := hex) (σ := σ_ex) (hτ.2 x) hσ

/-- **Universal refinement of Theorem 4** (`Vaananen_for_Abramsky_final.tex:418`): for a
universal $L_{\infty\omega}$-formula `ψ` (`ψ.IsUniversal`) of quantifier rank at most `m`,
a one-sided back EF strategy `τ : EFBackEloiseStrategy M N m a b` suffices to translate
`EvalEloiseStrategy M ψ a` to `EvalEloiseStrategy N ψ b`. -/
def efEvalThetaBack {L : Language.{u, v}} {κ : Type uκ} {M : Type w} {N : Type w'} :
    ∀ {m n : ℕ} {a : Fin n → M} {b : Fin n → N},
      EFBackEloiseStrategy M N m a b → {ψ : InfNNF L κ Empty n} →
      ψ.IsUniversal → ψ.qrank ≤ (m : Ordinal.{uκ}) →
      EvalEloiseStrategy M ψ a → EvalEloiseStrategy N ψ b
  | _, _, _, _, _, .falsum, _, _, .falsum => .falsum
  | _, _, _, _, _, .verum, _, _, .verum => .verum
  | _, _, _, _, _, .equal _ _, _, _, .equal => .equal
  | _, _, _, _, _, .notEqual _ _, _, _, .notEqual => .notEqual
  | _, _, _, _, _, .rel _ _, _, _, .rel => .rel
  | _, _, _, _, _, .notRel _ _, _, _, .notRel => .notRel
  | _, _, _, _, τ, .inf _ _, huniv, hqr, .inf σ₀ σ₁ =>
      .inf (efEvalThetaBack τ huniv.1 (max_le_iff.mp hqr).1 σ₀)
        (efEvalThetaBack τ huniv.2 (max_le_iff.mp hqr).2 σ₁)
  | _, _, _, _, τ, .sup ψ₀ ψ₁, huniv, hqr, .sup false cont =>
      .sup false (efEvalThetaBack τ huniv.1 (le_trans (le_max_left ψ₀.qrank ψ₁.qrank) hqr) cont)
  | _, _, _, _, τ, .sup ψ₀ ψ₁, huniv, hqr, .sup true cont =>
      .sup true (efEvalThetaBack τ huniv.2 (le_trans (le_max_right ψ₀.qrank ψ₁.qrank) hqr) cont)
  | _, _, _, _, τ, .iInf ψs, huniv, hqr, .iInf σs =>
      .iInf fun i ↦ efEvalThetaBack τ (huniv i)
        (le_trans (Ordinal.le_iSup (fun j ↦ (ψs j).qrank) i) hqr) (σs i)
  | _, _, _, _, τ, .iSup ψs, huniv, hqr, .iSup c σc =>
      .iSup c (efEvalThetaBack τ (huniv c)
        (le_trans (Ordinal.le_iSup (fun j ↦ (ψs j).qrank) c) hqr) σc)
  | 0, _, _, _, _, .all θ, _, hqr, _ => False.elim (not_succ_qrank_le_zero θ hqr)
  | _ + 1, _, _, _, .succ back back_cont, .all _, huniv, hqr, .all σ_all =>
      .all fun y : N ↦ efEvalThetaBack (back_cont y) huniv
        (Order.succ_le_succ_iff.mp (by simpa using hqr)) (σ_all (back y))
  | _, _, _, _, _, .ex _, huniv, _, _ => False.elim huniv

/-- Winning-strategy preservation for `efEvalThetaBack`. -/
theorem isWinning_efEvalThetaBack {L : Language.{u, v}} {κ : Type uκ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {a : Fin n → M} {b : Fin n → N}
      {τ : EFBackEloiseStrategy M N m a b} {ψ : InfNNF L κ Empty n}
      {huniv : ψ.IsUniversal} {hqr : ψ.qrank ≤ (m : Ordinal.{uκ})}
      {σ : EvalEloiseStrategy M ψ a},
      τ.IsWinning (L := L) → σ.IsWinning → (efEvalThetaBack τ huniv hqr σ).IsWinning
  | 0, _, _, _, .zero, .equal t₁ t₂, _, _, .equal, hτ, hσ => (hτ.equal_iff t₁ t₂).mp hσ
  | _ + 1, _, _, _, .succ _ _, .equal t₁ t₂, _, _, .equal, hτ, hσ => (hτ.1.equal_iff t₁ t₂).mp hσ
  | 0, _, _, _, .zero, .notEqual t₁ t₂, _, _, .notEqual, hτ, hσ => (hτ.notEqual_iff t₁ t₂).mp hσ
  | _ + 1, _, _, _, .succ _ _, .notEqual t₁ t₂, _, _, .notEqual, hτ, hσ =>
      (hτ.1.notEqual_iff t₁ t₂).mp hσ
  | 0, _, _, _, .zero, .rel R ts, _, _, .rel, hτ, hσ => (hτ.rel_iff R ts).mp hσ
  | _ + 1, _, _, _, .succ _ _, .rel R ts, _, _, .rel, hτ, hσ => (hτ.1.rel_iff R ts).mp hσ
  | 0, _, _, _, .zero, .notRel R ts, _, _, .notRel, hτ, hσ => (hτ.notRel_iff R ts).mp hσ
  | _ + 1, _, _, _, .succ _ _, .notRel R ts, _, _, .notRel, hτ, hσ => (hτ.1.notRel_iff R ts).mp hσ
  | _, _, _, _, _, .falsum, _, _, .falsum, _, hσ => hσ
  | _, _, _, _, _, .verum, _, _, .verum, _, _ => trivial
  | _, _, _, _, _, .inf _ _, huniv, _, .inf _ _, hτ, hσ =>
      ⟨isWinning_efEvalThetaBack (huniv := huniv.1) hτ hσ.1,
        isWinning_efEvalThetaBack (huniv := huniv.2) hτ hσ.2⟩
  | _, _, _, _, _, .sup _ _, huniv, _, .sup false cont, hτ, hσ =>
      isWinning_efEvalThetaBack (huniv := huniv.1) (σ := cont) hτ hσ
  | _, _, _, _, _, .sup _ _, huniv, _, .sup true cont, hτ, hσ =>
      isWinning_efEvalThetaBack (huniv := huniv.2) (σ := cont) hτ hσ
  | _, _, _, _, _, .iInf _, huniv, _, .iInf _, hτ, hσ =>
      fun i ↦ isWinning_efEvalThetaBack (huniv := huniv i) hτ (hσ i)
  | _, _, _, _, _, .iSup _, huniv, _, .iSup c σc, hτ, hσ =>
      isWinning_efEvalThetaBack (huniv := huniv c) (σ := σc) hτ hσ
  | 0, _, _, _, _, .all θ, _, hqr, _, _, _ => False.elim (not_succ_qrank_le_zero θ hqr)
  | _ + 1, _, _, _, .succ back bc, .all _, huniv, _, .all σ_all, hτ, hσ =>
      fun y ↦ isWinning_efEvalThetaBack (τ := bc y) (huniv := huniv) (σ := σ_all (back y))
        (hτ.2 y) (hσ (back y))
  | _, _, _, _, _, .ex _, huniv, _, _, _, _ => False.elim huniv

private theorem isExistential_distBaseBranch {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) (i : DistKappa L M) :
    (distBaseBranch L M s i).IsExistential := by
  classical
  rcases i with _ | ⟨n', lit⟩
  · rw [distBaseBranch_inl]; trivial
  · by_cases h : n' = n
    · subst h
      by_cases hh : lit.Holds s
      · rw [distBaseBranch_inr_of_holds M s hh]
        cases lit with
        | equal _ _ => rw [LitTemplate.toInfNNF_equal]; trivial
        | notEqual _ _ => rw [LitTemplate.toInfNNF_notEqual]; trivial
        | rel _ _ => rw [LitTemplate.toInfNNF_rel]; trivial
        | notRel _ _ => rw [LitTemplate.toInfNNF_notRel]; trivial
      · rw [distBaseBranch_inr_of_not_holds M s hh]
        trivial
    · rw [distBaseBranch_inr_of_ne M s lit h]
      trivial

private theorem isUniversal_distBaseBranch {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) (i : DistKappa L M) :
    (distBaseBranch L M s i).IsUniversal := by
  classical
  rcases i with _ | ⟨n', lit⟩
  · rw [distBaseBranch_inl]; trivial
  · by_cases h : n' = n
    · subst h
      by_cases hh : lit.Holds s
      · rw [distBaseBranch_inr_of_holds M s hh]
        cases lit with
        | equal _ _ => rw [LitTemplate.toInfNNF_equal]; trivial
        | notEqual _ _ => rw [LitTemplate.toInfNNF_notEqual]; trivial
        | rel _ _ => rw [LitTemplate.toInfNNF_rel]; trivial
        | notRel _ _ => rw [LitTemplate.toInfNNF_notRel]; trivial
      · rw [distBaseBranch_inr_of_not_holds M s hh]
        trivial
    · rw [distBaseBranch_inr_of_ne M s lit h]
      trivial

/-- Existential distinguishing formula $\psi^{\exists, m, n}_{M, s}$ for Theorem 5 when Abelard
only moves in `M`. -/
noncomputable def distExFormula (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    ℕ → ∀ (n : ℕ), (Fin n → M) → InfNNF L (DistKappa L M) Empty n
  | 0, _, s => .iInf (distBaseBranch L M s)
  | m + 1, n, s =>
      InfNNF.iInf fun i : DistKappa L M ↦
        match i with
        | .inl a => (distExFormula L M m (n + 1) (Fin.snoc s a)).ex
        | .inr _ => .verum

/-- Existential distinguishing sentence $\phi^{\exists} = \psi^{\exists, m, 0}_{M, \emptyset}$. -/
noncomputable def distExSentence (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m : ℕ) : InfNNFSentence L (DistKappa L M) :=
  distExFormula L M m 0 Fin.elim0

@[simp] theorem distExFormula_zero (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (n : ℕ) (s : Fin n → M) :
    distExFormula L M 0 n s = .iInf (distBaseBranch L M s) := by
  dsimp only [distExFormula]

@[simp] theorem distExFormula_succ (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m n : ℕ) (s : Fin n → M) :
    distExFormula L M (m + 1) n s =
      InfNNF.iInf fun i : DistKappa L M ↦
        match i with
        | .inl a => (distExFormula L M m (n + 1) (Fin.snoc s a)).ex
        | .inr _ => .verum := by
  dsimp only [distExFormula]
  rfl

/-- `distExFormula L M m n s` is always an existential formula (`IsExistential`). -/
theorem isExistential_distExFormula {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M), (distExFormula L M m n s).IsExistential
  | 0, n, s => fun i ↦ isExistential_distBaseBranch M s i
  | m + 1, n, s => fun i ↦ by
      rcases i with a | _
      · exact isExistential_distExFormula M m (n + 1) (Fin.snoc s a)
      · trivial

theorem isExistential_distExSentence {L : Language.{u, v}} (M : Type w) [L.Structure M] (m : ℕ) :
    (distExSentence L M m).IsExistential :=
  isExistential_distExFormula M m 0 Fin.elim0

theorem qrank_distExFormula_le {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M),
      (distExFormula L M m n s).qrank ≤ (m : Ordinal.{max u v w})
  | 0, n, s => by
      have : Nonempty (DistKappa L M) := nonempty_distKappa L M
      rw [distExFormula_zero, InfNNF.qrank_iInf, Nat.cast_zero]
      exact ciSup_le fun i ↦ by rw [qrank_distBaseBranch]
  | m + 1, n, s => by
      have : Nonempty (DistKappa L M) := nonempty_distKappa L M
      rw [distExFormula_succ, InfNNF.qrank_iInf]
      refine ciSup_le fun i ↦ ?_
      rcases i with a | _
      · simp only [InfNNF.qrank_ex, ← Order.succ_eq_add_one]
        exact Order.succ_le_succ (qrank_distExFormula_le M m (n + 1) (Fin.snoc s a))
      · simp

theorem qrank_distExSentence_le {L : Language.{u, v}} (M : Type w) [L.Structure M] (m : ℕ) :
    (distExSentence L M m).qrank ≤ (m : Ordinal.{max u v w}) :=
  qrank_distExFormula_le M m 0 Fin.elim0

/-- Eloise's trivial winning strategy $\Xi_E^{\exists}$ in $G(M, \psi^{\exists, m, n}_{M, s}, s)$.
-/
noncomputable def distExEloiseStrategyAux (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M), EvalEloiseStrategy M (distExFormula L M m n s) s
  | 0, n, s =>
      EvalEloiseStrategy.castFormula (distExFormula_zero L M n s).symm
        (evalEloiseDistBaseBranch L M s)
  | m + 1, n, s =>
      EvalEloiseStrategy.castFormula (distExFormula_succ L M m n s).symm
        (.iInf fun i : DistKappa L M ↦
          match i with
          | .inl a => .ex a (distExEloiseStrategyAux L M m (n + 1) (Fin.snoc s a))
          | .inr _ => .verum)

theorem isWinning_distExEloiseStrategyAux {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M), (distExEloiseStrategyAux L M m n s).IsWinning
  | 0, n, s => by
      rw [distExEloiseStrategyAux]
      exact EvalEloiseStrategy.isWinning_castFormula _ (isWinning_evalEloiseDistBaseBranch M s)
  | m + 1, n, s => by
      rw [distExEloiseStrategyAux]
      refine EvalEloiseStrategy.isWinning_castFormula _ ?_
      rw [EvalEloiseStrategy.isWinning_iInf]
      intro i
      rcases i with a | _
      · rw [EvalEloiseStrategy.isWinning_ex]
        exact isWinning_distExEloiseStrategyAux M m (n + 1) (Fin.snoc s a)
      · exact trivial

private noncomputable def distExAbelardZero (L : Language.{u, v})
    (M : Type w) {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    (s : Fin n → M) (s' : Fin n → N) :
    EvalAbelardStrategy N (distExFormula L M 0 n s) s' := by
  classical
  exact if h : ∃ i : DistKappa L M, ¬(distBaseBranch L M s i).Realize Empty.elim s' then
    let i₀ := Classical.choose h
    EvalAbelardStrategy.castFormula (distExFormula_zero L M n s).symm
      (.iInf i₀ (Classical.choose (evalAbelardStrategy_isWinning_of_not_realize
        (Classical.choose_spec h))))
  else
    EvalAbelardStrategy.castFormula (distExFormula_zero L M n s).symm
      (.iInf (defaultDistKappa L M)
        (EvalAbelardStrategy.castFormula (distBaseBranch_defaultDistKappa M s).symm .verum))

private theorem isWinning_distExAbelardZero {L : Language.{u, v}}
    (M : Type w) {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    {s : Fin n → M} {s' : Fin n → N} (hnot : ¬SameLiterals L s s') :
    (distExAbelardZero L M s s').IsWinning := by
  classical
  have hex : ∃ i : DistKappa L M, ¬(distBaseBranch L M s i).Realize Empty.elim s' := by
    have hnr := mt (realize_distFormula_zero_iff s s').mp hnot
    rw [distFormula_zero, InfNNF.realize_iInf, not_forall] at hnr
    exact hnr
  dsimp only [distExAbelardZero]
  rw [dite_eq_left hex]
  refine EvalAbelardStrategy.isWinning_castFormula _ ?_
  rw [EvalAbelardStrategy.isWinning_iInf]
  exact Classical.choose_spec (evalAbelardStrategy_isWinning_of_not_realize
    (Classical.choose_spec hex))

private noncomputable def distExAbelardOfMismatch (L : Language.{u, v})
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    ∀ (m : ℕ) {n : ℕ} (s : Fin n → M) (s' : Fin n → N),
      M → EvalAbelardStrategy N (distExFormula L M m n s) s'
  | 0, _, s, s', _ => distExAbelardZero L M s s'
  | m + 1, _, s, s', x₀ =>
      EvalAbelardStrategy.castFormula (distExFormula_succ L M m _ s).symm
        (.iInf (distInl x₀) (.ex fun y ↦
          distExAbelardOfMismatch L M N m (Fin.snoc s x₀) (Fin.snoc s' y) x₀))

private theorem isWinning_distExAbelardOfMismatch {L : Language.{u, v}}
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    ∀ (m : ℕ) {n : ℕ} {s : Fin n → M} {s' : Fin n → N} (x₀ : M),
      ¬SameLiterals L s s' → (distExAbelardOfMismatch L M N m s s' x₀).IsWinning
  | 0, _, _, _, _, hnot => isWinning_distExAbelardZero M hnot
  | m + 1, _, _, _, x₀, hnot => by
      rw [distExAbelardOfMismatch]
      refine EvalAbelardStrategy.isWinning_castFormula _ ?_
      rw [EvalAbelardStrategy.isWinning_iInf, EvalAbelardStrategy.isWinning_ex]
      intro y
      exact isWinning_distExAbelardOfMismatch M N m x₀ fun h ↦ hnot h.restrict_snoc

/-- Strategy translation $\Xi_A^{\exists}$ for one-sided (`OnlyLeft`) Abelard strategies in
$\mathrm{EF}_m(M, N)$ into $G(N, \psi^{\exists, m, n}_{M, s}, s')$. -/
noncomputable def distExAbelardStrategyAux (L : Language.{u, v})
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {s : Fin n → M} {s' : Fin n → N} (τ : EFAbelardStrategy M N m s s'),
      τ.OnlyLeft → EvalAbelardStrategy N (distExFormula L M m n s) s'
  | 0, _, s, s', .zero, _ => distExAbelardZero L M s s'
  | m + 1, _, s, s', .left x cont, hleft => by
      classical
      exact if _ : SameLiterals L s s' then
        EvalAbelardStrategy.castFormula (distExFormula_succ L M m _ s).symm
          (.iInf (distInl x) (.ex fun y ↦ distExAbelardStrategyAux L (cont y) (hleft y)))
      else
        distExAbelardOfMismatch L M N (m + 1) s s' x
  | _ + 1, _, _, _, .right _ _, hleft => False.elim hleft

theorem isWinning_distExAbelardStrategyAux {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {s : Fin n → M} {s' : Fin n → N} {τ : EFAbelardStrategy M N m s s'}
      (hleft : τ.OnlyLeft),
      τ.IsWinning (L := L) → (distExAbelardStrategyAux L τ hleft).IsWinning
  | 0, _, _, _, .zero, _, hτ => isWinning_distExAbelardZero M hτ
  | m + 1, _, s, s', .left x cont, hleft, hτ => by
      classical
      rw [distExAbelardStrategyAux]
      split_ifs with h
      · refine EvalAbelardStrategy.isWinning_castFormula _ ?_
        rw [EvalAbelardStrategy.isWinning_iInf, EvalAbelardStrategy.isWinning_ex]
        intro y
        exact isWinning_distExAbelardStrategyAux (hleft y) (hτ.resolve_left (not_not.mpr h) y)
      · exact isWinning_distExAbelardOfMismatch M N (m + 1) x h
  | _ + 1, _, _, _, .right _ _, hleft, _ => False.elim hleft

/-- **Existential refinement of Theorem 5** (`Vaananen_for_Abramsky_final.tex:422`): there is an
existential $L_{\infty\omega}$-sentence `φ` of quantifier rank at most `m` and strategy mappings
`Ξ_E`, `Ξ_A` taking any `OnlyLeft` Abelard strategy `τ` in $\mathrm{EF}_m(M, N)$ to strategies in
$G(M, \phi)$ and $G(N, \phi)$ preserving winning strategies. -/
theorem ef_abelard_left_to_eval_existential_sentence {L : Language.{u, v}}
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] (m : ℕ) :
    ∃ (κ : Type (max u v w)) (φ : InfNNFSentence L κ)
      (Ξ_E : ∀ τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
        τ.OnlyLeft → EvalEloiseStrategy M φ Fin.elim0)
      (Ξ_A : ∀ τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
        τ.OnlyLeft → EvalAbelardStrategy N φ Fin.elim0),
      φ.IsExistential ∧ φ.qrank ≤ (m : Ordinal.{max u v w}) ∧
      ∀ (τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N))
        (hleft : τ.OnlyLeft),
        (Ξ_E τ hleft).IsWinning ∧ (τ.IsWinning (L := L) → (Ξ_A τ hleft).IsWinning) :=
  ⟨DistKappa L M, distExSentence L M m,
    fun _ _ ↦ distExEloiseStrategyAux L M m 0 Fin.elim0,
    fun τ hleft ↦ distExAbelardStrategyAux L τ hleft,
    isExistential_distExSentence M m, qrank_distExSentence_le M m,
    fun _ hleft ↦ ⟨isWinning_distExEloiseStrategyAux M m 0 Fin.elim0,
      fun hτ ↦ isWinning_distExAbelardStrategyAux hleft hτ⟩⟩

/-- Universal distinguishing formula $\psi^{\forall, m, n}_{M, s}$ for Theorem 5 when Abelard
only moves in `N`. -/
noncomputable def distAllFormula (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    ℕ → ∀ (n : ℕ), (Fin n → M) → InfNNF L (DistKappa L M) Empty n
  | 0, _, s => .iInf (distBaseBranch L M s)
  | m + 1, n, s =>
      InfNNF.all (InfNNF.iSup fun i : DistKappa L M ↦
        match i with
        | .inl a => distAllFormula L M m (n + 1) (Fin.snoc s a)
        | .inr _ => .falsum)

/-- Universal distinguishing sentence $\phi^{\forall} = \psi^{\forall, m, 0}_{M, \emptyset}$. -/
noncomputable def distAllSentence (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m : ℕ) : InfNNFSentence L (DistKappa L M) :=
  distAllFormula L M m 0 Fin.elim0

@[simp] theorem distAllFormula_zero (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (n : ℕ) (s : Fin n → M) :
    distAllFormula L M 0 n s = .iInf (distBaseBranch L M s) := by
  dsimp only [distAllFormula]

@[simp] theorem distAllFormula_succ (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m n : ℕ) (s : Fin n → M) :
    distAllFormula L M (m + 1) n s =
      InfNNF.all (InfNNF.iSup fun i : DistKappa L M ↦
        match i with
        | .inl a => distAllFormula L M m (n + 1) (Fin.snoc s a)
        | .inr _ => .falsum) := by
  dsimp only [distAllFormula]
  rfl

/-- `distAllFormula L M m n s` is always a universal formula (`IsUniversal`). -/
theorem isUniversal_distAllFormula {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M), (distAllFormula L M m n s).IsUniversal
  | 0, n, s => fun i ↦ isUniversal_distBaseBranch M s i
  | m + 1, n, s => fun i ↦ by
      rcases i with a | _
      · exact isUniversal_distAllFormula M m (n + 1) (Fin.snoc s a)
      · trivial

theorem isUniversal_distAllSentence {L : Language.{u, v}} (M : Type w) [L.Structure M] (m : ℕ) :
    (distAllSentence L M m).IsUniversal :=
  isUniversal_distAllFormula M m 0 Fin.elim0

theorem qrank_distAllFormula_le {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M),
      (distAllFormula L M m n s).qrank ≤ (m : Ordinal.{max u v w})
  | 0, n, s => by
      have : Nonempty (DistKappa L M) := nonempty_distKappa L M
      rw [distAllFormula_zero, InfNNF.qrank_iInf, Nat.cast_zero]
      exact ciSup_le fun i ↦ by rw [qrank_distBaseBranch]
  | m + 1, n, s => by
      have : Nonempty (DistKappa L M) := nonempty_distKappa L M
      rw [distAllFormula_succ]
      simp only [InfNNF.qrank_all, InfNNF.qrank_iSup, ← Order.succ_eq_add_one]
      refine Order.succ_le_succ (ciSup_le fun i ↦ ?_)
      rcases i with a | _
      · exact qrank_distAllFormula_le M m (n + 1) (Fin.snoc s a)
      · simp

theorem qrank_distAllSentence_le {L : Language.{u, v}} (M : Type w) [L.Structure M] (m : ℕ) :
    (distAllSentence L M m).qrank ≤ (m : Ordinal.{max u v w}) :=
  qrank_distAllFormula_le M m 0 Fin.elim0

/-- Eloise's trivial winning strategy $\Xi_E^{\forall}$ in $G(M, \psi^{\forall, m, n}_{M, s}, s)$.
-/
noncomputable def distAllEloiseStrategyAux (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M), EvalEloiseStrategy M (distAllFormula L M m n s) s
  | 0, n, s =>
      EvalEloiseStrategy.castFormula (distAllFormula_zero L M n s).symm
        (evalEloiseDistBaseBranch L M s)
  | m + 1, n, s =>
      EvalEloiseStrategy.castFormula (distAllFormula_succ L M m n s).symm
        (.all fun a : M ↦
          .iSup (distInl a) (distAllEloiseStrategyAux L M m (n + 1) (Fin.snoc s a)))

theorem isWinning_distAllEloiseStrategyAux {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M), (distAllEloiseStrategyAux L M m n s).IsWinning
  | 0, n, s => by
      rw [distAllEloiseStrategyAux]
      exact EvalEloiseStrategy.isWinning_castFormula _ (isWinning_evalEloiseDistBaseBranch M s)
  | m + 1, n, s => by
      rw [distAllEloiseStrategyAux]
      refine EvalEloiseStrategy.isWinning_castFormula _ ?_
      rw [EvalEloiseStrategy.isWinning_all]
      intro a
      rw [EvalEloiseStrategy.isWinning_iSup]
      exact isWinning_distAllEloiseStrategyAux M m (n + 1) (Fin.snoc s a)

private noncomputable def distAllAbelardZero (L : Language.{u, v})
    (M : Type w) {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    (s : Fin n → M) (s' : Fin n → N) :
    EvalAbelardStrategy N (distAllFormula L M 0 n s) s' := by
  classical
  exact if h : ∃ i : DistKappa L M, ¬(distBaseBranch L M s i).Realize Empty.elim s' then
    let i₀ := Classical.choose h
    EvalAbelardStrategy.castFormula (distAllFormula_zero L M n s).symm
      (.iInf i₀ (Classical.choose (evalAbelardStrategy_isWinning_of_not_realize
        (Classical.choose_spec h))))
  else
    EvalAbelardStrategy.castFormula (distAllFormula_zero L M n s).symm
      (.iInf (defaultDistKappa L M)
        (EvalAbelardStrategy.castFormula (distBaseBranch_defaultDistKappa M s).symm .verum))

private theorem isWinning_distAllAbelardZero {L : Language.{u, v}}
    (M : Type w) {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    {s : Fin n → M} {s' : Fin n → N} (hnot : ¬SameLiterals L s s') :
    (distAllAbelardZero L M s s').IsWinning := by
  classical
  have hex : ∃ i : DistKappa L M, ¬(distBaseBranch L M s i).Realize Empty.elim s' := by
    have hnr := mt (realize_distFormula_zero_iff s s').mp hnot
    rw [distFormula_zero, InfNNF.realize_iInf, not_forall] at hnr
    exact hnr
  dsimp only [distAllAbelardZero]
  rw [dite_eq_left hex]
  refine EvalAbelardStrategy.isWinning_castFormula _ ?_
  rw [EvalAbelardStrategy.isWinning_iInf]
  exact Classical.choose_spec (evalAbelardStrategy_isWinning_of_not_realize
    (Classical.choose_spec hex))

private noncomputable def distAllAbelardOfMismatch (L : Language.{u, v})
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    ∀ (m : ℕ) {n : ℕ} (s : Fin n → M) (s' : Fin n → N),
      N → EvalAbelardStrategy N (distAllFormula L M m n s) s'
  | 0, _, s, s', _ => distAllAbelardZero L M s s'
  | m + 1, _, s, s', y₀ =>
      EvalAbelardStrategy.castFormula (distAllFormula_succ L M m _ s).symm
        (.all y₀ (.iSup fun i : DistKappa L M ↦
          match i with
          | .inl x => distAllAbelardOfMismatch L M N m (Fin.snoc s x) (Fin.snoc s' y₀) y₀
          | .inr _ => .falsum))

private theorem isWinning_distAllAbelardOfMismatch {L : Language.{u, v}}
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    ∀ (m : ℕ) {n : ℕ} {s : Fin n → M} {s' : Fin n → N} (y₀ : N),
      ¬SameLiterals L s s' → (distAllAbelardOfMismatch L M N m s s' y₀).IsWinning
  | 0, _, _, _, _, hnot => isWinning_distAllAbelardZero M hnot
  | m + 1, _, _, _, y₀, hnot => by
      rw [distAllAbelardOfMismatch]
      refine EvalAbelardStrategy.isWinning_castFormula _ ?_
      rw [EvalAbelardStrategy.isWinning_all, EvalAbelardStrategy.isWinning_iSup]
      intro i
      rcases i with x | _
      · exact isWinning_distAllAbelardOfMismatch M N m y₀ fun h ↦ hnot h.restrict_snoc
      · exact trivial

/-- Strategy translation $\Xi_A^{\forall}$ for one-sided (`OnlyRight`) Abelard strategies in
$\mathrm{EF}_m(M, N)$ into $G(N, \psi^{\forall, m, n}_{M, s}, s')$. -/
noncomputable def distAllAbelardStrategyAux (L : Language.{u, v})
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {s : Fin n → M} {s' : Fin n → N} (τ : EFAbelardStrategy M N m s s'),
      τ.OnlyRight → EvalAbelardStrategy N (distAllFormula L M m n s) s'
  | 0, _, s, s', .zero, _ => distAllAbelardZero L M s s'
  | _ + 1, _, _, _, .left _ _, hright => False.elim hright
  | m + 1, _, s, s', .right y cont, hright => by
      classical
      exact if _ : SameLiterals L s s' then
        EvalAbelardStrategy.castFormula (distAllFormula_succ L M m _ s).symm
          (.all y (.iSup fun i : DistKappa L M ↦
            match i with
            | .inl x => distAllAbelardStrategyAux L (cont x) (hright x)
            | .inr _ => .falsum))
      else
        distAllAbelardOfMismatch L M N (m + 1) s s' y

theorem isWinning_distAllAbelardStrategyAux {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {s : Fin n → M} {s' : Fin n → N} {τ : EFAbelardStrategy M N m s s'}
      (hright : τ.OnlyRight),
      τ.IsWinning (L := L) → (distAllAbelardStrategyAux L τ hright).IsWinning
  | 0, _, _, _, .zero, _, hτ => isWinning_distAllAbelardZero M hτ
  | _ + 1, _, _, _, .left _ _, hright, _ => False.elim hright
  | m + 1, _, s, s', .right y cont, hright, hτ => by
      classical
      rw [distAllAbelardStrategyAux]
      split_ifs with h
      · refine EvalAbelardStrategy.isWinning_castFormula _ ?_
        rw [EvalAbelardStrategy.isWinning_all, EvalAbelardStrategy.isWinning_iSup]
        intro i
        rcases i with x | _
        · exact isWinning_distAllAbelardStrategyAux (hright x) (hτ.resolve_left (not_not.mpr h) x)
        · exact trivial
      · exact isWinning_distAllAbelardOfMismatch M N (m + 1) y h

/-- **Universal refinement of Theorem 5** (`Vaananen_for_Abramsky_final.tex:422`): there is a
universal $L_{\infty\omega}$-sentence `φ` of quantifier rank at most `m` and strategy mappings
`Ξ_E`, `Ξ_A` taking any `OnlyRight` Abelard strategy `τ` in $\mathrm{EF}_m(M, N)$ to strategies in
$G(M, \phi)$ and $G(N, \phi)$ preserving winning strategies. -/
theorem ef_abelard_right_to_eval_universal_sentence {L : Language.{u, v}}
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] (m : ℕ) :
    ∃ (κ : Type (max u v w)) (φ : InfNNFSentence L κ)
      (Ξ_E : ∀ τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
        τ.OnlyRight → EvalEloiseStrategy M φ Fin.elim0)
      (Ξ_A : ∀ τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
        τ.OnlyRight → EvalAbelardStrategy N φ Fin.elim0),
      φ.IsUniversal ∧ φ.qrank ≤ (m : Ordinal.{max u v w}) ∧
      ∀ (τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N))
        (hright : τ.OnlyRight),
        (Ξ_E τ hright).IsWinning ∧ (τ.IsWinning (L := L) → (Ξ_A τ hright).IsWinning) :=
  ⟨DistKappa L M, distAllSentence L M m,
    fun _ _ ↦ distAllEloiseStrategyAux L M m 0 Fin.elim0,
    fun τ hright ↦ distAllAbelardStrategyAux L τ hright,
    isUniversal_distAllSentence M m, qrank_distAllSentence_le M m,
    fun _ hright ↦ ⟨isWinning_distAllEloiseStrategyAux M m 0 Fin.elim0,
      fun hτ ↦ isWinning_distAllAbelardStrategyAux hright hτ⟩⟩

section NonVacuity

/-- Unary relational signature used for non-vacuity witnesses in `EFRefinements`. -/
abbrev RefUnaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | _ => Empty

/-- Language embedding from `Language.empty` into `RefUnaryLang`. -/
def emptyToRefUnary : Language.empty →ᴸ RefUnaryLang where
  onFunction _ f := Empty.elim f
  onRelation _ r := Empty.elim r

/-- `RefUnaryLang`-structure on `Fin 2` where the unary relation holds only at `0`. -/
@[instance_reducible]
def finTwoZeroPred : RefUnaryLang.Structure (Fin 2) where
  funMap f := isEmptyElim f
  RelMap {n} r a := match n, r, a with
    | 1, _, a => a 0 = 0
    | 0, r, _ => Empty.elim r
    | _ + 2, r, _ => Empty.elim r

/-- `RefUnaryLang`-structure on `Fin 2` with empty interpretation of the unary relation. -/
@[instance_reducible]
def finTwoEmptyRelPred : RefUnaryLang.Structure (Fin 2) where
  funMap f := isEmptyElim f
  RelMap _ _ := False

/-- Intended-domain witness verifying that the sublanguage, existential, and universal refinements
of Theorems 4 and 5 are non-vacuously inhabited on nontrivial `Fin 2` structures. -/
theorem exists_nontrivial_ef_refinements :
    (∃ σN : EvalEloiseStrategy (Fin 2)
        (LHom.onInfNNF emptyToRefUnary (.ex .verum : InfNNFSentence Language.empty ℕ)) Fin.elim0,
      @EvalEloiseStrategy.IsWinning RefUnaryLang ℕ (Fin 2) finTwoEmptyRelPred 0
        (LHom.onInfNNF emptyToRefUnary (.ex .verum : InfNNFSentence Language.empty ℕ))
        Fin.elim0 σN) ∧
    (∃ (κ : Type) (φ : InfNNFSentence RefUnaryLang κ),
      φ.qrank ≤ (1 : Ordinal.{0}) ∧
      @InfNNFSentence.Realize RefUnaryLang κ φ (Fin 2) finTwoZeroPred ∧
      ¬@InfNNFSentence.Realize RefUnaryLang κ φ (Fin 2) finTwoEmptyRelPred) ∧
    (∃ (κ : Type) (φ : InfNNFSentence RefUnaryLang κ),
      φ.IsExistential ∧ φ.qrank ≤ (1 : Ordinal.{0}) ∧
      @InfNNFSentence.Realize RefUnaryLang κ φ (Fin 2) finTwoZeroPred ∧
      ¬@InfNNFSentence.Realize RefUnaryLang κ φ (Fin 2) finTwoEmptyRelPred) ∧
    (∃ (κ : Type) (φ : InfNNFSentence RefUnaryLang κ),
      φ.IsUniversal ∧ φ.qrank ≤ (1 : Ordinal.{0}) ∧
      @InfNNFSentence.Realize RefUnaryLang κ φ (Fin 2) finTwoEmptyRelPred ∧
      ¬@InfNNFSentence.Realize RefUnaryLang κ φ (Fin 2) finTwoZeroPred) := by
  let R : RefUnaryLang.Relations 1 := ()
  let φ₀ : InfNNFSentence Language.empty ℕ := .ex .verum
  have hqr0 : φ₀.qrank ≤ ((1 : ℕ) : Ordinal.{0}) := by simp [φ₀]
  let σ₀ : EvalEloiseStrategy (Fin 2) (LHom.onInfNNF emptyToRefUnary φ₀) Fin.elim0 :=
    .ex 0 .verum
  have hσ₀ : @EvalEloiseStrategy.IsWinning RefUnaryLang ℕ (Fin 2) finTwoZeroPred 0
      (LHom.onInfNNF emptyToRefUnary φ₀) Fin.elim0 σ₀ := trivial
  obtain ⟨τ₀, hτ₀⟩ := @exists_efEloiseStrategy_isWinning_emptyLang (Fin 2) (Fin 2)
    (@LHom.reduct Language.empty RefUnaryLang emptyToRefUnary (Fin 2) finTwoZeroPred)
    (@LHom.reduct Language.empty RefUnaryLang emptyToRefUnary (Fin 2) finTwoEmptyRelPred)
    1 (by simp) (by simp)
  obtain ⟨Θ_sub, hΘ_sub⟩ := @ef_and_eval_to_eval_sublanguage Language.empty RefUnaryLang
    emptyToRefUnary ℕ (Fin 2) (Fin 2) finTwoZeroPred finTwoEmptyRelPred 1 φ₀ hqr0
  have hσN := hΘ_sub σ₀ τ₀ hσ₀ hτ₀
  let τL : EFAbelardStrategy (Fin 2) (Fin 2) 1 Fin.elim0 Fin.elim0 := .left 0 fun _ ↦ .zero
  have hτL : @EFAbelardStrategy.IsWinning RefUnaryLang (Fin 2) (Fin 2)
      finTwoZeroPred finTwoEmptyRelPred 1 0 Fin.elim0 Fin.elim0 τL := by
    refine Or.inr fun _ hs ↦ ?_
    let a0 : Fin 1 → Fin 2 := Fin.snoc (α := fun _ ↦ Fin 2) Fin.elim0 0
    have hM : @RelMap RefUnaryLang (Fin 2) finTwoZeroPred 1 R
        (fun _ ↦ @Term.realize RefUnaryLang (Fin 2) finTwoZeroPred (Empty ⊕ Fin 1)
          (Sum.elim Empty.elim a0) (.var (.inr (0 : Fin 1)))) := by
      change a0 0 = 0; dsimp [a0]; exact Fin.snoc_last _ _
    exact (@SameLiterals.rel_iff RefUnaryLang (Fin 2) (Fin 2)
      finTwoZeroPred finTwoEmptyRelPred 1 a0 _ hs 1 R (fun _ ↦ .var (.inr 0))).mp hM
  let τR : EFAbelardStrategy (Fin 2) (Fin 2) 1 Fin.elim0 Fin.elim0 := .right 0 fun _ ↦ .zero
  have hτR : @EFAbelardStrategy.IsWinning RefUnaryLang (Fin 2) (Fin 2)
      finTwoEmptyRelPred finTwoZeroPred 1 0 Fin.elim0 Fin.elim0 τR := by
    refine Or.inr fun _ hs ↦ ?_
    let b0 : Fin 1 → Fin 2 := Fin.snoc (α := fun _ ↦ Fin 2) Fin.elim0 0
    have hN : @RelMap RefUnaryLang (Fin 2) finTwoZeroPred 1 R
        (fun _ ↦ @Term.realize RefUnaryLang (Fin 2) finTwoZeroPred (Empty ⊕ Fin 1)
          (Sum.elim Empty.elim b0) (.var (.inr (0 : Fin 1)))) := by
      change b0 0 = 0; dsimp [b0]; exact Fin.snoc_last _ _
    exact (@SameLiterals.rel_iff RefUnaryLang (Fin 2) (Fin 2)
      finTwoEmptyRelPred finTwoZeroPred 1 _ b0 hs 1 R (fun _ ↦ .var (.inr 0))).mpr hN
  obtain ⟨κS, φS, ΞSE, ΞSA, hqrS, hspecS⟩ :=
    @ef_abelard_to_eval_distinguishing_sublanguage RefUnaryLang RefUnaryLang
      (LHom.id RefUnaryLang) (Fin 2) (Fin 2) finTwoZeroPred finTwoEmptyRelPred 1
  obtain ⟨κE, φE, ΞEE, ΞEA, hφE, hqrE, hspecE⟩ :=
    @ef_abelard_left_to_eval_existential_sentence RefUnaryLang (Fin 2) (Fin 2)
      finTwoZeroPred finTwoEmptyRelPred 1
  obtain ⟨κU, φU, ΞUE, ΞUA, hφU, hqrU, hspecU⟩ :=
    @ef_abelard_right_to_eval_universal_sentence RefUnaryLang (Fin 2) (Fin 2)
      finTwoEmptyRelPred finTwoZeroPred 1
  obtain ⟨hSE, hSA⟩ := hspecS τL
  obtain ⟨hEE, hEA⟩ := hspecE τL (fun _ ↦ trivial)
  obtain ⟨hUE, hUA⟩ := hspecU τR (fun _ ↦ trivial)
  refine ⟨⟨Θ_sub σ₀ τ₀, hσN⟩,
    ⟨κS, LHom.onInfNNF (LHom.id RefUnaryLang) φS, by simpa using hqrS, ?_, ?_⟩,
    ⟨κE, φE, hφE, by simpa using hqrE, ?_, ?_⟩,
    ⟨κU, φU, hφU, by simpa using hqrU, ?_, ?_⟩⟩
  · let _ := finTwoZeroPred
    exact (InfNNFSentence.realize_def _ (Fin 2)).mpr (EvalEloiseStrategy.isWinning_realize hSE)
  · let _ := finTwoEmptyRelPred
    rw [InfNNFSentence.realize_def]
    exact EvalAbelardStrategy.isWinning_not_realize (hSA hτL)
  · let _ := finTwoZeroPred
    exact (InfNNFSentence.realize_def φE (Fin 2)).mpr (EvalEloiseStrategy.isWinning_realize hEE)
  · let _ := finTwoEmptyRelPred
    rw [InfNNFSentence.realize_def]
    exact EvalAbelardStrategy.isWinning_not_realize (hEA hτL)
  · let _ := finTwoEmptyRelPred
    exact (InfNNFSentence.realize_def φU (Fin 2)).mpr (EvalEloiseStrategy.isWinning_realize hUE)
  · let _ := finTwoZeroPred
    rw [InfNNFSentence.realize_def]
    exact EvalAbelardStrategy.isWinning_not_realize (hUA hτR)

end NonVacuity

end Papers.arxiv_2212_01658

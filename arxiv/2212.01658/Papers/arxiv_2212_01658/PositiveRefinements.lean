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

public import Papers.arxiv_2212_01658.EFRefinements

/-!
# Positive Fragment Refinements of Theorems 4 and 5

This module formalizes the positive-fragment syntactic refinements in Section 4 of Jouko
Väänänen's *The Strategic Balance of Games in Logic* (`arXiv:2212.01658`,
`Vaananen_for_Abramsky_final.tex:418-423`):

1. **Positive Ehrenfeucht–Fraïssé Game (`AtomicPreserve`, `EFEloiseStrategy.IsPosWinning`,
   `EFAbelardStrategy.IsPosWinning`)**: one-way preservation of positive atomic formulas (term
   equalities and relation applications) and the corresponding winning predicates in
   $\mathrm{EF}^+_k(M, N)$.
2. **Positive Refinement of Theorem 4 (`isWinning_efEvalTheta_of_isPositive`)**: for a positive
   $L_{\infty\omega}$-formula `ψ` (`ψ.IsPositive`) of quantifier rank at most `m`, a winning
   Eloise strategy in $\mathrm{EF}^+_m(M, N)$ suffices for `efEvalTheta` to preserve winning
   strategies.
3. **Positive Refinement of Theorem 5 (`distPosSentence`,
   `ef_pos_abelard_to_eval_positive_sentence`)**: explicit positive distinguishing sentence
   $\phi^+ = \psi^{+, m, 0}_{M, \emptyset}$ of quantifier rank at most `m` together with strategy
   translations $\Xi_E^+$ and $\Xi_A^+$ preserving winning Abelard strategies from
   $\mathrm{EF}^+_m(M, N)$.
-/

public section

universe u v uκ w w'

namespace Papers.arxiv_2212_01658

open FirstOrder Language Structure

/-- One-way preservation of positive atomic formulas (term equalities and relation applications)
from tuple `a : Fin n → M` to `b : Fin n → N`. -/
structure AtomicPreserve (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop where
  /-- Every term equality holding at `a` in `M` also holds at `b` in `N`. -/
  equal_imp : ∀ t₁ t₂ : L.Term (Empty ⊕ Fin n),
    t₁.realize (Sum.elim Empty.elim a) = t₂.realize (Sum.elim Empty.elim a) →
      t₁.realize (Sum.elim Empty.elim b) = t₂.realize (Sum.elim Empty.elim b)
  /-- Every relation holding at `a` in `M` also holds at `b` in `N`. -/
  rel_imp : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)),
    RelMap R (fun i ↦ (ts i).realize (Sum.elim Empty.elim a)) →
      RelMap R (fun i ↦ (ts i).realize (Sum.elim Empty.elim b))

namespace AtomicPreserve

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
variable {n : ℕ} {a : Fin n → M} {b : Fin n → N}

theorem of_sameLiterals (h : SameLiterals L a b) : AtomicPreserve L a b where
  equal_imp t₁ t₂ := (h.equal_iff t₁ t₂).mp
  rel_imp R ts := (h.rel_iff R ts).mp

private theorem term_realize_comp {k : ℕ} (g : Fin k → Fin n) (u : Fin n → M) :
    ∀ t : L.Term (Empty ⊕ Fin k),
      (t.relabel (Sum.map id g)).realize (Sum.elim Empty.elim u) =
        t.realize (Sum.elim Empty.elim (u ∘ g))
  | .var (.inl e) => e.elim
  | .var (.inr _) => rfl
  | .func _ ts => by
      simp only [Term.relabel, Term.realize_func]
      exact congrArg _ (funext fun i ↦ term_realize_comp g u (ts i))

theorem comp (h : AtomicPreserve L a b) {k : ℕ} (g : Fin k → Fin n) :
    AtomicPreserve L (a ∘ g) (b ∘ g) where
  equal_imp t₁ t₂ ht := by
    rw [← term_realize_comp g a t₁, ← term_realize_comp g a t₂] at ht
    rw [← term_realize_comp g b t₁, ← term_realize_comp g b t₂]
    exact h.equal_imp _ _ ht
  rel_imp R ts hr := by
    simp_rw [← term_realize_comp g a] at hr
    simp_rw [← term_realize_comp g b]
    exact h.rel_imp R _ hr

theorem restrict_snoc {x : M} {y : N}
    (h : AtomicPreserve L (Fin.snoc a x) (Fin.snoc b y)) : AtomicPreserve L a b := by
  simpa only [show Fin.snoc a x ∘ Fin.castSucc = a from funext fun i ↦ by simp,
    show Fin.snoc b y ∘ Fin.castSucc = b from funext fun i ↦ by simp] using
    h.comp Fin.castSucc

end AtomicPreserve

/-- Winning predicate for Eloise in the positive Ehrenfeucht–Fraïssé game
$\mathrm{EF}^+_k(M, N)$ where Abelard must exhibit an atomic formula holding in `M` and failing
in `N`. -/
@[expose] def EFEloiseStrategy.IsPosWinning {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, EFEloiseStrategy M N k a b → Prop
  | _, _, a, b, .zero => AtomicPreserve L a b
  | _, _, a, b, .succ _ _ forth_cont back_cont =>
      AtomicPreserve L a b ∧
        (∀ x : M, IsPosWinning (L := L) (forth_cont x)) ∧
        (∀ y : N, IsPosWinning (L := L) (back_cont y))

/-- Winning predicate for Abelard in the positive Ehrenfeucht–Fraïssé game $\mathrm{EF}^+_k(M, N)$.
-/
@[expose] def EFAbelardStrategy.IsPosWinning {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, EFAbelardStrategy M N k a b → Prop
  | _, _, a, b, .zero => ¬AtomicPreserve L a b
  | _, _, a, b, .left _ cont =>
      ¬AtomicPreserve L a b ∨ ∀ y : N, IsPosWinning (L := L) (cont y)
  | _, _, a, b, .right _ cont =>
      ¬AtomicPreserve L a b ∨ ∀ x : M, IsPosWinning (L := L) (cont x)

@[simp, grind =] theorem EFEloiseStrategy.isPosWinning_zero {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    (.zero : EFEloiseStrategy M N 0 a b).IsPosWinning (L := L) ↔ AtomicPreserve L a b :=
  Iff.rfl

@[simp, grind =] theorem EFEloiseStrategy.isPosWinning_succ {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (forth : M → N) (back : N → M)
    (forth_cont : ∀ x : M, EFEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b (forth x)))
    (back_cont : ∀ y : N, EFEloiseStrategy M N k (Fin.snoc a (back y)) (Fin.snoc b y)) :
    (EFEloiseStrategy.succ forth back forth_cont back_cont).IsPosWinning (L := L) ↔
      AtomicPreserve L a b ∧
        (∀ x : M, (forth_cont x).IsPosWinning (L := L)) ∧
        (∀ y : N, (back_cont y).IsPosWinning (L := L)) :=
  Iff.rfl

@[simp, grind =] theorem EFAbelardStrategy.isPosWinning_zero {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    (.zero : EFAbelardStrategy M N 0 a b).IsPosWinning (L := L) ↔ ¬AtomicPreserve L a b :=
  Iff.rfl

@[simp, grind =] theorem EFAbelardStrategy.isPosWinning_left {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (x : M) (cont : ∀ y : N, EFAbelardStrategy M N k (Fin.snoc a x) (Fin.snoc b y)) :
    (EFAbelardStrategy.left x cont).IsPosWinning (L := L) ↔
      ¬AtomicPreserve L a b ∨ ∀ y : N, (cont y).IsPosWinning (L := L) :=
  Iff.rfl

@[simp, grind =] theorem EFAbelardStrategy.isPosWinning_right {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (y : N) (cont : ∀ x : M, EFAbelardStrategy M N k (Fin.snoc a x) (Fin.snoc b y)) :
    (EFAbelardStrategy.right y cont).IsPosWinning (L := L) ↔
      ¬AtomicPreserve L a b ∨ ∀ x : M, (cont x).IsPosWinning (L := L) :=
  Iff.rfl

/-- **Positive fragment refinement of Theorem 4** (`Vaananen_for_Abramsky_final.tex:418`): when
`ψ` is a positive $L_{\infty\omega}$-formula (`ψ.IsPositive`) of quantifier rank at most `m`, a
winning strategy `τ` for Eloise in the positive EF game (`τ.IsPosWinning`) suffices for
`efEvalTheta` to preserve winning strategies. -/
theorem isWinning_efEvalTheta_of_isPositive {L : Language.{u, v}} {κ : Type uκ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {a : Fin n → M} {b : Fin n → N}
      {τ : EFEloiseStrategy M N m a b} {ψ : InfNNF L κ Empty n}
      {_hpos : ψ.IsPositive} {hqr : ψ.qrank ≤ (m : Ordinal.{uκ})}
      {σ : EvalEloiseStrategy M ψ a},
      τ.IsPosWinning (L := L) → σ.IsWinning → (efEvalTheta τ hqr σ).IsWinning
  | 0, _, _, _, .zero, .equal t₁ t₂, _, _, .equal, hτ, hσ => hτ.equal_imp t₁ t₂ hσ
  | _ + 1, _, _, _, .succ _ _ _ _, .equal t₁ t₂, _, _, .equal, hτ, hσ => hτ.1.equal_imp t₁ t₂ hσ
  | 0, _, _, _, .zero, .rel R ts, _, _, .rel, hτ, hσ => hτ.rel_imp R ts hσ
  | _ + 1, _, _, _, .succ _ _ _ _, .rel R ts, _, _, .rel, hτ, hσ => hτ.1.rel_imp R ts hσ
  | _, _, _, _, _, .falsum, _, _, .falsum, _, hσ => False.elim hσ
  | _, _, _, _, _, .notEqual _ _, hpos, _, _, _, _ => False.elim hpos
  | _, _, _, _, _, .notRel _ _, hpos, _, _, _, _ => False.elim hpos
  | _, _, _, _, _, .verum, _, _, .verum, _, _ => trivial
  | _, _, _, _, _, .inf _ _, hpos, _, .inf _ _, hτ, hσ =>
      ⟨isWinning_efEvalTheta_of_isPositive (_hpos := hpos.1) hτ hσ.1,
        isWinning_efEvalTheta_of_isPositive (_hpos := hpos.2) hτ hσ.2⟩
  | _, _, _, _, _, .sup _ _, hpos, _, .sup false cont, hτ, hσ =>
      isWinning_efEvalTheta_of_isPositive (_hpos := hpos.1) (σ := cont) hτ hσ
  | _, _, _, _, _, .sup _ _, hpos, _, .sup true cont, hτ, hσ =>
      isWinning_efEvalTheta_of_isPositive (_hpos := hpos.2) (σ := cont) hτ hσ
  | _, _, _, _, _, .iInf _, hpos, _, .iInf _, hτ, hσ =>
      fun i ↦ isWinning_efEvalTheta_of_isPositive (_hpos := hpos i) hτ (hσ i)
  | _, _, _, _, _, .iSup _, hpos, _, .iSup c σc, hτ, hσ =>
      isWinning_efEvalTheta_of_isPositive (_hpos := hpos c) (σ := σc) hτ hσ
  | 0, _, _, _, _, .all θ, _, hqr, _, _, _ => False.elim (not_succ_qrank_le_zero θ hqr)
  | _ + 1, _, _, _, .succ _ back _ bc, .all _, hpos, _, .all σ_all, hτ, hσ =>
      fun y ↦ isWinning_efEvalTheta_of_isPositive (τ := bc y) (_hpos := hpos)
        (σ := σ_all (back y)) (hτ.2.2 y) (hσ (back y))
  | 0, _, _, _, _, .ex θ, _, hqr, _, _, _ => False.elim (not_succ_qrank_le_zero θ hqr)
  | _ + 1, _, _, _, .succ _ _ fc _, .ex _, hpos, _, .ex x σ_ex, hτ, hσ =>
      isWinning_efEvalTheta_of_isPositive (τ := fc x) (_hpos := hpos) (σ := σ_ex) (hτ.2.1 x) hσ

/-- Base positive atomic conjunction branch for `distPosFormula`. -/
noncomputable def distPosBaseBranch (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) (i : DistKappa L M) : InfNNF L (DistKappa L M) Empty n := by
  classical
  exact match i with
  | .inl _ => .verum
  | .inr ⟨n', lit⟩ =>
      if h : n' = n then
        match h ▸ lit with
        | .equal t₁ t₂ =>
            if (LitTemplate.equal t₁ t₂).Holds s then .equal t₁ t₂ else .verum
        | .rel R ts =>
            if (LitTemplate.rel R ts).Holds s then .rel R ts else .verum
        | .notEqual _ _ => .verum
        | .notRel _ _ => .verum
      else .verum

private theorem distPosBaseBranch_inl {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) (a : M) :
    distPosBaseBranch L M s (.inl a) = .verum := by
  dsimp only [distPosBaseBranch]

private theorem distPosBaseBranch_inr_of_ne {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n n' : ℕ} (s : Fin n → M) (lit : LitTemplate L n') (h : n' ≠ n) :
    distPosBaseBranch L M s (.inr ⟨n', lit⟩) = .verum := by
  classical
  dsimp only [distPosBaseBranch]
  exact dite_eq_right h

private theorem distPosBaseBranch_inr_equal_of_holds {L : Language.{u, v}} (M : Type w)
    [L.Structure M] {n : ℕ} (s : Fin n → M) {t₁ t₂ : L.Term (Empty ⊕ Fin n)}
    (hh : (LitTemplate.equal t₁ t₂).Holds s) :
    distPosBaseBranch L M s (.inr ⟨n, .equal t₁ t₂⟩) = .equal t₁ t₂ := by
  classical
  dsimp only [distPosBaseBranch]
  rw [dite_eq_left rfl]
  exact ite_eq_left hh

private theorem distPosBaseBranch_inr_equal_of_not_holds {L : Language.{u, v}} (M : Type w)
    [L.Structure M] {n : ℕ} (s : Fin n → M) {t₁ t₂ : L.Term (Empty ⊕ Fin n)}
    (hh : ¬(LitTemplate.equal t₁ t₂).Holds s) :
    distPosBaseBranch L M s (.inr ⟨n, .equal t₁ t₂⟩) = .verum := by
  classical
  dsimp only [distPosBaseBranch]
  rw [dite_eq_left rfl]
  exact ite_eq_right hh

private theorem distPosBaseBranch_inr_rel_of_holds {L : Language.{u, v}} (M : Type w)
    [L.Structure M] {n l : ℕ} (s : Fin n → M) {R : L.Relations l}
    {ts : Fin l → L.Term (Empty ⊕ Fin n)} (hh : (LitTemplate.rel R ts).Holds s) :
    distPosBaseBranch L M s (.inr ⟨n, .rel R ts⟩) = .rel R ts := by
  classical
  dsimp only [distPosBaseBranch]
  rw [dite_eq_left rfl]
  exact ite_eq_left hh

private theorem distPosBaseBranch_inr_rel_of_not_holds {L : Language.{u, v}} (M : Type w)
    [L.Structure M] {n l : ℕ} (s : Fin n → M) {R : L.Relations l}
    {ts : Fin l → L.Term (Empty ⊕ Fin n)} (hh : ¬(LitTemplate.rel R ts).Holds s) :
    distPosBaseBranch L M s (.inr ⟨n, .rel R ts⟩) = .verum := by
  classical
  dsimp only [distPosBaseBranch]
  rw [dite_eq_left rfl]
  exact ite_eq_right hh

private theorem distPosBaseBranch_inr_notEqual {L : Language.{u, v}} (M : Type w)
    [L.Structure M] {n : ℕ} (s : Fin n → M) (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    distPosBaseBranch L M s (.inr ⟨n, .notEqual t₁ t₂⟩) = .verum := by
  classical
  dsimp only [distPosBaseBranch]
  exact dite_eq_left rfl

private theorem distPosBaseBranch_inr_notRel {L : Language.{u, v}} (M : Type w)
    [L.Structure M] {n l : ℕ} (s : Fin n → M) (R : L.Relations l)
    (ts : Fin l → L.Term (Empty ⊕ Fin n)) :
    distPosBaseBranch L M s (.inr ⟨n, .notRel R ts⟩) = .verum := by
  classical
  dsimp only [distPosBaseBranch]
  exact dite_eq_left rfl

private theorem distPosBaseBranch_defaultDistKappa {L : Language.{u, v}} (M : Type w)
    [L.Structure M] {n : ℕ} (s : Fin n → M) :
    distPosBaseBranch L M s (defaultDistKappa L M) = .verum := by
  rw [defaultDistKappa_def]
  by_cases hn : (1 : ℕ) = n
  · subst hn
    exact distPosBaseBranch_inr_notEqual M s _ _
  · exact distPosBaseBranch_inr_of_ne M s _ hn

private theorem isPositive_distPosBaseBranch {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) (i : DistKappa L M) :
    (distPosBaseBranch L M s i).IsPositive := by
  classical
  rcases i with _ | ⟨n', lit⟩
  · rw [distPosBaseBranch_inl]; trivial
  · by_cases h : n' = n
    · subst h
      cases lit with
      | equal t₁ t₂ =>
        by_cases hh : (LitTemplate.equal t₁ t₂).Holds s
        · rw [distPosBaseBranch_inr_equal_of_holds M s hh]; trivial
        · rw [distPosBaseBranch_inr_equal_of_not_holds M s hh]; trivial
      | rel R ts =>
        by_cases hh : (LitTemplate.rel R ts).Holds s
        · rw [distPosBaseBranch_inr_rel_of_holds M s hh]; trivial
        · rw [distPosBaseBranch_inr_rel_of_not_holds M s hh]; trivial
      | notEqual t₁ t₂ => rw [distPosBaseBranch_inr_notEqual M s t₁ t₂]; trivial
      | notRel R ts => rw [distPosBaseBranch_inr_notRel M s R ts]; trivial
    · rw [distPosBaseBranch_inr_of_ne M s lit h]; trivial

@[simp] private theorem qrank_distPosBaseBranch {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) (i : DistKappa L M) :
    (distPosBaseBranch L M s i).qrank = 0 := by
  classical
  rcases i with _ | ⟨n', lit⟩
  · rw [distPosBaseBranch_inl]; rfl
  · by_cases h : n' = n
    · subst h
      cases lit with
      | equal t₁ t₂ =>
        by_cases hh : (LitTemplate.equal t₁ t₂).Holds s
        · rw [distPosBaseBranch_inr_equal_of_holds M s hh]; rfl
        · rw [distPosBaseBranch_inr_equal_of_not_holds M s hh]; rfl
      | rel R ts =>
        by_cases hh : (LitTemplate.rel R ts).Holds s
        · rw [distPosBaseBranch_inr_rel_of_holds M s hh]; rfl
        · rw [distPosBaseBranch_inr_rel_of_not_holds M s hh]; rfl
      | notEqual t₁ t₂ => rw [distPosBaseBranch_inr_notEqual M s t₁ t₂]; rfl
      | notRel R ts => rw [distPosBaseBranch_inr_notRel M s R ts]; rfl
    · rw [distPosBaseBranch_inr_of_ne M s lit h]; rfl

private theorem realize_distPosBaseBranch {L : Language.{u, v}}
    (M : Type w) [L.Structure M] {n : ℕ} (s : Fin n → M) (i : DistKappa L M) :
    (distPosBaseBranch L M s i).Realize Empty.elim s := by
  classical
  rcases i with _ | ⟨n', lit⟩
  · rw [distPosBaseBranch_inl]; trivial
  · by_cases h : n' = n
    · subst h
      cases lit with
      | equal t₁ t₂ =>
        by_cases hh : (LitTemplate.equal t₁ t₂).Holds s
        · rw [distPosBaseBranch_inr_equal_of_holds M s hh]
          exact (LitTemplate.holds_equal s t₁ t₂).mp hh
        · rw [distPosBaseBranch_inr_equal_of_not_holds M s hh]; trivial
      | rel R ts =>
        by_cases hh : (LitTemplate.rel R ts).Holds s
        · rw [distPosBaseBranch_inr_rel_of_holds M s hh]
          exact (LitTemplate.holds_rel s R ts).mp hh
        · rw [distPosBaseBranch_inr_rel_of_not_holds M s hh]; trivial
      | notEqual t₁ t₂ => rw [distPosBaseBranch_inr_notEqual M s t₁ t₂]; trivial
      | notRel R ts => rw [distPosBaseBranch_inr_notRel M s R ts]; trivial
    · rw [distPosBaseBranch_inr_of_ne M s lit h]; trivial

private theorem realize_iInf_distPosBaseBranch_iff {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} (s : Fin n → M) (s' : Fin n → N) :
    (InfNNF.iInf (distPosBaseBranch L M s)).Realize Empty.elim s' ↔ AtomicPreserve L s s' := by
  classical
  rw [InfNNF.realize_iInf]
  refine ⟨fun h ↦ ⟨fun t₁ t₂ ht ↦ ?_, fun R ts hr ↦ ?_⟩, fun hp i ↦ ?_⟩
  · have hi := h (.inr ⟨n, .equal t₁ t₂⟩)
    have hh : (LitTemplate.equal t₁ t₂).Holds s := (LitTemplate.holds_equal s t₁ t₂).mpr ht
    rw [distPosBaseBranch_inr_equal_of_holds M s hh] at hi
    exact hi
  · have hi := h (.inr ⟨n, .rel R ts⟩)
    have hh : (LitTemplate.rel R ts).Holds s := (LitTemplate.holds_rel s R ts).mpr hr
    rw [distPosBaseBranch_inr_rel_of_holds M s hh] at hi
    exact hi
  · rcases i with _ | ⟨n', lit⟩
    · rw [distPosBaseBranch_inl]; trivial
    · by_cases hn : n' = n
      · subst hn
        cases lit with
        | equal t₁ t₂ =>
          by_cases hh : (LitTemplate.equal t₁ t₂).Holds s
          · rw [distPosBaseBranch_inr_equal_of_holds M s hh]
            exact hp.equal_imp t₁ t₂ ((LitTemplate.holds_equal s t₁ t₂).mp hh)
          · rw [distPosBaseBranch_inr_equal_of_not_holds M s hh]; trivial
        | rel R ts =>
          by_cases hh : (LitTemplate.rel R ts).Holds s
          · rw [distPosBaseBranch_inr_rel_of_holds M s hh]
            exact hp.rel_imp R ts ((LitTemplate.holds_rel s R ts).mp hh)
          · rw [distPosBaseBranch_inr_rel_of_not_holds M s hh]; trivial
        | notEqual t₁ t₂ => rw [distPosBaseBranch_inr_notEqual M s t₁ t₂]; trivial
        | notRel R ts => rw [distPosBaseBranch_inr_notRel M s R ts]; trivial
      · rw [distPosBaseBranch_inr_of_ne M s lit hn]; trivial

/-- Positive distinguishing formula $\psi^{+, m, n}_{M, s}$ for Theorem 5 when Abelard wins the
positive EF game. -/
noncomputable def distPosFormula (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    ℕ → ∀ (n : ℕ), (Fin n → M) → InfNNF L (DistKappa L M) Empty n
  | 0, _, s => .iInf (distPosBaseBranch L M s)
  | m + 1, n, s =>
      InfNNF.inf
        (InfNNF.all (InfNNF.iSup fun i : DistKappa L M ↦
          match i with
          | .inl a => distPosFormula L M m (n + 1) (Fin.snoc s a)
          | .inr _ => .falsum))
        (InfNNF.iInf fun i : DistKappa L M ↦
          match i with
          | .inl a => (distPosFormula L M m (n + 1) (Fin.snoc s a)).ex
          | .inr _ => .verum)

/-- Positive distinguishing sentence $\phi^+ = \psi^{+, m, 0}_{M, \emptyset}$. -/
noncomputable def distPosSentence (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m : ℕ) : InfNNFSentence L (DistKappa L M) :=
  distPosFormula L M m 0 Fin.elim0

@[simp] theorem distPosFormula_zero (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (n : ℕ) (s : Fin n → M) :
    distPosFormula L M 0 n s = .iInf (distPosBaseBranch L M s) := by
  dsimp only [distPosFormula]

@[simp] theorem distPosFormula_succ (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m n : ℕ) (s : Fin n → M) :
    distPosFormula L M (m + 1) n s =
      InfNNF.inf
        (InfNNF.all (InfNNF.iSup fun i : DistKappa L M ↦
          match i with
          | .inl a => distPosFormula L M m (n + 1) (Fin.snoc s a)
          | .inr _ => .falsum))
        (InfNNF.iInf fun i : DistKappa L M ↦
          match i with
          | .inl a => (distPosFormula L M m (n + 1) (Fin.snoc s a)).ex
          | .inr _ => .verum) := by
  dsimp only [distPosFormula]
  rfl

/-- `distPosFormula L M m n s` is always a positive formula (`IsPositive`). -/
theorem isPositive_distPosFormula {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M), (distPosFormula L M m n s).IsPositive
  | 0, n, s => fun i ↦ isPositive_distPosBaseBranch M s i
  | m + 1, n, s => ⟨fun i ↦ by
      rcases i with a | _
      · exact isPositive_distPosFormula M m (n + 1) (Fin.snoc s a)
      · trivial,
    fun i ↦ by
      rcases i with a | _
      · exact isPositive_distPosFormula M m (n + 1) (Fin.snoc s a)
      · trivial⟩

theorem isPositive_distPosSentence {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (m : ℕ) : (distPosSentence L M m).IsPositive :=
  isPositive_distPosFormula M m 0 Fin.elim0

theorem qrank_distPosFormula_le {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M),
      (distPosFormula L M m n s).qrank ≤ (m : Ordinal.{max u v w})
  | 0, n, s => by
      have : Nonempty (DistKappa L M) := nonempty_distKappa L M
      rw [distPosFormula_zero, InfNNF.qrank_iInf, Nat.cast_zero]
      exact ciSup_le fun i ↦ by rw [qrank_distPosBaseBranch]
  | m + 1, n, s => by
      have : Nonempty (DistKappa L M) := nonempty_distKappa L M
      rw [distPosFormula_succ, InfNNF.qrank_inf, max_le_iff]
      refine ⟨?_, ciSup_le fun i ↦ ?_⟩
      · simp only [InfNNF.qrank_all, InfNNF.qrank_iSup, ← Order.succ_eq_add_one]
        refine Order.succ_le_succ (ciSup_le fun i ↦ ?_)
        rcases i with a | _
        · exact qrank_distPosFormula_le M m (n + 1) (Fin.snoc s a)
        · simp
      · rcases i with a | _
        · simp only [InfNNF.qrank_ex, ← Order.succ_eq_add_one]
          exact Order.succ_le_succ (qrank_distPosFormula_le M m (n + 1) (Fin.snoc s a))
        · simp

theorem qrank_distPosSentence_le {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (m : ℕ) : (distPosSentence L M m).qrank ≤ (m : Ordinal.{max u v w}) :=
  qrank_distPosFormula_le M m 0 Fin.elim0

private noncomputable def evalEloiseDistPosBaseBranch (L : Language.{u, v})
    (M : Type w) [L.Structure M] {n : ℕ} (s : Fin n → M) :
    EvalEloiseStrategy M (.iInf (distPosBaseBranch L M s)) s :=
  .iInf fun i ↦ Classical.choose (evalEloiseStrategy_isWinning_of_realize
    (realize_distPosBaseBranch M s i))

private theorem isWinning_evalEloiseDistPosBaseBranch (L : Language.{u, v})
    (M : Type w) [L.Structure M] {n : ℕ} (s : Fin n → M) :
    (evalEloiseDistPosBaseBranch L M s).IsWinning := by
  dsimp only [evalEloiseDistPosBaseBranch]
  rw [EvalEloiseStrategy.isWinning_iInf]
  intro i
  exact Classical.choose_spec (evalEloiseStrategy_isWinning_of_realize
    (realize_distPosBaseBranch M s i))

/-- Eloise's trivial winning strategy $\Xi_E^+$ in $G(M, \psi^{+, m, n}_{M, s}, s)$. -/
noncomputable def distPosEloiseStrategyAux (L : Language.{u, v})
    (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M), EvalEloiseStrategy M (distPosFormula L M m n s) s
  | 0, n, s =>
      EvalEloiseStrategy.castFormula (distPosFormula_zero L M n s).symm
        (evalEloiseDistPosBaseBranch L M s)
  | m + 1, n, s =>
      EvalEloiseStrategy.castFormula (distPosFormula_succ L M m n s).symm
        (.inf
          (.all fun a : M ↦ .iSup (distInl a)
            (distPosEloiseStrategyAux L M m (n + 1) (Fin.snoc s a)))
          (.iInf fun i : DistKappa L M ↦
            match i with
            | .inl a => .ex a (distPosEloiseStrategyAux L M m (n + 1) (Fin.snoc s a))
            | .inr _ => .verum))

theorem isWinning_distPosEloiseStrategyAux {L : Language.{u, v}}
    (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M), (distPosEloiseStrategyAux L M m n s).IsWinning
  | 0, n, s => by
      rw [distPosEloiseStrategyAux]
      exact EvalEloiseStrategy.isWinning_castFormula _ (isWinning_evalEloiseDistPosBaseBranch L M s)
  | m + 1, n, s => by
      rw [distPosEloiseStrategyAux]
      refine EvalEloiseStrategy.isWinning_castFormula _ ?_
      rw [EvalEloiseStrategy.isWinning_inf]
      refine ⟨?_, ?_⟩
      · rw [EvalEloiseStrategy.isWinning_all]
        intro a
        rw [EvalEloiseStrategy.isWinning_iSup]
        exact isWinning_distPosEloiseStrategyAux M m (n + 1) (Fin.snoc s a)
      · rw [EvalEloiseStrategy.isWinning_iInf]
        intro i
        rcases i with a | _
        · rw [EvalEloiseStrategy.isWinning_ex]
          exact isWinning_distPosEloiseStrategyAux M m (n + 1) (Fin.snoc s a)
        · exact trivial

private noncomputable def distPosAbelardZero (L : Language.{u, v})
    (M : Type w) {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    (s : Fin n → M) (s' : Fin n → N) :
    EvalAbelardStrategy N (distPosFormula L M 0 n s) s' := by
  classical
  exact if h : ∃ i : DistKappa L M, ¬(distPosBaseBranch L M s i).Realize Empty.elim s' then
    let i₀ := Classical.choose h
    EvalAbelardStrategy.castFormula (distPosFormula_zero L M n s).symm
      (.iInf i₀ (Classical.choose (evalAbelardStrategy_isWinning_of_not_realize
        (Classical.choose_spec h))))
  else
    EvalAbelardStrategy.castFormula (distPosFormula_zero L M n s).symm
      (.iInf (defaultDistKappa L M)
        (EvalAbelardStrategy.castFormula (distPosBaseBranch_defaultDistKappa M s).symm .verum))

private theorem isWinning_distPosAbelardZero {L : Language.{u, v}}
    (M : Type w) {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    {s : Fin n → M} {s' : Fin n → N} (hnot : ¬AtomicPreserve L s s') :
    (distPosAbelardZero L M s s').IsWinning := by
  classical
  have hex : ∃ i : DistKappa L M, ¬(distPosBaseBranch L M s i).Realize Empty.elim s' := by
    have hnr := mt (realize_iInf_distPosBaseBranch_iff s s').mp hnot
    rw [InfNNF.realize_iInf, not_forall] at hnr
    exact hnr
  dsimp only [distPosAbelardZero]
  rw [dite_eq_left hex]
  refine EvalAbelardStrategy.isWinning_castFormula _ ?_
  rw [EvalAbelardStrategy.isWinning_iInf]
  exact Classical.choose_spec (evalAbelardStrategy_isWinning_of_not_realize
    (Classical.choose_spec hex))

private noncomputable def distPosAbelardOfMismatch (L : Language.{u, v})
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    ∀ (m : ℕ) {n : ℕ} (s : Fin n → M) (s' : Fin n → N),
      (M ⊕ N) → EvalAbelardStrategy N (distPosFormula L M m n s) s'
  | 0, _, s, s', _ => distPosAbelardZero L M s s'
  | m + 1, _, s, s', .inl x₀ =>
      EvalAbelardStrategy.castFormula (distPosFormula_succ L M m _ s).symm
        (.inf true (.iInf (distInl x₀) (.ex fun y ↦
          distPosAbelardOfMismatch L M N m (Fin.snoc s x₀) (Fin.snoc s' y) (.inl x₀))))
  | m + 1, _, s, s', .inr y₀ =>
      EvalAbelardStrategy.castFormula (distPosFormula_succ L M m _ s).symm
        (.inf false (.all y₀ (.iSup fun i : DistKappa L M ↦
          match i with
          | .inl x =>
              distPosAbelardOfMismatch L M N m (Fin.snoc s x) (Fin.snoc s' y₀) (.inr y₀)
          | .inr _ => .falsum)))

private theorem isWinning_distPosAbelardOfMismatch {L : Language.{u, v}}
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    ∀ (m : ℕ) {n : ℕ} {s : Fin n → M} {s' : Fin n → N} (w : M ⊕ N),
      ¬AtomicPreserve L s s' → (distPosAbelardOfMismatch L M N m s s' w).IsWinning
  | 0, _, _, _, _, hnot => isWinning_distPosAbelardZero M hnot
  | m + 1, _, _, _, .inl x₀, hnot => by
      rw [distPosAbelardOfMismatch]
      refine EvalAbelardStrategy.isWinning_castFormula _ ?_
      rw [EvalAbelardStrategy.isWinning_inf, EvalAbelardStrategy.isWinning_iInf,
        EvalAbelardStrategy.isWinning_ex]
      intro y
      exact isWinning_distPosAbelardOfMismatch M N m (.inl x₀) fun h ↦ hnot h.restrict_snoc
  | m + 1, _, _, _, .inr y₀, hnot => by
      rw [distPosAbelardOfMismatch]
      refine EvalAbelardStrategy.isWinning_castFormula _ ?_
      rw [EvalAbelardStrategy.isWinning_inf, EvalAbelardStrategy.isWinning_all,
        EvalAbelardStrategy.isWinning_iSup]
      intro i
      rcases i with x | _
      · exact isWinning_distPosAbelardOfMismatch M N m (.inr y₀) fun h ↦ hnot h.restrict_snoc
      · exact trivial

/-- Strategy translation $\Xi_A^+$ mapping any Abelard strategy in $\mathrm{EF}^+_m(M, N)$ to an
Abelard strategy in $G(N, \psi^{+, m, n}_{M, s}, s')$. -/
noncomputable def distPosAbelardStrategyAux (L : Language.{u, v})
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {s : Fin n → M} {s' : Fin n → N},
      EFAbelardStrategy M N m s s' → EvalAbelardStrategy N (distPosFormula L M m n s) s'
  | 0, _, s, s', .zero => distPosAbelardZero L M s s'
  | m + 1, _, s, s', .left x cont => by
      classical
      exact if _ : AtomicPreserve L s s' then
        EvalAbelardStrategy.castFormula (distPosFormula_succ L M m _ s).symm
          (.inf true (.iInf (distInl x) (.ex fun y ↦ distPosAbelardStrategyAux L (cont y))))
      else
        distPosAbelardOfMismatch L M N (m + 1) s s' (.inl x)
  | m + 1, _, s, s', .right y cont => by
      classical
      exact if _ : AtomicPreserve L s s' then
        EvalAbelardStrategy.castFormula (distPosFormula_succ L M m _ s).symm
          (.inf false (.all y (.iSup fun i : DistKappa L M ↦
            match i with
            | .inl x => distPosAbelardStrategyAux L (cont x)
            | .inr _ => .falsum)))
      else
        distPosAbelardOfMismatch L M N (m + 1) s s' (.inr y)

theorem isWinning_distPosAbelardStrategyAux {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {s : Fin n → M} {s' : Fin n → N} {τ : EFAbelardStrategy M N m s s'},
      τ.IsPosWinning (L := L) → (distPosAbelardStrategyAux L τ).IsWinning
  | 0, _, _, _, .zero, hτ => isWinning_distPosAbelardZero M hτ
  | m + 1, _, s, s', .left x cont, hτ => by
      classical
      rw [distPosAbelardStrategyAux]
      split_ifs with h
      · refine EvalAbelardStrategy.isWinning_castFormula _ ?_
        rw [EvalAbelardStrategy.isWinning_inf, EvalAbelardStrategy.isWinning_iInf,
          EvalAbelardStrategy.isWinning_ex]
        intro y
        exact isWinning_distPosAbelardStrategyAux (hτ.resolve_left (not_not.mpr h) y)
      · exact isWinning_distPosAbelardOfMismatch M N (m + 1) (.inl x) h
  | m + 1, _, s, s', .right y cont, hτ => by
      classical
      rw [distPosAbelardStrategyAux]
      split_ifs with h
      · refine EvalAbelardStrategy.isWinning_castFormula _ ?_
        rw [EvalAbelardStrategy.isWinning_inf, EvalAbelardStrategy.isWinning_all,
          EvalAbelardStrategy.isWinning_iSup]
        intro i
        rcases i with x | _
        · exact isWinning_distPosAbelardStrategyAux (hτ.resolve_left (not_not.mpr h) x)
        · exact trivial
      · exact isWinning_distPosAbelardOfMismatch M N (m + 1) (.inr y) h

/-- **Positive fragment refinement of Theorem 5** (`Vaananen_for_Abramsky_final.tex:422`): for any
structure `M` and `m : ℕ`, there is a positive $L_{\infty\omega}$-sentence `φ` of quantifier rank
at most `m` and strategy mappings `Ξ_E`, `Ξ_A` taking any Abelard strategy `τ` in
$\mathrm{EF}_m(M, N)$ to strategies in $G(M, \phi)$ and $G(N, \phi)$ such that `Ξ_E N τ` is
always winning and `Ξ_A N τ` is winning whenever `τ` wins the positive EF game (`τ.IsPosWinning`).
-/
theorem ef_pos_abelard_to_eval_positive_sentence {L : Language.{u, v}}
    (M : Type w) [L.Structure M] (m : ℕ) :
    ∃ (κ : Type (max u v w)) (φ : InfNNFSentence L κ)
      (Ξ_E : ∀ (N : Type w') [L.Structure N],
        EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        EvalEloiseStrategy M φ Fin.elim0)
      (Ξ_A : ∀ (N : Type w') [L.Structure N],
        EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        EvalAbelardStrategy N φ Fin.elim0),
      φ.IsPositive ∧ φ.qrank ≤ (m : Ordinal.{max u v w}) ∧
      ∀ (N : Type w') [L.Structure N]
        (τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)),
        (Ξ_E N τ).IsWinning ∧ (τ.IsPosWinning (L := L) → (Ξ_A N τ).IsWinning) :=
  ⟨DistKappa L M, distPosSentence L M m,
    fun _ _ _ ↦ distPosEloiseStrategyAux L M m 0 Fin.elim0,
    fun _ _ τ ↦ distPosAbelardStrategyAux L τ,
    isPositive_distPosSentence M m, qrank_distPosSentence_le M m,
    fun _ _ _ ↦ ⟨isWinning_distPosEloiseStrategyAux M m 0 Fin.elim0,
      fun hτ ↦ isWinning_distPosAbelardStrategyAux hτ⟩⟩

section NonVacuity

/-- Unary relational signature used for non-vacuity checks in `PositiveRefinements`. -/
abbrev UnaryRelLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | _ => Empty

/-- `UnaryRelLang`-structure on `Fin 2` where the unary relation holds only at `0`. -/
@[instance_reducible]
def finTwoSingletonPred : UnaryRelLang.Structure (Fin 2) where
  funMap f := isEmptyElim f
  RelMap {n} r a := match n, r, a with
    | 1, _, a => a 0 = 0
    | 0, r, _ => Empty.elim r
    | _ + 2, r, _ => Empty.elim r

/-- `UnaryRelLang`-structure on `Fin 2` with empty interpretation of the unary relation. -/
@[instance_reducible]
def finTwoEmptyPred : UnaryRelLang.Structure (Fin 2) where
  funMap f := isEmptyElim f
  RelMap _ _ := False

/-- Intended-domain witness verifying that both the positive and existential Theorem 5
refinements are jointly inhabited on nontrivial `Fin 2` structures over `UnaryRelLang`. -/
theorem exists_nontrivial_pos_and_ex_refinements :
    (∃ (κ : Type) (φ : InfNNFSentence UnaryRelLang κ),
      φ.IsPositive ∧ φ.qrank ≤ (1 : Ordinal.{0}) ∧
      @InfNNFSentence.Realize UnaryRelLang κ φ (Fin 2) finTwoSingletonPred ∧
      ¬@InfNNFSentence.Realize UnaryRelLang κ φ (Fin 2) finTwoEmptyPred) ∧
    (∃ (κ : Type) (φ : InfNNFSentence UnaryRelLang κ),
      φ.IsExistential ∧ φ.qrank ≤ (1 : Ordinal.{0}) ∧
      @InfNNFSentence.Realize UnaryRelLang κ φ (Fin 2) finTwoSingletonPred ∧
      ¬@InfNNFSentence.Realize UnaryRelLang κ φ (Fin 2) finTwoEmptyPred) := by
  let τ : EFAbelardStrategy (Fin 2) (Fin 2) 1 Fin.elim0 Fin.elim0 :=
    .left 0 fun _ ↦ .zero
  have hpos : @EFAbelardStrategy.IsPosWinning UnaryRelLang (Fin 2) (Fin 2)
      finTwoSingletonPred finTwoEmptyPred 1 0 Fin.elim0 Fin.elim0 τ := by
    refine Or.inr fun _ hp ↦ ?_
    let R : UnaryRelLang.Relations 1 := ()
    let a0 : Fin 1 → Fin 2 := Fin.snoc (α := fun _ ↦ Fin 2) Fin.elim0 0
    have hM : @RelMap UnaryRelLang (Fin 2) finTwoSingletonPred 1 R
        (fun _ ↦ @Term.realize UnaryRelLang (Fin 2) finTwoSingletonPred (Empty ⊕ Fin 1)
          (Sum.elim Empty.elim a0) (.var (.inr (0 : Fin 1)))) := by
      change a0 0 = 0
      dsimp [a0]; exact Fin.snoc_last _ _
    exact @AtomicPreserve.rel_imp UnaryRelLang (Fin 2) (Fin 2)
      finTwoSingletonPred finTwoEmptyPred _ _ _ hp 1 R (fun _ ↦ .var (.inr 0)) hM
  have hex : @EFAbelardStrategy.IsWinning UnaryRelLang (Fin 2) (Fin 2)
      finTwoSingletonPred finTwoEmptyPred 1 0 Fin.elim0 Fin.elim0 τ := by
    refine Or.inr fun _ hs ↦ ?_
    let R : UnaryRelLang.Relations 1 := ()
    let a0 : Fin 1 → Fin 2 := Fin.snoc (α := fun _ ↦ Fin 2) Fin.elim0 0
    have hM : @RelMap UnaryRelLang (Fin 2) finTwoSingletonPred 1 R
        (fun _ ↦ @Term.realize UnaryRelLang (Fin 2) finTwoSingletonPred (Empty ⊕ Fin 1)
          (Sum.elim Empty.elim a0) (.var (.inr (0 : Fin 1)))) := by
      change a0 0 = 0
      dsimp [a0]; exact Fin.snoc_last _ _
    exact (@SameLiterals.rel_iff UnaryRelLang (Fin 2) (Fin 2)
      finTwoSingletonPred finTwoEmptyPred 1 a0 _ hs 1 R (fun _ ↦ .var (.inr 0))).mp hM
  obtain ⟨κ₁, φ₁, _, _, hφ₁pos, hqr₁, hspec₁⟩ :=
    @ef_pos_abelard_to_eval_positive_sentence UnaryRelLang (Fin 2) finTwoSingletonPred 1
  obtain ⟨hE₁, hA₁⟩ := @hspec₁ (Fin 2) finTwoEmptyPred τ
  obtain ⟨κ₂, φ₂, Ξ₂E, Ξ₂A, hφ₂ex, hqr₂, hspec₂⟩ :=
    @ef_abelard_left_to_eval_existential_sentence UnaryRelLang (Fin 2) (Fin 2)
      finTwoSingletonPred finTwoEmptyPred 1
  obtain ⟨hE₂, hA₂⟩ := hspec₂ τ (fun _ ↦ trivial)
  refine ⟨⟨κ₁, φ₁, hφ₁pos, by simpa using hqr₁, ?_, ?_⟩,
    ⟨κ₂, φ₂, hφ₂ex, by simpa using hqr₂, ?_, ?_⟩⟩
  · let _ := finTwoSingletonPred
    exact (InfNNFSentence.realize_def φ₁ (Fin 2)).mpr (EvalEloiseStrategy.isWinning_realize hE₁)
  · let _ := finTwoEmptyPred
    rw [InfNNFSentence.realize_def]
    exact EvalAbelardStrategy.isWinning_not_realize (hA₁ hpos)
  · let _ := finTwoSingletonPred
    exact (InfNNFSentence.realize_def φ₂ (Fin 2)).mpr (EvalEloiseStrategy.isWinning_realize hE₂)
  · let _ := finTwoEmptyPred
    rw [InfNNFSentence.realize_def]
    exact EvalAbelardStrategy.isWinning_not_realize (hA₂ hex)

end NonVacuity

end Papers.arxiv_2212_01658

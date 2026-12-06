/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.FixedPoint

/-!
# Stratified Datalog to Bounded Fixed-Point Logic: `S-DATALOG ⊆ FO(BFP)`

This module provides syntactic combinators for `FO(BFP)` (`BFPFormula` and `BFPBody`) and proves
the forward inclusion `S-DATALOG ⊆ FO(BFP)` on **all** structures (`revisedhorn.tex:886-888`,
used for Corollary 6). The converse inclusion `FO(BFP) ⊆ S-DATALOG` and combined equivalence
`sdatalog_equiv_foBFP` are proved in `Papers.arxiv_2209_04837.BFPToSDatalog`.
-/

public section

universe u v w

open FirstOrder Language

namespace Papers.arxiv_2209_04837

/-! ### Part 1: Syntactic Combinators for `BFPFormula` and `BFPBody` -/

section BFPCombinators

variable {L : Language.{u, v}}

/-- Extend a variable renaming `f : Fin m → Fin n` across one newly bound variable at `Fin.last`. -/
@[expose] def liftFinLast {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun i => (f i).castSucc)

/-- Extend a variable renaming `f : Fin m → Fin n` across `k` fixed-point variables on the right. -/
@[expose] def liftFinAdd {m n : ℕ} (k : ℕ) (f : Fin m → Fin n) : Fin (m + k) → Fin (n + k) :=
  Fin.addCases (fun i => Fin.castAdd k (f i)) (fun j => Fin.natAdd n j)

private theorem snoc_comp_liftFinLast {M : Type w} {m n : ℕ} (f : Fin m → Fin n)
    (v : Fin n → M) (x : M) :
    Fin.snoc v x ∘ liftFinLast f = Fin.snoc (v ∘ f) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftFinLast, Fin.snoc_last]
  · simp [liftFinLast, Fin.snoc_castSucc]

private theorem append_comp_liftFinAdd {M : Type w} {m n k : ℕ} (f : Fin m → Fin n)
    (v : Fin n → M) (xs : Fin k → M) :
    Fin.append v xs ∘ liftFinAdd k f = Fin.append (v ∘ f) xs := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [liftFinAdd, Fin.append_left]
  · simp [liftFinAdd, Fin.append_right]

mutual
/-- Relabel the free variables of an `FO(BFP)` formula. -/
@[expose] def BFPFormula.relabel {m n : ℕ} (f : Fin m → Fin n) :
    BFPFormula L m → BFPFormula L n
  | .ofFO φ => .ofFO (φ.relabel f)
  | .neg φ => .neg (φ.relabel f)
  | .conj φ ψ => .conj (φ.relabel f) (ψ.relabel f)
  | .ex φ => .ex (φ.relabel (liftFinLast f))
  | .bfp (k := k) body args =>
      .bfp (body.relabel (liftFinAdd k f)) (fun j => (args j).relabel f)

/-- Relabel the free variables of a `BFPBody`. -/
@[expose] def BFPBody.relabel {k m n : ℕ} (f : Fin m → Fin n) :
    BFPBody L k m → BFPBody L k n
  | .base φ => .base (φ.relabel f)
  | .recAtom args => .recAtom (fun j => (args j).relabel f)
  | .conj b₁ b₂ => .conj (b₁.relabel f) (b₂.relabel f)
  | .disj b₁ b₂ => .disj (b₁.relabel f) (b₂.relabel f)
  | .ex b => .ex (b.relabel (liftFinLast f))
end

mutual
theorem BFPFormula.realize_relabel {M : Type w} [L.Structure M] :
    {m n : ℕ} → (f : Fin m → Fin n) → (φ : BFPFormula L m) → (v : Fin n → M) →
    (φ.relabel f).Realize v ↔ φ.Realize (v ∘ f)
  | _, _, f, .ofFO ψ, v => by
      simp only [BFPFormula.relabel, BFPFormula.Realize, Formula.realize_relabel]
  | _, _, f, .neg ψ, v => by
      simp only [BFPFormula.relabel, BFPFormula.Realize]
      exact not_congr (ψ.realize_relabel f v)
  | _, _, f, .conj ψ₁ ψ₂, v => by
      simp only [BFPFormula.relabel, BFPFormula.Realize]
      exact and_congr (ψ₁.realize_relabel f v) (ψ₂.realize_relabel f v)
  | _, _, f, .ex ψ, v => by
      simp only [BFPFormula.relabel, BFPFormula.Realize]
      refine exists_congr fun x => ?_
      rw [ψ.realize_relabel (liftFinLast f) (Fin.snoc v x), snoc_comp_liftFinLast]
  | _, _, f, .bfp (k := k) body args, v => by
      simp only [BFPFormula.relabel, BFPFormula.realize_bfp]
      have harg : (fun j => ((args j).relabel f).realize v) =
          (fun j => (args j).realize (v ∘ f)) := by
        funext j; exact Term.realize_relabel
      have hstep : BFPBody.stepHom (body.relabel (liftFinAdd k f)) v =
          BFPBody.stepHom body (v ∘ f) := by
        apply OrderHom.ext; funext R; ext xs
        change BFPBody.Realize R (body.relabel (liftFinAdd k f)) (Fin.append v xs) ↔ _
        rw [body.realize_relabel (liftFinAdd k f) R (Fin.append v xs), append_comp_liftFinAdd]
        rfl
      rw [harg, hstep]

theorem BFPBody.realize_relabel {M : Type w} [L.Structure M] :
    {k m n : ℕ} → (f : Fin m → Fin n) → (R : Set (Fin k → M)) → (b : BFPBody L k m) →
    (v : Fin n → M) → (b.relabel f).Realize R v ↔ b.Realize R (v ∘ f)
  | _, _, _, f, _, .base ψ, v => by
      rw [BFPBody.relabel, BFPBody.realize_base, BFPBody.realize_base]
      exact ψ.realize_relabel f v
  | _, _, _, f, R, .recAtom args, v => by
      rw [BFPBody.relabel, BFPBody.realize_recAtom, BFPBody.realize_recAtom]
      have harg : (fun j => ((args j).relabel f).realize v) =
          (fun j => (args j).realize (v ∘ f)) := by
        funext j; exact Term.realize_relabel
      rw [harg]
  | _, _, _, f, R, .conj b₁ b₂, v => by
      rw [BFPBody.relabel, BFPBody.realize_conj, BFPBody.realize_conj]
      exact and_congr (b₁.realize_relabel f R v) (b₂.realize_relabel f R v)
  | _, _, _, f, R, .disj b₁ b₂, v => by
      rw [BFPBody.relabel, BFPBody.realize_disj, BFPBody.realize_disj]
      exact or_congr (b₁.realize_relabel f R v) (b₂.realize_relabel f R v)
  | _, _, _, f, R, .ex b', v => by
      rw [BFPBody.relabel, BFPBody.realize_ex, BFPBody.realize_ex]
      refine exists_congr fun x => ?_
      rw [b'.realize_relabel (liftFinLast f) R (Fin.snoc v x), snoc_comp_liftFinLast]
end

namespace BFPFormula

/-- Falsity `⊥` in bounded fixed-point logic. -/
@[expose] def bot {n : ℕ} : BFPFormula L n := .ofFO ⊥
/-- Truth `⊤` in bounded fixed-point logic. -/
@[expose] def top {n : ℕ} : BFPFormula L n := .neg bot
/-- Disjunction `φ ∨ ψ` in bounded fixed-point logic. -/
@[expose] def disj {n : ℕ} (φ ψ : BFPFormula L n) : BFPFormula L n :=
  .neg (.conj (.neg φ) (.neg ψ))
/-- Implication `φ → ψ` in bounded fixed-point logic. -/
@[expose] def imp {n : ℕ} (φ ψ : BFPFormula L n) : BFPFormula L n := disj (.neg φ) ψ
/-- Universal quantification `∀ x, φ` in bounded fixed-point logic. -/
@[expose] def all {n : ℕ} (φ : BFPFormula L (n + 1)) : BFPFormula L n := .neg (.ex (.neg φ))

/-- Conjunction over a list of `BFPFormula`s. -/
@[expose] def conjList {n : ℕ} : List (BFPFormula L n) → BFPFormula L n
  | [] => top
  | φ :: fs => .conj φ (conjList fs)

/-- Block of `m` existential quantifiers on a `BFPFormula`. -/
@[expose] def exs {n : ℕ} : (m : ℕ) → BFPFormula L (n + m) → BFPFormula L n
  | 0, φ => φ
  | m + 1, φ => exs m (.ex φ)

theorem realize_bot {M : Type w} [L.Structure M] {n : ℕ} (v : Fin n → M) :
    (bot (L := L)).Realize v ↔ False := by
  simp [bot, BFPFormula.realize_ofFO]

theorem realize_top {M : Type w} [L.Structure M] {n : ℕ} (v : Fin n → M) :
    (top (L := L)).Realize v ↔ True := by
  simp [top, bot, BFPFormula.realize_neg, BFPFormula.realize_ofFO]

theorem realize_disj {M : Type w} [L.Structure M] {n : ℕ} (φ ψ : BFPFormula L n) (v : Fin n → M) :
    (disj φ ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v := by
  simp only [disj, BFPFormula.realize_neg, BFPFormula.realize_conj]; tauto

theorem realize_imp {M : Type w} [L.Structure M] {n : ℕ} (φ ψ : BFPFormula L n) (v : Fin n → M) :
    (imp φ ψ).Realize v ↔ (φ.Realize v → ψ.Realize v) := by
  simp only [imp, realize_disj, BFPFormula.realize_neg]; tauto

theorem realize_all {M : Type w} [L.Structure M] {n : ℕ} (φ : BFPFormula L (n + 1))
    (v : Fin n → M) : (all φ).Realize v ↔ ∀ x : M, φ.Realize (Fin.snoc v x) := by
  simp [all, BFPFormula.realize_neg, BFPFormula.realize_ex]

theorem realize_conjList {M : Type w} [L.Structure M] {n : ℕ} (fs : List (BFPFormula L n))
    (v : Fin n → M) : (conjList fs).Realize v ↔ ∀ φ ∈ fs, φ.Realize v := by
  induction fs with
  | nil => simp [conjList, realize_top]
  | cons φ fs ih =>
      simp only [conjList, BFPFormula.realize_conj, List.mem_cons, forall_eq_or_imp, ih]

theorem realize_exs {M : Type w} [L.Structure M] {n : ℕ} :
    (m : ℕ) → (φ : BFPFormula L (n + m)) → (v : Fin n → M) →
    (exs m φ).Realize v ↔ ∃ xs : Fin m → M, φ.Realize (Fin.append v xs)
  | 0, φ, v => by
      simp only [exs]
      constructor
      · intro h
        refine ⟨Fin.elim0, ?_⟩
        convert h using 1; funext i; exact Fin.append_left v Fin.elim0 i
      · rintro ⟨xs, hx⟩
        convert hx using 1; funext i; exact (Fin.append_left v xs i).symm
  | m + 1, φ, v => by
      rw [exs, realize_exs m (.ex φ) v]
      simp only [BFPFormula.realize_ex]
      have hsnoc : ∀ (xs : Fin m → M) (x : M),
          Fin.append v (Fin.snoc xs x) = Fin.snoc (Fin.append v xs) x := by
        intro xs x; funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · rw [Fin.append_left]
          have h : Fin.castAdd (m + 1) a = (Fin.castAdd m a).castSucc := Fin.ext rfl
          rw [h, Fin.snoc_castSucc, Fin.append_left]
        · rw [Fin.append_right]
          refine Fin.lastCases ?_ (fun q => ?_) b
          · have h : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := Fin.ext rfl
            rw [h, Fin.snoc_last]
            exact (Fin.snoc_last (α := fun _ => M) x (Fin.append v xs)).symm
          · have h : Fin.natAdd n q.castSucc = (Fin.natAdd n q).castSucc := Fin.ext rfl
            rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]
      constructor
      · rintro ⟨xs, x, hx⟩
        exact ⟨Fin.snoc xs x, by rwa [hsnoc]⟩
      · rintro ⟨xs, hx⟩
        refine ⟨Fin.init xs, xs (Fin.last m), ?_⟩
        rw [← hsnoc, Fin.snoc_init_self]
        exact hx

end BFPFormula

namespace BFPBody

/-- Truth `⊤` in a `BFP` fixed-point body. -/
@[expose] def top {k n : ℕ} : BFPBody L k n := .base BFPFormula.top
/-- Falsity `⊥` in a `BFP` fixed-point body. -/
@[expose] def bot {k n : ℕ} : BFPBody L k n := .base BFPFormula.bot

/-- Conjunction over a list of `BFPBody` terms. -/
@[expose] def conjList {k n : ℕ} : List (BFPBody L k n) → BFPBody L k n
  | [] => top
  | b :: bs => .conj b (conjList bs)

/-- Disjunction over a list of `BFPBody` terms. -/
@[expose] def disjList {k n : ℕ} : List (BFPBody L k n) → BFPBody L k n
  | [] => bot
  | b :: bs => .disj b (disjList bs)

/-- Block of `m` existential quantifiers on a `BFPBody`. -/
@[expose] def exs {k n : ℕ} : (m : ℕ) → BFPBody L k (n + m) → BFPBody L k n
  | 0, b => b
  | m + 1, b => exs m (.ex b)

theorem realize_conjList {M : Type w} [L.Structure M] {k n : ℕ} (R : Set (Fin k → M))
    (bs : List (BFPBody L k n)) (v : Fin n → M) :
    (conjList bs).Realize R v ↔ ∀ b ∈ bs, b.Realize R v := by
  induction bs with
  | nil => simp [conjList, top, BFPBody.realize_base, BFPFormula.realize_top]
  | cons b bs ih =>
      simp only [conjList, BFPBody.realize_conj, List.mem_cons, forall_eq_or_imp, ih]

theorem realize_disjList {M : Type w} [L.Structure M] {k n : ℕ} (R : Set (Fin k → M))
    (bs : List (BFPBody L k n)) (v : Fin n → M) :
    (disjList bs).Realize R v ↔ ∃ b ∈ bs, b.Realize R v := by
  induction bs with
  | nil => simp [disjList, bot, BFPBody.realize_base, BFPFormula.realize_bot]
  | cons b bs ih =>
      simp only [disjList, BFPBody.realize_disj, List.mem_cons, exists_eq_or_imp, ih]

theorem realize_exs {M : Type w} [L.Structure M] {k n : ℕ} (R : Set (Fin k → M)) :
    (m : ℕ) → (b : BFPBody L k (n + m)) → (v : Fin n → M) →
    (exs m b).Realize R v ↔ ∃ xs : Fin m → M, b.Realize R (Fin.append v xs)
  | 0, b, v => by
      simp only [exs]
      constructor
      · intro h
        refine ⟨Fin.elim0, ?_⟩
        convert h using 1; funext i; exact Fin.append_left v Fin.elim0 i
      · rintro ⟨xs, hx⟩
        convert hx using 1; funext i; exact (Fin.append_left v xs i).symm
  | m + 1, b, v => by
      rw [exs, realize_exs R m (.ex b) v]
      simp only [BFPBody.realize_ex]
      have hsnoc : ∀ (xs : Fin m → M) (x : M),
          Fin.append v (Fin.snoc xs x) = Fin.snoc (Fin.append v xs) x := by
        intro xs x; funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · rw [Fin.append_left]
          have h : Fin.castAdd (m + 1) a = (Fin.castAdd m a).castSucc := Fin.ext rfl
          rw [h, Fin.snoc_castSucc, Fin.append_left]
        · rw [Fin.append_right]
          refine Fin.lastCases ?_ (fun q => ?_) b
          · have h : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := Fin.ext rfl
            rw [h, Fin.snoc_last]
            exact (Fin.snoc_last (α := fun _ => M) x (Fin.append v xs)).symm
          · have h : Fin.natAdd n q.castSucc = (Fin.natAdd n q).castSucc := Fin.ext rfl
            rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]
      constructor
      · rintro ⟨xs, x, hx⟩
        exact ⟨Fin.snoc xs x, by rwa [hsnoc]⟩
      · rintro ⟨xs, hx⟩
        refine ⟨Fin.init xs, xs (Fin.last m), ?_⟩
        rw [← hsnoc, Fin.snoc_init_self]
        exact hx

end BFPBody

end BFPCombinators

/-! ### Part 2: `S-DATALOG ⊆ FO(BFP)` on All Structures -/

section SDatalogToBFP

/-- Translate a first-order `BoundedFormula` over an expanded language `L'` into `BFPFormula L`
given `BFPFormula L` definitions of all relation symbols of `L'`. -/
private def boundedFormulaToBFP {L L' : Language.{u, v}}
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (relDef : ∀ {k}, L'.Relations k → BFPFormula L k) {free : ℕ} :
    {k : ℕ} → L'.BoundedFormula (Fin free) k → BFPFormula L (free + k)
  | _, .falsum => BFPFormula.bot
  | _, .equal t₁ t₂ =>
      .ofFO (Term.equal (castTerm castFun (flatTerm t₁)) (castTerm castFun (flatTerm t₂)))
  | k, .rel (l := l) r args =>
      let eqs : List (BFPFormula L ((free + k) + l)) :=
        (List.finRange l).map fun j =>
          .ofFO (Term.equal ((castTerm castFun (flatTerm (args j))).relabel (Fin.castAdd l))
            (.var (Fin.natAdd (free + k) j)))
      BFPFormula.exs l (.conj (BFPFormula.conjList eqs)
        ((relDef r).relabel (Fin.natAdd (free + k))))
  | _, .imp φ₁ φ₂ =>
      BFPFormula.imp (boundedFormulaToBFP (free := free) castFun relDef φ₁)
        (boundedFormulaToBFP (free := free) castFun relDef φ₂)
  | _, .all φ =>
      BFPFormula.all (boundedFormulaToBFP (free := free) castFun relDef φ)

private theorem realize_boundedFormulaToBFP {L L' : Language.{u, v}} {M : Type w}
    [inst : L.Structure M] [inst' : Language.Structure L' M]
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (hfun : ∀ {n} (f : L'.Functions n) (xs : Fin n → M),
      @Structure.funMap L' M inst' n f xs = @Structure.funMap L M inst n (castFun n f) xs)
    (relDef : ∀ {k}, L'.Relations k → BFPFormula L k)
    (hrel : ∀ {k} (r : L'.Relations k) (v : Fin k → M),
      (relDef r).Realize v ↔ @Structure.RelMap L' M inst' k r v)
    {free k : ℕ} (φ : L'.BoundedFormula (Fin free) k) (v : Fin (free + k) → M) :
    (boundedFormulaToBFP castFun relDef φ).Realize v ↔ @flatEval L' M inst' free k φ v := by
  induction φ with
  | falsum =>
      simp [boundedFormulaToBFP, BFPFormula.realize_bot, flatEval_def, BoundedFormula.Realize]
  | equal t₁ t₂ =>
      simp only [boundedFormulaToBFP, BFPFormula.realize_ofFO, Formula.realize_equal, flatEval_def]
      change _ ↔ @Term.realize L' M inst' _ (Sum.elim (v ∘ Fin.castAdd _) (v ∘ Fin.natAdd free))
        t₁ = @Term.realize L' M inst' _ (Sum.elim (v ∘ Fin.castAdd _) (v ∘ Fin.natAdd free)) t₂
      rw [realize_castTerm castFun hfun, realize_castTerm castFun hfun,
        realize_flatTerm, realize_flatTerm]
  | rel r args =>
      rename_i k' l'
      simp only [boundedFormulaToBFP, BFPFormula.realize_exs, BFPFormula.realize_conj,
        BFPFormula.realize_conjList, BFPFormula.realize_relabel]
      change (∃ ys : Fin l' → M,
        (∀ φ ∈ (List.finRange l').map fun j =>
            BFPFormula.ofFO (Term.equal
              ((castTerm castFun (flatTerm (args j))).relabel (Fin.castAdd l'))
              (.var (Fin.natAdd (free + k') j))),
          φ.Realize (Fin.append v ys)) ∧
          (relDef r).Realize (Fin.append v ys ∘ Fin.natAdd (free + k'))) ↔
        @Structure.RelMap L' M inst' l' r (fun j =>
          @Term.realize L' M inst' _ (Sum.elim (v ∘ Fin.castAdd k') (v ∘ Fin.natAdd free))
            (args j))
      have hleft : ∀ ys : Fin l' → M, Fin.append v ys ∘ Fin.castAdd l' = v := fun ys => by
        funext i; exact Fin.append_left v ys i
      have hright : ∀ ys : Fin l' → M, Fin.append v ys ∘ Fin.natAdd (free + k') = ys := fun ys => by
        funext j; exact Fin.append_right v ys j
      constructor
      · rintro ⟨ys, hys, hr⟩
        rw [hright, hrel] at hr
        have heq : ys = fun j =>
            @Term.realize L' M inst' _
              (Sum.elim (v ∘ Fin.castAdd k') (v ∘ Fin.natAdd free)) (args j) := by
          funext j
          have h := hys _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
          simp only [BFPFormula.realize_ofFO, Formula.realize_equal, Term.realize_relabel,
            Term.realize_var] at h
          rw [hleft, Fin.append_right, realize_castTerm castFun hfun, realize_flatTerm] at h
          exact h.symm
        rwa [← heq]
      · intro hr
        refine ⟨fun j => @Term.realize L' M inst' _
            (Sum.elim (v ∘ Fin.castAdd k') (v ∘ Fin.natAdd free)) (args j), ?_, ?_⟩
        · intro φ hφ
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
          simp only [BFPFormula.realize_ofFO, Formula.realize_equal, Term.realize_relabel,
            Term.realize_var]
          rw [hleft, Fin.append_right, realize_castTerm castFun hfun, realize_flatTerm]
        · rw [hright, hrel]; exact hr
  | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [boundedFormulaToBFP, BFPFormula.realize_imp, flatEval_def,
        BoundedFormula.realize_imp, ih₁ v, ih₂ v]
  | all φ ih =>
      rename_i k'
      simp only [boundedFormulaToBFP, BFPFormula.realize_all, flatEval_def,
        BoundedFormula.realize_all]
      refine forall_congr' fun x => (ih (Fin.snoc v x)).trans ?_
      change @BoundedFormula.Realize L' M inst' _ _ φ _ _ ↔ _
      refine iff_of_eq (congrArg₂ (@BoundedFormula.Realize L' M inst' _ _ φ) ?_ ?_)
      · funext a
        have h : Fin.castAdd (k' + 1) a = (Fin.castAdd k' a).castSucc := Fin.ext rfl
        simp only [Function.comp_apply, h, Fin.snoc_castSucc]
      · funext j
        refine Fin.lastCases ?_ (fun q => ?_) j
        · have h : Fin.natAdd free (Fin.last k') = Fin.last (free + k') := Fin.ext rfl
          simp only [Function.comp_apply, h, Fin.snoc_last]
          exact Fin.snoc_last (α := fun _ => M) x v
        · have h : Fin.natAdd free q.castSucc = (Fin.natAdd free q).castSucc := Fin.ext rfl
          simp only [Function.comp_apply, h, Fin.snoc_castSucc]

private def formulaToBFP {L L' : Language.{u, v}}
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (relDef : ∀ {k}, L'.Relations k → BFPFormula L k) {free : ℕ}
    (φ : L'.Formula (Fin free)) : BFPFormula L free :=
  boundedFormulaToBFP castFun relDef φ

private theorem realize_formulaToBFP {L L' : Language.{u, v}} {M : Type w}
    [inst : L.Structure M] [inst' : Language.Structure L' M]
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (hfun : ∀ {n} (f : L'.Functions n) (xs : Fin n → M),
      @Structure.funMap L' M inst' n f xs = @Structure.funMap L M inst n (castFun n f) xs)
    (relDef : ∀ {k}, L'.Relations k → BFPFormula L k)
    (hrel : ∀ {k} (r : L'.Relations k) (v : Fin k → M),
      (relDef r).Realize v ↔ @Structure.RelMap L' M inst' k r v)
    {free : ℕ} (φ : L'.Formula (Fin free)) (v : Fin free → M) :
    (formulaToBFP castFun relDef φ).Realize v ↔ @Formula.Realize L' M inst' _ φ v := by
  rw [formulaToBFP, realize_boundedFormulaToBFP castFun hfun relDef hrel φ v]
  change @BoundedFormula.Realize L' M inst' _ 0 φ _ _ ↔
    @BoundedFormula.Realize L' M inst' _ 0 φ v default
  exact iff_of_eq (congrArg₂ (@BoundedFormula.Realize L' M inst' _ 0 φ)
    (by funext i; rfl) (Subsingleton.elim _ _))

/-- Existential-positive `BFPBody` defining the tagged step operator `dlTagStep P c₀ c₁` for a
pure `DATALOG` stratum `P`. -/
private def datalogStepBody {L L' : Language.{u, v}}
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (relDef : ∀ {k}, L'.Relations k → BFPFormula L k)
    (P : DatalogProgram L') (hP : P.IsDatalog) (a : ℕ) :
    BFPBody L (P.numIDB + maxArity P) ((a + 2) + (P.numIDB + maxArity P)) :=
  let kTag := P.numIDB + maxArity P
  BFPBody.disjList (P.rules.attach.map fun ⟨r, hr⟩ =>
    let hrD := hP r hr
    let c₀t : L.Term (Fin (((a + 2) + kTag) + r.width)) :=
      .var (Fin.castAdd r.width (Fin.castAdd kTag (Fin.castSucc (Fin.last a))))
    let c₁t : L.Term (Fin (((a + 2) + kTag) + r.width)) :=
      .var (Fin.castAdd r.width (Fin.castAdd kTag (Fin.last (a + 1))))
    let bodyAtoms : List (BFPBody L kTag (((a + 2) + kTag) + r.width)) :=
      r.body.attach.map fun ⟨α, hα⟩ =>
        have h0 : α.bound = 0 := hrD.1 α hα
        let argTerms : Fin (P.arity α.rel) → L.Term (Fin (((a + 2) + kTag) + r.width)) :=
          fun q => (castTerm castFun (α.args q)).relabel
            (Sum.elim (Fin.natAdd ((a + 2) + kTag)) (fun u => (Fin.cast h0 u).elim0))
        BFPBody.recAtom (dlTagTerms P c₀t c₁t α.rel argTerms)
    let litAtoms : List (BFPBody L kTag (((a + 2) + kTag) + r.width)) :=
      r.lits.map fun l =>
        BFPBody.base ((formulaToBFP castFun relDef l.toFormula).relabel
          (Fin.natAdd ((a + 2) + kTag)))
    let headTerms : Fin (P.arity r.head.rel) → L.Term (Fin (((a + 2) + kTag) + r.width)) :=
      fun q => (castTerm castFun (r.head.args q)).relabel (Fin.natAdd ((a + 2) + kTag))
    let headEqs : List (BFPBody L kTag (((a + 2) + kTag) + r.width)) :=
      (List.finRange kTag).map fun p =>
        BFPBody.base (.ofFO (Term.equal (dlTagTerms P c₀t c₁t r.head.rel headTerms p)
          (.var (Fin.castAdd r.width (Fin.natAdd (a + 2) p)))))
    BFPBody.exs r.width
      (BFPBody.conj (BFPBody.conjList bodyAtoms)
        (BFPBody.conj (BFPBody.conjList litAtoms) (BFPBody.conjList headEqs))))

private theorem realize_datalogStepBody {L L' : Language.{u, v}} {M : Type w}
    [inst : L.Structure M] [inst' : Language.Structure L' M]
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (hfun : ∀ {n} (f : L'.Functions n) (xs : Fin n → M),
      @Structure.funMap L' M inst' n f xs = @Structure.funMap L M inst n (castFun n f) xs)
    (relDef : ∀ {k}, L'.Relations k → BFPFormula L k)
    (hrel : ∀ {k} (r : L'.Relations k) (v : Fin k → M),
      (relDef r).Realize v ↔ @Structure.RelMap L' M inst' k r v)
    (P : DatalogProgram L') (hP : P.IsDatalog) {a : ℕ} (v : Fin a → M) (c₀ c₁ : M)
    (R : Set (Fin (P.numIDB + maxArity P) → M)) (y : Fin (P.numIDB + maxArity P) → M) :
    BFPBody.Realize R (datalogStepBody castFun relDef P hP a)
        (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) ↔
      y ∈ @dlTagStep L' P M inst' c₀ c₁ R := by
  have hw0 : ∀ (r : DatalogRule L' P.arity) (u : Fin r.width → M),
      Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u
        (Fin.castAdd r.width (Fin.castAdd (P.numIDB + maxArity P) (Fin.castSucc (Fin.last a)))) =
      c₀ := fun r u => by
    rw [Fin.append_left, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_last]
  have hw1 : ∀ (r : DatalogRule L' P.arity) (u : Fin r.width → M),
      Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u
        (Fin.castAdd r.width (Fin.castAdd (P.numIDB + maxArity P) (Fin.last (a + 1)))) =
      c₁ := fun r u => by
    rw [Fin.append_left, Fin.append_left, Fin.snoc_last]
  have hheadEval : ∀ (r : DatalogRule L' P.arity) (u : Fin r.width → M)
      (p : Fin (P.numIDB + maxArity P)),
      let w := Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u
      let c₀t : L.Term (Fin (((a + 2) + (P.numIDB + maxArity P)) + r.width)) :=
        .var (Fin.castAdd r.width
          (Fin.castAdd (P.numIDB + maxArity P) (Fin.castSucc (Fin.last a))))
      let c₁t : L.Term (Fin (((a + 2) + (P.numIDB + maxArity P)) + r.width)) :=
        .var (Fin.castAdd r.width (Fin.castAdd (P.numIDB + maxArity P) (Fin.last (a + 1))))
      let headTerms : Fin (P.arity r.head.rel) →
          L.Term (Fin (((a + 2) + (P.numIDB + maxArity P)) + r.width)) :=
        fun q => (castTerm castFun (r.head.args q)).relabel
          (Fin.natAdd ((a + 2) + (P.numIDB + maxArity P)))
      (dlTagTerms P c₀t c₁t r.head.rel headTerms p).realize w =
        dlTagTuple P c₀ c₁ r.head.rel
          (fun q => @Term.realize L' M inst' _ u (r.head.args q)) p := by
    intro r u p
    dsimp only
    have hwu : Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u ∘
        Fin.natAdd ((a + 2) + (P.numIDB + maxArity P)) = u := by
      funext j; exact Fin.append_right _ u j
    have h := congrFun (realize_dlTagTerms P
      (.var (Fin.castAdd r.width
        (Fin.castAdd (P.numIDB + maxArity P) (Fin.castSucc (Fin.last a)))))
      (.var (Fin.castAdd r.width (Fin.castAdd (P.numIDB + maxArity P) (Fin.last (a + 1)))))
      r.head.rel
      (fun q => (castTerm castFun (r.head.args q)).relabel
        (Fin.natAdd ((a + 2) + (P.numIDB + maxArity P))))
      (Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u)) p
    simp only [Term.realize_var, hw0 r u, hw1 r u] at h
    rw [h]
    refine congrFun (congrArg (dlTagTuple P c₀ c₁ r.head.rel) (funext fun q => ?_)) p
    rw [Term.realize_relabel, hwu, realize_castTerm castFun hfun]
  rw [datalogStepBody, mem_dlTagStep_iff, BFPBody.realize_disjList]
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hbody⟩
    rw [BFPBody.realize_exs] at hbody
    obtain ⟨u, hu⟩ := hbody
    simp only [BFPBody.realize_conj, BFPBody.realize_conjList] at hu
    obtain ⟨hB, hL, hH⟩ := hu
    have hwu : Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u ∘
        Fin.natAdd ((a + 2) + (P.numIDB + maxArity P)) = u := by
      funext j; exact Fin.append_right _ u j
    refine ⟨r, hr, u, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro α hα z
      have hα' := hB _ (List.mem_map.mpr ⟨⟨α, hα⟩, List.mem_attach _ _, rfl⟩)
      simp only [BFPBody.realize_recAtom] at hα'
      rw [realize_dlTagTerms] at hα'
      simp only [Term.realize_var, hw0 r u, hw1 r u] at hα'
      have hargs : (fun q => ((castTerm castFun (α.args q)).relabel
          (Sum.elim (Fin.natAdd ((a + 2) + (P.numIDB + maxArity P)))
            (fun x => (Fin.cast ((hP r hr).1 α hα) x).elim0))).realize
            (Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u)) =
          (fun q => @Term.realize L' M inst' _ (Sum.elim u z) (α.args q)) := by
        funext q
        rw [Term.realize_relabel, realize_castTerm castFun hfun]
        congr 1; funext x
        cases x with
        | inl j => exact Fin.append_right _ u j
        | inr j => exact (Fin.cast ((hP r hr).1 α hα) j).elim0
      rwa [hargs] at hα'
    · intro l hl
      have hl' := hL _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
      simp only [BFPBody.realize_base, BFPFormula.realize_relabel] at hl'
      rwa [hwu, realize_formulaToBFP castFun hfun relDef hrel, Literal.realize_toFormula] at hl'
    · intro φ hφ
      rw [(hP r hr).2] at hφ; simp at hφ
    · funext p
      have hp := hH _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)
      simp only [BFPBody.realize_base, BFPFormula.realize_ofFO, Formula.realize_equal] at hp
      have hrhs : (Term.var (L := L) (Fin.castAdd r.width (Fin.natAdd (a + 2) p))).realize
          (Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u) = y p := by
        simp [Fin.append_left, Fin.append_right]
      rw [hheadEval r u p, hrhs] at hp
      exact hp
  · rintro ⟨r, hr, u, ⟨hB, hL, _⟩, hhead⟩
    refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
    rw [BFPBody.realize_exs]
    refine ⟨u, ?_⟩
    simp only [BFPBody.realize_conj, BFPBody.realize_conjList]
    have hwu : Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u ∘
        Fin.natAdd ((a + 2) + (P.numIDB + maxArity P)) = u := by
      funext j; exact Fin.append_right _ u j
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨⟨α, hα⟩, _, rfl⟩ := List.mem_map.mp hb
      simp only [BFPBody.realize_recAtom]
      rw [realize_dlTagTerms]
      simp only [Term.realize_var, hw0 r u, hw1 r u]
      have h0 : α.bound = 0 := (hP r hr).1 α hα
      have hargs : (fun q => ((castTerm castFun (α.args q)).relabel
          (Sum.elim (Fin.natAdd ((a + 2) + (P.numIDB + maxArity P)))
            (fun x => (Fin.cast h0 x).elim0))).realize
            (Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u)) =
          (fun q => @Term.realize L' M inst' _
            (Sum.elim u (fun x => (Fin.cast h0 x).elim0)) (α.args q)) := by
        funext q
        rw [Term.realize_relabel, realize_castTerm castFun hfun]
        congr 1; funext x
        cases x with
        | inl j => exact Fin.append_right _ u j
        | inr j => exact (Fin.cast h0 j).elim0
      rw [hargs]
      exact hB α hα (fun x => (Fin.cast h0 x).elim0)
    · intro b hb
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
      simp only [BFPBody.realize_base, BFPFormula.realize_relabel]
      rw [hwu, realize_formulaToBFP castFun hfun relDef hrel, Literal.realize_toFormula]
      exact hL l hl
    · intro b hb
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
      simp only [BFPBody.realize_base, BFPFormula.realize_ofFO, Formula.realize_equal]
      have hrhs : (Term.var (L := L) (Fin.castAdd r.width (Fin.natAdd (a + 2) p))).realize
          (Fin.append (Fin.append (Fin.snoc (Fin.snoc v c₀) c₁) y) u) = y p := by
        simp [Fin.append_left, Fin.append_right]
      rw [hheadEval r u p, hrhs]
      exact congrFun hhead p

/-- Compile one pure `DATALOG` stratum `P` over `L'` into a `BFPFormula L` for IDB `i`,
valid on **all** structures (empty, singleton, finite, or infinite). -/
private noncomputable def datalogProgramToBFP {L L' : Language.{u, v}}
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (relDef : ∀ {k}, L'.Relations k → BFPFormula L k)
    (P : DatalogProgram L') (hP : P.IsDatalog) (i : Fin P.numIDB) :
    BFPFormula L (P.arity i) :=
  let a := P.arity i
  let kTag := P.numIDB + maxArity P
  let eqAll : BFPFormula L a :=
    BFPFormula.all (BFPFormula.all (.ofFO
      (Term.equal (.var (Fin.castSucc (Fin.last a))) (.var (Fin.last (a + 1))))))
  let subSingF : BFPFormula L a :=
    BFPFormula.imp eqAll (formulaToBFP castFun relDef (stageFormula P P.numIDB i))
  let targetTerms : Fin kTag → L.Term (Fin (a + 2)) :=
    dlTagTerms P (.var (Fin.castSucc (Fin.last a))) (.var (Fin.last (a + 1))) i
      (fun q => .var (Fin.castAdd 2 q))
  let bfpCore : BFPFormula L (a + 2) :=
    BFPFormula.bfp (datalogStepBody castFun relDef P hP a) targetTerms
  let neqF : BFPFormula L (a + 2) :=
    .neg (.ofFO (Term.equal (.var (Fin.castSucc (Fin.last a))) (.var (Fin.last (a + 1)))))
  let nonSubF : BFPFormula L a :=
    BFPFormula.all (BFPFormula.all (BFPFormula.imp neqF bfpCore))
  .conj subSingF nonSubF

private theorem realize_datalogProgramToBFP {L L' : Language.{u, v}} {M : Type w}
    [inst : L.Structure M] [inst' : Language.Structure L' M]
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (hfun : ∀ {n} (f : L'.Functions n) (xs : Fin n → M),
      @Structure.funMap L' M inst' n f xs = @Structure.funMap L M inst n (castFun n f) xs)
    (relDef : ∀ {k}, L'.Relations k → BFPFormula L k)
    (hrel : ∀ {k} (r : L'.Relations k) (v : Fin k → M),
      (relDef r).Realize v ↔ @Structure.RelMap L' M inst' k r v)
    (P : DatalogProgram L') (hP : P.IsDatalog) (i : Fin P.numIDB) (v : Fin (P.arity i) → M) :
    (datalogProgramToBFP castFun relDef P hP i).Realize v ↔
      v ∈ @DatalogProgram.lfp L' P M inst' i := by
  simp only [datalogProgramToBFP, BFPFormula.realize_conj, BFPFormula.realize_neg,
    BFPFormula.realize_ofFO, BFPFormula.realize_imp, BFPFormula.realize_all,
    Formula.realize_equal, Term.realize_var, Fin.snoc_castSucc, Fin.snoc_last]
  have hSubF : (formulaToBFP castFun relDef (stageFormula P P.numIDB i)).Realize v ↔
      v ∈ @DatalogProgram.stage L' P M inst' P.numIDB i := by
    rw [realize_formulaToBFP castFun hfun relDef hrel, realize_stageFormula]
  have hBfpAt : ∀ c₀ c₁ : M,
      (BFPFormula.bfp (datalogStepBody castFun relDef P hP (P.arity i))
        (dlTagTerms P (.var (Fin.castSucc (Fin.last (P.arity i))))
          (.var (Fin.last (P.arity i + 1))) i
          (fun q => .var (Fin.castAdd 2 q)))).Realize (Fin.snoc (Fin.snoc v c₀) c₁) ↔
      dlTagTuple P c₀ c₁ i v ∈ (@dlTagStep L' P M inst' c₀ c₁).lfp := by
    intro c₀ c₁
    rw [BFPFormula.realize_bfp]
    have hstepHom : BFPBody.stepHom (datalogStepBody castFun relDef P hP (P.arity i))
        (Fin.snoc (Fin.snoc v c₀) c₁) = @dlTagStep L' P M inst' c₀ c₁ := by
      apply OrderHom.ext; funext R; ext y
      exact realize_datalogStepBody castFun hfun relDef hrel P hP v c₀ c₁ R y
    rw [hstepHom, realize_dlTagTerms]
    have hc0 : (Term.var (L := L) (Fin.castSucc (Fin.last (P.arity i)))).realize
        (Fin.snoc (Fin.snoc v c₀) c₁) = c₀ := by
      simp only [Term.realize_var, Fin.snoc_castSucc, Fin.snoc_last]
    have hc1 : (Term.var (L := L) (Fin.last (P.arity i + 1))).realize
        (Fin.snoc (Fin.snoc v c₀) c₁) = c₁ := by
      simp only [Term.realize_var, Fin.snoc_last]
    have harg : (fun q : Fin (P.arity i) =>
        (Term.var (L := L) (Fin.castAdd 2 q)).realize (Fin.snoc (Fin.snoc v c₀) c₁)) = v := by
      funext q
      change Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) v c₀) c₁
        (Fin.castSucc (Fin.castSucc q)) = v q
      simp only [Fin.snoc_castSucc]
    rw [hc0, hc1, harg]
  by_cases hsub : ∀ x y : M, x = y
  · have _ : Subsingleton M := ⟨hsub⟩
    constructor
    · intro ⟨h1, _⟩
      have hst := hSubF.mp (h1 hsub)
      rwa [stage_eq_lfp_of_subsingleton] at hst
    · intro hv
      refine ⟨fun _ => hSubF.mpr ?_, fun c₀ c₁ hne => absurd (hsub c₀ c₁) hne⟩
      rwa [stage_eq_lfp_of_subsingleton]
  · push Not at hsub
    obtain ⟨a₀, a₁, hne⟩ := hsub
    have hnotall : ¬ ∀ x y : M, x = y := fun hall => hne (hall a₀ a₁)
    constructor
    · intro ⟨_, hall⟩
      have hm := (hBfpAt a₀ a₁).mp (hall a₀ a₁ hne)
      rwa [lfp_dlTagStep P hne, mem_dlTagSet_iff P hne] at hm
    · intro hv
      refine ⟨fun hall => absurd hall hnotall, fun c₀ c₁ hc => (hBfpAt c₀ c₁).mpr ?_⟩
      rwa [lfp_dlTagStep P hc, mem_dlTagSet_iff P hc]

private theorem stratifiedProg_rels_toBFP {L L_out : Language.{u, v}}
    (SP : StratifiedProg L L_out) (hSP : SP.IsSDatalog) :
    ∃ relDef : ∀ {k}, L_out.Relations k → BFPFormula L k,
      ∀ (M : Type w) [inst : L.Structure M] {k} (r : L_out.Relations k) (v : Fin k → M),
        (relDef r).Realize v ↔
          @Structure.RelMap L_out M (@StratifiedProg.eval _ _ SP M inst) k r v := by
  suffices h : ∀ {L₀ L₁ : Language.{u, v}} (SP' : StratifiedProg L₀ L₁),
      SP'.IsSDatalog →
      (castFun₀ : ∀ n, L₀.Functions n → L.Functions n) →
      (relDef₀ : ∀ {k}, L₀.Relations k → BFPFormula L k) →
      ∃ relDef₁ : ∀ {k}, L₁.Relations k → BFPFormula L k,
        ∀ (M : Type w) [inst : L.Structure M] [inst₀ : L₀.Structure M],
          (∀ {n} (f : L₀.Functions n) (xs : Fin n → M),
            @Structure.funMap L₀ M inst₀ n f xs =
              @Structure.funMap L M inst n (castFun₀ n f) xs) →
          (∀ {k} (r : L₀.Relations k) (v : Fin k → M),
            (relDef₀ r).Realize v ↔ @Structure.RelMap L₀ M inst₀ k r v) →
          ∀ {k} (r : L₁.Relations k) (v : Fin k → M),
            (relDef₁ r).Realize v ↔
              @Structure.RelMap L₁ M (@StratifiedProg.eval _ _ SP' M inst₀) k r v by
    obtain ⟨relDef, hrel⟩ := h SP hSP (fun _ f => f)
      (fun {k} r => .ofFO (r.boundedFormula (fun j => .var (.inl j))))
    refine ⟨relDef, fun M inst k r v => hrel M (fun _ _ => rfl) (fun {k'} r' v' => ?_) r v⟩
    change Structure.RelMap r' (fun j => v' j) ↔ Structure.RelMap r' v'
    rfl
  intro L₀ L₁ SP'
  induction SP' with
  | nil _ =>
      intro _ _ relDef₀
      exact ⟨relDef₀, fun _ _ _ _ hrel _ r v => hrel r v⟩
  | cons P rest ih =>
      intro ⟨hP, hrest⟩ castFun₀ relDef₀
      let relDefMid : ∀ {k}, (addRels _ P.arity).Relations k → BFPFormula L k := fun r =>
        match r with
        | .inl r₀ => relDef₀ r₀
        | .inr ⟨⟨i, hi⟩⟩ => (datalogProgramToBFP castFun₀ relDef₀ P hP i).relabel (Fin.cast hi)
      obtain ⟨relDef₁, hrel₁⟩ := ih hrest castFun₀ relDefMid
      refine ⟨relDef₁, fun M inst inst₀ hfun₀ hrel₀ k r v => ?_⟩
      let instMid : (addRels _ P.arity).Structure M :=
        @addRelsStruct _ _ P.arity M inst₀ (@DatalogProgram.lfp _ P M inst₀)
      refine @hrel₁ M inst instMid hfun₀ (fun {k'} r' v' => ?_) k r v
      cases r' with
      | inl r₀ => exact hrel₀ r₀ v'
      | inr u =>
          rcases u with ⟨⟨i, hi⟩⟩
          subst hi
          change ((datalogProgramToBFP castFun₀ relDef₀ P hP i).relabel (Fin.cast rfl)).Realize v' ↔
            v' ∈ @DatalogProgram.lfp _ P M inst₀ i
          rw [BFPFormula.realize_relabel]
          exact realize_datalogProgramToBFP castFun₀ hfun₀ relDef₀ hrel₀ P hP i v'

/-- **Forward half (`S-DATALOG ⊆ FO(BFP)`)**: Every `S-DATALOG` formula is equivalent on **all**
structures to an `FO(BFP)` formula. -/
theorem sdatalog_to_foBFP {L : Language.{u, v}} {free : ℕ}
    (F : StratifiedFormula L free) (hF : F.IsSDatalog) :
    ∃ φ : BFPFormula L free,
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M),
        φ.Realize a ↔ F.Realize a := by
  obtain ⟨relDef, hrel⟩ := stratifiedProg_rels_toBFP.{u, v, w} F.prefixProg hF.1
  let φ : BFPFormula L free :=
    (datalogProgramToBFP F.prefixProg.castFun relDef F.final.prog hF.2 F.final.target).relabel
      (Fin.cast F.final.arity_target)
  refine ⟨φ, fun M inst a => ?_⟩
  simp only [φ, BFPFormula.realize_relabel]
  have hfunMid : ∀ {n} (f : F.midLang.Functions n) (xs : Fin n → M),
      @Structure.funMap F.midLang M (@StratifiedProg.eval _ _ F.prefixProg M inst) n f xs =
        @Structure.funMap L M inst n (F.prefixProg.castFun n f) xs :=
    fun f xs => F.prefixProg.castFun_eval M (inst := inst) f xs
  exact @realize_datalogProgramToBFP L F.midLang M inst
    (@StratifiedProg.eval _ _ F.prefixProg M inst) F.prefixProg.castFun hfunMid relDef
    (fun r v => hrel M r v) F.final.prog hF.2 F.final.target (a ∘ Fin.cast F.final.arity_target)

end SDatalogToBFP

end Papers.arxiv_2209_04837

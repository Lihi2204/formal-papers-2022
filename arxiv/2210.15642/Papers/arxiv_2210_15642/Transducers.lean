module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Papers.arxiv_2210_15642.Blockwise

import Mathlib.Computability.NFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists

/-!
# Finite-state transducers and rational transductions (Section 3, Step III)

This module formalizes finite-state transducers and Step III of Section 3 of
Baumann–Ganardi–Thinniyam–Zetzsche:

* `Transducer`, `Transducer.Reach`, `Transducer.Recognizes`, `RationalTransduction` (Section 3).
* `isRegular_iff_rationalTransduction`: unary rational transductions recognize precisely the
  regular languages (`Language.IsRegular`).
* **Lemma `lem:transductions`** (`sigma1_rational_transduction`): for finite `A ⊆ B` with
  `|A| + 1 ≤ |B|` and `|B| ≥ 3`, every `k`-ary rational transduction `T ⊆ (A^*)^k` is
  `Σ₁`-definable over `basicConsts B` (and hence over `B`).
-/

public section

namespace Papers.arxiv_2210_15642

section TransducerDefs

/-- A `k`-ary finite-state transducer `T = (Q, A, δ, q₀, Q_f)` (Section 3). -/
@[ext]
structure Transducer (Q : Type*) (A : Type*) (k : ℕ) where
  /-- Initial state `q₀`. -/
  init : Q
  /-- Set of final states `Q_f ⊆ Q`. -/
  final : Set Q
  /-- Transition relation `δ ⊆ Q × (A ∪ {ε})^k × Q`. -/
  trans : Q → (Fin k → Option A) → Q → Prop

/-- Convert a single `Option A` transition label to a word of length `0` or `1`. -/
@[expose] def optWord {A : Type*} : Option A → List A
  | none => []
  | some a => [a]

@[simp]
theorem optWord_none {A : Type*} : optWord (none : Option A) = [] := rfl

@[simp]
theorem optWord_some {A : Type*} (a : A) : optWord (some a) = [a] := rfl

/-- Multi-step reachability in a `k`-ary transducer `T` reading/producing word tuple `w`. -/
inductive Transducer.Reach {Q A : Type*} {k : ℕ} (T : Transducer Q A k) :
    Q → (Fin k → List A) → Q → Prop where
  | refl (q : Q) : T.Reach q (fun _ => []) q
  | step {q₁ q₂ q₃ : Q} {lbl : Fin k → Option A} {w : Fin k → List A} :
      T.trans q₁ lbl q₂ → T.Reach q₂ w q₃ →
      T.Reach q₁ (fun i => optWord (lbl i) ++ w i) q₃

/-- Transitivity of transducer reachability. -/
theorem Transducer.Reach.trans {Q A : Type*} {k : ℕ} {T : Transducer Q A k}
    {q₁ q₂ q₃ : Q} {u v : Fin k → List A}
    (h₁ : T.Reach q₁ u q₂) (h₂ : T.Reach q₂ v q₃) :
    T.Reach q₁ (fun i => u i ++ v i) q₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step htr _ ih =>
    have h := Transducer.Reach.step htr (ih h₂)
    simpa only [List.append_assoc] using h

/-- Single-step reachability in a transducer. -/
theorem Transducer.Reach.single {Q A : Type*} {k : ℕ} {T : Transducer Q A k}
    {q₁ q₂ : Q} {lbl : Fin k → Option A} (htr : T.trans q₁ lbl q₂) :
    T.Reach q₁ (fun i => optWord (lbl i)) q₂ := by
  simpa using Transducer.Reach.step htr (Transducer.Reach.refl q₂)

/-- The `k`-ary relation `R(T) ⊆ (A^*)^k` recognized by a transducer `T`. -/
def Transducer.Recognizes {Q A : Type*} {k : ℕ} (T : Transducer Q A k)
    (w : Fin k → List A) : Prop :=
  ∃ qf ∈ T.final, T.Reach T.init w qf

/-- Unfolding characterization of `Transducer.Recognizes`. -/
theorem Transducer.recognizes_iff {Q A : Type*} {k : ℕ} (T : Transducer Q A k)
    (w : Fin k → List A) :
    T.Recognizes w ↔ ∃ qf ∈ T.final, T.Reach T.init w qf :=
  Iff.rfl

/-- Reindexing the state space of a transducer along an equivalence preserves `Recognizes`. -/
theorem Transducer.recognizes_reindex {Q Q' A : Type*} {k : ℕ}
    (T : Transducer Q A k) (e : Q ≃ Q') :
    let T' : Transducer Q' A k :=
      { init := e T.init
        final := { q' | e.symm q' ∈ T.final }
        trans := fun q₁ lbl q₂ => T.trans (e.symm q₁) lbl (e.symm q₂) }
    ∀ w, T'.Recognizes w ↔ T.Recognizes w := by
  intro T'
  have hreach_mp : ∀ {q₁ q₂ : Q'} {w}, T'.Reach q₁ w q₂ → T.Reach (e.symm q₁) w (e.symm q₂) := by
    intro q₁ q₂ w h
    induction h with
    | refl _ => exact Transducer.Reach.refl _
    | step htr _ ih => exact Transducer.Reach.step htr ih
  have hreach_mpr : ∀ {q₁ q₂ : Q} {w}, T.Reach q₁ w q₂ → T'.Reach (e q₁) w (e q₂) := by
    intro q₁ q₂ w h
    induction h with
    | refl _ => exact Transducer.Reach.refl _
    | step htr _ ih =>
      exact Transducer.Reach.step (by simpa [T'] using htr) ih
  intro w
  constructor
  · rintro ⟨qf, hqf, hreach⟩
    exact ⟨e.symm qf, hqf, by simpa [T'] using hreach_mp hreach⟩
  · rintro ⟨qf, hqf, hreach⟩
    exact ⟨e qf, by simpa [T'] using hqf, hreach_mpr hreach⟩

/-- A `k`-ary relation `R ⊆ (A^*)^k` is a rational transduction if it is recognized by some
finite-state transducer (Section 3). -/
def RationalTransduction {A : Type*} {k : ℕ} (R : (Fin k → List A) → Prop) : Prop :=
  ∃ (n : ℕ) (T : Transducer (Fin n) A k), ∀ w, R w ↔ T.Recognizes w

/-- Unfolding characterization of `RationalTransduction`. -/
theorem rationalTransduction_iff {A : Type*} {k : ℕ} (R : (Fin k → List A) → Prop) :
    RationalTransduction R ↔
      ∃ (n : ℕ) (T : Transducer (Fin n) A k), ∀ w, R w ↔ T.Recognizes w :=
  Iff.rfl

/-- Any transducer with a `Finite` state type recognizes a rational transduction. -/
theorem RationalTransduction.of_finite {Q A : Type*} [Finite Q] {k : ℕ}
    (T : Transducer Q A k) : RationalTransduction T.Recognizes := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨n,
    { init := e T.init
      final := { q' | e.symm q' ∈ T.final }
      trans := fun q₁ lbl q₂ => T.trans (e.symm q₁) lbl (e.symm q₂) }, ?_⟩
  intro w
  exact (T.recognizes_reindex e w).symm

/-- Equivalence preservation for `RationalTransduction`. -/
theorem RationalTransduction.of_iff {A : Type*} {k : ℕ} {R S : (Fin k → List A) → Prop}
    (hR : RationalTransduction R) (h : ∀ w, R w ↔ S w) : RationalTransduction S := by
  obtain ⟨n, T, hT⟩ := hR
  exact ⟨n, T, fun w => (h w).symm.trans (hT w)⟩

private theorem reach_unary_split_cons {Q A : Type*} {T : Transducer Q A 1}
    {q₁ q₃ : Q} {a : A} {w : List A} :
    ∀ {u : Fin 1 → List A}, T.Reach q₁ u q₃ → u 0 = a :: w →
      ∃ q₂ q₂', T.Reach q₁ (fun _ => []) q₂ ∧ T.trans q₂ (fun _ => some a) q₂' ∧
        T.Reach q₂' (fun _ => w) q₃ := by
  intro u h
  induction h with
  | refl _ => intro h0; simp at h0
  | @step q₁ q₂ q₃ lbl u' htr hrest ih =>
    intro h0
    cases hlbl : lbl 0 with
    | none =>
      simp only [hlbl, optWord_none, List.nil_append] at h0
      obtain ⟨r₁, r₂, hr₁, hrtr, hr₂⟩ := ih h0
      have hnil : T.Reach q₁ (fun _ => []) r₁ := by
        have hstep := Transducer.Reach.step htr hr₁
        have heq : (fun i : Fin 1 => optWord (lbl i) ++ []) = (fun _ => []) := by
          funext i; rw [Subsingleton.elim i 0, hlbl]; rfl
        rwa [heq] at hstep
      exact ⟨r₁, r₂, hnil, hrtr, hr₂⟩
    | some c =>
      simp only [hlbl, optWord_some, List.singleton_append, List.cons.injEq] at h0
      rcases h0 with ⟨hca, hu'⟩
      subst hca
      have hlbl_eq : lbl = (fun _ => some c) := by
        funext i; rw [Subsingleton.elim i 0, hlbl]
      have hu'_eq : u' = (fun _ => w) := by
        funext i; rw [Subsingleton.elim i 0, hu']
      rw [hlbl_eq] at htr
      rw [hu'_eq] at hrest
      exact ⟨q₁, q₂, Transducer.Reach.refl q₁, htr, hrest⟩

/-- Unary transducers (`k = 1`) recognize precisely the regular languages (`Language.IsRegular`,
Section 3). -/
theorem isRegular_iff_rationalTransduction {A : Type*} (L : Language A) :
    L.IsRegular ↔ RationalTransduction (fun v : Fin 1 → List A => v 0 ∈ L) := by
  classical
  constructor
  · rintro ⟨σ, _, M, rfl⟩
    let T : Transducer σ A 1 :=
      { init := M.start
        final := M.accept
        trans := fun q₁ lbl q₂ => ∃ a : A, lbl 0 = some a ∧ M.step q₁ a = q₂ }
    have hgen : ∀ {q₁ q₂ : σ} {u : Fin 1 → List A}, T.Reach q₁ u q₂ → M.evalFrom q₁ (u 0) = q₂ := by
      intro q₁ q₂ u h'
      induction h' with
      | refl _ => simp
      | @step r₁ r₂ r₃ lbl u' htr _ ih =>
        obtain ⟨a, ha, hstep⟩ := htr
        simp only [ha, optWord_some, List.singleton_append, DFA.evalFrom_cons, hstep, ih]
    have hreach : ∀ (q₁ q₂ : σ) (w : List A),
        T.Reach q₁ (fun _ => w) q₂ ↔ M.evalFrom q₁ w = q₂ := by
      intro q₁ q₂ w
      refine ⟨fun h => hgen h, fun h => ?_⟩
      induction w generalizing q₁ with
      | nil =>
        simp only [DFA.evalFrom_nil] at h
        subst h; exact Transducer.Reach.refl _
      | cons a w ih =>
        simp only [DFA.evalFrom_cons] at h
        have hstep : T.trans q₁ (fun _ => some a) (M.step q₁ a) := ⟨a, rfl, rfl⟩
        have h1 := Transducer.Reach.step hstep (ih (M.step q₁ a) h)
        simpa only [optWord_some, List.singleton_append] using h1
    refine (RationalTransduction.of_finite T).of_iff fun v => ?_
    have hv : v = (fun _ => v 0) := by funext i; rw [Subsingleton.elim i 0]
    rw [hv]
    simp only [Transducer.Recognizes, hreach, DFA.mem_accepts, DFA.eval]
    constructor
    · rintro ⟨qf, hqf, rfl⟩; exact hqf
    · intro h; exact ⟨M.evalFrom M.start (v 0), h, rfl⟩
  · rintro ⟨n, T, hT⟩
    let M : NFA A (Fin n) :=
      { step := fun q a => { q' | T.Reach q (fun _ => [a]) q' }
        start := { q | T.Reach T.init (fun _ => []) q }
        accept := T.final }
    have heval : ∀ (w : List A) (q : Fin n),
        q ∈ M.eval w ↔ T.Reach T.init (fun _ => w) q := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        intro q
        simp [M, NFA.eval]
      | append_singleton w a ih =>
        intro q
        rw [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
        constructor
        · rintro ⟨q₁, hq₁, hstep⟩
          have h1 : T.Reach T.init (fun _ => w) q₁ := (ih q₁).mp hq₁
          exact h1.trans hstep
        · intro h
          have hsplit : ∀ {r₁ r₃ : Fin n} {u : List A},
              T.Reach r₁ (fun _ => u ++ [a]) r₃ →
              ∃ r₂, T.Reach r₁ (fun _ => u) r₂ ∧ T.Reach r₂ (fun _ => [a]) r₃ := by
            intro r₁ r₃ u hu
            induction u generalizing r₁ with
            | nil =>
              exact ⟨r₁, Transducer.Reach.refl r₁, hu⟩
            | cons c u' ihu =>
              obtain ⟨s₁, s₂, hs₁, hstr, hs₂⟩ := reach_unary_split_cons hu rfl
              obtain ⟨r₂, hr₂, hr₃⟩ := ihu hs₂
              have hstep : T.Reach s₁ (fun _ => [c]) s₂ := Transducer.Reach.single hstr
              have hleft : T.Reach r₁ (fun _ => c :: u') r₂ := by
                have h12 := hs₁.trans hstep
                have h123 := h12.trans hr₂
                simpa using h123
              exact ⟨r₂, hleft, hr₃⟩
          obtain ⟨q₁, hq₁, hstep⟩ := hsplit h
          exact ⟨q₁, (ih q₁).mpr hq₁, hstep⟩
    refine ⟨Set (Fin n), inferInstance, M.toDFA, ?_⟩
    rw [NFA.toDFA_correct]
    ext w
    have hTw : w ∈ L ↔ T.Recognizes (fun _ => w) := hT (fun _ => w)
    rw [NFA.mem_accepts, hTw]
    simp only [Transducer.Recognizes]
    constructor
    · rintro ⟨q, hqf, hq⟩; exact ⟨q, hqf, (heval w q).mp hq⟩
    · rintro ⟨q, hqf, hq⟩; exact ⟨q, hqf, (heval w q).mpr hq⟩

end TransducerDefs

section StepThree

variable {B : Type*}

private theorem snoc_zero1_tr (v : Fin 1 → List B) (w : List B) :
    Fin.snoc (α := fun _ => List B) v w 0 = v 0 :=
  Fin.snoc_castSucc (α := fun _ => List B) w v 0

private theorem snoc_last1_tr (v : Fin 1 → List B) (w : List B) :
    Fin.snoc (α := fun _ => List B) v w 1 = w :=
  Fin.snoc_last (α := fun _ => List B) w v

private theorem flatten_map_inj_of_const_len {α β : Type*} {f : α → List β} {L : ℕ}
    (hf_len : ∀ x, (f x).length = L) (hf_inj : Function.Injective f) (hL : 0 < L) :
    ∀ {xs ys : List α}, (xs.map f).flatten = (ys.map f).flatten → xs = ys
  | [], [], _ => rfl
  | [], y :: _, h => by
    have := congrArg List.length h
    simp [hf_len] at this; omega
  | x :: _, [], h => by
    have := congrArg List.length h
    simp [hf_len] at this; omega
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.flatten_cons] at h
    have hlen : (f x).length = (f y).length := by rw [hf_len, hf_len]
    obtain ⟨hxy, hrest⟩ := List.append_inj h hlen
    exact congrArg₂ List.cons (hf_inj hxy)
      (flatten_map_inj_of_const_len hf_len hf_inj hL hrest)

/-- Transition step `(q, lbl, q')` of a `k`-ary transducer. -/
private abbrev TrStep (Q A : Type*) (k : ℕ) := Q × (Fin k → Option A) × Q

/-- Validity of an explicit list of transitions from `q₁` to `q₂`. -/
private def ValidRun {Q A : Type*} {k : ℕ} (T : Transducer Q A k) :
    Q → Q → List (TrStep Q A k) → Prop
  | q₁, q₂, [] => q₁ = q₂
  | q₁, q₂, (s, lbl, t) :: rest => q₁ = s ∧ T.trans s lbl t ∧ ValidRun T t q₂ rest

/-- Output word on coordinate `i` produced by a run list `ρ`. -/
private def runOutput {Q A : Type*} {k : ℕ} (ρ : List (TrStep Q A k)) (i : Fin k) : List A :=
  (ρ.map fun t => optWord (t.2.1 i)).flatten

private theorem reach_iff_exists_validRun {Q A : Type*} {k : ℕ} (T : Transducer Q A k)
    (q₁ q₂ : Q) (w : Fin k → List A) :
    T.Reach q₁ w q₂ ↔
      ∃ ρ : List (TrStep Q A k), ValidRun T q₁ q₂ ρ ∧ ∀ i, w i = runOutput ρ i := by
  constructor
  · intro h
    induction h with
    | refl q => exact ⟨[], rfl, fun _ => rfl⟩
    | @step s t u lbl w' htr _ ih =>
      obtain ⟨ρ, hvalid, hout⟩ := ih
      refine ⟨(s, lbl, t) :: ρ, ⟨rfl, htr, hvalid⟩, fun i => ?_⟩
      simp [runOutput, hout i]
  · rintro ⟨ρ, hvalid, hout⟩
    induction ρ generalizing q₁ w with
    | nil =>
      subst hvalid
      have hw : w = fun _ => [] := by funext i; exact hout i
      rw [hw]; exact Transducer.Reach.refl _
    | cons step rest ih =>
      rcases step with ⟨s, lbl, t⟩
      rcases hvalid with ⟨rfl, htr, hrest⟩
      have h1 := ih t (fun i => runOutput rest i) hrest (fun _ => rfl)
      have h2 := Transducer.Reach.step htr h1
      have hw : w = fun i => optWord (lbl i) ++ runOutput rest i := by
        funext i; exact hout i
      rwa [hw]

private theorem reach_subalphabet_labels {Q A : Type*} {k : ℕ} {T : Transducer Q A k}
    {Sub : Set A} {q₁ q₂ : Q} {w : Fin k → List A}
    (hreach : T.Reach q₁ w q₂) (hw : ∀ i, w i ∈ Subalphabet Sub) :
    (Transducer.mk T.init T.final
      (fun s lbl t => T.trans s lbl t ∧ ∀ i c, lbl i = some c → c ∈ Sub)).Reach q₁ w q₂ := by
  induction hreach with
  | refl q => exact Transducer.Reach.refl q
  | @step s t u lbl w' htr _ ih =>
    have hlbl : ∀ i c, lbl i = some c → c ∈ Sub := by
      intro i c hc
      have hmem := (mem_subalphabet_iff.mp (hw i)) c
      apply hmem
      simp [hc]
    have hw' : ∀ i, w' i ∈ Subalphabet Sub := fun i => (append_mem_subalphabet.mp (hw i)).2
    exact Transducer.Reach.step ⟨htr, hlbl⟩ (ih hw')

/-- Transition code `a^{j+1} b^{N - j}` of length `N + 1` (Section 3, Step III). -/
private def tCode (a b : B) (N : ℕ) (j : Fin N) : List B :=
  List.replicate (j.val + 1) a ++ List.replicate (N - j.val) b

private theorem tCode_length (a b : B) (N : ℕ) (j : Fin N) :
    (tCode a b N j).length = N + 1 := by
  simp only [tCode, List.length_append, List.length_replicate]
  omega

private theorem tCode_mem_subalphabet (a b : B) (N : ℕ) (j : Fin N) :
    tCode a b N j ∈ Subalphabet ({a, b} : Set B) :=
  append_mem_subalphabet.mpr
    ⟨Subalphabet.mono (fun _ h => Or.inl h) ((mem_star_singleton_iff a _).mpr ⟨j.val + 1, rfl⟩),
     Subalphabet.mono (fun _ h => Or.inr h) ((mem_star_singleton_iff b _).mpr ⟨N - j.val, rfl⟩)⟩

private theorem tCode_injective {a b : B} (hab : a ≠ b) (N : ℕ) :
    Function.Injective (tCode a b N) := by
  classical
  intro j₁ j₂ h
  have hc := congrArg (List.count a) h
  simp only [tCode, List.count_append, List.count_replicate_self,
    List.count_replicate, beq_iff_eq, hab.symm, ↓reduceIte, Nat.add_zero] at hc
  exact Fin.ext (by omega)

/-- Letter code `a b^{j+1} a b^{m - 1 - j} a` of length `m + 3` (Section 3, Step III). -/
private def letterCode (a b : B) (m : ℕ) (j : Fin m) : List B :=
  [a] ++ List.replicate (j.val + 1) b ++ [a] ++ List.replicate (m - 1 - j.val) b ++ [a]

private theorem letterCode_length (a b : B) (m : ℕ) (j : Fin m) :
    (letterCode a b m j).length = m + 3 := by
  simp only [letterCode, List.length_append, List.length_singleton, List.length_replicate]
  omega

private theorem letterCode_mem_subalphabet (a b : B) (m : ℕ) (j : Fin m) :
    letterCode a b m j ∈ Subalphabet ({a, b} : Set B) := by
  have ha : [a] ∈ Subalphabet ({a, b} : Set B) := singleton_mem_subalphabet.mpr (Or.inl rfl)
  have hb : ∀ r, List.replicate r b ∈ Subalphabet ({a, b} : Set B) := fun r =>
    Subalphabet.mono (fun _ h => Or.inr h) ((mem_star_singleton_iff b _).mpr ⟨r, rfl⟩)
  exact append_mem_subalphabet.mpr
    ⟨append_mem_subalphabet.mpr
      ⟨append_mem_subalphabet.mpr
        ⟨append_mem_subalphabet.mpr ⟨ha, hb _⟩, ha⟩, hb _⟩, ha⟩

private theorem letterCode_count_a [DecidableEq B] {a b : B} (hab : a ≠ b) (m : ℕ) (j : Fin m) :
    (letterCode a b m j).count a = 3 := by
  simp [letterCode, List.count_append, List.count_replicate, hab.symm]

private theorem letterCode_injective {a b : B} (hab : a ≠ b) (m : ℕ) :
    Function.Injective (letterCode a b m) := by
  intro j₁ j₂ h
  simp only [letterCode, List.append_assoc, List.cons_append, List.cons.injEq] at h
  have hpref : ∀ (r₁ r₂ : ℕ) (t₁ t₂ : List B),
      List.replicate r₁ b ++ a :: t₁ = List.replicate r₂ b ++ a :: t₂ → r₁ = r₂ := by
    intro r₁
    induction r₁ with
    | zero =>
      intro r₂ t₁ t₂ heq
      cases r₂ with
      | zero => rfl
      | succ r₂ =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
          List.cons.injEq] at heq
        exact absurd heq.1 hab
    | succ r₁ ih =>
      intro r₂ t₁ t₂ heq
      cases r₂ with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
          List.cons.injEq] at heq
        exact absurd heq.1.symm hab
      | succ r₂ =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
        exact congrArg Nat.succ (ih r₂ t₁ t₂ heq.2)
  have := hpref (j₁.val + 1) (j₂.val + 1) _ _ h.2
  exact Fin.ext (by omega)

/-- Epsilon code `b^{m + 3}` of length `m + 3` (Section 3, Step III). -/
private def epsCode (b : B) (m : ℕ) : List B :=
  List.replicate (m + 3) b

private theorem sublist_append_of_not_mem_head {a : B} {t p q : List B}
    (hnot : a ∉ p) (hsub : (a :: t).Sublist (p ++ q)) : (a :: t).Sublist q := by
  induction p with
  | nil => simpa using hsub
  | cons c p' ih =>
    have hne : c ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : a ∉ p' := fun h => hnot (List.mem_cons_of_mem c h)
    rw [List.cons_append] at hsub
    cases hsub with
    | cons _ hrest => exact ih hnot' hrest
    | cons_cons _ _ => exact absurd rfl hne

private theorem count_a_lt_three_of_proper_prefix_letterCode [DecidableEq B] {a b : B}
    (hab : a ≠ b) (m : ℕ) (j : Fin m) {p q : List B}
    (heq : p ++ q = letterCode a b m j) (hq : q ≠ []) : p.count a < 3 := by
  have hrev := congrArg List.reverse heq
  rw [List.reverse_append] at hrev
  have hlc_rev : ∃ t, (letterCode a b m j).reverse = a :: t :=
    ⟨List.replicate (m - 1 - j.val) b ++ a :: (List.replicate (j.val + 1) b ++ [a]), by
      simp [letterCode, List.reverse_append]⟩
  obtain ⟨t, ht⟩ := hlc_rev
  cases hq_rev : q.reverse with
  | nil =>
    have : q = [] := by
      have := congrArg List.reverse hq_rev; simpa using this
    exact absurd this hq
  | cons c qr =>
    rw [hq_rev, ht, List.cons_append, List.cons.injEq] at hrev
    have hca_q : 1 ≤ q.count a := by
      have hmem : a ∈ q := by
        have hmem_rev : a ∈ q.reverse := by rw [hq_rev, hrev.1]; exact List.mem_cons_self
        exact List.mem_reverse.mp hmem_rev
      exact List.count_pos_iff.mpr hmem
    have htot := congrArg (List.count a) heq
    rw [List.count_append, letterCode_count_a hab] at htot
    omega

private theorem count_a_encOpt_flatten [DecidableEq B] {a b : B} (hab : a ≠ b) (m : ℕ) :
    ∀ bs : List (Option (Fin m)),
      ((bs.map fun o => o.elim (epsCode b m) (letterCode a b m)).flatten).count a =
        3 * (bs.filterMap id).length
  | [] => by simp
  | none :: t => by
    simp only [List.map_cons, Option.elim_none, List.flatten_cons, List.count_append,
      List.filterMap_cons, id_eq, count_a_encOpt_flatten hab m t]
    simp [epsCode, List.count_replicate, hab.symm]
  | some j :: t => by
    simp only [List.map_cons, Option.elim_some, List.flatten_cons, List.count_append,
      letterCode_count_a hab, count_a_encOpt_flatten hab m t, List.filterMap_cons, id_eq,
      List.length_cons]
    omega

private theorem count_a_letterCode_flatten [DecidableEq B] {a b : B} (hab : a ≠ b) (m : ℕ) :
    ∀ js : List (Fin m), ((js.map (letterCode a b m)).flatten).count a = 3 * js.length
  | [] => by simp
  | j :: t => by
    simp only [List.map_cons, List.flatten_cons, List.count_append, letterCode_count_a hab,
      count_a_letterCode_flatten hab m t, List.length_cons]
    omega

private theorem drop_epsCode_unique {a b : B} (hab : a ≠ b) (m : ℕ) :
    ∀ (bs : List (Option (Fin m))) (js : List (Fin m)),
      ((js.map (letterCode a b m)).flatten).Sublist
        ((bs.map fun o => o.elim (epsCode b m) (letterCode a b m)).flatten) →
      js.length = (bs.filterMap id).length →
      js = bs.filterMap id
  | [], js, _, hlen => by
    simp only [List.filterMap_nil, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  | none :: bs', js, hsub, hlen => by
    simp only [List.filterMap_cons, id_eq] at hlen ⊢
    cases js with
    | nil =>
      simp only [List.length_nil] at hlen
      exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
    | cons j js' =>
      simp only [List.map_cons, Option.elim_none, List.flatten_cons] at hsub
      have hhead : ∃ t, (letterCode a b m j ++ (js'.map (letterCode a b m)).flatten) = a :: t :=
        ⟨List.replicate (j.val + 1) b ++
          a :: (List.replicate (m - 1 - j.val) b ++ a :: (js'.map (letterCode a b m)).flatten), by
          simp [letterCode]⟩
      obtain ⟨t, ht⟩ := hhead
      rw [ht] at hsub
      have hnot : a ∉ epsCode b m := by
        intro hmem; exact hab (List.mem_replicate.mp hmem).2
      have hsub' := sublist_append_of_not_mem_head hnot hsub
      rw [← ht] at hsub'
      exact drop_epsCode_unique hab m bs' (j :: js') hsub' hlen
  | some j₀ :: bs', js, hsub, hlen => by
    classical
    have hfm : (some j₀ :: bs').filterMap id = j₀ :: bs'.filterMap id := rfl
    rw [hfm] at hlen ⊢
    cases js with
    | nil => simp at hlen
    | cons j js' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, Option.elim_some, List.flatten_cons] at hsub
      obtain ⟨p₁, p₂, heq, hp₁, hp₂⟩ := List.sublist_append_iff.mp hsub
      have hcnt_u := count_a_encOpt_flatten hab m bs'
      have hcnt_v := count_a_letterCode_flatten hab m js'
      have hp₁_le : p₁.count a ≤ 3 :=
        (hp₁.count_le a).trans (le_of_eq (letterCode_count_a hab m j₀))
      have hp₂_le : p₂.count a ≤ 3 * js'.length := by
        have := hp₂.count_le a; rw [hcnt_u, ← hlen] at this; exact this
      have hsum : p₁.count a + p₂.count a = 3 + 3 * js'.length := by
        have := congrArg (List.count a) heq
        rw [List.count_append, List.count_append, letterCode_count_a hab, hcnt_v] at this
        exact this.symm
      have hp₁_eq : p₁.count a = 3 := by omega
      have hp₁_lc : p₁ = letterCode a b m j ∧ p₂ = (js'.map (letterCode a b m)).flatten := by
        rcases List.append_eq_append_iff.mp heq with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
        · cases s with
          | nil =>
            simp only [List.append_nil, List.nil_append] at hs1 hs2
            exact ⟨hs1, hs2.symm⟩
          | cons c s' =>
            exfalso
            cases js' with
            | nil =>
              simp only [List.map_nil, List.flatten_nil] at hs2
              simp at hs2
            | cons j'' js'' =>
              simp only [List.map_cons, List.flatten_cons, letterCode, List.append_assoc,
                List.cons_append, List.cons.injEq] at hs2
              have hc : c = a := hs2.1.symm
              have hca := congrArg (List.count a) hs1
              rw [List.count_append, letterCode_count_a hab, hc, List.count_cons_self] at hca
              omega
        · cases s with
          | nil =>
            simp only [List.append_nil, List.nil_append] at hs1 hs2
            exact ⟨hs1.symm, hs2⟩
          | cons c s' =>
            exfalso
            have hlt := count_a_lt_three_of_proper_prefix_letterCode hab m j hs1.symm
              (List.cons_ne_nil c s')
            omega
      rcases hp₁_lc with ⟨rfl, rfl⟩
      have hlen_lc : (letterCode a b m j).length = (letterCode a b m j₀).length := by
        rw [letterCode_length, letterCode_length]
      have hj : j = j₀ := letterCode_injective hab m (hp₁.eq_of_length hlen_lc)
      exact congrArg₂ List.cons hj (drop_epsCode_unique hab m bs' js' hp₂ hlen)

/-- Even-length alternating-pair adjacency predicate. -/
private def EvenPairs {α : Type*} (Adj : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => False
  | x :: y :: rest => Adj x y ∧ EvenPairs Adj rest

/-- Full adjacent-pair predicate on a list. -/
private def AllAdj {α : Type*} (Adj : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => Adj x y ∧ AllAdj Adj (y :: rest)

private theorem allAdj_iff_even_odd {α : Type*} (Adj : α → α → Prop)
    (js : List α) (hne : js ≠ []) :
    AllAdj Adj js ↔
      (EvenPairs Adj js ∧ ∃ j₁ mid j₂, js = j₁ :: mid ++ [j₂] ∧ EvenPairs Adj mid) ∨
      ((∃ j₁ mid, js = j₁ :: mid ∧ EvenPairs Adj mid) ∧
        (∃ mid j₂, js = mid ++ [j₂] ∧ EvenPairs Adj mid)) := by
  have hfwd : ∀ (l : List α), l ≠ [] → AllAdj Adj l →
      (EvenPairs Adj l ∧ ∃ j₁ mid j₂, l = j₁ :: mid ++ [j₂] ∧ EvenPairs Adj mid) ∨
      ((∃ j₁ mid, l = j₁ :: mid ∧ EvenPairs Adj mid) ∧
        (∃ mid j₂, l = mid ++ [j₂] ∧ EvenPairs Adj mid)) := by
    intro l
    induction l using List.twoStepInduction with
    | nil => intro h; exact absurd rfl h
    | singleton x =>
      intro _ _
      right
      exact ⟨⟨x, [], rfl, trivial⟩, ⟨[], x, rfl, trivial⟩⟩
    | cons_cons x y rest ih =>
      intro _ ⟨hxy, hrest⟩
      cases rest with
      | nil =>
        left
        exact ⟨⟨hxy, trivial⟩, ⟨x, [], y, rfl, trivial⟩⟩
      | cons z rest' =>
        rcases ih (List.cons_ne_nil z rest') hrest.2 with
          ⟨heven_z, ⟨j₁, mid, j₂, hmid_eq, heven_mid⟩⟩ |
          ⟨⟨j₁, mid₁, h1, hm1⟩, ⟨mid₂, j₂, h2, hm2⟩⟩
        · left
          simp only [List.cons_append, List.cons.injEq] at hmid_eq
          rcases hmid_eq with ⟨rfl, rfl⟩
          refine ⟨⟨hxy, heven_z⟩, ⟨x, y :: z :: mid, j₂, ?_, ⟨hrest.1, heven_mid⟩⟩⟩
          simp
        · right
          rcases List.cons.inj h1 with ⟨rfl, rfl⟩
          refine ⟨⟨x, y :: z :: rest', rfl, ⟨hrest.1, hm1⟩⟩, ⟨x :: y :: mid₂, j₂, ?_, ⟨hxy, hm2⟩⟩⟩
          rw [h2]; simp
  have hbwd_even : ∀ (l : List α),
      EvenPairs Adj l → (∃ j₁ mid j₂, l = j₁ :: mid ++ [j₂] ∧ EvenPairs Adj mid) →
      AllAdj Adj l := by
    intro l
    induction l using List.twoStepInduction with
    | nil => intro _ _; trivial
    | singleton _ => intro h; exact False.elim h
    | cons_cons x y rest ih =>
      intro ⟨hxy, hrest⟩ ⟨j₁, mid, j₂, heq, hmid⟩
      cases rest with
      | nil => exact ⟨hxy, trivial⟩
      | cons z rest' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        cases mid with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at htail
          exact absurd htail.2 (List.cons_ne_nil z rest')
        | cons m₁ mid' =>
          cases mid' with
          | nil => exact False.elim hmid
          | cons m₂ mid'' =>
            simp only [List.cons_append, List.cons.injEq] at htail
            rcases htail with ⟨rfl, rfl, htail'⟩
            exact ⟨hxy, hmid.1, ih hrest ⟨z, mid'', j₂, by simp [htail'], hmid.2⟩⟩
  have hbwd_odd : ∀ (l : List α),
      (∃ j₁ mid, l = j₁ :: mid ∧ EvenPairs Adj mid) →
      (∃ mid j₂, l = mid ++ [j₂] ∧ EvenPairs Adj mid) → AllAdj Adj l := by
    intro l
    induction l using List.twoStepInduction with
    | nil => intro ⟨_, _, h, _⟩ _; simp at h
    | singleton _ => intro _ _; trivial
    | cons_cons x y rest ih =>
      intro ⟨j₁, mid₁, h1, hm1⟩ ⟨mid₂, j₂, h2, hm2⟩
      simp only [List.cons.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      cases mid₂ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h2
        exact absurd h2.2 (List.cons_ne_nil y rest)
      | cons a mid₂' =>
        cases mid₂' with
        | nil => exact False.elim hm2
        | cons b mid₂'' =>
          simp only [List.cons_append, List.cons.injEq] at h2
          rcases h2 with ⟨rfl, rfl, hrest_eq⟩
          cases rest with
          | nil => exact False.elim hm1
          | cons z rest' =>
            exact ⟨hm2.1, hm1.1, ih ⟨z, rest', rfl, hm1.2⟩ ⟨mid₂'', j₂, hrest_eq, hm2.2⟩⟩
  refine ⟨hfwd js hne, ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hbwd_even js h1 h2
  · exact hbwd_odd js h1 h2

private theorem validRun_of_allAdj {Q A : Type*} {k : ℕ} {T : Transducer Q A k}
    (ts : List (TrStep Q A k)) (hts : ∀ t ∈ ts, T.trans t.1 t.2.1 t.2.2) :
    ∀ (js : List (Fin ts.length)) (qf : Q),
      (h : js ≠ []) →
      (ts[js.head h]).1 = T.init →
      (ts[js.getLast h]).2.2 = qf →
      AllAdj (fun j₁ j₂ : Fin ts.length => (ts[j₁]).2.2 = (ts[j₂]).1) js →
      ValidRun T T.init qf (js.map fun j => ts[j]) := by
  have hgen : ∀ (q₁ qf : Q) (js : List (Fin ts.length)) (h : js ≠ []),
      (ts[js.head h]).1 = q₁ →
      (ts[js.getLast h]).2.2 = qf →
      AllAdj (fun j₁ j₂ : Fin ts.length => (ts[j₁]).2.2 = (ts[j₂]).1) js →
      ValidRun T q₁ qf (js.map fun j => ts[j]) := by
    intro q₁ qf js
    induction js generalizing q₁ with
    | nil => intro h; exact absurd rfl h
    | cons j rest ih =>
      intro _ hinit hfin hadj
      simp only [List.head_cons] at hinit
      cases rest with
      | nil =>
        simp only [List.getLast_singleton] at hfin
        simp only [List.map_cons, List.map_nil, ValidRun]
        exact ⟨hinit.symm, hts _ (List.getElem_mem j.isLt), hfin⟩
      | cons j₂ rest' =>
        simp only [List.getLast_cons (List.cons_ne_nil j₂ rest')] at hfin
        rcases hadj with ⟨hlink, hadj'⟩
        simp only [List.map_cons, ValidRun]
        exact ⟨hinit.symm, hts _ (List.getElem_mem j.isLt),
          ih (ts[j]).2.2 (List.cons_ne_nil j₂ rest') hlink.symm hfin hadj'⟩
  intro js qf h hinit hfin hadj
  exact hgen T.init qf js h hinit hfin hadj

private theorem allAdj_of_validRun {Q A : Type*} {k : ℕ} {T : Transducer Q A k}
    (ts : List (TrStep Q A k)) :
    ∀ (js : List (Fin ts.length)) (q₁ qf : Q) (h : js ≠ []),
      ValidRun T q₁ qf (js.map fun j => ts[j]) →
      (ts[js.head h]).1 = q₁ ∧ (ts[js.getLast h]).2.2 = qf ∧
        AllAdj (fun j₁ j₂ : Fin ts.length => (ts[j₁]).2.2 = (ts[j₂]).1) js := by
  intro js
  induction js with
  | nil => intro _ _ h; exact absurd rfl h
  | cons j rest ih =>
    intro q₁ qf _ hvalid
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, ValidRun] at hvalid
      exact ⟨hvalid.1.symm, hvalid.2.2, trivial⟩
    | cons j₂ rest' =>
      simp only [List.map_cons, ValidRun] at hvalid
      rcases ih (ts[j]).2.2 qf (List.cons_ne_nil j₂ rest') hvalid.2.2 with ⟨h1, h2, hadj⟩
      simp only [List.head_cons] at h1
      exact ⟨hvalid.1.symm, h2, h1.symm, hadj⟩

/-- **Lemma `lem:transductions`** (Section 3, Step III):
Let `Sub ⊆ B` be a proper subalphabet (`∃ sep, sep ∉ Sub`) of a finite alphabet `B` with
`|B| ≥ 3`. Every `k`-ary rational transduction `R ⊆ (Sub^*)^k` is `Σ₁`-definable over
`basicConsts B` (and hence over `B`). -/
theorem sigma1_rational_transduction [Fintype B] (hcard : 3 ≤ Fintype.card B)
    (Sub : Set B) (hsep_ex : ∃ sep : B, sep ∉ Sub)
    {k : ℕ} {R : (Fin k → List B) → Prop}
    (hsub : ∀ w, R w → ∀ i, w i ∈ Subalphabet Sub)
    (hR : RationalTransduction R) :
    SigmaDefinableWith (basicConsts B) 1 R := by
  classical
  have hcard2 : 2 ≤ Fintype.card B := by omega
  have hFalse : SigmaDefinableWith (basicConsts B) 1 (fun _ : Fin k → List B => False) :=
    (SigmaDefinableWith.finset_any (S := basicConsts B) (i := 1) (∅ : Finset Unit)
      (P := fun _ _ => False) (fun _ h => False.elim (Finset.notMem_empty _ h))).of_iff
        (fun _ => by simp)
  have hAllNil : SigmaDefinableWith (basicConsts B) 1
      (fun w : Fin k → List B => ∀ i : Fin k, w i = []) := by
    have hnil_def : SigmaDefinableWith (basicConsts B) 1 (fun v : Fin 1 → List B => v 0 = []) := by
      refine (SigmaDefinableWith.var_sublist_const (S := basicConsts B) (i := 1) (0 : Fin 1)
        ⟨[], mem_basicConsts_iff.mpr (by simp)⟩).of_iff fun v => ?_
      simp
    exact (SigmaDefinableWith.finset_all (S := basicConsts B) (i := 1) Finset.univ
      (fun i _ => hnil_def.comp (k := k) ![i])).of_iff fun w => by simp
  -- Handle `Sub = ∅`: every tuple in `R` must be `(ε, ..., ε)`.
  by_cases hSubEmpty : ¬ Sub.Nonempty
  · by_cases hEx : ∃ w, R w
    · refine hAllNil.of_iff fun w => ?_
      constructor
      · intro hnil
        obtain ⟨w₀, hw₀⟩ := hEx
        have hw₀_nil : w₀ = w := by
          funext i
          rw [hnil i]
          cases hwi : w₀ i with
          | nil => rfl
          | cons c _ =>
            exfalso
            exact hSubEmpty ⟨c, mem_subalphabet_iff.mp (hsub w₀ hw₀ i) c (by simp [hwi])⟩
        rwa [← hw₀_nil]
      · intro hw i
        cases hwi : w i with
        | nil => rfl
        | cons c _ =>
          exfalso
          exact hSubEmpty ⟨c, mem_subalphabet_iff.mp (hsub w hw i) c (by simp [hwi])⟩
    · exact hFalse.of_iff fun w => ⟨False.elim, fun hw => hEx ⟨w, hw⟩⟩
  -- Now `Sub` is nonempty; choose pairwise distinct `a, b, sep` with `sep ∉ Sub ∪ {a, b}`.
  push Not at hSubEmpty
  obtain ⟨sep, hsep⟩ := hsep_ex
  have hpick : ∃ a b : B, a ≠ b ∧ a ≠ sep ∧ b ≠ sep ∧ sep ∉ Sub ∪ ({a, b} : Set B) := by
    obtain ⟨a, ha⟩ := hSubEmpty
    have has : a ≠ sep := fun h => hsep (h ▸ ha)
    by_cases htwo : ∃ b ∈ Sub, b ≠ a
    · obtain ⟨b, hb, hba⟩ := htwo
      have hbs : b ≠ sep := fun h => hsep (h ▸ hb)
      refine ⟨a, b, hba.symm, has, hbs, ?_⟩
      simp [hsep, has.symm, hbs.symm]
    · push Not at htwo
      have hlt : ({a, sep} : Finset B).card < Fintype.card B := by
        rw [Finset.card_pair has]; omega
      obtain ⟨b, _, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_not
      refine ⟨a, b, Ne.symm hb_not.1, has, hb_not.2, ?_⟩
      simp [hsep, has.symm, Ne.symm hb_not.2]
  obtain ⟨a, b, hab, has, hbs, hsep_union⟩ := hpick
  let Sub' : Set B := Sub ∪ ({a, b} : Set B)
  have hsep_ab : sep ∉ ({a, b} : Set B) := by simp [has.symm, hbs.symm]
  -- Restrict transducer transitions to labels in `Sub`.
  obtain ⟨n, T, hT⟩ := hR
  let T' : Transducer (Fin n) B k :=
    { init := T.init
      final := T.final
      trans := fun s lbl t => T.trans s lbl t ∧ ∀ i c, lbl i = some c → c ∈ Sub }
  have hT' : ∀ w, R w ↔ T'.Recognizes w := by
    intro w
    rw [hT w]
    constructor
    · intro hrec
      obtain ⟨qf, hqf, hreach⟩ := hrec
      exact ⟨qf, hqf, reach_subalphabet_labels hreach (hsub w ((hT w).mpr ⟨qf, hqf, hreach⟩))⟩
    · rintro ⟨qf, hqf, hreach⟩
      have hgen : ∀ {q₁ q₂ : Fin n} {u : Fin k → List B}, T'.Reach q₁ u q₂ → T.Reach q₁ u q₂ := by
        intro q₁ q₂ u h
        induction h with
        | refl q => exact Transducer.Reach.refl q
        | step htr _ ih => exact Transducer.Reach.step htr.1 ih
      exact ⟨qf, hqf, hgen hreach⟩
  -- Separate empty runs from nonempty runs.
  let EmptyRec : (Fin k → List B) → Prop := fun w => T'.init ∈ T'.final ∧ ∀ i, w i = []
  let NonemptyRec : (Fin k → List B) → Prop := fun w =>
    ∃ (qf : Fin n) (ρ : List (TrStep (Fin n) B k)),
      qf ∈ T'.final ∧ ρ ≠ [] ∧ ValidRun T' T'.init qf ρ ∧ ∀ i, w i = runOutput ρ i
  have hSplit : ∀ w, R w ↔ EmptyRec w ∨ NonemptyRec w := by
    intro w
    rw [hT' w]
    constructor
    · rintro ⟨qf, hqf, hreach⟩
      obtain ⟨ρ, hvalid, hout⟩ := (reach_iff_exists_validRun T' T'.init qf w).mp hreach
      cases ρ with
      | nil =>
        left
        have hinit : T'.init = qf := hvalid
        subst qf; exact ⟨hqf, hout⟩
      | cons step rest =>
        right
        exact ⟨qf, step :: rest, hqf, List.cons_ne_nil _ _, hvalid, hout⟩
    · rintro (⟨hfin, hnil⟩ | ⟨qf, ρ, hqf, _, hvalid, hout⟩)
      · exact ⟨T'.init, hfin, (reach_iff_exists_validRun T' T'.init T'.init w).mpr
          ⟨[], rfl, hnil⟩⟩
      · exact ⟨qf, hqf, (reach_iff_exists_validRun T' T'.init qf w).mpr ⟨ρ, hvalid, hout⟩⟩
  have hEmptyDef : SigmaDefinableWith (basicConsts B) 1 EmptyRec := by
    by_cases hfin : T'.init ∈ T'.final
    · exact hAllNil.of_iff fun w => ⟨fun h => ⟨hfin, h⟩, fun h => h.2⟩
    · exact hFalse.of_iff fun w => ⟨False.elim, fun h => hfin h.1⟩
  -- Enumerate all transitions of `T'` as a finite list `ts`.
  let trFinset : Finset (TrStep (Fin n) B k) :=
    Finset.univ.filter fun t => T'.trans t.1 t.2.1 t.2.2
  let ts : List (TrStep (Fin n) B k) := trFinset.toList
  have hts_mem : ∀ t, t ∈ ts ↔ T'.trans t.1 t.2.1 t.2.2 := by
    intro t; simp [ts, trFinset]
  let N := ts.length
  by_cases hN0 : N = 0
  · have hNonemptyFalse : ∀ w, ¬ NonemptyRec w := by
      rintro w ⟨qf, ρ, _, hne, hvalid, _⟩
      cases ρ with
      | nil => exact hne rfl
      | cons step rest =>
        have hmem : step ∈ ts := (hts_mem step).mpr hvalid.2.1
        have hlen : 0 < ts.length := List.length_pos_of_mem hmem
        omega
    exact hEmptyDef.of_iff fun w => by
      rw [hSplit w]; exact ⟨Or.inl, fun h => h.elim id (fun h' => False.elim (hNonemptyFalse w h'))⟩
  -- Now `N ≥ 1`; enumerate `Sub` via `Fin m ≃ SubFinset`.
  let SubFinset : Finset B := Finset.univ.filter (· ∈ Sub)
  let eSub : Fin SubFinset.card ≃ { c : B // c ∈ SubFinset } :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe SubFinset).symm)).trans
      (Fintype.equivFin { c : B // c ∈ SubFinset }).symm
  let m := SubFinset.card
  let subLet : Fin m → B := fun j => (eSub j).1
  have hsubLet_mem : ∀ j : Fin m, subLet j ∈ Sub := fun j =>
    (Finset.mem_filter.mp (eSub j).2).2
  -- Define `X` (transition codes), `Δ` (compatible pairs of transition codes), `Y` (letter codes).
  let X : Language B := { w | ∃ j : Fin N, w = tCode a b N j }
  let Adj : Fin N → Fin N → Prop := fun j₁ j₂ => (ts[j₁]).2.2 = (ts[j₂]).1
  let Δ : Language B :=
    { w | ∃ j₁ j₂ : Fin N, Adj j₁ j₂ ∧ w = tCode a b N j₁ ++ tCode a b N j₂ }
  let Y : Language B := { w | ∃ j : Fin m, w = letterCode a b m j }
  have hX_def : SigmaDefinableWith (basicConsts B) 1
      (fun v : Fin 1 → List B => v 0 ∈ KStar.kstar X) :=
    sigma1_kstar_fixed_len hsep_ab (k := N + 1) (X := X)
      (fun _ ⟨j, hj⟩ => ⟨hj ▸ tCode_mem_subalphabet a b N j, hj ▸ tCode_length a b N j⟩)
  have hΔ_def : SigmaDefinableWith (basicConsts B) 1
      (fun v : Fin 1 → List B => v 0 ∈ KStar.kstar Δ) :=
    sigma1_kstar_fixed_len hsep_ab (k := 2 * (N + 1)) (X := Δ)
      (fun _ ⟨j₁, j₂, _, hj⟩ =>
        ⟨hj ▸ append_mem_subalphabet.mpr
            ⟨tCode_mem_subalphabet a b N j₁, tCode_mem_subalphabet a b N j₂⟩,
          by rw [hj, List.length_append, tCode_length, tCode_length]; omega⟩)
  have hY_def : SigmaDefinableWith (basicConsts B) 1
      (fun v : Fin 1 → List B => v 0 ∈ KStar.kstar Y) :=
    sigma1_kstar_fixed_len hsep_ab (k := m + 3) (X := Y)
      (fun _ ⟨j, hj⟩ => ⟨hj ▸ letterCode_mem_subalphabet a b m j, hj ▸ letterCode_length a b m j⟩)
  -- Helper: `Σ₁`-definability of `c ++ L` and `L ++ c`.
  have hPrepend : ∀ (c : List B) (L : Language B),
      SigmaDefinableWith (basicConsts B) 1 (fun v : Fin 1 → List B => v 0 ∈ L) →
      SigmaDefinableWith (basicConsts B) 1 (fun v : Fin 1 → List B => ∃ u ∈ L, v 0 = c ++ u) := by
    intro c L hL
    have h := (hL.comp (k := 2) ![1]).and
      ((sigma1_prepend_const hcard2 c).comp (k := 2) ![1, 0])
    refine h.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨u, hu, heq⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        snoc_zero1_tr, snoc_last1_tr] at hu heq
      exact ⟨u, hu, heq⟩
    · rintro ⟨u, hu, heq⟩
      refine ⟨u, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        snoc_zero1_tr, snoc_last1_tr]
      exact ⟨hu, heq⟩
  have hAppend : ∀ (c : List B) (L : Language B),
      SigmaDefinableWith (basicConsts B) 1 (fun v : Fin 1 → List B => v 0 ∈ L) →
      SigmaDefinableWith (basicConsts B) 1 (fun v : Fin 1 → List B => ∃ u ∈ L, v 0 = u ++ c) := by
    intro c L hL
    have h := (hL.comp (k := 2) ![1]).and
      ((sigma1_append_const hcard2 c).comp (k := 2) ![1, 0])
    refine h.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨u, hu, heq⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        snoc_zero1_tr, snoc_last1_tr] at hu heq
      exact ⟨u, hu, heq⟩
    · rintro ⟨u, hu, heq⟩
      refine ⟨u, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        snoc_zero1_tr, snoc_last1_tr]
      exact ⟨hu, heq⟩
  -- Build `prun`: `w` encodes a valid nonempty accepting run `js` of `T'`.
  let initFin : Finset (Fin N) := Finset.univ.filter fun j => (ts[j]).1 = T'.init
  let finFin : Finset (Fin N) := Finset.univ.filter fun j => (ts[j]).2.2 ∈ T'.final
  have hStartsInit : SigmaDefinableWith (basicConsts B) 1
      (fun v : Fin 1 → List B =>
        ∃ j ∈ initFin, ∃ u ∈ KStar.kstar X, v 0 = tCode a b N j ++ u) :=
    SigmaDefinableWith.finset_any initFin fun j _ =>
      hPrepend (tCode a b N j) (KStar.kstar X) hX_def
  have hEndsFin : SigmaDefinableWith (basicConsts B) 1
      (fun v : Fin 1 → List B =>
        ∃ j ∈ finFin, ∃ u ∈ KStar.kstar X, v 0 = u ++ tCode a b N j) :=
    SigmaDefinableWith.finset_any finFin fun j _ =>
      hAppend (tCode a b N j) (KStar.kstar X) hX_def
  have hXΔ : SigmaDefinableWith (basicConsts B) 1
      (fun v : Fin 1 → List B =>
        ∃ j : Fin N, ∃ u ∈ KStar.kstar Δ, v 0 = tCode a b N j ++ u) :=
    (SigmaDefinableWith.finset_any Finset.univ fun j _ =>
      hPrepend (tCode a b N j) (KStar.kstar Δ) hΔ_def).of_iff fun v => by simp
  have hΔX : SigmaDefinableWith (basicConsts B) 1
      (fun v : Fin 1 → List B =>
        ∃ j : Fin N, ∃ u ∈ KStar.kstar Δ, v 0 = u ++ tCode a b N j) :=
    (SigmaDefinableWith.finset_any Finset.univ fun j _ =>
      hAppend (tCode a b N j) (KStar.kstar Δ) hΔ_def).of_iff fun v => by simp
  have hXΔX : SigmaDefinableWith (basicConsts B) 1
      (fun v : Fin 1 → List B =>
        ∃ j₁ : Fin N, ∃ j₂ : Fin N,
          ∃ u ∈ KStar.kstar Δ, v 0 = tCode a b N j₁ ++ u ++ tCode a b N j₂) := by
    refine (SigmaDefinableWith.finset_any Finset.univ fun j₁ _ =>
      SigmaDefinableWith.finset_any Finset.univ fun j₂ _ =>
        hAppend (tCode a b N j₂)
          ({ z | ∃ u ∈ KStar.kstar Δ, z = tCode a b N j₁ ++ u } : Language B)
          (hPrepend (tCode a b N j₁) (KStar.kstar Δ) hΔ_def)).of_iff fun v => ?_
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j₁, j₂, z, ⟨u, hu, rfl⟩, hv⟩; exact ⟨j₁, j₂, u, hu, hv⟩
    · rintro ⟨j₁, j₂, u, hu, hv⟩; exact ⟨j₁, j₂, tCode a b N j₁ ++ u, ⟨u, hu, rfl⟩, hv⟩
  let prunCond : (Fin 1 → List B) → Prop := fun v =>
    (∃ j ∈ initFin, ∃ u ∈ KStar.kstar X, v 0 = tCode a b N j ++ u) ∧
    (∃ j ∈ finFin, ∃ u ∈ KStar.kstar X, v 0 = u ++ tCode a b N j) ∧
    ((v 0 ∈ KStar.kstar Δ ∧
        ∃ j₁ j₂ : Fin N, ∃ u ∈ KStar.kstar Δ,
          v 0 = tCode a b N j₁ ++ u ++ tCode a b N j₂) ∨
      ((∃ j : Fin N, ∃ u ∈ KStar.kstar Δ, v 0 = tCode a b N j ++ u) ∧
       (∃ j : Fin N, ∃ u ∈ KStar.kstar Δ, v 0 = u ++ tCode a b N j)))
  have hprun_def : SigmaDefinableWith (basicConsts B) 1 prunCond :=
    hStartsInit.and (hEndsFin.and ((hΔ_def.and hXΔX).or (hXΔ.and hΔX)))
  -- Characterize `KStar.kstar X` and `KStar.kstar Δ` in terms of `List (Fin N)`.
  have hX_kstar : ∀ w : List B,
      w ∈ KStar.kstar X ↔ ∃ js : List (Fin N), w = (js.map (tCode a b N)).flatten := by
    intro w
    rw [Language.mem_kstar]
    constructor
    · rintro ⟨L, rfl, hL⟩
      have hex : ∃ js : List (Fin N), L = js.map (tCode a b N) := by
        induction L with
        | nil => exact ⟨[], rfl⟩
        | cons x xs ih =>
          obtain ⟨j, hj⟩ := hL x List.mem_cons_self
          obtain ⟨js, hjs⟩ := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
          exact ⟨j :: js, by simp [hj, hjs]⟩
      obtain ⟨js, rfl⟩ := hex
      exact ⟨js, rfl⟩
    · rintro ⟨js, rfl⟩
      exact ⟨js.map (tCode a b N), rfl, fun x hx => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact ⟨j, rfl⟩⟩
  have hΔ_kstar : ∀ w : List B,
      w ∈ KStar.kstar Δ ↔
        ∃ js : List (Fin N), EvenPairs Adj js ∧ w = (js.map (tCode a b N)).flatten := by
    intro w
    rw [Language.mem_kstar]
    constructor
    · rintro ⟨L, rfl, hL⟩
      induction L with
      | nil => exact ⟨[], trivial, rfl⟩
      | cons x xs ih =>
        obtain ⟨j₁, j₂, hadj, hx⟩ := hL x List.mem_cons_self
        obtain ⟨js, hev, hxs⟩ := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
        refine ⟨j₁ :: j₂ :: js, ⟨hadj, hev⟩, ?_⟩
        simp [hx, hxs, List.append_assoc]
    · rintro ⟨js, hev, rfl⟩
      induction js using List.twoStepInduction with
      | nil => exact ⟨[], rfl, fun _ h => by simp at h⟩
      | singleton _ => exact False.elim hev
      | cons_cons j₁ j₂ rest ih =>
        obtain ⟨L, hflat, hL⟩ := ih hev.2
        refine ⟨(tCode a b N j₁ ++ tCode a b N j₂) :: L, ?_, ?_⟩
        · simp [hflat, List.append_assoc]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨j₁, j₂, hev.1, rfl⟩
          · exact hL x hx'
  have htCode_flat_inj : ∀ {js₁ js₂ : List (Fin N)},
      (js₁.map (tCode a b N)).flatten = (js₂.map (tCode a b N)).flatten → js₁ = js₂ :=
    flatten_map_inj_of_const_len (tCode_length a b N) (tCode_injective hab N) (by omega)
  have hprun_iff : ∀ w : List B,
      prunCond ![w] ↔
        ∃ (js : List (Fin N)) (h : js ≠ []),
          w = (js.map (tCode a b N)).flatten ∧
          (ts[js.head h]).1 = T'.init ∧
          (ts[js.getLast h]).2.2 ∈ T'.final ∧
          AllAdj Adj js := by
    intro w
    constructor
    · rintro ⟨⟨j₀, hj₀, u₀, hu₀, hw0⟩, ⟨jf, hjf, uf, huf, hwf⟩, hcase⟩
      simp only [Matrix.cons_val_zero] at hw0 hwf hcase
      obtain ⟨js₀, rfl⟩ := (hX_kstar u₀).mp hu₀
      let js := j₀ :: js₀
      have hne : js ≠ [] := List.cons_ne_nil j₀ js₀
      have hw : w = (js.map (tCode a b N)).flatten := by simpa [js] using hw0
      obtain ⟨jsf, rfl⟩ := (hX_kstar uf).mp huf
      have hjs_last : js = jsf ++ [jf] := by
        apply htCode_flat_inj
        rw [← hw, hwf, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton]
      have hinit : (ts[js.head hne]).1 = T'.init := (Finset.mem_filter.mp hj₀).2
      have hfin : (ts[js.getLast hne]).2.2 ∈ T'.final := by
        have hgl : js.getLast hne = jf := by simp [hjs_last]
        have hjf' : (ts[jf]).2.2 ∈ T'.final := (Finset.mem_filter.mp hjf).2
        simpa [hgl] using hjf'
      have hadj : AllAdj Adj js := by
        refine (allAdj_iff_even_odd Adj js hne).mpr ?_
        rcases hcase with ⟨hΔw, j₁, j₂, u, hu, hwu⟩ | ⟨⟨j₁, u₁, hu₁, hw1⟩, ⟨j₂, u₂, hu₂, hw2⟩⟩
        · left
          obtain ⟨js_ev, hev, hjs_ev⟩ := (hΔ_kstar w).mp hΔw
          have h1 : js = js_ev := htCode_flat_inj (hw.symm.trans hjs_ev)
          obtain ⟨mid, hmid_ev, rfl⟩ := (hΔ_kstar u).mp hu
          have h2 : js = j₁ :: mid ++ [j₂] := by
            apply htCode_flat_inj
            rw [← hw, hwu]
            simp [List.append_assoc]
          exact ⟨h1 ▸ hev, ⟨j₁, mid, j₂, h2, hmid_ev⟩⟩
        · right
          obtain ⟨mid₁, hm1, rfl⟩ := (hΔ_kstar u₁).mp hu₁
          obtain ⟨mid₂, hm2, rfl⟩ := (hΔ_kstar u₂).mp hu₂
          have h1 : js = j₁ :: mid₁ := htCode_flat_inj (by simpa [← hw] using hw1)
          have h2 : js = mid₂ ++ [j₂] := htCode_flat_inj (by rw [← hw, hw2]; simp)
          exact ⟨⟨j₁, mid₁, h1, hm1⟩, ⟨mid₂, j₂, h2, hm2⟩⟩
      exact ⟨js, hne, hw, hinit, hfin, hadj⟩
    · rintro ⟨js, hne, hw, hinit, hfin, hadj⟩
      simp only [prunCond, Matrix.cons_val_zero]
      have h1 : ∃ j ∈ initFin, ∃ u ∈ KStar.kstar X, w = tCode a b N j ++ u := by
        cases js with
        | nil => exact absurd rfl hne
        | cons j₀ rest =>
          refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit⟩,
            (rest.map (tCode a b N)).flatten, (hX_kstar _).mpr ⟨rest, rfl⟩, by simpa using hw⟩
      have h2 : ∃ j ∈ finFin, ∃ u ∈ KStar.kstar X, w = u ++ tCode a b N j := by
        have hdl := List.dropLast_append_getLast hne
        refine ⟨js.getLast hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfin⟩,
          (js.dropLast.map (tCode a b N)).flatten, (hX_kstar _).mpr ⟨js.dropLast, rfl⟩, ?_⟩
        conv_lhs => rw [hw, ← hdl]
        simp [List.map_append, List.flatten_append]
      have h3 : (w ∈ KStar.kstar Δ ∧
          ∃ j₁ j₂ : Fin N, ∃ u ∈ KStar.kstar Δ,
            w = tCode a b N j₁ ++ u ++ tCode a b N j₂) ∨
        ((∃ j : Fin N, ∃ u ∈ KStar.kstar Δ, w = tCode a b N j ++ u) ∧
         (∃ j : Fin N, ∃ u ∈ KStar.kstar Δ, w = u ++ tCode a b N j)) := by
        rcases (allAdj_iff_even_odd Adj js hne).mp hadj with
          ⟨hev, ⟨j₁, mid, j₂, hjs_eq, hmid_ev⟩⟩ |
          ⟨⟨j₁, mid₁, h1', hm1⟩, ⟨mid₂, j₂, h2', hm2⟩⟩
        · left
          refine ⟨(hΔ_kstar w).mpr ⟨js, hev, hw⟩, j₁, j₂, (mid.map (tCode a b N)).flatten,
            (hΔ_kstar _).mpr ⟨mid, hmid_ev, rfl⟩, ?_⟩
          rw [hw, hjs_eq]; simp [List.append_assoc]
        · right
          refine ⟨⟨j₁, (mid₁.map (tCode a b N)).flatten, (hΔ_kstar _).mpr ⟨mid₁, hm1, rfl⟩,
              by rw [hw, h1']; simp⟩,
            ⟨j₂, (mid₂.map (tCode a b N)).flatten, (hΔ_kstar _).mpr ⟨mid₂, hm2, rfl⟩,
              by rw [hw, h2']; simp⟩⟩
      exact ⟨h1, h2, h3⟩
  -- Build `pinput i`: relates run encoding `w` to `i`-th track output `w_i`.
  let lblIdx : Fin k → Fin N → Option (Fin m) := fun i j =>
    ((ts[j]).2.1 i).bind fun c =>
      if hc : c ∈ Sub then some (eSub.symm ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩)
      else none
  have hlblIdx_spec : ∀ i j,
      optWord ((ts[j]).2.1 i) = (lblIdx i j).elim [] (fun r => [subLet r]) := by
    intro i j
    dsimp only [lblIdx]
    cases h : (ts[j]).2.1 i with
    | none => rfl
    | some c =>
      have hc : c ∈ Sub := ((hts_mem _).mp (List.getElem_mem j.isLt)).2 i c h
      simp [hc, subLet]
  let encOpt : Option (Fin m) → List B := fun o => o.elim (epsCode b m) (letterCode a b m)
  have hEncOpt_len : ∀ o, (encOpt o).length = m + 3 := by
    intro o; cases o with
    | none => simp [encOpt, epsCode]
    | some r => exact letterCode_length a b m r
  have hEncOpt_sub : ∀ o, encOpt o ∈ Subalphabet Sub' := by
    intro o; cases o with
    | none =>
      exact Subalphabet.mono (fun _ h => Or.inr (Or.inr h))
        ((mem_star_singleton_iff b _).mpr ⟨m + 3, rfl⟩)
    | some r =>
      exact Subalphabet.mono (fun _ h => Or.inr h) (letterCode_mem_subalphabet a b m r)
  have hpinput_def : ∀ i : Fin k, SigmaDefinableWith (basicConsts B) 1
      (fun v : Fin 2 → List B =>
        ∃ js : List (Fin N),
          v 0 = (js.map (tCode a b N)).flatten ∧
          v 1 = runOutput (js.map fun j => ts[j]) i) := by
    intro i
    let T₁ : Set (List B × List B) := { p | ∃ j : Fin N, p = (tCode a b N j, encOpt (lblIdx i j)) }
    let T₂ : Set (List B × List B) := { p | ∃ r : Fin m, p = (letterCode a b m r, [subLet r]) }
    have hT₁_def : SigmaDefinableWith (basicConsts B) 1
        (fun v : Fin 2 → List B => BlockwiseClosure T₁ (v 0) (v 1)) :=
      sigma1_blockwise_transduction hsep_union (k := N + 1) (ℓ := m + 3) (T := T₁)
        (fun p ⟨j, hj⟩ => by
          rw [hj]
          exact ⟨Subalphabet.mono (fun _ h => Or.inr h) (tCode_mem_subalphabet a b N j),
            tCode_length a b N j, hEncOpt_sub _, hEncOpt_len _⟩)
    have hT₂_def : SigmaDefinableWith (basicConsts B) 1
        (fun v : Fin 2 → List B => BlockwiseClosure T₂ (v 0) (v 1)) :=
      sigma1_blockwise_transduction hsep_union (k := m + 3) (ℓ := 1) (T := T₂)
        (fun p ⟨r, hr⟩ => by
          rw [hr]
          exact ⟨Subalphabet.mono (fun _ h => Or.inr h) (letterCode_mem_subalphabet a b m r),
            letterCode_length a b m r,
            (singleton_mem_subalphabet (B := Sub')).mpr (Or.inl (hsubLet_mem r)), rfl⟩)
    let hBody := (hT₁_def.comp (k := 4) ![0, 2]).and
      ((hY_def.comp (k := 4) ![3]).and
        ((SigmaDefinableWith.var_sublist (S := basicConsts B) (i := 1) (3 : Fin 4) 2).and
          (((sigma1_count_eq hcard2 a a).comp (k := 4) ![3, 2]).and
            (hT₂_def.comp (k := 4) ![3, 1]))))
    refine (hBody.exists_append (k := 2) (m := 2)).of_iff fun v => ?_
    have hY_kstar : ∀ z : List B,
        z ∈ KStar.kstar Y ↔ ∃ rs : List (Fin m), z = (rs.map (letterCode a b m)).flatten := by
      intro z
      rw [Language.mem_kstar]
      constructor
      · rintro ⟨L, rfl, hL⟩
        have hex : ∃ rs : List (Fin m), L = rs.map (letterCode a b m) := by
          induction L with
          | nil => exact ⟨[], rfl⟩
          | cons x xs ih =>
            obtain ⟨r, hr⟩ := hL x List.mem_cons_self
            obtain ⟨rs, hrs⟩ := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
            exact ⟨r :: rs, by simp [hr, hrs]⟩
        obtain ⟨rs, rfl⟩ := hex
        exact ⟨rs, rfl⟩
      · rintro ⟨rs, rfl⟩
        exact ⟨rs.map (letterCode a b m), rfl, fun x hx => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; exact ⟨r, rfl⟩⟩
    have hrun_eq : ∀ (js : List (Fin N)),
        runOutput (js.map fun j => ts[j]) i =
          (((js.map (lblIdx i)).filterMap id).map fun r => [subLet r]).flatten := by
      intro js
      induction js with
      | nil => rfl
      | cons j t ih =>
        simp only [runOutput, List.map_cons, List.flatten_cons] at ih ⊢
        rw [hlblIdx_spec i j]
        cases lblIdx i j with
        | none => simpa using ih
        | some r => simpa using ih
    constructor
    · rintro ⟨z, h1, h2, h3, h4, h5⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
        show Fin.append v z 2 = z 0 from Fin.append_right v z 0,
        show Fin.append v z 3 = z 1 from Fin.append_right v z 1] at *
      rw [blockwiseClosure_iff] at h1 h5
      obtain ⟨ps₁, hps₁, hv0, hz0⟩ := h1
      have hex_js : ∃ js : List (Fin N),
          ps₁ = js.map fun j => (tCode a b N j, encOpt (lblIdx i j)) := by
        clear hv0 hz0 h2 h3 h4 h5
        induction ps₁ with
        | nil => exact ⟨[], rfl⟩
        | cons p t ih =>
          obtain ⟨j, hj⟩ := hps₁ p List.mem_cons_self
          obtain ⟨js, hjs⟩ := ih fun q hq => hps₁ q (List.mem_cons_of_mem _ hq)
          exact ⟨j :: js, by simp [hj, hjs]⟩
      obtain ⟨js, rfl⟩ := hex_js
      simp only [List.map_map, Function.comp_def] at hv0 hz0
      obtain ⟨rs, hz1⟩ := (hY_kstar (z 1)).mp h2
      rw [hz1, hz0] at h3 h4
      have hlen_eq : rs.length = ((js.map (lblIdx i)).filterMap id).length := by
        have h4' := h4
        rw [count_a_letterCode_flatten hab m rs,
          show (List.map (fun x => encOpt (lblIdx i x)) js) =
            (js.map (lblIdx i)).map encOpt by simp [List.map_map, Function.comp_def],
          count_a_encOpt_flatten hab m] at h4'
        omega
      have hrs_eq : rs = (js.map (lblIdx i)).filterMap id := by
        apply drop_epsCode_unique hab m (js.map (lblIdx i)) rs
        · simpa [encOpt, List.map_map, Function.comp_def] using h3
        · exact hlen_eq
      obtain ⟨ps₂, hps₂, hz1', hv1⟩ := h5
      have hex_rs' : ∃ rs' : List (Fin m),
          ps₂ = rs'.map fun r => (letterCode a b m r, [subLet r]) := by
        clear hv0 hz0 hz1 hz1' hv1 h3 h4 hlen_eq hrs_eq
        induction ps₂ with
        | nil => exact ⟨[], rfl⟩
        | cons p t ih =>
          obtain ⟨r, hr⟩ := hps₂ p List.mem_cons_self
          obtain ⟨rs', hrs'⟩ := ih fun q hq => hps₂ q (List.mem_cons_of_mem _ hq)
          exact ⟨r :: rs', by simp [hr, hrs']⟩
      obtain ⟨rs', rfl⟩ := hex_rs'
      simp only [List.map_map, Function.comp_def] at hz1' hv1
      have hrs'_eq : rs = rs' :=
        flatten_map_inj_of_const_len (letterCode_length a b m) (letterCode_injective hab m)
          (by omega) (hz1.symm.trans hz1')
      refine ⟨js, hv0, ?_⟩
      rw [hv1, ← hrs'_eq, hrs_eq, hrun_eq]
    · rintro ⟨js, hv0, hv1⟩
      let os := js.map (lblIdx i)
      let rs := os.filterMap id
      let u := (os.map encOpt).flatten
      let v_mid := (rs.map (letterCode a b m)).flatten
      let z : Fin 2 → List B := ![u, v_mid]
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
        show Fin.append v z 2 = u from Fin.append_right v z 0,
        show Fin.append v z 3 = v_mid from Fin.append_right v z 1]
      have hsub_mid : v_mid.Sublist u := by
        dsimp only [v_mid, u, rs]
        clear hv0 hv1
        induction os with
        | nil => simp
        | cons o t ih =>
          cases o with
          | none =>
            simp only [List.filterMap_cons, List.map_cons, List.flatten_cons]
            exact ih.trans (List.sublist_append_right _ _)
          | some r =>
            simp only [List.filterMap_cons, List.map_cons, List.flatten_cons, encOpt,
              Option.elim_some]
            exact (List.Sublist.refl _).append ih
      refine ⟨?_, (hY_kstar v_mid).mpr ⟨rs, rfl⟩, hsub_mid, ?_, ?_⟩
      · rw [blockwiseClosure_iff]
        refine ⟨js.map fun j => (tCode a b N j, encOpt (lblIdx i j)), ?_, ?_, ?_⟩
        · intro p hp
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp; exact ⟨j, rfl⟩
        · simpa [List.map_map, Function.comp_def] using hv0
        · simp [u, os, List.map_map, Function.comp_def]
      · rw [count_a_letterCode_flatten hab m rs, count_a_encOpt_flatten hab m os]
      · rw [blockwiseClosure_iff]
        refine ⟨rs.map fun r => (letterCode a b m r, [subLet r]), ?_, ?_, ?_⟩
        · intro p hp
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp; exact ⟨r, rfl⟩
        · simp [v_mid, List.map_map, Function.comp_def]
        · rw [hv1, hrun_eq]; simp [rs, os, List.map_map, Function.comp_def]
  -- Combine `prun(w)` and `⋀_i pinput_i(w, w_i)` to define `NonemptyRec`.
  have hNonemptyDef : SigmaDefinableWith (basicConsts B) 1 NonemptyRec := by
    have hRunAll := (hprun_def.comp (k := k + 1) ![Fin.last k]).and
      (SigmaDefinableWith.finset_all Finset.univ fun i _ =>
        (hpinput_def i).comp (k := k + 1) ![Fin.last k, i.castSucc])
    refine hRunAll.exists_last.of_iff fun w => ?_
    have hsnoc_last : ∀ u : List B,
        Fin.snoc (α := fun _ => List B) w u (Fin.last k) = u := fun u =>
      Fin.snoc_last (α := fun _ => List B) u w
    have hsnoc_cast : ∀ (u : List B) (i : Fin k),
        Fin.snoc (α := fun _ => List B) w u i.castSucc = w i := fun u i =>
      Fin.snoc_castSucc (α := fun _ => List B) u w i
    constructor
    · rintro ⟨u, hprun, hpin⟩
      have hprun' : prunCond ![u] := by
        have heq : Fin.snoc (α := fun _ => List B) w u ∘ ![Fin.last k] = ![u] := by
          funext x; rw [Subsingleton.elim x 0]; simp [hsnoc_last]
        rwa [heq] at hprun
      obtain ⟨js, hne, rfl, hinit, hfin, hadj⟩ := (hprun_iff u).mp hprun'
      refine ⟨(ts[js.getLast hne]).2.2, js.map fun j => ts[j], hfin,
        by simp [hne], validRun_of_allAdj ts (fun t ht => (hts_mem t).mp ht)
          js _ hne hinit rfl hadj, fun i => ?_⟩
      have hi := hpin i (Finset.mem_univ i)
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        hsnoc_last, hsnoc_cast] at hi
      obtain ⟨js', hjs_eq, hout⟩ := hi
      have hsame : js' = js := (htCode_flat_inj hjs_eq).symm
      subst hsame; exact hout
    · rintro ⟨qf, ρ, hqf, hne, hvalid, hout⟩
      have hex_js : ∀ (q₁ q₂ : Fin n) (ρ' : List (TrStep (Fin n) B k)),
          ValidRun T' q₁ q₂ ρ' → ∃ js : List (Fin N), ρ' = js.map fun j => ts[j] := by
        intro q₁ q₂ ρ'
        induction ρ' generalizing q₁ with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons step rest ih =>
          rcases step with ⟨s, lbl, t⟩
          rintro ⟨rfl, htr, hrest⟩
          have hmem : (q₁, lbl, t) ∈ ts := (hts_mem _).mpr htr
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
          obtain ⟨js, hjs⟩ := ih t hrest
          exact ⟨⟨idx, hidx⟩ :: js, by simp [hget, hjs]⟩
      obtain ⟨js, rfl⟩ := hex_js T'.init qf ρ hvalid
      have hjs_ne : js ≠ [] := by intro h; subst h; exact hne rfl
      obtain ⟨hinit, hfin, hadj⟩ := allAdj_of_validRun ts js T'.init qf hjs_ne hvalid
      let u := (js.map (tCode a b N)).flatten
      refine ⟨u, ?_, ?_⟩
      · have heq : Fin.snoc (α := fun _ => List B) w u ∘ ![Fin.last k] = ![u] := by
          funext x; rw [Subsingleton.elim x 0]; simp [hsnoc_last]
        rw [heq]
        exact (hprun_iff u).mpr ⟨js, hjs_ne, rfl, hinit, hfin ▸ hqf, hadj⟩
      · intro i _
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          hsnoc_last, hsnoc_cast]
        exact ⟨js, rfl, hout i⟩
  exact (hEmptyDef.or hNonemptyDef).of_iff fun w => (hSplit w).symm

end StepThree

end Papers.arxiv_2210_15642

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

public import Papers.arxiv_2210_15642.Transducers

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Rational transduction closure operations (Section 3, Step V preliminaries)

This module provides binary finite-state transducers and closure theorems for rational
transductions used in Step V of Baumann–Ganardi–Thinniyam–Zetzsche:

* `transductionApply`, `transductionComp`, `IsRationalRel`, `BinTransducer`.
* `IsRationalRel.comp`: composition of binary rational transductions is rational
  (Berstel 1979).
* `IsRationalRel.invMorphismInterRegular`: inverse morphism intersected with a regular language
  is a binary rational transduction.
* `rationalTransduction_combine_pair`: synchronized product of two binary rational transductions
  with `k` track morphisms into a `(k + 2)`-ary rational transduction.
-/

public section

namespace Papers.arxiv_2210_15642

section TransducerAlgebra

/-- Application `T L = {v | ∃ u ∈ L, T u v}` of a binary relation to a language (Section 3). -/
def transductionApply {A B : Type*} (T : List A → List B → Prop) (L : Language A) : Language B :=
  { v | ∃ u ∈ L, T u v }

/-- Membership characterization for `transductionApply`. -/
theorem mem_transductionApply_iff {A B : Type*} (T : List A → List B → Prop)
    (L : Language A) (v : List B) :
    v ∈ transductionApply T L ↔ ∃ u ∈ L, T u v := Iff.rfl

/-- Composition `S ∘ T = {(u, w) | ∃ v, T u v ∧ S v w}` of binary relations (Section 3). -/
def transductionComp {A B C : Type*}
    (S : List B → List C → Prop) (T : List A → List B → Prop) : List A → List C → Prop :=
  fun u w => ∃ v, T u v ∧ S v w

/-- Unfolding lemma for `transductionComp`. -/
theorem transductionComp_iff {A B C : Type*}
    (S : List B → List C → Prop) (T : List A → List B → Prop) (u : List A) (w : List C) :
    transductionComp S T u w ↔ ∃ v, T u v ∧ S v w := Iff.rfl

/-- A binary relation `R ⊆ A^* × B^*` is a rational transduction (over the disjoint union
alphabet `A ⊕ B`). -/
def IsRationalRel {A B : Type*} (R : List A → List B → Prop) : Prop :=
  RationalTransduction (fun w : Fin 2 → List (A ⊕ B) =>
    ∃ u v, w 0 = u.map Sum.inl ∧ w 1 = v.map Sum.inr ∧ R u v)

/-- Two-sorted binary finite-state transducer over alphabets `A` and `B`. -/
@[ext]
structure BinTransducer (Q A B : Type*) where
  /-- Initial state. -/
  init : Q
  /-- Set of final states. -/
  final : Set Q
  /-- Transition relation `δ ⊆ Q × (A ∪ {ε}) × (B ∪ {ε}) × Q`. -/
  trans : Q → Option A → Option B → Q → Prop

/-- Multi-step reachability in a binary transducer `T`. -/
inductive BinTransducer.Reach {Q A B : Type*} (T : BinTransducer Q A B) :
    Q → List A → List B → Q → Prop where
  | refl (q : Q) : T.Reach q [] [] q
  | step {q₁ q₂ q₃ : Q} {oa : Option A} {ob : Option B} {u : List A} {v : List B} :
      T.trans q₁ oa ob q₂ → T.Reach q₂ u v q₃ →
      T.Reach q₁ (optWord oa ++ u) (optWord ob ++ v) q₃

/-- Transitivity of reachability in a binary transducer. -/
theorem BinTransducer.Reach.trans {Q A B : Type*} {T : BinTransducer Q A B}
    {q₁ q₂ q₃ : Q} {u₁ u₂ : List A} {v₁ v₂ : List B}
    (h₁ : T.Reach q₁ u₁ v₁ q₂) (h₂ : T.Reach q₂ u₂ v₂ q₃) :
    T.Reach q₁ (u₁ ++ u₂) (v₁ ++ v₂) q₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step htr _ ih =>
    simpa only [List.append_assoc] using BinTransducer.Reach.step htr (ih h₂)

/-- Single-step reachability in a binary transducer. -/
theorem BinTransducer.Reach.single {Q A B : Type*} {T : BinTransducer Q A B}
    {q₁ q₂ : Q} {oa : Option A} {ob : Option B} (htr : T.trans q₁ oa ob q₂) :
    T.Reach q₁ (optWord oa) (optWord ob) q₂ := by
  simpa using BinTransducer.Reach.step htr (BinTransducer.Reach.refl q₂)

/-- The binary relation recognized by a `BinTransducer`. -/
def BinTransducer.Recognizes {Q A B : Type*} (T : BinTransducer Q A B)
    (u : List A) (v : List B) : Prop :=
  ∃ qf ∈ T.final, T.Reach T.init u v qf

/-- Any `BinTransducer` with a `Finite` state space recognizes a rational relation. -/
theorem IsRationalRel.of_binTransducer {Q A B : Type*} [Finite Q]
    (T : BinTransducer Q A B) : IsRationalRel T.Recognizes := by
  let T' : Transducer Q (A ⊕ B) 2 :=
    { init := T.init
      final := T.final
      trans := fun q₁ lbl q₂ =>
        ∃ oa ob, lbl = ![oa.map Sum.inl, ob.map Sum.inr] ∧ T.trans q₁ oa ob q₂ }
  have hreach_mp : ∀ {q₁ q₂ : Q} {w : Fin 2 → List (A ⊕ B)},
      T'.Reach q₁ w q₂ →
      ∃ u v, w 0 = u.map Sum.inl ∧ w 1 = v.map Sum.inr ∧ T.Reach q₁ u v q₂ := by
    intro q₁ q₂ w h
    induction h with
    | refl q => exact ⟨[], [], rfl, rfl, BinTransducer.Reach.refl q⟩
    | @step s t r lbl w' htr _ ih =>
      obtain ⟨oa, ob, rfl, htr'⟩ := htr
      obtain ⟨u, v, hu, hv, hrec⟩ := ih
      refine ⟨optWord oa ++ u, optWord ob ++ v, ?_, ?_, BinTransducer.Reach.step htr' hrec⟩
      · cases oa <;> simp [hu]
      · cases ob <;> simp [hv]
  have hreach_mpr : ∀ {q₁ q₂ : Q} {u : List A} {v : List B},
      T.Reach q₁ u v q₂ → T'.Reach q₁ ![u.map Sum.inl, v.map Sum.inr] q₂ := by
    intro q₁ q₂ u v h
    induction h with
    | refl q =>
      have h0 : (![([] : List (A ⊕ B)), ([] : List (A ⊕ B))]) = (fun _ : Fin 2 => []) := by
        funext i; fin_cases i <;> rfl
      simpa only [List.map_nil, h0] using Transducer.Reach.refl (T := T') q
    | @step s t r oa ob u' v' htr _ ih =>
      have hstep := Transducer.Reach.step (T := T') ⟨oa, ob, rfl, htr⟩ ih
      have heq : (fun i : Fin 2 => optWord (![oa.map Sum.inl, ob.map Sum.inr] i) ++
          ![u'.map Sum.inl, v'.map Sum.inr] i) =
          ![(optWord oa ++ u').map Sum.inl, (optWord ob ++ v').map Sum.inr] := by
        funext i; fin_cases i
        · cases oa <;> simp
        · cases ob <;> simp
      rwa [heq] at hstep
  refine (RationalTransduction.of_finite T').of_iff fun w => ?_
  rw [Transducer.recognizes_iff]
  constructor
  · rintro ⟨qf, hqf, hreach⟩
    obtain ⟨u, v, hu, hv, hrec⟩ := hreach_mp hreach
    exact ⟨u, v, hu, hv, qf, hqf, hrec⟩
  · rintro ⟨u, v, hu, hv, qf, hqf, hrec⟩
    have hw : w = ![u.map Sum.inl, v.map Sum.inr] := by
      funext i; fin_cases i
      · exact hu
      · exact hv
    rw [hw]
    exact ⟨qf, hqf, hreach_mpr hrec⟩

/-- Equivalence between `IsRationalRel R` and recognition by a `BinTransducer (Fin n) A B`. -/
theorem isRationalRel_iff_binTransducer {A B : Type*} (R : List A → List B → Prop) :
    IsRationalRel R ↔
      ∃ (n : ℕ) (T : BinTransducer (Fin n) A B), ∀ u v, R u v ↔ T.Recognizes u v := by
  rw [IsRationalRel, rationalTransduction_iff]
  constructor
  · rintro ⟨n, T, hT⟩
    let TB : BinTransducer (Fin n) A B :=
      { init := T.init
        final := T.final
        trans := fun q₁ oa ob q₂ => T.trans q₁ ![oa.map Sum.inl, ob.map Sum.inr] q₂ }
    refine ⟨n, TB, fun u v => ?_⟩
    have hrec_mp : ∀ {q₁ q₂ : Fin n} {w : Fin 2 → List (A ⊕ B)},
        T.Reach q₁ w q₂ →
        ∀ {u' : List A} {v' : List B},
          w 0 = u'.map Sum.inl → w 1 = v'.map Sum.inr → TB.Reach q₁ u' v' q₂ := by
      intro q₁ q₂ w h
      induction h with
      | refl q =>
        intro u' v' hu hv
        have hu0 : u' = [] := by cases u' with | nil => rfl | cons _ _ => simp at hu
        have hv0 : v' = [] := by cases v' with | nil => rfl | cons _ _ => simp at hv
        rw [hu0, hv0]; exact BinTransducer.Reach.refl q
      | @step s t r lbl w' htr _ ih =>
        intro u' v' hu hv
        have h0 : ∃ (oa : Option A) (u'' : List A),
            lbl 0 = oa.map Sum.inl ∧ u' = optWord oa ++ u'' ∧ w' 0 = u''.map Sum.inl := by
          cases hlbl0 : lbl 0 with
          | none => exact ⟨none, u', rfl, rfl, by simpa [hlbl0] using hu⟩
          | some x =>
            cases x with
            | inl a =>
              cases u' with
              | nil => simp [hlbl0] at hu
              | cons a' u'' =>
                simp only [hlbl0, optWord_some, List.singleton_append, List.map_cons,
                  List.cons.injEq, Sum.inl.injEq] at hu
                exact ⟨some a, u'', rfl, by rw [hu.1]; rfl, hu.2⟩
            | inr b =>
              cases u' with
              | nil => simp [hlbl0] at hu
              | cons a' u'' => simp [hlbl0] at hu
        have h1 : ∃ (ob : Option B) (v'' : List B),
            lbl 1 = ob.map Sum.inr ∧ v' = optWord ob ++ v'' ∧ w' 1 = v''.map Sum.inr := by
          cases hlbl1 : lbl 1 with
          | none => exact ⟨none, v', rfl, rfl, by simpa [hlbl1] using hv⟩
          | some x =>
            cases x with
            | inl a =>
              cases v' with
              | nil => simp [hlbl1] at hv
              | cons b' v'' => simp [hlbl1] at hv
            | inr b =>
              cases v' with
              | nil => simp [hlbl1] at hv
              | cons b' v'' =>
                simp only [hlbl1, optWord_some, List.singleton_append, List.map_cons,
                  List.cons.injEq, Sum.inr.injEq] at hv
                exact ⟨some b, v'', rfl, by rw [hv.1]; rfl, hv.2⟩
        obtain ⟨oa, u'', hlbl0, rfl, hu''⟩ := h0
        obtain ⟨ob, v'', hlbl1, rfl, hv''⟩ := h1
        have hlbl_eq : lbl = ![oa.map Sum.inl, ob.map Sum.inr] := by
          funext i; fin_cases i
          · exact hlbl0
          · exact hlbl1
        rw [hlbl_eq] at htr
        exact BinTransducer.Reach.step htr (ih hu'' hv'')
    have hrec_mpr : ∀ {q₁ q₂ : Fin n} {u' : List A} {v' : List B},
        TB.Reach q₁ u' v' q₂ → T.Reach q₁ ![u'.map Sum.inl, v'.map Sum.inr] q₂ := by
      intro q₁ q₂ u' v' h
      induction h with
      | refl q =>
        have h0 : (![([] : List (A ⊕ B)), ([] : List (A ⊕ B))]) = (fun _ : Fin 2 => []) := by
          funext i; fin_cases i <;> rfl
        simpa only [List.map_nil, h0] using Transducer.Reach.refl (T := T) q
      | @step s t r oa ob u'' v'' htr _ ih =>
        have hstep := Transducer.Reach.step (T := T) htr ih
        have heq : (fun i : Fin 2 => optWord (![oa.map Sum.inl, ob.map Sum.inr] i) ++
            ![u''.map Sum.inl, v''.map Sum.inr] i) =
            ![(optWord oa ++ u'').map Sum.inl, (optWord ob ++ v'').map Sum.inr] := by
          funext i; fin_cases i
          · cases oa <;> simp
          · cases ob <;> simp
        rwa [heq] at hstep
    constructor
    · intro hRuv
      have hrec : T.Recognizes ![u.map Sum.inl, v.map Sum.inr] :=
        (hT _).mp ⟨u, v, rfl, rfl, hRuv⟩
      obtain ⟨qf, hqf, hreach⟩ := (Transducer.recognizes_iff T _).mp hrec
      exact ⟨qf, hqf, hrec_mp hreach rfl rfl⟩
    · rintro ⟨qf, hqf, hreach⟩
      have h := (hT ![u.map Sum.inl, v.map Sum.inr]).mpr
        ((Transducer.recognizes_iff T _).mpr ⟨qf, hqf, hrec_mpr hreach⟩)
      obtain ⟨u', v', hu, hv, hRuv⟩ := h
      have hu' : u = u' := List.map_injective_iff.mpr Sum.inl_injective hu
      have hv' : v = v' := List.map_injective_iff.mpr Sum.inr_injective hv
      rwa [hu', hv']
  · rintro ⟨n, T, hT⟩
    rw [← rationalTransduction_iff]
    refine RationalTransduction.of_iff (IsRationalRel.of_binTransducer T) fun w => ?_
    constructor
    · rintro ⟨u, v, hu, hv, hrec⟩; exact ⟨u, v, hu, hv, (hT u v).mpr hrec⟩
    · rintro ⟨u, v, hu, hv, hRuv⟩; exact ⟨u, v, hu, hv, (hT u v).mp hRuv⟩

/-- Equivalence preservation for `IsRationalRel`. -/
theorem IsRationalRel.of_iff {A B : Type*} {R S : List A → List B → Prop}
    (hR : IsRationalRel R) (h : ∀ u v, R u v ↔ S u v) : IsRationalRel S :=
  RationalTransduction.of_iff hR fun _ => by simp only [h]

private inductive BinReachLen {Q A B : Type*} (T : BinTransducer Q A B) :
    ℕ → Q → List A → List B → Q → Prop where
  | refl (q : Q) : BinReachLen T 0 q [] [] q
  | step {k : ℕ} {q₁ q₂ q₃ : Q} {oa : Option A} {ob : Option B} {u : List A} {v : List B} :
      T.trans q₁ oa ob q₂ → BinReachLen T k q₂ u v q₃ →
      BinReachLen T (k + 1) q₁ (optWord oa ++ u) (optWord ob ++ v) q₃

private theorem binReach_iff_len {Q A B : Type*} {T : BinTransducer Q A B}
    {q₁ q₂ : Q} {u : List A} {v : List B} :
    T.Reach q₁ u v q₂ ↔ ∃ k, BinReachLen T k q₁ u v q₂ := by
  constructor
  · intro h
    induction h with
    | refl q => exact ⟨0, BinReachLen.refl q⟩
    | step htr _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, BinReachLen.step htr hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | refl q => exact BinTransducer.Reach.refl q
    | step htr _ ih => exact BinTransducer.Reach.step htr ih

/-- Composition of two rational binary relations is rational (Section 3, citing Berstel 1979). -/
theorem IsRationalRel.comp {A B C : Type*}
    {S : List B → List C → Prop} {T : List A → List B → Prop}
    (hS : IsRationalRel S) (hT : IsRationalRel T) :
    IsRationalRel (transductionComp S T) := by
  obtain ⟨nT, MT, hMT⟩ := (isRationalRel_iff_binTransducer T).mp hT
  obtain ⟨nS, MS, hMS⟩ := (isRationalRel_iff_binTransducer S).mp hS
  let M : BinTransducer (Fin nT × Fin nS) A C :=
    { init := (MT.init, MS.init)
      final := { p | p.1 ∈ MT.final ∧ p.2 ∈ MS.final }
      trans := fun p₁ oa oc p₂ =>
        (oc = none ∧ p₂.2 = p₁.2 ∧ MT.trans p₁.1 oa none p₂.1) ∨
        (oa = none ∧ p₂.1 = p₁.1 ∧ MS.trans p₁.2 none oc p₂.2) ∨
        (∃ b : B, MT.trans p₁.1 oa (some b) p₂.1 ∧ MS.trans p₁.2 (some b) oc p₂.2) }
  have hfwd : ∀ (N : ℕ) (k₁ k₂ : ℕ), k₁ + k₂ ≤ N →
      ∀ (qT₁ qT₂ : Fin nT) (qS₁ qS₂ : Fin nS) (u : List A) (v₁ v₂ : List B) (w : List C),
        v₁ = v₂ →
        BinReachLen MT k₁ qT₁ u v₁ qT₂ → BinReachLen MS k₂ qS₁ v₂ w qS₂ →
        M.Reach (qT₁, qS₁) u w (qT₂, qS₂) := by
    intro N
    induction N with
    | zero =>
      intro k₁ k₂ hle qT₁ qT₂ qS₁ qS₂ u v₁ v₂ w _ h₁ h₂
      have hk1 : k₁ = 0 := by omega
      have hk2 : k₂ = 0 := by omega
      subst hk1; subst hk2
      cases h₁; cases h₂
      exact BinTransducer.Reach.refl _
    | succ N ih =>
      intro k₁ k₂ hle qT₁ qT₂ qS₁ qS₂ u v₁ v₂ w hv h₁ h₂
      cases h₁ with
      | refl _ =>
        cases h₂ with
        | refl _ => exact BinTransducer.Reach.refl _
        | @step k₂' _ qSmid _ ob oc v' w' htrS hrestS =>
          cases ob with
          | none =>
            have hstep : M.trans (qT₁, qS₁) none oc (qT₁, qSmid) :=
              Or.inr (Or.inl ⟨rfl, rfl, htrS⟩)
            have hrec := ih 0 k₂' (by omega) qT₁ qT₁ qSmid qS₂ [] [] v' w'
              (by simpa using hv) (BinReachLen.refl qT₁) hrestS
            simpa using BinTransducer.Reach.step hstep hrec
          | some b => simp at hv
      | @step k₁' _ qTmid _ oa ob u' v' htrT hrestT =>
        cases ob with
        | none =>
          have hstep : M.trans (qT₁, qS₁) oa none (qTmid, qS₁) :=
            Or.inl ⟨rfl, rfl, htrT⟩
          have hrec := ih k₁' k₂ (by omega) qTmid qT₂ qS₁ qS₂ u' v' v₂ w
            (by simpa using hv) hrestT h₂
          simpa using BinTransducer.Reach.step hstep hrec
        | some b =>
          cases h₂ with
          | refl _ => simp at hv
          | @step k₂' _ qSmid _ obS oc v'' w' htrS hrestS =>
            cases obS with
            | none =>
              have hstep : M.trans (qT₁, qS₁) none oc (qT₁, qSmid) :=
                Or.inr (Or.inl ⟨rfl, rfl, htrS⟩)
              have hrec := ih (k₁' + 1) k₂' (by omega) qT₁ qT₂ qSmid qS₂
                (optWord oa ++ u') (optWord (some b) ++ v') v'' w'
                (by simpa using hv) (BinReachLen.step htrT hrestT) hrestS
              simpa using BinTransducer.Reach.step hstep hrec
            | some b' =>
              simp only [optWord_some, List.singleton_append, List.cons.injEq] at hv
              rcases hv with ⟨rfl, hv'⟩
              have hstep : M.trans (qT₁, qS₁) oa oc (qTmid, qSmid) :=
                Or.inr (Or.inr ⟨b, htrT, htrS⟩)
              have hrec := ih k₁' k₂' (by omega) qTmid qT₂ qSmid qS₂ u' v' v'' w'
                hv' hrestT hrestS
              exact BinTransducer.Reach.step hstep hrec
  have hbwd : ∀ {p₁ p₂ : Fin nT × Fin nS} {u : List A} {w : List C},
      M.Reach p₁ u w p₂ →
      ∃ v : List B, MT.Reach p₁.1 u v p₂.1 ∧ MS.Reach p₁.2 v w p₂.2 := by
    intro p₁ p₂ u w h
    induction h with
    | refl p => exact ⟨[], BinTransducer.Reach.refl p.1, BinTransducer.Reach.refl p.2⟩
    | @step s t r oa oc u' w' htr _ ih =>
      obtain ⟨v', hT', hS'⟩ := ih
      rcases htr with ⟨rfl, hs2, htrT⟩ | ⟨rfl, hs1, htrS⟩ | ⟨b, htrT, htrS⟩
      · refine ⟨v', ?_, hs2 ▸ hS'⟩
        simpa using BinTransducer.Reach.step htrT hT'
      · refine ⟨v', hs1 ▸ hT', ?_⟩
        simpa using BinTransducer.Reach.step htrS hS'
      · exact ⟨b :: v', BinTransducer.Reach.step htrT hT', BinTransducer.Reach.step htrS hS'⟩
  refine (IsRationalRel.of_binTransducer M).of_iff fun u w => ?_
  constructor
  · rintro ⟨⟨qfT, qfS⟩, ⟨h1, h2⟩, hreach⟩
    obtain ⟨v, hTv, hSv⟩ := hbwd hreach
    exact ⟨v, (hMT u v).mpr ⟨qfT, h1, hTv⟩, (hMS v w).mpr ⟨qfS, h2, hSv⟩⟩
  · rintro ⟨v, hTv, hSv⟩
    obtain ⟨qfT, h1, hreachT⟩ := (hMT u v).mp hTv
    obtain ⟨qfS, h2, hreachS⟩ := (hMS v w).mp hSv
    obtain ⟨k₁, hk₁⟩ := binReach_iff_len.mp hreachT
    obtain ⟨k₂, hk₂⟩ := binReach_iff_len.mp hreachS
    exact ⟨(qfT, qfS), ⟨h1, h2⟩, hfwd (k₁ + k₂) k₁ k₂ le_rfl _ _ _ _ _ _ _ _ rfl hk₁ hk₂⟩

/-- For a finite alphabet `B`, a morphism `γ : B → List A`, and a regular language `L : Language B`,
the relation `{(γ(v), v) | v ∈ L}` is a rational binary transduction (Section 3, Step V). -/
theorem IsRationalRel.invMorphismInterRegular {A B : Type*} [Finite B]
    (γ : B → List A) {L : Language B} (hL : L.IsRegular) :
    IsRationalRel (fun u v => v ∈ L ∧ u = (v.map γ).flatten) := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨σ, _, D, rfl⟩ := hL
  let Q := σ ⊕ (σ × Σ b : B, Fin (γ b).length)
  have : Finite Q := inferInstance
  let M : BinTransducer Q A B :=
    { init := Sum.inl D.start
      final := { s | ∃ q ∈ D.accept, s = Sum.inl q }
      trans := fun s₁ oa ob s₂ =>
        (∃ q b, s₁ = Sum.inl q ∧ oa = none ∧ ob = some b ∧
          ((γ b = [] ∧ s₂ = Sum.inl (D.step q b)) ∨
           (∃ h : 0 < (γ b).length, s₂ = Sum.inr (D.step q b, ⟨b, ⟨0, h⟩⟩)))) ∨
        (∃ (q : σ) (b : B) (idx : Fin (γ b).length),
          s₁ = Sum.inr (q, ⟨b, idx⟩) ∧ oa = some ((γ b)[idx.val]) ∧ ob = none ∧
          ((idx.val + 1 = (γ b).length ∧ s₂ = Sum.inl q) ∨
           (∃ h : idx.val + 1 < (γ b).length, s₂ = Sum.inr (q, ⟨b, ⟨idx.val + 1, h⟩⟩)))) }
  have hdrop : ∀ (q : σ) (b : B) (k : ℕ) (hk : k < (γ b).length),
      M.Reach (Sum.inr (q, ⟨b, ⟨k, hk⟩⟩)) ((γ b).drop k) [] (Sum.inl q) := by
    intro q b
    suffices ∀ (rem k : ℕ) (hk : k < (γ b).length), (γ b).length - k = rem →
        M.Reach (Sum.inr (q, ⟨b, ⟨k, hk⟩⟩)) ((γ b).drop k) [] (Sum.inl q) from
      fun k hk => this ((γ b).length - k) k hk rfl
    intro rem
    induction rem with
    | zero => intro k hk h; omega
    | succ rem ih =>
      intro k hk hrem
      have hdrop_eq : (γ b).drop k = (γ b)[k] :: (γ b).drop (k + 1) :=
        List.drop_eq_getElem_cons hk
      by_cases hlast : k + 1 = (γ b).length
      · have hdrop_nil : (γ b).drop (k + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hdrop_eq, hdrop_nil]
        have htr : M.trans (Sum.inr (q, ⟨b, ⟨k, hk⟩⟩)) (some ((γ b)[k])) none (Sum.inl q) :=
          Or.inr ⟨q, b, ⟨k, hk⟩, rfl, rfl, rfl, Or.inl ⟨hlast, rfl⟩⟩
        simpa using BinTransducer.Reach.single htr
      · have hlt : k + 1 < (γ b).length := by omega
        have htr : M.trans (Sum.inr (q, ⟨b, ⟨k, hk⟩⟩)) (some ((γ b)[k])) none
            (Sum.inr (q, ⟨b, ⟨k + 1, hlt⟩⟩)) :=
          Or.inr ⟨q, b, ⟨k, hk⟩, rfl, rfl, rfl, Or.inr ⟨hlt, rfl⟩⟩
        rw [hdrop_eq]
        simpa using BinTransducer.Reach.step htr
          (ih (k + 1) hlt (by rw [Nat.sub_add_eq, hrem]; rfl))
  have hfwd : ∀ (q : σ) (v : List B),
      M.Reach (Sum.inl q) ((v.map γ).flatten) v (Sum.inl (D.evalFrom q v)) := by
    intro q v
    induction v generalizing q with
    | nil => exact BinTransducer.Reach.refl _
    | cons b v' ih =>
      simp only [List.map_cons, List.flatten_cons, DFA.evalFrom_cons]
      cases hgb : γ b with
      | nil =>
        have htr : M.trans (Sum.inl q) none (some b) (Sum.inl (D.step q b)) :=
          Or.inl ⟨q, b, rfl, rfl, rfl, Or.inl ⟨hgb, rfl⟩⟩
        simpa using BinTransducer.Reach.step htr (ih (D.step q b))
      | cons a rest =>
        have hpos : 0 < (γ b).length := by rw [hgb]; simp
        have htr : M.trans (Sum.inl q) none (some b)
            (Sum.inr (D.step q b, ⟨b, ⟨0, hpos⟩⟩)) :=
          Or.inl ⟨q, b, rfl, rfl, rfl, Or.inr ⟨hpos, rfl⟩⟩
        have h1 : M.Reach (Sum.inr (D.step q b, ⟨b, ⟨0, hpos⟩⟩)) (γ b) []
            (Sum.inl (D.step q b)) := by
          simpa using hdrop (D.step q b) b 0 hpos
        have h2 := h1.trans (ih (D.step q b))
        have h3 := BinTransducer.Reach.step htr h2
        simpa [hgb] using h3
  have hbwd : ∀ {s₁ s₂ : Q} {u : List A} {v : List B},
      M.Reach s₁ u v s₂ →
      ∀ {qf : σ}, s₂ = Sum.inl qf →
        (∀ q, s₁ = Sum.inl q → D.evalFrom q v = qf ∧ u = (v.map γ).flatten) ∧
        (∀ (q : σ) (b : B) (idx : Fin (γ b).length), s₁ = Sum.inr (q, ⟨b, idx⟩) →
          D.evalFrom q v = qf ∧ u = (γ b).drop idx.val ++ (v.map γ).flatten) := by
    intro s₁ s₂ u v h
    induction h with
    | refl s =>
      intro qf hs
      refine ⟨fun q hq => ?_, fun q b idx hq => ?_⟩
      · cases hs.symm.trans hq; exact ⟨rfl, rfl⟩
      · cases hs.symm.trans hq
    | @step s t r oa ob u' v' htr _ ih =>
      intro qf hr
      obtain ⟨ih_inl, ih_inr⟩ := ih hr
      refine ⟨fun q hs => ?_, fun q b idx hs => ?_⟩
      · rcases htr with ⟨q', b, hs', rfl, rfl, hbranch⟩ | ⟨_, _, _, hs', _, _, _⟩
        · cases hs.symm.trans hs'
          rcases hbranch with ⟨hgb, rfl⟩ | ⟨hpos, rfl⟩
          · obtain ⟨heval, hu⟩ := ih_inl (D.step q b) rfl
            exact ⟨by simpa [DFA.evalFrom_cons] using heval, by simp [hgb, hu]⟩
          · obtain ⟨heval, hu⟩ := ih_inr (D.step q b) b ⟨0, hpos⟩ rfl
            exact ⟨by simpa [DFA.evalFrom_cons] using heval, by simpa using hu⟩
        · cases hs.symm.trans hs'
      · rcases htr with ⟨_, _, hs', _, _, _⟩ | ⟨q', b', idx', hs', rfl, rfl, hbranch⟩
        · cases hs.symm.trans hs'
        · have hpair := Sum.inr.inj (hs.symm.trans hs')
          rcases Prod.mk.inj hpair with ⟨rfl, hsig⟩
          cases hsig
          rcases hbranch with ⟨hlast, rfl⟩ | ⟨hlt, rfl⟩
          · obtain ⟨heval, hu⟩ := ih_inl q rfl
            have hdrop_eq : (γ b).drop idx.val = [(γ b)[idx.val]] := by
              rw [List.drop_eq_getElem_cons idx.isLt, List.drop_eq_nil_iff.mpr (by omega)]
            exact ⟨heval, by simpa [hdrop_eq] using hu⟩
          · obtain ⟨heval, hu⟩ := ih_inr q b ⟨idx.val + 1, hlt⟩ rfl
            refine ⟨heval, ?_⟩
            rw [List.drop_eq_getElem_cons idx.isLt, List.cons_append]
            simpa using hu
  refine (IsRationalRel.of_binTransducer M).of_iff fun u v => ?_
  constructor
  · rintro ⟨s, ⟨qf, hqf, rfl⟩, hreach⟩
    obtain ⟨heval, hu⟩ := (hbwd hreach rfl).1 D.start rfl
    exact ⟨by simpa [DFA.mem_accepts, DFA.eval, heval] using hqf, hu⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨Sum.inl (D.eval v), ⟨D.eval v, hv, rfl⟩, hfwd D.start v⟩

/-- Combine two binary rational relations `T₁, T₂ ⊆ A^* × C^*` and `k` morphisms
`f : Fin k → C → List A` into a single `(k + 2)`-ary rational transduction over `A`
(Section 3, Lemma `re-transducer`). -/
theorem rationalTransduction_combine_pair {A C : Type*} [Finite C] {k : ℕ}
    {T₁ T₂ : List A → List C → Prop}
    (hT₁ : IsRationalRel T₁) (hT₂ : IsRationalRel T₂) (f : Fin k → C → List A) :
    RationalTransduction (fun w : Fin (k + 2) → List A =>
      ∃ c : List C,
        T₁ (w ⟨k, by omega⟩) c ∧
        T₂ (w ⟨k + 1, by omega⟩) c ∧
        ∀ i : Fin k, w i.castSucc.castSucc = (c.map (f i)).flatten) := by
  classical
  have := Fintype.ofFinite C
  obtain ⟨n₁, M₁, hM₁⟩ := (isRationalRel_iff_binTransducer T₁).mp hT₁
  obtain ⟨n₂, M₂, hM₂⟩ := (isRationalRel_iff_binTransducer T₂).mp hT₂
  let maxLen : C → ℕ := fun c =>
    (Finset.univ.image fun i : Fin k => (f i c).length).sup id
  have hmaxLen : ∀ (c : C) (i : Fin k), (f i c).length ≤ maxLen c := fun c i =>
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let Q := (Fin n₁ × Fin n₂) ⊕ (Fin n₁ × Fin n₂ × Σ c : C, Fin (maxLen c))
  have : Finite Q := inferInstance
  let padLbl : (Fin k → Option A) → Option A → Option A → (Fin (k + 2) → Option A) :=
    fun lf ou ov j =>
      if hj : j.val < k then lf ⟨j.val, hj⟩
      else if j.val = k then ou
      else ov
  let emitLbl : ∀ (c : C), Fin (maxLen c) → (Fin (k + 2) → Option A) :=
    fun c idx => padLbl (fun i => (f i c)[idx.val]?) none none
  let M : Transducer Q A (k + 2) :=
    { init := Sum.inl (M₁.init, M₂.init)
      final := { s | ∃ q₁ q₂, q₁ ∈ M₁.final ∧ q₂ ∈ M₂.final ∧ s = Sum.inl (q₁, q₂) }
      trans := fun s₁ lbl s₂ =>
        (∃ q₁ q₁' q₂ oa, s₁ = Sum.inl (q₁, q₂) ∧ s₂ = Sum.inl (q₁', q₂) ∧
          lbl = padLbl (fun _ => none) oa none ∧ M₁.trans q₁ oa none q₁') ∨
        (∃ q₁ q₂ q₂' ob, s₁ = Sum.inl (q₁, q₂) ∧ s₂ = Sum.inl (q₁, q₂') ∧
          lbl = padLbl (fun _ => none) none ob ∧ M₂.trans q₂ ob none q₂') ∨
        (∃ q₁ q₁' q₂ q₂' oa ob c, s₁ = Sum.inl (q₁, q₂) ∧
          lbl = padLbl (fun _ => none) oa ob ∧
          M₁.trans q₁ oa (some c) q₁' ∧ M₂.trans q₂ ob (some c) q₂' ∧
          ((maxLen c = 0 ∧ s₂ = Sum.inl (q₁', q₂')) ∨
           (∃ h : 0 < maxLen c, s₂ = Sum.inr (q₁', q₂', ⟨c, ⟨0, h⟩⟩)))) ∨
        (∃ (q₁ : Fin n₁) (q₂ : Fin n₂) (c : C) (idx : Fin (maxLen c)),
          s₁ = Sum.inr (q₁, q₂, ⟨c, idx⟩) ∧
          lbl = emitLbl c idx ∧
          ((idx.val + 1 = maxLen c ∧ s₂ = Sum.inl (q₁, q₂)) ∨
           (∃ h : idx.val + 1 < maxLen c, s₂ = Sum.inr (q₁, q₂, ⟨c, ⟨idx.val + 1, h⟩⟩)))) }
  have hpad_cast : ∀ (lf : Fin k → Option A) (ou ov : Option A) (i : Fin k),
      padLbl lf ou ov i.castSucc.castSucc = lf i := by
    intro lf ou ov i; simp [padLbl, i.isLt]
  have hpad_k : ∀ (lf : Fin k → Option A) (ou ov : Option A),
      padLbl lf ou ov ⟨k, by omega⟩ = ou := by
    intro lf ou ov; simp [padLbl]
  have hpad_k1 : ∀ (lf : Fin k → Option A) (ou ov : Option A),
      padLbl lf ou ov ⟨k + 1, by omega⟩ = ov := by
    intro lf ou ov; simp [padLbl]
  have hemit : ∀ (q₁ : Fin n₁) (q₂ : Fin n₂) (c : C) (idx : ℕ) (hidx : idx < maxLen c),
      M.Reach (Sum.inr (q₁, q₂, ⟨c, ⟨idx, hidx⟩⟩))
        (fun j => if hj : j.val < k then (f ⟨j.val, hj⟩ c).drop idx else [])
        (Sum.inl (q₁, q₂)) := by
    intro q₁ q₂ c
    suffices ∀ (rem idx : ℕ) (hidx : idx < maxLen c), maxLen c - idx = rem →
        M.Reach (Sum.inr (q₁, q₂, ⟨c, ⟨idx, hidx⟩⟩))
          (fun j => if hj : j.val < k then (f ⟨j.val, hj⟩ c).drop idx else [])
          (Sum.inl (q₁, q₂)) from
      fun idx hidx => this (maxLen c - idx) idx hidx rfl
    intro rem
    induction rem with
    | zero => intro idx hidx h; omega
    | succ rem ih =>
      intro idx hidx hrem
      have hdrop_step : ∀ (i : Fin k),
          optWord ((f i c)[idx]?) ++ (f i c).drop (idx + 1) = (f i c).drop idx := by
        intro i
        by_cases hi : idx < (f i c).length
        · rw [List.getElem?_eq_getElem hi, optWord_some, List.singleton_append,
            ← List.drop_eq_getElem_cons hi]
        · rw [List.getElem?_eq_none (by omega), optWord_none, List.nil_append,
            List.drop_eq_nil_iff.mpr (by omega), List.drop_eq_nil_iff.mpr (by omega)]
      by_cases hlast : idx + 1 = maxLen c
      · have htr : M.trans (Sum.inr (q₁, q₂, ⟨c, ⟨idx, hidx⟩⟩))
            (emitLbl c ⟨idx, hidx⟩) (Sum.inl (q₁, q₂)) :=
          Or.inr (Or.inr (Or.inr ⟨q₁, q₂, c, ⟨idx, hidx⟩, rfl, rfl, Or.inl ⟨hlast, rfl⟩⟩))
        have hstep := Transducer.Reach.single htr
        have heq : (fun j : Fin (k + 2) => optWord (emitLbl c ⟨idx, hidx⟩ j)) =
            (fun j : Fin (k + 2) => if hj : j.val < k then (f ⟨j.val, hj⟩ c).drop idx else []) := by
          funext j
          by_cases hj : j.val < k
          · simp only [emitLbl, padLbl, hj, ↓reduceDIte]
            have hle : (f ⟨j.val, hj⟩ c).length ≤ idx + 1 := by
              have := hmaxLen c ⟨j.val, hj⟩; omega
            have hdnil : (f ⟨j.val, hj⟩ c).drop (idx + 1) = [] := List.drop_eq_nil_iff.mpr hle
            rw [← hdrop_step ⟨j.val, hj⟩, hdnil, List.append_nil]
          · simp only [emitLbl, padLbl, hj, ↓reduceDIte]
            split <;> rfl
        rwa [heq] at hstep
      · have hlt : idx + 1 < maxLen c := by omega
        have htr : M.trans (Sum.inr (q₁, q₂, ⟨c, ⟨idx, hidx⟩⟩))
            (emitLbl c ⟨idx, hidx⟩) (Sum.inr (q₁, q₂, ⟨c, ⟨idx + 1, hlt⟩⟩)) :=
          Or.inr (Or.inr (Or.inr ⟨q₁, q₂, c, ⟨idx, hidx⟩, rfl, rfl, Or.inr ⟨hlt, rfl⟩⟩))
        have hstep := Transducer.Reach.step htr (ih (idx + 1) hlt (by omega))
        have heq : (fun j : Fin (k + 2) => optWord (emitLbl c ⟨idx, hidx⟩ j) ++
            if hj : j.val < k then (f ⟨j.val, hj⟩ c).drop (idx + 1) else []) =
            (fun j : Fin (k + 2) => if hj : j.val < k then (f ⟨j.val, hj⟩ c).drop idx else []) := by
          funext j
          by_cases hj : j.val < k
          · simp only [emitLbl, padLbl, hj, ↓reduceDIte, hdrop_step]
          · simp only [emitLbl, padLbl, hj, ↓reduceDIte]
            split <;> rfl
        rwa [heq] at hstep
  have hfwd : ∀ (N : ℕ) (k₁ k₂ : ℕ), k₁ + k₂ ≤ N →
      ∀ (q₁ q₁' : Fin n₁) (q₂ q₂' : Fin n₂) (u v : List A) (c₁ c₂ : List C),
        c₁ = c₂ →
        BinReachLen M₁ k₁ q₁ u c₁ q₁' → BinReachLen M₂ k₂ q₂ v c₂ q₂' →
        M.Reach (Sum.inl (q₁, q₂))
          (fun j => if hj : j.val < k then (c₁.map (f ⟨j.val, hj⟩)).flatten
                    else if j.val = k then u else v)
          (Sum.inl (q₁', q₂')) := by
    intro N
    induction N with
    | zero =>
      intro k₁ k₂ hle q₁ q₁' q₂ q₂' u v c₁ c₂ _ h₁ h₂
      have hk1 : k₁ = 0 := by omega
      have hk2 : k₂ = 0 := by omega
      subst hk1; subst hk2
      cases h₁; cases h₂
      have hnil : (fun j : Fin (k + 2) =>
          if hj : j.val < k then (([] : List C).map (f ⟨j.val, hj⟩)).flatten
          else if j.val = k then ([] : List A) else []) = (fun _ => []) := by
        funext j; split <;> [simp; split <;> rfl]
      rw [hnil]; exact Transducer.Reach.refl _
    | succ N ih =>
      intro k₁ k₂ hle q₁ q₁' q₂ q₂' u v c₁ c₂ hc h₁ h₂
      cases h₁ with
      | refl _ =>
        cases h₂ with
        | refl _ =>
          have hnil : (fun j : Fin (k + 2) =>
              if hj : j.val < k then (([] : List C).map (f ⟨j.val, hj⟩)).flatten
              else if j.val = k then ([] : List A) else []) = (fun _ => []) := by
            funext j; split <;> [simp; split <;> rfl]
          rw [hnil]; exact Transducer.Reach.refl _
        | @step k₂' _ q₂m _ ob oc v' c' htr₂ hrest₂ =>
          cases oc with
          | none =>
            have htr : M.trans (Sum.inl (q₁, q₂)) (padLbl (fun _ => none) none ob)
                (Sum.inl (q₁, q₂m)) :=
              Or.inr (Or.inl ⟨q₁, q₂, q₂m, ob, rfl, rfl, rfl, htr₂⟩)
            have hrec := ih 0 k₂' (by omega) q₁ q₁ q₂m q₂' [] v' [] c'
              (by simpa using hc) (BinReachLen.refl q₁) hrest₂
            have hstep := Transducer.Reach.step htr hrec
            have heq : (fun j : Fin (k + 2) => optWord (padLbl (fun _ => none) none ob j) ++
                (if hj : j.val < k then (([] : List C).map (f ⟨j.val, hj⟩)).flatten
                 else if j.val = k then [] else v')) =
                (fun j : Fin (k + 2) =>
                  if hj : j.val < k then (([] : List C).map (f ⟨j.val, hj⟩)).flatten
                  else if j.val = k then [] else optWord ob ++ v') := by
              funext j
              by_cases hj : j.val < k
              · simp [padLbl, hj]
              · by_cases hjk : j.val = k <;> simp [padLbl, hj, hjk]
            rwa [heq] at hstep
          | some c₀ => simp at hc
      | @step k₁' _ q₁m _ oa oc u' c' htr₁ hrest₁ =>
        cases oc with
        | none =>
          have htr : M.trans (Sum.inl (q₁, q₂)) (padLbl (fun _ => none) oa none)
              (Sum.inl (q₁m, q₂)) :=
            Or.inl ⟨q₁, q₁m, q₂, oa, rfl, rfl, rfl, htr₁⟩
          have hrec := ih k₁' k₂ (by omega) q₁m q₁' q₂ q₂' u' v c' c₂
            (by simpa using hc) hrest₁ h₂
          have hstep := Transducer.Reach.step htr hrec
          have heq : (fun j : Fin (k + 2) => optWord (padLbl (fun _ => none) oa none j) ++
              (if hj : j.val < k then (c'.map (f ⟨j.val, hj⟩)).flatten
               else if j.val = k then u' else v)) =
              (fun j : Fin (k + 2) => if hj : j.val < k then (c'.map (f ⟨j.val, hj⟩)).flatten
               else if j.val = k then optWord oa ++ u' else v) := by
            funext j
            by_cases hj : j.val < k
            · simp [padLbl, hj]
            · by_cases hjk : j.val = k <;> simp [padLbl, hj, hjk]
          simpa only [optWord_none, List.nil_append, heq] using hstep
        | some c₀ =>
          cases h₂ with
          | refl _ => simp at hc
          | @step k₂' _ q₂m _ ob oc₂ v' c'' htr₂ hrest₂ =>
            cases oc₂ with
            | none =>
              have htr : M.trans (Sum.inl (q₁, q₂)) (padLbl (fun _ => none) none ob)
                  (Sum.inl (q₁, q₂m)) :=
                Or.inr (Or.inl ⟨q₁, q₂, q₂m, ob, rfl, rfl, rfl, htr₂⟩)
              have hrec := ih (k₁' + 1) k₂' (by omega) q₁ q₁' q₂m q₂'
                (optWord oa ++ u') v' (optWord (some c₀) ++ c') c''
                (by simpa using hc) (BinReachLen.step htr₁ hrest₁) hrest₂
              have hstep := Transducer.Reach.step htr hrec
              have heq : (fun j : Fin (k + 2) => optWord (padLbl (fun _ => none) none ob j) ++
                  (if hj : j.val < k then ((optWord (some c₀) ++ c').map (f ⟨j.val, hj⟩)).flatten
                   else if j.val = k then optWord oa ++ u' else v')) =
                  (fun j : Fin (k + 2) =>
                    if hj : j.val < k then ((optWord (some c₀) ++ c').map (f ⟨j.val, hj⟩)).flatten
                    else if j.val = k then optWord oa ++ u' else optWord ob ++ v') := by
                funext j
                by_cases hj : j.val < k
                · simp [padLbl, hj]
                · by_cases hjk : j.val = k <;> simp [padLbl, hj, hjk]
              rwa [heq] at hstep
            | some c₀' =>
              simp only [optWord_some, List.singleton_append, List.cons.injEq] at hc
              rcases hc with ⟨rfl, hc'⟩
              have hrec := ih k₁' k₂' (by omega) q₁m q₁' q₂m q₂' u' v' c' c'' hc' hrest₁ hrest₂
              by_cases hml : maxLen c₀ = 0
              · have htr : M.trans (Sum.inl (q₁, q₂)) (padLbl (fun _ => none) oa ob)
                    (Sum.inl (q₁m, q₂m)) :=
                  Or.inr (Or.inr (Or.inl ⟨q₁, q₁m, q₂, q₂m, oa, ob, c₀, rfl, rfl, htr₁, htr₂,
                    Or.inl ⟨hml, rfl⟩⟩))
                have hstep := Transducer.Reach.step htr hrec
                have heq : (fun j : Fin (k + 2) => optWord (padLbl (fun _ => none) oa ob j) ++
                    (if hj : j.val < k then (c'.map (f ⟨j.val, hj⟩)).flatten
                     else if j.val = k then u' else v')) =
                    (fun j : Fin (k + 2) =>
                      if hj : j.val < k then ((optWord (some c₀) ++ c').map (f ⟨j.val, hj⟩)).flatten
                      else if j.val = k then optWord oa ++ u' else optWord ob ++ v') := by
                  funext j
                  by_cases hj : j.val < k
                  · have hf0 : f ⟨j.val, hj⟩ c₀ = [] :=
                      List.eq_nil_of_length_eq_zero (by have := hmaxLen c₀ ⟨j.val, hj⟩; omega)
                    simp [padLbl, hj, hf0]
                  · by_cases hjk : j.val = k <;> simp [padLbl, hj, hjk]
                rwa [heq] at hstep
              · have hpos : 0 < maxLen c₀ := Nat.pos_of_ne_zero hml
                have htr : M.trans (Sum.inl (q₁, q₂)) (padLbl (fun _ => none) oa ob)
                    (Sum.inr (q₁m, q₂m, ⟨c₀, ⟨0, hpos⟩⟩)) :=
                  Or.inr (Or.inr (Or.inl ⟨q₁, q₁m, q₂, q₂m, oa, ob, c₀, rfl, rfl, htr₁, htr₂,
                    Or.inr ⟨hpos, rfl⟩⟩))
                have h1 := (hemit q₁m q₂m c₀ 0 hpos).trans hrec
                have hstep := Transducer.Reach.step htr h1
                have heq : (fun j : Fin (k + 2) => optWord (padLbl (fun _ => none) oa ob j) ++
                    ((if hj : j.val < k then (f ⟨j.val, hj⟩ c₀).drop 0 else []) ++
                     (if hj : j.val < k then (c'.map (f ⟨j.val, hj⟩)).flatten
                      else if j.val = k then u' else v'))) =
                    (fun j : Fin (k + 2) =>
                      if hj : j.val < k then ((optWord (some c₀) ++ c').map (f ⟨j.val, hj⟩)).flatten
                      else if j.val = k then optWord oa ++ u' else optWord ob ++ v') := by
                  funext j
                  by_cases hj : j.val < k
                  · simp [padLbl, hj]
                  · by_cases hjk : j.val = k <;> simp [padLbl, hj, hjk]
                rwa [heq] at hstep
  have hbwd : ∀ {s₁ s₂ : Q} {w : Fin (k + 2) → List A},
      M.Reach s₁ w s₂ →
      ∀ {qf₁ : Fin n₁} {qf₂ : Fin n₂}, s₂ = Sum.inl (qf₁, qf₂) →
        (∀ q₁ q₂, s₁ = Sum.inl (q₁, q₂) →
          ∃ c : List C, M₁.Reach q₁ (w ⟨k, by omega⟩) c qf₁ ∧
            M₂.Reach q₂ (w ⟨k + 1, by omega⟩) c qf₂ ∧
            ∀ i : Fin k, w i.castSucc.castSucc = (c.map (f i)).flatten) ∧
        (∀ (q₁ : Fin n₁) (q₂ : Fin n₂) (c₀ : C) (idx : Fin (maxLen c₀)),
          s₁ = Sum.inr (q₁, q₂, ⟨c₀, idx⟩) →
          ∃ c : List C, M₁.Reach q₁ (w ⟨k, by omega⟩) c qf₁ ∧
            M₂.Reach q₂ (w ⟨k + 1, by omega⟩) c qf₂ ∧
            ∀ i : Fin k, w i.castSucc.castSucc =
              (f i c₀).drop idx.val ++ (c.map (f i)).flatten) := by
    intro s₁ s₂ w h
    induction h with
    | refl s =>
      intro qf₁ qf₂ hs
      refine ⟨fun q₁ q₂ hq => ?_, fun q₁ q₂ c₀ idx hq => ?_⟩
      · rcases Prod.mk.inj (Sum.inl.inj (hs.symm.trans hq)) with ⟨rfl, rfl⟩
        exact ⟨[], BinTransducer.Reach.refl _, BinTransducer.Reach.refl _, fun _ => rfl⟩
      · cases hs.symm.trans hq
    | @step s t r lbl w' htr _ ih =>
      intro qf₁ qf₂ hr
      obtain ⟨ih_inl, ih_inr⟩ := ih hr
      refine ⟨fun q₁ q₂ hs => ?_, fun q₁ q₂ c₀ idx hs => ?_⟩
      · rcases htr with
          ⟨a₁, a₁', a₂, oa, hs', rfl, rfl, htr₁⟩ |
          ⟨a₁, a₂, a₂', ob, hs', rfl, rfl, htr₂⟩ |
          ⟨a₁, a₁', a₂, a₂', oa, ob, c₀, hs', rfl, htr₁, htr₂, hbr⟩ |
          ⟨_, _, _, _, hs', _, _⟩
        · rcases Prod.mk.inj (Sum.inl.inj (hs.symm.trans hs')) with ⟨rfl, rfl⟩
          obtain ⟨c, h1, h2, hf⟩ := ih_inl a₁' q₂ rfl
          refine ⟨c, ?_, ?_, fun i => ?_⟩
          · simp only [hpad_k]; simpa using BinTransducer.Reach.step htr₁ h1
          · simp only [hpad_k1]; simpa using h2
          · simp only [hpad_cast]; simpa using hf i
        · rcases Prod.mk.inj (Sum.inl.inj (hs.symm.trans hs')) with ⟨rfl, rfl⟩
          obtain ⟨c, h1, h2, hf⟩ := ih_inl q₁ a₂' rfl
          refine ⟨c, ?_, ?_, fun i => ?_⟩
          · simp only [hpad_k]; simpa using h1
          · simp only [hpad_k1]; simpa using BinTransducer.Reach.step htr₂ h2
          · simp only [hpad_cast]; simpa using hf i
        · rcases Prod.mk.inj (Sum.inl.inj (hs.symm.trans hs')) with ⟨rfl, rfl⟩
          rcases hbr with ⟨hml, rfl⟩ | ⟨hpos, rfl⟩
          · obtain ⟨c, h1, h2, hf⟩ := ih_inl a₁' a₂' rfl
            refine ⟨c₀ :: c, ?_, ?_, fun i => ?_⟩
            · simp only [hpad_k]; exact BinTransducer.Reach.step htr₁ h1
            · simp only [hpad_k1]; exact BinTransducer.Reach.step htr₂ h2
            · simp only [hpad_cast, optWord_none, List.nil_append, hf i]
              have hf0 : f i c₀ = [] :=
                List.eq_nil_of_length_eq_zero (by have := hmaxLen c₀ i; omega)
              simp [hf0]
          · obtain ⟨c, h1, h2, hf⟩ := ih_inr a₁' a₂' c₀ ⟨0, hpos⟩ rfl
            refine ⟨c₀ :: c, ?_, ?_, fun i => ?_⟩
            · simp only [hpad_k]; exact BinTransducer.Reach.step htr₁ h1
            · simp only [hpad_k1]; exact BinTransducer.Reach.step htr₂ h2
            · simp only [hpad_cast, optWord_none, List.nil_append, hf i]; simp
        · cases hs.symm.trans hs'
      · rcases htr with
          ⟨_, _, _, _, hs', _, _, _⟩ |
          ⟨_, _, _, _, hs', _, _, _⟩ |
          ⟨_, _, _, _, _, _, _, hs', _, _, _, _⟩ |
          ⟨a₁, a₂, c', idx', hs', rfl, hbr⟩
        · cases hs.symm.trans hs'
        · cases hs.symm.trans hs'
        · cases hs.symm.trans hs'
        · have hp := Sum.inr.inj (hs.symm.trans hs')
          rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
          rcases Prod.mk.inj hp2 with ⟨rfl, hsig⟩
          cases hsig
          have hdrop_step : ∀ (i : Fin k),
              optWord ((f i c₀)[idx.val]?) ++ (f i c₀).drop (idx.val + 1) =
                (f i c₀).drop idx.val := by
            intro i
            by_cases hi : idx.val < (f i c₀).length
            · rw [List.getElem?_eq_getElem hi, optWord_some, List.singleton_append,
                ← List.drop_eq_getElem_cons hi]
            · rw [List.getElem?_eq_none (by omega), optWord_none, List.nil_append,
                List.drop_eq_nil_iff.mpr (by omega), List.drop_eq_nil_iff.mpr (by omega)]
          rcases hbr with ⟨hlast, rfl⟩ | ⟨hlt, rfl⟩
          · obtain ⟨c, h1, h2, hf⟩ := ih_inl q₁ q₂ rfl
            refine ⟨c, ?_, ?_, fun i => ?_⟩
            · simp only [emitLbl, hpad_k, optWord_none, List.nil_append]; exact h1
            · simp only [emitLbl, hpad_k1, optWord_none, List.nil_append]; exact h2
            · simp only [emitLbl, hpad_cast, hf i]
              have hle : (f i c₀).length ≤ idx.val + 1 := by have := hmaxLen c₀ i; omega
              have hdnil : (f i c₀).drop (idx.val + 1) = [] := List.drop_eq_nil_iff.mpr hle
              rw [← hdrop_step i, hdnil, List.append_nil]
          · obtain ⟨c, h1, h2, hf⟩ := ih_inr q₁ q₂ c₀ ⟨idx.val + 1, hlt⟩ rfl
            refine ⟨c, ?_, ?_, fun i => ?_⟩
            · simp only [emitLbl, hpad_k, optWord_none, List.nil_append]; exact h1
            · simp only [emitLbl, hpad_k1, optWord_none, List.nil_append]; exact h2
            · simp only [emitLbl, hpad_cast, hf i, ← List.append_assoc, hdrop_step i]
  refine (RationalTransduction.of_finite M).of_iff fun w => ?_
  rw [Transducer.recognizes_iff]
  constructor
  · rintro ⟨s, ⟨qf₁, qf₂, hqf₁, hqf₂, rfl⟩, hreach⟩
    obtain ⟨c, h1, h2, hf⟩ := (hbwd hreach rfl).1 M₁.init M₂.init rfl
    exact ⟨c, (hM₁ _ _).mpr ⟨qf₁, hqf₁, h1⟩, (hM₂ _ _).mpr ⟨qf₂, hqf₂, h2⟩, hf⟩
  · rintro ⟨c, h1, h2, hf⟩
    obtain ⟨qf₁, hqf₁, hr₁⟩ := (hM₁ _ _).mp h1
    obtain ⟨qf₂, hqf₂, hr₂⟩ := (hM₂ _ _).mp h2
    obtain ⟨k₁, hk₁⟩ := binReach_iff_len.mp hr₁
    obtain ⟨k₂, hk₂⟩ := binReach_iff_len.mp hr₂
    have hreach := hfwd (k₁ + k₂) k₁ k₂ le_rfl M₁.init qf₁ M₂.init qf₂
      (w ⟨k, by omega⟩) (w ⟨k + 1, by omega⟩) c c rfl hk₁ hk₂
    have hw : (fun j : Fin (k + 2) =>
        if hj : j.val < k then (c.map (f ⟨j.val, hj⟩)).flatten
        else if j.val = k then w ⟨k, by omega⟩ else w ⟨k + 1, by omega⟩) = w := by
      funext j
      split_ifs with hj hjk
      · exact (hf ⟨j.val, hj⟩).symm
      · exact congrArg w (Fin.ext hjk.symm)
      · exact congrArg w (Fin.ext (show k + 1 = j.val by have := j.isLt; omega))
    rw [hw] at hreach
    exact ⟨Sum.inl (qf₁, qf₂), ⟨qf₁, qf₂, hqf₁, hqf₂, rfl⟩, hreach⟩

end TransducerAlgebra

end Papers.arxiv_2210_15642

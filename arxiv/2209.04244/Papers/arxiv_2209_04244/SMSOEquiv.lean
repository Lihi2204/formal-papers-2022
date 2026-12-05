module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Hitarth, M. Praveen, "WEX: Formal
   Specifications for Windows in Stream Processing", arXiv:2209.04244,
   https://arxiv.org/abs/2209.04244. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04244.SMSO
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Expressive Equivalence of S-MSO and `k`-SLA

This module formalizes the Büchi–Elgot–Trakhtenbrot expressive equivalence between
Symbolic MSO (S-MSO) and `k`-Symbolic Lookback Automata (`k`-SLA) from Section 2
(`main.tex:473-508`) of arXiv:2209.04244.

## Main definitions

* `Papers.arxiv_2209_04244.SMSOFormula.toKSLA`: Inductive translation from an S-MSO
  formula `φ(x₁,...,x_m,X₁,...,X_n)` to a finite `k`-SLA over the extended alphabet theory
  `𝒜_(x₁,...,x_m,X₁,...,X_n)`.
* `Papers.arxiv_2209_04244.kslaFinToSMSO`: Computable translation from a `k`-SLA on
  `Fin r` with decidable final states to an equivalent S-MSO sentence (also reused for
  Theorem 1 undecidability).
* `Papers.arxiv_2209_04244.KSLA.toSMSO`: Translation from any finite `k`-SLA to an
  equivalent S-MSO sentence.

## Main results

* `Papers.arxiv_2209_04244.SMSOFormula.accepts_toKSLA_encodeWord`:
  `encodeWord k w v V ∈ (φ.toKSLA 𝒜).language ↔ φ.Realize 𝒜 w v V` (`main.tex:495-500`).
* `Papers.arxiv_2209_04244.KSLA.language_toSMSO`:
  `L(S.toSMSO) = L(S)` (`main.tex:502-508`).
* `Papers.arxiv_2209_04244.smso_iff_ksla_expressive`: A language is definable by an
  S-MSO sentence if and only if it is accepted by a finite `k`-SLA.
-/

public section

namespace Papers.arxiv_2209_04244

/-! ### Part 1: S-MSO to `k`-SLA (`main.tex:492-500`) -/

section SMSOToKSLA

variable {α Ψ : Type*} {k : ℕ}

/-- Single-variable well-formedness automaton checking that the first-order tag bit `x` is
`true` at exactly one position in the block sequence. -/
private def foUniqueVarKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ} (x : Fin m) :
    KSLA k (𝒜.extendVars m n) (Fin 3) where
  init := 0
  final := {1}
  delta q₁ q₂ := match q₁.val, q₂.val with
    | 0, 0 => 𝒜.extendTagGuard 𝒜.top (fun t ↦ !(t.1 x))
    | 0, 1 => 𝒜.extendTagGuard 𝒜.top (fun t ↦ t.1 x)
    | 1, 1 => 𝒜.extendTagGuard 𝒜.top (fun t ↦ !(t.1 x))
    | 1, 2 => 𝒜.extendTagGuard 𝒜.top (fun t ↦ t.1 x)
    | 2, 2 => (𝒜.extendVars m n).top
    | _, _ => (𝒜.extendVars m n).bot

private lemma reachable_foUniqueVarKSLA_zero_one (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    {m n : ℕ} (x : Fin m)
    (bs : List (Fin (k + 1) → α × (Fin m → Bool) × (Fin n → Bool))) :
    (foUniqueVarKSLA 𝒜 x).Reachable 0 bs 1 ↔
      ∃! t : Fin bs.length, (bs[t.val] (Fin.last k)).2.1 x = true := by
  have hstay1 : ∀ bs' : List (Fin (k + 1) → α × (Fin m → Bool) × (Fin n → Bool)),
      (foUniqueVarKSLA 𝒜 x).Reachable 1 bs' 1 ↔
        ∀ t : Fin bs'.length, (bs'[t.val] (Fin.last k)).2.1 x = false := by
    intro bs'
    induction bs' with
    | nil => simp
    | cons b bs' ih =>
      rw [KSLA.reachable_cons]
      constructor
      · rintro ⟨q₁, hq₁, hrest⟩
        fin_cases q₁
        · exact False.elim ((𝒜.extendVars m n).models_bot b hq₁)
        · change (𝒜.extendVars m n).models b (𝒜.extendTagGuard 𝒜.top (fun t ↦ !(t.1 x))) at hq₁
          rw [AlphabetTheory.models_extendTagGuard] at hq₁
          have hbf : (b (Fin.last k)).2.1 x = false := by simpa using hq₁.2
          intro t
          refine Fin.cases ?_ ?_ t
          · exact hbf
          · exact ih.mp hrest
        · exfalso
          clear hq₁ ih
          induction bs' with
          | nil =>
            rw [KSLA.reachable_nil] at hrest
            exact absurd hrest (by simp)
          | cons b' bs' ih2 =>
            rw [KSLA.reachable_cons] at hrest
            rcases hrest with ⟨q₂, hq₂, hrest2⟩
            fin_cases q₂
            · exact (𝒜.extendVars m n).models_bot b' hq₂
            · exact (𝒜.extendVars m n).models_bot b' hq₂
            · exact ih2 hrest2
      · intro hall
        refine ⟨1, ?_, ih.mpr (fun t ↦ hall t.succ)⟩
        change (𝒜.extendVars m n).models b (𝒜.extendTagGuard 𝒜.top (fun t ↦ !(t.1 x)))
        rw [AlphabetTheory.models_extendTagGuard]
        have h0 : (b (Fin.last k)).2.1 x = false := hall 0
        exact ⟨𝒜.models_top _, by rw [h0]; rfl⟩
  induction bs with
  | nil =>
    simp only [KSLA.reachable_nil, List.length_nil]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨t, _, _⟩; exact Fin.elim0 t
  | cons b bs ih =>
    rw [KSLA.reachable_cons]
    constructor
    · rintro ⟨q₁, hq₁, hrest⟩
      fin_cases q₁
      · change (𝒜.extendVars m n).models b (𝒜.extendTagGuard 𝒜.top (fun t ↦ !(t.1 x))) at hq₁
        rw [AlphabetTheory.models_extendTagGuard] at hq₁
        have hbf : (b (Fin.last k)).2.1 x = false := by simpa using hq₁.2
        obtain ⟨t, ht, huniq⟩ := ih.mp hrest
        refine ⟨t.succ, ht, ?_⟩
        intro t' ht'
        refine Fin.cases ?_ ?_ t' ht'
        · intro h0
          have h0' : (b (Fin.last k)).2.1 x = true := h0
          rw [hbf] at h0'
          exact absurd h0' (by decide)
        · intro t'' ht''; exact congr_arg Fin.succ (huniq t'' ht'')
      · change (𝒜.extendVars m n).models b (𝒜.extendTagGuard 𝒜.top (fun t ↦ t.1 x)) at hq₁
        rw [AlphabetTheory.models_extendTagGuard] at hq₁
        have hbt : (b (Fin.last k)).2.1 x = true := hq₁.2
        have hall := (hstay1 bs).mp hrest
        refine ⟨0, hbt, ?_⟩
        intro t' ht'
        refine Fin.cases (fun _ ↦ rfl) ?_ t' ht'
        intro t'' ht''
        have := hall t''
        simp [this] at ht''
      · exact False.elim ((𝒜.extendVars m n).models_bot b hq₁)
    · rintro ⟨t, ht, huniq⟩
      refine Fin.cases ?_ ?_ t ht huniq
      · intro h0 huniq0
        refine ⟨1, ?_, (hstay1 bs).mpr ?_⟩
        · change (𝒜.extendVars m n).models b (𝒜.extendTagGuard 𝒜.top (fun t ↦ t.1 x))
          rw [AlphabetTheory.models_extendTagGuard]
          exact ⟨𝒜.models_top _, h0⟩
        · intro t'
          by_contra hne
          have htrue : (bs[t'.val] (Fin.last k)).2.1 x = true := by
            cases h : (bs[t'.val] (Fin.last k)).2.1 x <;> simp_all
          exact Fin.succ_ne_zero t' (huniq0 t'.succ htrue)
      · intro t' ht' huniq'
        have hbf : (b (Fin.last k)).2.1 x = false := by
          cases h : (b (Fin.last k)).2.1 x
          · rfl
          · exact absurd (huniq' 0 h) (Fin.succ_ne_zero t').symm
        refine ⟨0, ?_, ih.mpr ⟨t', ht', ?_⟩⟩
        · change (𝒜.extendVars m n).models b (𝒜.extendTagGuard 𝒜.top (fun t ↦ !(t.1 x)))
          rw [AlphabetTheory.models_extendTagGuard]
          exact ⟨𝒜.models_top _, by simp [hbf]⟩
        · intro t'' ht''
          exact Fin.succ_inj.mp (huniq' t''.succ ht'')

/-- Well-formedness `k`-SLA checking that every first-order variable `x : Fin m` is `true`
at a unique position in the block list. -/
private noncomputable def foWellFormedKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (m n : ℕ) : KSLA k (𝒜.extendVars m n) (Fin m → Fin 3) where
  init := fun _ ↦ 0
  final := { s | ∀ x, s x = 1 }
  delta s s' :=
    (𝒜.extendVars m n).finsetAnd Finset.univ
      (fun x : Fin m ↦ (foUniqueVarKSLA 𝒜 x).delta (s x) (s' x))

private lemma reachable_foWellFormedKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (m n : ℕ)
    (s s' : Fin m → Fin 3)
    (bs : List (Fin (k + 1) → α × (Fin m → Bool) × (Fin n → Bool))) :
    (foWellFormedKSLA 𝒜 m n).Reachable s bs s' ↔
      ∀ x : Fin m, (foUniqueVarKSLA 𝒜 x).Reachable (s x) bs (s' x) := by
  induction bs generalizing s with
  | nil => simp [funext_iff]
  | cons b bs ih =>
    simp only [KSLA.reachable_cons, ih]
    simp only [foWellFormedKSLA, AlphabetTheory.models_finsetAnd, Finset.mem_univ,
      forall_true_left]
    constructor
    · rintro ⟨s₁, hs₁, hrest⟩ x
      exact ⟨s₁ x, hs₁ x, hrest x⟩
    · intro hall
      exact ⟨fun x ↦ Classical.choose (hall x),
        fun x ↦ (Classical.choose_spec (hall x)).1,
        fun x ↦ (Classical.choose_spec (hall x)).2⟩

private lemma mem_language_foWellFormedKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (m n : ℕ)
    (u : List (α × (Fin m → Bool) × (Fin n → Bool))) :
    u ∈ (foWellFormedKSLA 𝒜 m n).language ↔
      k + 1 ≤ u.length ∧
        ∃ v : Fin m → Fin (blockList k u).length,
          ∀ (t : Fin (blockList k u).length) (x : Fin m),
            (((blockList k u)[t.val]'t.isLt) (Fin.last k)).2.1 x = true ↔ v x = t := by
  rw [KSLA.mem_language_iff]
  constructor
  · rintro ⟨qf, hqf, hlen, hr⟩
    refine ⟨hlen, ?_⟩
    rw [reachable_foWellFormedKSLA] at hr
    have huniq : ∀ x : Fin m, ∃! t : Fin (blockList k u).length,
        (((blockList k u)[t.val]'t.isLt) (Fin.last k)).2.1 x = true := fun x ↦ by
      have hrx : (foUniqueVarKSLA 𝒜 x).Reachable 0 (blockList k u) 1 := by
        simpa [foWellFormedKSLA, hqf x] using hr x
      exact (reachable_foUniqueVarKSLA_zero_one 𝒜 x _).mp hrx
    refine ⟨fun x ↦ Classical.choose (huniq x), fun t x ↦ ?_⟩
    have hspec := Classical.choose_spec (huniq x)
    constructor
    · intro ht; exact (hspec.2 t ht).symm
    · rintro rfl; exact hspec.1
  · rintro ⟨hlen, v, hv⟩
    refine ⟨fun _ ↦ 1, fun _ ↦ rfl, hlen, ?_⟩
    rw [reachable_foWellFormedKSLA]
    intro x
    change (foUniqueVarKSLA 𝒜 x).Reachable 0 (blockList k u) 1
    rw [reachable_foUniqueVarKSLA_zero_one]
    exact ⟨v x, (hv (v x) x).mpr rfl, fun t ht ↦ ((hv t x).mp ht).symm⟩

/-- Automaton checking that at some position `t` with `bit x = true`, guard `φ` holds. -/
private def guardBitKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ}
    (φ : Ψ) (x : Fin m) : KSLA k (𝒜.extendVars m n) Bool where
  init := false
  final := {true}
  delta
    | false, false => (𝒜.extendVars m n).top
    | false, true => 𝒜.extendTagGuard φ (fun t ↦ t.1 x)
    | true, true => (𝒜.extendVars m n).top
    | true, false => (𝒜.extendVars m n).bot

private lemma reachable_guardBitKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ}
    (φ : Ψ) (x : Fin m)
    (bs : List (Fin (k + 1) → α × (Fin m → Bool) × (Fin n → Bool))) :
    (guardBitKSLA 𝒜 (n := n) φ x).Reachable false bs true ↔
      ∃ t : Fin bs.length,
        𝒜.models (fun j ↦ (bs[t.val] j).1) φ ∧ (bs[t.val] (Fin.last k)).2.1 x = true := by
  have hstay : ∀ bs' : List (Fin (k + 1) → α × (Fin m → Bool) × (Fin n → Bool)),
      (guardBitKSLA 𝒜 (n := n) φ x).Reachable true bs' true := by
    intro bs'
    induction bs' with
    | nil => simp
    | cons b bs' ih =>
      rw [KSLA.reachable_cons]
      exact ⟨true, (𝒜.extendVars m n).models_top b, ih⟩
  induction bs with
  | nil =>
    simp only [KSLA.reachable_nil, List.length_nil]
    exact ⟨fun h ↦ absurd h (by decide), fun ⟨t, _⟩ ↦ Fin.elim0 t⟩
  | cons b bs ih =>
    rw [KSLA.reachable_cons]
    constructor
    · rintro ⟨q₁, hq₁, hrest⟩
      cases q₁ with
      | false =>
        obtain ⟨t, h1, h2⟩ := ih.mp hrest
        exact ⟨t.succ, h1, h2⟩
      | true =>
        rw [guardBitKSLA, AlphabetTheory.models_extendTagGuard] at hq₁
        exact ⟨0, hq₁.1, hq₁.2⟩
    · rintro ⟨t, h1, h2⟩
      refine Fin.cases ?_ ?_ t h1 h2
      · intro h10 h20
        exact ⟨true, (AlphabetTheory.models_extendTagGuard 𝒜 b φ _).mpr ⟨h10, h20⟩, hstay bs⟩
      · intro t' h1' h2'
        exact ⟨false, (𝒜.extendVars m n).models_top b, ih.mpr ⟨t', h1', h2'⟩⟩

/-- Automaton checking that some position with `bit x = true` occurs strictly before some
position with `bit y = true`. -/
private def ltBitKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ}
    (x y : Fin m) : KSLA k (𝒜.extendVars m n) (Fin 3) where
  init := 0
  final := {2}
  delta q₁ q₂ := match q₁.val, q₂.val with
    | 0, 0 => (𝒜.extendVars m n).top
    | 0, 1 => 𝒜.extendTagGuard 𝒜.top (fun t ↦ t.1 x)
    | 1, 1 => (𝒜.extendVars m n).top
    | 1, 2 => 𝒜.extendTagGuard 𝒜.top (fun t ↦ t.1 y)
    | 2, 2 => (𝒜.extendVars m n).top
    | _, _ => (𝒜.extendVars m n).bot

private lemma reachable_ltBitKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ}
    (x y : Fin m)
    (bs : List (Fin (k + 1) → α × (Fin m → Bool) × (Fin n → Bool))) :
    (ltBitKSLA 𝒜 (n := n) x y).Reachable 0 bs 2 ↔
      ∃ t₁ t₂ : Fin bs.length, t₁ < t₂ ∧
        (bs[t₁.val] (Fin.last k)).2.1 x = true ∧ (bs[t₂.val] (Fin.last k)).2.1 y = true := by
  have hstay2 : ∀ bs' : List (Fin (k + 1) → α × (Fin m → Bool) × (Fin n → Bool)),
      (ltBitKSLA 𝒜 (n := n) x y).Reachable 2 bs' 2 := by
    intro bs'
    induction bs' with
    | nil => simp
    | cons b bs' ih =>
      rw [KSLA.reachable_cons]
      exact ⟨2, (𝒜.extendVars m n).models_top b, ih⟩
  have h12 : ∀ bs' : List (Fin (k + 1) → α × (Fin m → Bool) × (Fin n → Bool)),
      (ltBitKSLA 𝒜 (n := n) x y).Reachable 1 bs' 2 ↔
        ∃ t₂ : Fin bs'.length, (bs'[t₂.val] (Fin.last k)).2.1 y = true := by
    intro bs'
    induction bs' with
    | nil =>
      simp only [KSLA.reachable_nil, List.length_nil]
      exact ⟨fun h ↦ absurd h (by decide), fun ⟨t, _⟩ ↦ Fin.elim0 t⟩
    | cons b bs' ih =>
      rw [KSLA.reachable_cons]
      constructor
      · rintro ⟨q₁, hq₁, hrest⟩
        fin_cases q₁
        · exact False.elim ((𝒜.extendVars m n).models_bot b hq₁)
        · obtain ⟨t₂, ht₂⟩ := ih.mp hrest
          exact ⟨t₂.succ, ht₂⟩
        · change (𝒜.extendVars m n).models b (𝒜.extendTagGuard 𝒜.top (fun t ↦ t.1 y)) at hq₁
          rw [AlphabetTheory.models_extendTagGuard] at hq₁
          exact ⟨0, hq₁.2⟩
      · rintro ⟨t₂, ht₂⟩
        refine Fin.cases ?_ ?_ t₂ ht₂
        · intro h0
          exact ⟨2, (AlphabetTheory.models_extendTagGuard 𝒜 b 𝒜.top _).mpr ⟨𝒜.models_top _, h0⟩,
            hstay2 bs'⟩
        · intro t₂' ht₂'
          exact ⟨1, (𝒜.extendVars m n).models_top b, ih.mpr ⟨t₂', ht₂'⟩⟩
  induction bs with
  | nil =>
    simp only [KSLA.reachable_nil, List.length_nil]
    exact ⟨fun h ↦ absurd h (by decide), fun ⟨t, _⟩ ↦ Fin.elim0 t⟩
  | cons b bs ih =>
    rw [KSLA.reachable_cons]
    constructor
    · rintro ⟨q₁, hq₁, hrest⟩
      fin_cases q₁
      · obtain ⟨t₁, t₂, hlt, hx, hy⟩ := ih.mp hrest
        exact ⟨t₁.succ, t₂.succ, Nat.succ_lt_succ hlt, hx, hy⟩
      · change (𝒜.extendVars m n).models b (𝒜.extendTagGuard 𝒜.top (fun t ↦ t.1 x)) at hq₁
        rw [AlphabetTheory.models_extendTagGuard] at hq₁
        obtain ⟨t₂, hy⟩ := (h12 bs).mp hrest
        exact ⟨0, t₂.succ, by change 0 < t₂.val + 1; omega, hq₁.2, hy⟩
      · exact False.elim ((𝒜.extendVars m n).models_bot b hq₁)
    · rintro ⟨t₁, t₂, hlt, hx, hy⟩
      refine Fin.cases ?_ ?_ t₁ hlt hx
      · intro hlt0 hx0
        refine Fin.cases ?_ ?_ t₂ hlt0 hy
        · intro h0 _; exact absurd h0 (lt_irrefl _)
        · intro t₂' _ hy'
          exact ⟨1, (AlphabetTheory.models_extendTagGuard 𝒜 b 𝒜.top _).mpr ⟨𝒜.models_top _, hx0⟩,
            (h12 bs).mpr ⟨t₂', hy'⟩⟩
      · intro t₁' hlt' hx'
        refine Fin.cases ?_ ?_ t₂ hlt' hy
        · intro h0 _; exact absurd h0 (Nat.not_lt_zero _)
        · intro t₂' hlt'' hy'
          exact ⟨0, (𝒜.extendVars m n).models_top b,
            ih.mpr ⟨t₁', t₂', Nat.lt_of_succ_lt_succ hlt'', hx', hy'⟩⟩

/-- Automaton checking that at some position both `bit x = true` and `bit X = true`. -/
private def memBitKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ}
    (x : Fin m) (X : Fin n) : KSLA k (𝒜.extendVars m n) Bool where
  init := false
  final := {true}
  delta
    | false, false => (𝒜.extendVars m n).top
    | false, true => 𝒜.extendTagGuard 𝒜.top (fun t ↦ t.1 x && t.2 X)
    | true, true => (𝒜.extendVars m n).top
    | true, false => (𝒜.extendVars m n).bot

private lemma reachable_memBitKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ}
    (x : Fin m) (X : Fin n)
    (bs : List (Fin (k + 1) → α × (Fin m → Bool) × (Fin n → Bool))) :
    (memBitKSLA 𝒜 x X).Reachable false bs true ↔
      ∃ t : Fin bs.length,
        (bs[t.val] (Fin.last k)).2.1 x = true ∧ (bs[t.val] (Fin.last k)).2.2 X = true := by
  have hstay : ∀ bs' : List (Fin (k + 1) → α × (Fin m → Bool) × (Fin n → Bool)),
      (memBitKSLA 𝒜 x X).Reachable true bs' true := by
    intro bs'
    induction bs' with
    | nil => simp
    | cons b bs' ih =>
      rw [KSLA.reachable_cons]
      exact ⟨true, (𝒜.extendVars m n).models_top b, ih⟩
  induction bs with
  | nil =>
    simp only [KSLA.reachable_nil, List.length_nil]
    exact ⟨fun h ↦ absurd h (by decide), fun ⟨t, _⟩ ↦ Fin.elim0 t⟩
  | cons b bs ih =>
    rw [KSLA.reachable_cons]
    constructor
    · rintro ⟨q₁, hq₁, hrest⟩
      cases q₁ with
      | false =>
        obtain ⟨t, h1, h2⟩ := ih.mp hrest
        exact ⟨t.succ, h1, h2⟩
      | true =>
        rw [memBitKSLA, AlphabetTheory.models_extendTagGuard] at hq₁
        have ⟨hx, hX⟩ := Bool.and_eq_true_iff.mp hq₁.2
        exact ⟨0, hx, hX⟩
    · rintro ⟨t, hx, hX⟩
      refine Fin.cases ?_ ?_ t hx hX
      · intro hx0 hX0
        refine ⟨true, (AlphabetTheory.models_extendTagGuard 𝒜 b 𝒜.top _).mpr
          ⟨𝒜.models_top _, Bool.and_eq_true_iff.mpr ⟨hx0, hX0⟩⟩, hstay bs⟩
      · intro t' hx' hX'
        exact ⟨false, (𝒜.extendVars m n).models_top b, ih.mpr ⟨t', hx', hX'⟩⟩

/-- Project out the last first-order variable `Fin.last m` from a `k`-SLA over
`𝒜.extendVars (m + 1) n` by taking disjunction over `b ∈ {false, true}`. -/
private def projectFO {Q : Type*} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ}
    (S : KSLA k (𝒜.extendVars (m + 1) n) Q) : KSLA k (𝒜.extendVars m n) Q where
  init := S.init
  final := S.final
  delta q q' := fun tag ↦
    𝒜.or (S.delta q q' (Fin.snoc tag.1 false, tag.2))
      (S.delta q q' (Fin.snoc tag.1 true, tag.2))

/-- Project out the last second-order variable `Fin.last n` from a `k`-SLA over
`𝒜.extendVars m (n + 1)` by taking disjunction over `b ∈ {false, true}`. -/
private def projectSO {Q : Type*} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ}
    (S : KSLA k (𝒜.extendVars m (n + 1)) Q) : KSLA k (𝒜.extendVars m n) Q where
  init := S.init
  final := S.final
  delta q q' := fun tag ↦
    𝒜.or (S.delta q q' (tag.1, Fin.snoc tag.2 false))
      (S.delta q q' (tag.1, Fin.snoc tag.2 true))

private def liftFOWord {m n : ℕ} (k : ℕ)
    (u : List (α × (Fin m → Bool) × (Fin n → Bool)))
    (bits : Fin (blockList k u).length → Bool) :
    List (α × (Fin (m + 1) → Bool) × (Fin n → Bool)) :=
  List.ofFn (fun i : Fin u.length ↦
    (u[i].1,
      Fin.snoc u[i].2.1 (if h : k ≤ i.val then
        bits ⟨i.val - k, by rw [length_blockList]; omega⟩ else false),
      u[i].2.2))

private def liftSOWord {m n : ℕ} (k : ℕ)
    (u : List (α × (Fin m → Bool) × (Fin n → Bool)))
    (bits : Fin (blockList k u).length → Bool) :
    List (α × (Fin m → Bool) × (Fin (n + 1) → Bool)) :=
  List.ofFn (fun i : Fin u.length ↦
    (u[i].1,
      u[i].2.1,
      Fin.snoc u[i].2.2 (if h : k ≤ i.val then
        bits ⟨i.val - k, by rw [length_blockList]; omega⟩ else false)))

private lemma length_blockList_liftFOWord {m n : ℕ} (k : ℕ)
    (u : List (α × (Fin m → Bool) × (Fin n → Bool)))
    (bits : Fin (blockList k u).length → Bool) :
    (blockList k (liftFOWord k u bits)).length = (blockList k u).length := by
  simp [length_blockList, liftFOWord]

private lemma length_blockList_liftSOWord {m n : ℕ} (k : ℕ)
    (u : List (α × (Fin m → Bool) × (Fin n → Bool)))
    (bits : Fin (blockList k u).length → Bool) :
    (blockList k (liftSOWord k u bits)).length = (blockList k u).length := by
  simp [length_blockList, liftSOWord]

private lemma liftFOWord_block_spec {m n : ℕ} (k : ℕ)
    (u : List (α × (Fin m → Bool) × (Fin n → Bool)))
    (bits : Fin (blockList k u).length → Bool)
    (t : Fin (blockList k u).length) :
    let ht : t.val < (blockList k (liftFOWord k u bits)).length := by
      have hlen := length_blockList_liftFOWord k u bits
      have := t.isLt; omega
    let b' := (blockList k (liftFOWord k u bits))[t.val]'ht
    let b := (blockList k u)[t.val]'t.isLt
    (fun j ↦ (b' j).1) = (fun j ↦ (b j).1) ∧
      (b' (Fin.last k)).2 = (Fin.snoc (b (Fin.last k)).2.1 (bits t), (b (Fin.last k)).2.2) := by
  intro ht b' b
  refine ⟨?_, ?_⟩
  · funext j
    simp only [b', b]
    rw [getElem_blockList, getElem_blockList]
    simp [liftFOWord]
  · simp only [b', b]
    rw [getElem_blockList, getElem_blockList]
    have hge : k ≤ t.val + k := Nat.le_add_left k t.val
    simp [liftFOWord, hge]

private lemma liftSOWord_block_spec {m n : ℕ} (k : ℕ)
    (u : List (α × (Fin m → Bool) × (Fin n → Bool)))
    (bits : Fin (blockList k u).length → Bool)
    (t : Fin (blockList k u).length) :
    let ht : t.val < (blockList k (liftSOWord k u bits)).length := by
      have hlen := length_blockList_liftSOWord k u bits
      have := t.isLt; omega
    let b' := (blockList k (liftSOWord k u bits))[t.val]'ht
    let b := (blockList k u)[t.val]'t.isLt
    (fun j ↦ (b' j).1) = (fun j ↦ (b j).1) ∧
      (b' (Fin.last k)).2 = ((b (Fin.last k)).2.1, Fin.snoc (b (Fin.last k)).2.2 (bits t)) := by
  intro ht b' b
  refine ⟨?_, ?_⟩
  · funext j
    simp only [b', b]
    rw [getElem_blockList, getElem_blockList]
    simp [liftSOWord]
  · simp only [b', b]
    rw [getElem_blockList, getElem_blockList]
    have hge : k ≤ t.val + k := Nat.le_add_left k t.val
    simp [liftSOWord, hge]

private lemma reachable_projectFO {Q : Type*} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ}
    (S : KSLA k (𝒜.extendVars (m + 1) n) Q)
    (u : List (α × (Fin m → Bool) × (Fin n → Bool))) (q q' : Q) :
    (projectFO 𝒜 S).Reachable q (blockList k u) q' ↔
      ∃ bits : Fin (blockList k u).length → Bool,
        S.Reachable q (blockList k (liftFOWord k u bits)) q' := by
  rw [KSLA.reachable_iff_exists_seq]
  constructor
  · rintro ⟨r, hr0, hrl, hrstep⟩
    have hbit : ∀ t : Fin (blockList k u).length, ∃ c : Bool,
        𝒜.models (fun j ↦ ((blockList k u)[t.val] j).1)
          (S.delta (r t.castSucc) (r t.succ)
            (Fin.snoc (((blockList k u)[t.val] (Fin.last k)).2.1) c,
              ((blockList k u)[t.val] (Fin.last k)).2.2)) := by
      intro t
      have ht := hrstep t
      simp only [projectFO, AlphabetTheory.models_extendTag, 𝒜.models_or] at ht
      rcases ht with h0 | h1
      · exact ⟨false, h0⟩
      · exact ⟨true, h1⟩
    let bits : Fin (blockList k u).length → Bool := fun t ↦ Classical.choose (hbit t)
    refine ⟨bits, (S.reachable_iff_exists_seq q q' _).mpr ?_⟩
    have hlen := length_blockList_liftFOWord k u bits
    refine ⟨fun i ↦ r (Fin.cast (by rw [hlen]) i), ?_, ?_, ?_⟩
    · simpa using hr0
    · dsimp only
      have hcl : Fin.cast (by rw [hlen]) (Fin.last (blockList k (liftFOWord k u bits)).length) =
          Fin.last (blockList k u).length := by ext; exact hlen
      rw [hcl]; exact hrl
    · intro t
      dsimp only
      let t0 : Fin (blockList k u).length := Fin.cast hlen t
      have hspec := Classical.choose_spec (hbit t0)
      have hl := liftFOWord_block_spec k u bits t0
      rw [AlphabetTheory.models_extendTag]
      have hcast1 : (Fin.cast (by rw [hlen]) t.castSucc : Fin ((blockList k u).length + 1)) =
          t0.castSucc := rfl
      have hcast2 : (Fin.cast (by rw [hlen]) t.succ : Fin ((blockList k u).length + 1)) =
          t0.succ := rfl
      rw [hcast1, hcast2]
      have hl1 : (fun j ↦ ((blockList k (liftFOWord k u bits))[t.val] j).1) =
          (fun j ↦ ((blockList k u)[t0.val] j).1) := hl.1
      have hl2 : ((blockList k (liftFOWord k u bits))[t.val] (Fin.last k)).2 =
          (Fin.snoc (((blockList k u)[t0.val] (Fin.last k)).2.1) (bits t0),
            ((blockList k u)[t0.val] (Fin.last k)).2.2) := hl.2
      rw [hl1, hl2]
      exact hspec
  · rintro ⟨bits, hreach⟩
    rw [S.reachable_iff_exists_seq] at hreach
    rcases hreach with ⟨r, hr0, hrl, hrstep⟩
    have hlen := length_blockList_liftFOWord k u bits
    refine ⟨fun i ↦ r (Fin.cast (by rw [hlen]) i), ?_, ?_, ?_⟩
    · simpa using hr0
    · dsimp only
      have hcl : Fin.cast (by rw [hlen]) (Fin.last (blockList k u).length) =
          Fin.last (blockList k (liftFOWord k u bits)).length := by ext; exact hlen.symm
      rw [hcl]; exact hrl
    · intro t
      dsimp only
      let t' : Fin (blockList k (liftFOWord k u bits)).length := Fin.cast hlen.symm t
      have ht := hrstep t'
      rw [AlphabetTheory.models_extendTag] at ht
      have hl := liftFOWord_block_spec k u bits t
      have hcast1 : (Fin.cast (by rw [hlen]) t.castSucc :
          Fin ((blockList k (liftFOWord k u bits)).length + 1)) = t'.castSucc := rfl
      have hcast2 : (Fin.cast (by rw [hlen]) t.succ :
          Fin ((blockList k (liftFOWord k u bits)).length + 1)) = t'.succ := rfl
      rw [hcast1, hcast2]
      simp only [projectFO, AlphabetTheory.models_extendTag, 𝒜.models_or]
      have hl1 : (fun j ↦ ((blockList k (liftFOWord k u bits))[t'.val] j).1) =
          (fun j ↦ ((blockList k u)[t.val] j).1) := hl.1
      have hl2 : ((blockList k (liftFOWord k u bits))[t'.val] (Fin.last k)).2 =
          (Fin.snoc (((blockList k u)[t.val] (Fin.last k)).2.1) (bits t),
            ((blockList k u)[t.val] (Fin.last k)).2.2) := hl.2
      rw [hl1, hl2] at ht
      cases hb : bits t
      · rw [hb] at ht; exact Or.inl ht
      · rw [hb] at ht; exact Or.inr ht

private lemma reachable_projectSO {Q : Type*} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) {m n : ℕ}
    (S : KSLA k (𝒜.extendVars m (n + 1)) Q)
    (u : List (α × (Fin m → Bool) × (Fin n → Bool))) (q q' : Q) :
    (projectSO 𝒜 S).Reachable q (blockList k u) q' ↔
      ∃ bits : Fin (blockList k u).length → Bool,
        S.Reachable q (blockList k (liftSOWord k u bits)) q' := by
  rw [KSLA.reachable_iff_exists_seq]
  constructor
  · rintro ⟨r, hr0, hrl, hrstep⟩
    have hbit : ∀ t : Fin (blockList k u).length, ∃ c : Bool,
        𝒜.models (fun j ↦ ((blockList k u)[t.val] j).1)
          (S.delta (r t.castSucc) (r t.succ)
            (((blockList k u)[t.val] (Fin.last k)).2.1,
              Fin.snoc (((blockList k u)[t.val] (Fin.last k)).2.2) c)) := by
      intro t
      have ht := hrstep t
      simp only [projectSO, AlphabetTheory.models_extendTag, 𝒜.models_or] at ht
      rcases ht with h0 | h1
      · exact ⟨false, h0⟩
      · exact ⟨true, h1⟩
    let bits : Fin (blockList k u).length → Bool := fun t ↦ Classical.choose (hbit t)
    refine ⟨bits, (S.reachable_iff_exists_seq q q' _).mpr ?_⟩
    have hlen := length_blockList_liftSOWord k u bits
    refine ⟨fun i ↦ r (Fin.cast (by rw [hlen]) i), ?_, ?_, ?_⟩
    · simpa using hr0
    · dsimp only
      have hcl : Fin.cast (by rw [hlen]) (Fin.last (blockList k (liftSOWord k u bits)).length) =
          Fin.last (blockList k u).length := by ext; exact hlen
      rw [hcl]; exact hrl
    · intro t
      dsimp only
      let t0 : Fin (blockList k u).length := Fin.cast hlen t
      have hspec := Classical.choose_spec (hbit t0)
      have hl := liftSOWord_block_spec k u bits t0
      rw [AlphabetTheory.models_extendTag]
      have hcast1 : (Fin.cast (by rw [hlen]) t.castSucc : Fin ((blockList k u).length + 1)) =
          t0.castSucc := rfl
      have hcast2 : (Fin.cast (by rw [hlen]) t.succ : Fin ((blockList k u).length + 1)) =
          t0.succ := rfl
      rw [hcast1, hcast2]
      have hl1 : (fun j ↦ ((blockList k (liftSOWord k u bits))[t.val] j).1) =
          (fun j ↦ ((blockList k u)[t0.val] j).1) := hl.1
      have hl2 : ((blockList k (liftSOWord k u bits))[t.val] (Fin.last k)).2 =
          (((blockList k u)[t0.val] (Fin.last k)).2.1,
            Fin.snoc (((blockList k u)[t0.val] (Fin.last k)).2.2) (bits t0)) := hl.2
      rw [hl1, hl2]
      exact hspec
  · rintro ⟨bits, hreach⟩
    rw [S.reachable_iff_exists_seq] at hreach
    rcases hreach with ⟨r, hr0, hrl, hrstep⟩
    have hlen := length_blockList_liftSOWord k u bits
    refine ⟨fun i ↦ r (Fin.cast (by rw [hlen]) i), ?_, ?_, ?_⟩
    · simpa using hr0
    · dsimp only
      have hcl : Fin.cast (by rw [hlen]) (Fin.last (blockList k u).length) =
          Fin.last (blockList k (liftSOWord k u bits)).length := by ext; exact hlen.symm
      rw [hcl]; exact hrl
    · intro t
      dsimp only
      let t' : Fin (blockList k (liftSOWord k u bits)).length := Fin.cast hlen.symm t
      have ht := hrstep t'
      rw [AlphabetTheory.models_extendTag] at ht
      have hl := liftSOWord_block_spec k u bits t
      have hcast1 : (Fin.cast (by rw [hlen]) t.castSucc :
          Fin ((blockList k (liftSOWord k u bits)).length + 1)) = t'.castSucc := rfl
      have hcast2 : (Fin.cast (by rw [hlen]) t.succ :
          Fin ((blockList k (liftSOWord k u bits)).length + 1)) = t'.succ := rfl
      rw [hcast1, hcast2]
      simp only [projectSO, AlphabetTheory.models_extendTag, 𝒜.models_or]
      have hl1 : (fun j ↦ ((blockList k (liftSOWord k u bits))[t'.val] j).1) =
          (fun j ↦ ((blockList k u)[t.val] j).1) := hl.1
      have hl2 : ((blockList k (liftSOWord k u bits))[t'.val] (Fin.last k)).2 =
          (((blockList k u)[t.val] (Fin.last k)).2.1,
            Fin.snoc (((blockList k u)[t.val] (Fin.last k)).2.2) (bits t)) := hl.2
      rw [hl1, hl2] at ht
      cases hb : bits t
      · rw [hb] at ht; exact Or.inl ht
      · rw [hb] at ht; exact Or.inr ht

/-- State space of the `k`-SLA inductively built from an S-MSO formula `φ`. -/
@[expose] def SMSOFormula.State : {m n : ℕ} → SMSOFormula Ψ m n → Type
  | m, _, .guard _ _ => (Fin m → Fin 3) × Bool
  | m, _, .lt _ _ => (Fin m → Fin 3) × Fin 3
  | m, _, .mem _ _ => (Fin m → Fin 3) × Bool
  | m, _, .not φ => (Fin m → Fin 3) × Finset φ.State
  | _, _, .and φ ψ => φ.State × ψ.State
  | _, _, .ex φ => φ.State
  | _, _, .exSet φ => φ.State

/-- Every `SMSOFormula.State φ` is finite. -/
noncomputable instance SMSOFormula.instFintypeState :
    {m n : ℕ} → (φ : SMSOFormula Ψ m n) → Fintype φ.State
  | _, _, .guard _ _ => inferInstanceAs (Fintype ((Fin _ → Fin 3) × Bool))
  | _, _, .lt _ _ => inferInstanceAs (Fintype ((Fin _ → Fin 3) × Fin 3))
  | _, _, .mem _ _ => inferInstanceAs (Fintype ((Fin _ → Fin 3) × Bool))
  | _, _, .not φ =>
    let _ := instFintypeState φ
    inferInstanceAs (Fintype ((Fin _ → Fin 3) × Finset φ.State))
  | _, _, .and φ ψ =>
    let _ := instFintypeState φ
    let _ := instFintypeState ψ
    inferInstanceAs (Fintype (φ.State × ψ.State))
  | _, _, .ex φ => instFintypeState φ
  | _, _, .exSet φ => instFintypeState φ

/-- Inductive translation from an S-MSO formula `φ(x₁,...,x_m,X₁,...,X_n)` to a finite
`k`-SLA over the extended alphabet theory `𝒜.extendVars m n` (`main.tex:492-500`). -/
noncomputable def SMSOFormula.toKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) :
    {m n : ℕ} → (φ : SMSOFormula Ψ m n) → KSLA k (𝒜.extendVars m n) φ.State
  | m, n, .guard ψ x => (foWellFormedKSLA 𝒜 m n).product (guardBitKSLA 𝒜 ψ x)
  | m, n, .lt x y => (foWellFormedKSLA 𝒜 m n).product (ltBitKSLA 𝒜 x y)
  | m, n, .mem x X => (foWellFormedKSLA 𝒜 m n).product (memBitKSLA 𝒜 x X)
  | m, n, .not φ =>
    let _ := SMSOFormula.instFintypeState φ
    by
      classical
      exact (foWellFormedKSLA 𝒜 m n).product (φ.toKSLA 𝒜).complement
  | _, _, .and φ ψ => (φ.toKSLA 𝒜).product (ψ.toKSLA 𝒜)
  | _, _, .ex φ => projectFO 𝒜 (φ.toKSLA 𝒜)
  | _, _, .exSet φ => projectSO 𝒜 (φ.toKSLA 𝒜)

/-- Master invariant of `SMSOFormula.toKSLA`: an extended word `u` is accepted by
`φ.toKSLA 𝒜` iff `k + 1 ≤ u.length`, every first-order tag bit is `true` at a unique valid
position `v x`, and `φ` holds on the underlying word `u.map Prod.fst` under `(v, V)`. -/
theorem SMSOFormula.mem_language_toKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) :
    ∀ {m n : ℕ} (φ : SMSOFormula Ψ m n)
      (u : List (α × (Fin m → Bool) × (Fin n → Bool))),
      u ∈ (φ.toKSLA 𝒜).language ↔
        k + 1 ≤ u.length ∧
          ∃ v : Fin m → Fin (blockList k u).length,
            (∀ (t : Fin (blockList k u).length) (x : Fin m),
              (((blockList k u)[t.val]'t.isLt) (Fin.last k)).2.1 x = true ↔ v x = t) ∧
            φ.RealizeBlocks 𝒜 ((blockList k u).map (fun b j ↦ (b j).1))
              (fun x ↦ Fin.cast (List.length_map _).symm (v x))
              (fun X ↦ { t | (((blockList k u)[t.val]'(by simpa using t.isLt))
                (Fin.last k)).2.2 X = true }) := by
  intro m n φ
  induction φ with
  | @guard m n ψ x =>
    intro u
    change u ∈ ((foWellFormedKSLA 𝒜 m n).product (guardBitKSLA 𝒜 ψ x)).language ↔ _
    rw [KSLA.language_product, Set.mem_inter_iff, mem_language_foWellFormedKSLA,
      KSLA.mem_language_iff]
    constructor
    · rintro ⟨⟨hlen, v, hv⟩, ⟨qf, hqf, _, hr⟩⟩
      have hqf' : qf = true := hqf
      subst hqf'
      obtain ⟨t, hmod, hbit⟩ := (reachable_guardBitKSLA 𝒜 ψ x _).mp hr
      have hvt : v x = t := (hv t x).mp hbit
      refine ⟨hlen, v, hv, ?_⟩
      simpa [SMSOFormula.realizeBlocks_guard, hvt] using hmod
    · rintro ⟨hlen, v, hv, hreal⟩
      refine ⟨⟨hlen, v, hv⟩, ⟨true, rfl, hlen, (reachable_guardBitKSLA 𝒜 ψ x _).mpr ?_⟩⟩
      refine ⟨v x, ?_, (hv (v x) x).mpr rfl⟩
      simpa [SMSOFormula.realizeBlocks_guard] using hreal
  | @lt m n x y =>
    intro u
    change u ∈ ((foWellFormedKSLA 𝒜 m n).product (ltBitKSLA 𝒜 x y)).language ↔ _
    rw [KSLA.language_product, Set.mem_inter_iff, mem_language_foWellFormedKSLA,
      KSLA.mem_language_iff]
    constructor
    · rintro ⟨⟨hlen, v, hv⟩, ⟨qf, hqf, _, hr⟩⟩
      have hqf' : qf = 2 := hqf
      subst hqf'
      obtain ⟨t₁, t₂, hlt, hx, hy⟩ := (reachable_ltBitKSLA 𝒜 x y _).mp hr
      have hvx : v x = t₁ := (hv t₁ x).mp hx
      have hvy : v y = t₂ := (hv t₂ y).mp hy
      refine ⟨hlen, v, hv, ?_⟩
      simpa [SMSOFormula.realizeBlocks_lt, hvx, hvy] using hlt
    · rintro ⟨hlen, v, hv, hreal⟩
      refine ⟨⟨hlen, v, hv⟩, ⟨2, rfl, hlen, (reachable_ltBitKSLA 𝒜 x y _).mpr ?_⟩⟩
      exact ⟨v x, v y, by simpa [SMSOFormula.realizeBlocks_lt] using hreal,
        (hv (v x) x).mpr rfl, (hv (v y) y).mpr rfl⟩
  | @mem m n x X =>
    intro u
    change u ∈ ((foWellFormedKSLA 𝒜 m n).product (memBitKSLA 𝒜 x X)).language ↔ _
    rw [KSLA.language_product, Set.mem_inter_iff, mem_language_foWellFormedKSLA,
      KSLA.mem_language_iff]
    constructor
    · rintro ⟨⟨hlen, v, hv⟩, ⟨qf, hqf, _, hr⟩⟩
      have hqf' : qf = true := hqf
      subst hqf'
      obtain ⟨t, hx, hX⟩ := (reachable_memBitKSLA 𝒜 x X _).mp hr
      have hvx : v x = t := (hv t x).mp hx
      refine ⟨hlen, v, hv, ?_⟩
      simpa [SMSOFormula.realizeBlocks_mem, hvx] using hX
    · rintro ⟨hlen, v, hv, hreal⟩
      refine ⟨⟨hlen, v, hv⟩, ⟨true, rfl, hlen, (reachable_memBitKSLA 𝒜 x X _).mpr ?_⟩⟩
      exact ⟨v x, (hv (v x) x).mpr rfl, by simpa [SMSOFormula.realizeBlocks_mem] using hreal⟩
  | @not m n φ ih =>
    intro u
    classical
    change u ∈ ((foWellFormedKSLA 𝒜 m n).product (φ.toKSLA 𝒜).complement).language ↔ _
    rw [KSLA.language_product, Set.mem_inter_iff, mem_language_foWellFormedKSLA,
      KSLA.language_complement, Set.mem_sdiff, Set.mem_ofPred_eq, ih u]
    constructor
    · rintro ⟨⟨hlen, v, hv⟩, ⟨_, hnot⟩⟩
      refine ⟨hlen, v, hv, ?_⟩
      rw [SMSOFormula.realizeBlocks_not]
      intro hreal
      exact hnot ⟨hlen, v, hv, hreal⟩
    · rintro ⟨hlen, v, hv, hnotreal⟩
      rw [SMSOFormula.realizeBlocks_not] at hnotreal
      refine ⟨⟨hlen, v, hv⟩, ⟨hlen, ?_⟩⟩
      rintro ⟨_, v', hv', hreal'⟩
      have hv_eq : v' = v := funext fun x ↦ ((hv (v' x) x).mp ((hv' (v' x) x).mpr rfl)).symm
      subst hv_eq
      exact hnotreal hreal'
  | @and m n φ ψ ihφ ihψ =>
    intro u
    change u ∈ ((φ.toKSLA 𝒜).product (ψ.toKSLA 𝒜)).language ↔ _
    rw [KSLA.language_product, Set.mem_inter_iff, ihφ u, ihψ u]
    constructor
    · rintro ⟨⟨hlen, v, hv, hφ⟩, ⟨_, v', hv', hψ⟩⟩
      have hv_eq : v' = v := funext fun x ↦ ((hv (v' x) x).mp ((hv' (v' x) x).mpr rfl)).symm
      rw [hv_eq] at hψ
      refine ⟨hlen, v, hv, ?_⟩
      rw [SMSOFormula.realizeBlocks_and]
      exact ⟨hφ, hψ⟩
    · rintro ⟨hlen, v, hv, hboth⟩
      rw [SMSOFormula.realizeBlocks_and] at hboth
      exact ⟨⟨hlen, v, hv, hboth.1⟩, ⟨hlen, v, hv, hboth.2⟩⟩
  | @ex m n φ ih =>
    intro u
    change u ∈ (projectFO 𝒜 (φ.toKSLA 𝒜)).language ↔ _
    rw [KSLA.mem_language_iff]
    constructor
    · rintro ⟨qf, hqf, hlen, hr⟩
      obtain ⟨bits, hr'⟩ := (reachable_projectFO 𝒜 (φ.toKSLA 𝒜) u _ qf).mp hr
      have hu' : liftFOWord k u bits ∈ (φ.toKSLA 𝒜).language := by
        rw [KSLA.mem_language_iff]
        exact ⟨qf, hqf, by simpa [liftFOWord] using hlen, hr'⟩
      obtain ⟨_, v', hv', hreal'⟩ := (ih (liftFOWord k u bits)).mp hu'
      have hbl_len := length_blockList_liftFOWord k u bits
      have hmap_eq : (blockList k (liftFOWord k u bits)).map (fun b j ↦ (b j).1) =
          (blockList k u).map (fun b j ↦ (b j).1) := by
        apply List.ext_getElem
        · simp [hbl_len]
        · intro t h₁ h₂
          have ht : t < (blockList k u).length := by simpa using h₂
          simp only [List.getElem_map]
          exact (liftFOWord_block_spec k u bits ⟨t, ht⟩).1
      let v : Fin m → Fin (blockList k u).length := fun x ↦ Fin.cast hbl_len (v' x.castSucc)
      let i0 : Fin (blockList k u).length := Fin.cast hbl_len (v' (Fin.last m))
      have hv : ∀ (t : Fin (blockList k u).length) (x : Fin m),
          (((blockList k u)[t.val]'t.isLt) (Fin.last k)).2.1 x = true ↔ v x = t := by
        intro t x
        let t' : Fin (blockList k (liftFOWord k u bits)).length := Fin.cast hbl_len.symm t
        have h := hv' t' x.castSucc
        have hl := (liftFOWord_block_spec k u bits t).2
        have htag : (((blockList k (liftFOWord k u bits))[t'.val]'t'.isLt)
            (Fin.last k)).2.1 x.castSucc =
            (((blockList k u)[t.val]'t.isLt) (Fin.last k)).2.1 x := by
          have := congr_arg (fun p ↦ p.1 x.castSucc) hl
          simpa [t'] using this
        rw [htag] at h
        rw [h]
        exact ⟨fun heq ↦ by ext; simpa [v, t'] using congr_arg Fin.val heq,
          fun heq ↦ by ext; simpa [v, t'] using congr_arg Fin.val heq⟩
      refine ⟨hlen, v, hv, ?_⟩
      rw [SMSOFormula.realizeBlocks_ex]
      refine ⟨Fin.cast (List.length_map _).symm i0, ?_⟩
      refine (φ.realizeBlocks_congr 𝒜 hmap_eq ?_ ?_).mp hreal'
      · intro x
        refine Fin.lastCases ?_ ?_ x
        · simp [i0]
        · intro x'; simp [v]
      · intro X t₁ t₂ hval
        simp only [Set.mem_ofPred_eq]
        have ht₂ : t₂.val < (blockList k u).length := by simpa using t₂.isLt
        have hl := (liftFOWord_block_spec k u bits ⟨t₂.val, ht₂⟩).2
        have hget : (blockList k (liftFOWord k u bits))[t₁.val]'(by simpa using t₁.isLt) =
            (blockList k (liftFOWord k u bits))[t₂.val]'(by omega) := by congr 1
        rw [hget]
        exact iff_of_eq (congr_arg (fun p ↦ p.2 X = true) hl)
    · rintro ⟨hlen, v, hv, hreal⟩
      rw [SMSOFormula.realizeBlocks_ex] at hreal
      rcases hreal with ⟨i0, hi0⟩
      let i0' : Fin (blockList k u).length := Fin.cast (List.length_map _) i0
      let bits : Fin (blockList k u).length → Bool := fun t ↦ decide (i0' = t)
      have hbl_len := length_blockList_liftFOWord k u bits
      have hmap_eq : (blockList k u).map (fun b j ↦ (b j).1) =
          (blockList k (liftFOWord k u bits)).map (fun b j ↦ (b j).1) := by
        apply List.ext_getElem
        · simp [hbl_len]
        · intro t h₁ h₂
          have ht : t < (blockList k u).length := by simpa using h₁
          simp only [List.getElem_map]
          exact (liftFOWord_block_spec k u bits ⟨t, ht⟩).1.symm
      let v' : Fin (m + 1) → Fin (blockList k (liftFOWord k u bits)).length :=
        Fin.snoc (fun x ↦ Fin.cast hbl_len.symm (v x)) (Fin.cast hbl_len.symm i0')
      have hv' : ∀ (t : Fin (blockList k (liftFOWord k u bits)).length) (x : Fin (m + 1)),
          (((blockList k (liftFOWord k u bits))[t.val]'t.isLt) (Fin.last k)).2.1 x = true ↔
            v' x = t := by
        intro t x
        let t0 : Fin (blockList k u).length := Fin.cast hbl_len t
        have hl := (liftFOWord_block_spec k u bits t0).2
        have htag : (((blockList k (liftFOWord k u bits))[t.val]'t.isLt) (Fin.last k)).2.1 x =
            (Fin.snoc (α := fun _ ↦ Bool)
              (((blockList k u)[t0.val]'t0.isLt) (Fin.last k)).2.1 (bits t0)) x := by
          have := congr_arg (fun p ↦ p.1 x) hl
          simpa [t0] using this
        rw [htag]
        refine Fin.lastCases ?_ ?_ x
        · simp only [Fin.snoc_last, v', bits, decide_eq_true_eq]
          exact ⟨fun heq ↦ by ext; simpa [t0] using congr_arg Fin.val heq,
            fun heq ↦ by ext; simpa [t0] using congr_arg Fin.val heq⟩
        · intro x'
          simp only [Fin.snoc_castSucc, v']
          rw [hv t0 x']
          exact ⟨fun heq ↦ by ext; simpa [t0] using congr_arg Fin.val heq,
            fun heq ↦ by ext; simpa [t0] using congr_arg Fin.val heq⟩
      have htr : φ.RealizeBlocks 𝒜 ((blockList k (liftFOWord k u bits)).map (fun b j ↦ (b j).1))
          (fun x ↦ Fin.cast (List.length_map _).symm (v' x))
          (fun X ↦ { t | (((blockList k (liftFOWord k u bits))[t.val]'(by simpa using t.isLt))
            (Fin.last k)).2.2 X = true }) := by
        refine (φ.realizeBlocks_congr 𝒜 hmap_eq ?_ ?_).mp hi0
        · intro x
          refine Fin.lastCases ?_ ?_ x
          · simp [v', i0']
          · intro x'; simp [v']
        · intro X t₁ t₂ hval
          simp only [Set.mem_ofPred_eq]
          have ht₁ : t₁.val < (blockList k u).length := by simpa using t₁.isLt
          have hl := (liftFOWord_block_spec k u bits ⟨t₁.val, ht₁⟩).2
          have hget : (blockList k (liftFOWord k u bits))[t₂.val]'(by simpa using t₂.isLt) =
              (blockList k (liftFOWord k u bits))[t₁.val]'(by omega) := by
            congr 1; exact hval.symm
          rw [hget]
          exact iff_of_eq (congr_arg (fun p ↦ p.2 X = true) hl).symm
      have hu' : liftFOWord k u bits ∈ (φ.toKSLA 𝒜).language :=
        (ih (liftFOWord k u bits)).mpr ⟨by simpa [liftFOWord] using hlen, v', hv', htr⟩
      rw [KSLA.mem_language_iff] at hu'
      rcases hu' with ⟨qf, hqf, _, hr'⟩
      exact ⟨qf, hqf, hlen, (reachable_projectFO 𝒜 (φ.toKSLA 𝒜) u _ qf).mpr ⟨bits, hr'⟩⟩
  | @exSet m n φ ih =>
    intro u
    classical
    change u ∈ (projectSO 𝒜 (φ.toKSLA 𝒜)).language ↔ _
    rw [KSLA.mem_language_iff]
    constructor
    · rintro ⟨qf, hqf, hlen, hr⟩
      obtain ⟨bits, hr'⟩ := (reachable_projectSO 𝒜 (φ.toKSLA 𝒜) u _ qf).mp hr
      have hu' : liftSOWord k u bits ∈ (φ.toKSLA 𝒜).language := by
        rw [KSLA.mem_language_iff]
        exact ⟨qf, hqf, by simpa [liftSOWord] using hlen, hr'⟩
      obtain ⟨_, v', hv', hreal'⟩ := (ih (liftSOWord k u bits)).mp hu'
      have hbl_len := length_blockList_liftSOWord k u bits
      have hmap_eq : (blockList k (liftSOWord k u bits)).map (fun b j ↦ (b j).1) =
          (blockList k u).map (fun b j ↦ (b j).1) := by
        apply List.ext_getElem
        · simp [hbl_len]
        · intro t h₁ h₂
          have ht : t < (blockList k u).length := by simpa using h₂
          simp only [List.getElem_map]
          exact (liftSOWord_block_spec k u bits ⟨t, ht⟩).1
      let v : Fin m → Fin (blockList k u).length := fun x ↦ Fin.cast hbl_len (v' x)
      have hv : ∀ (t : Fin (blockList k u).length) (x : Fin m),
          (((blockList k u)[t.val]'t.isLt) (Fin.last k)).2.1 x = true ↔ v x = t := by
        intro t x
        let t' : Fin (blockList k (liftSOWord k u bits)).length := Fin.cast hbl_len.symm t
        have h := hv' t' x
        have hl := (liftSOWord_block_spec k u bits t).2
        have htag : (((blockList k (liftSOWord k u bits))[t'.val]'t'.isLt)
            (Fin.last k)).2.1 x =
            (((blockList k u)[t.val]'t.isLt) (Fin.last k)).2.1 x := by
          have := congr_arg (fun p ↦ p.1 x) hl
          simpa [t'] using this
        rw [htag] at h
        rw [h]
        exact ⟨fun heq ↦ by ext; simpa [v, t'] using congr_arg Fin.val heq,
          fun heq ↦ by ext; simpa [v, t'] using congr_arg Fin.val heq⟩
      refine ⟨hlen, v, hv, ?_⟩
      rw [SMSOFormula.realizeBlocks_exSet]
      let Sset : Set (Fin ((blockList k u).map (fun b j ↦ (b j).1)).length) :=
        { t | bits (Fin.cast (List.length_map _) t) = true }
      refine ⟨Sset, ?_⟩
      refine (φ.realizeBlocks_congr 𝒜 hmap_eq ?_ ?_).mp hreal'
      · intro x; simp [v]
      · intro X t₁ t₂ hval
        simp only [Set.mem_ofPred_eq]
        have ht₂ : t₂.val < (blockList k u).length := by simpa using t₂.isLt
        have hl := (liftSOWord_block_spec k u bits ⟨t₂.val, ht₂⟩).2
        have hget : (blockList k (liftSOWord k u bits))[t₁.val]'(by simpa using t₁.isLt) =
            (blockList k (liftSOWord k u bits))[t₂.val]'(by omega) := by congr 1
        rw [hget]
        have heq := congr_arg (fun p ↦ p.2 X) hl
        simp only at heq
        rw [heq]
        refine Fin.lastCases ?_ ?_ X
        · simp only [Fin.snoc_last, Sset, Set.mem_ofPred_eq]
          rfl
        · intro X'; simp
    · rintro ⟨hlen, v, hv, hreal⟩
      rw [SMSOFormula.realizeBlocks_exSet] at hreal
      rcases hreal with ⟨Sset, hSset⟩
      let bits : Fin (blockList k u).length → Bool :=
        fun t ↦ decide (Fin.cast (List.length_map _).symm t ∈ Sset)
      have hbl_len := length_blockList_liftSOWord k u bits
      have hmap_eq : (blockList k u).map (fun b j ↦ (b j).1) =
          (blockList k (liftSOWord k u bits)).map (fun b j ↦ (b j).1) := by
        apply List.ext_getElem
        · simp [hbl_len]
        · intro t h₁ h₂
          have ht : t < (blockList k u).length := by simpa using h₁
          simp only [List.getElem_map]
          exact (liftSOWord_block_spec k u bits ⟨t, ht⟩).1.symm
      let v' : Fin m → Fin (blockList k (liftSOWord k u bits)).length :=
        fun x ↦ Fin.cast hbl_len.symm (v x)
      have hv' : ∀ (t : Fin (blockList k (liftSOWord k u bits)).length) (x : Fin m),
          (((blockList k (liftSOWord k u bits))[t.val]'t.isLt) (Fin.last k)).2.1 x = true ↔
            v' x = t := by
        intro t x
        let t0 : Fin (blockList k u).length := Fin.cast hbl_len t
        have hl := (liftSOWord_block_spec k u bits t0).2
        have htag : (((blockList k (liftSOWord k u bits))[t.val]'t.isLt) (Fin.last k)).2.1 x =
            (((blockList k u)[t0.val]'t0.isLt) (Fin.last k)).2.1 x := by
          have := congr_arg (fun p ↦ p.1 x) hl
          simpa [t0] using this
        rw [htag, hv t0 x]
        exact ⟨fun heq ↦ by ext; simpa [v', t0] using congr_arg Fin.val heq,
          fun heq ↦ by ext; simpa [v', t0] using congr_arg Fin.val heq⟩
      have htr : φ.RealizeBlocks 𝒜 ((blockList k (liftSOWord k u bits)).map (fun b j ↦ (b j).1))
          (fun x ↦ Fin.cast (List.length_map _).symm (v' x))
          (fun X ↦ { t | (((blockList k (liftSOWord k u bits))[t.val]'(by simpa using t.isLt))
            (Fin.last k)).2.2 X = true }) := by
        refine (φ.realizeBlocks_congr 𝒜 hmap_eq ?_ ?_).mp hSset
        · intro x; simp [v']
        · intro X t₁ t₂ hval
          simp only [Set.mem_ofPred_eq]
          have ht₁ : t₁.val < (blockList k u).length := by simpa using t₁.isLt
          have hl := (liftSOWord_block_spec k u bits ⟨t₁.val, ht₁⟩).2
          have hget : (blockList k (liftSOWord k u bits))[t₂.val]'(by simpa using t₂.isLt) =
              (blockList k (liftSOWord k u bits))[t₁.val]'(by omega) := by
            congr 1; exact hval.symm
          rw [hget]
          have heq := congr_arg (fun p ↦ p.2 X) hl
          simp only at heq
          rw [heq]
          refine Fin.lastCases ?_ ?_ X
          · simp only [Fin.snoc_last, bits, decide_eq_true_eq]
            have hEq : (Fin.cast (List.length_map _).symm ⟨t₁.val, ht₁⟩ :
                Fin ((blockList k u).map (fun b j ↦ (b j).1)).length) = t₁ := by ext; rfl
            rw [hEq]
          · intro X'; simp
      have hu' : liftSOWord k u bits ∈ (φ.toKSLA 𝒜).language :=
        (ih (liftSOWord k u bits)).mpr ⟨by simpa [liftSOWord] using hlen, v', hv', htr⟩
      rw [KSLA.mem_language_iff] at hu'
      rcases hu' with ⟨qf, hqf, _, hr'⟩
      exact ⟨qf, hqf, hlen, (reachable_projectSO 𝒜 (φ.toKSLA 𝒜) u _ qf).mpr ⟨bits, hr'⟩⟩

/-- Exact equivalence for `encodeWord` (`main.tex:495-500`): for any word `w` with
`k + 1 ≤ w.length` and valuation `(v, V)`, `encodeWord k w v V` is accepted by `φ.toKSLA 𝒜`
if and only if `w, (v, V) ⊨ φ`. -/
theorem SMSOFormula.accepts_toKSLA_encodeWord (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    {m n : ℕ} (φ : SMSOFormula Ψ m n) (w : List α) (hw : k + 1 ≤ w.length)
    (v : Fin m → Fin (blockList k w).length)
    (V : Fin n → Set (Fin (blockList k w).length)) :
    encodeWord k w v V ∈ (φ.toKSLA 𝒜).language ↔ φ.Realize 𝒜 w v V := by
  rw [φ.mem_language_toKSLA 𝒜 (encodeWord k w v V), SMSOFormula.realize_iff]
  have hlen_enc : (encodeWord k w v V).length = w.length := length_encodeWord k w v V
  have hbl_len : (blockList k (encodeWord k w v V)).length = (blockList k w).length := by
    simp [length_blockList, hlen_enc]
  have hmap : (blockList k (encodeWord k w v V)).map (fun b j ↦ (b j).1) = blockList k w := by
    rw [← blockList_map_fst, map_fst_encodeWord]
  let v₀ : Fin m → Fin (blockList k (encodeWord k w v V)).length :=
    fun x ↦ Fin.cast hbl_len.symm (v x)
  have hv₀ : ∀ (t : Fin (blockList k (encodeWord k w v V)).length) (x : Fin m),
      (((blockList k (encodeWord k w v V))[t.val]'t.isLt) (Fin.last k)).2.1 x = true ↔
        v₀ x = t := by
    intro t x
    have h := (blockList_encodeWord_tag k w v V (Fin.cast hbl_len t)).2.1 x
    simp only [Fin.val_cast] at h
    rw [h]
    exact ⟨fun heq ↦ by ext; simpa [v₀] using congr_arg Fin.val heq,
      fun heq ↦ by ext; simpa [v₀] using congr_arg Fin.val heq⟩
  have hcongr : φ.RealizeBlocks 𝒜 ((blockList k (encodeWord k w v V)).map (fun b j ↦ (b j).1))
      (fun x ↦ Fin.cast (List.length_map _).symm (v₀ x))
      (fun X ↦ { t | (((blockList k (encodeWord k w v V))[t.val]'(by simpa using t.isLt))
        (Fin.last k)).2.2 X = true }) ↔
      φ.RealizeBlocks 𝒜 (blockList k w) v V := by
    refine φ.realizeBlocks_congr 𝒜 hmap (fun x ↦ rfl) ?_
    intro X t₁ t₂ hval
    simp only [Set.mem_ofPred_eq]
    have hget : (blockList k (encodeWord k w v V))[t₁.val]'(by simpa using t₁.isLt) =
        (blockList k (encodeWord k w v V))[t₂.val]'(by have := t₂.isLt; omega) := by
      congr 1
    rw [hget]
    exact (blockList_encodeWord_tag k w v V t₂).2.2 X
  constructor
  · rintro ⟨_, v', hv', hreal'⟩
    have hv_eq : v' = v₀ := funext fun x ↦ ((hv₀ (v' x) x).mp ((hv' (v' x) x).mpr rfl)).symm
    subst hv_eq
    exact hcongr.mp hreal'
  · intro hreal
    exact ⟨by omega, v₀, hv₀, hcongr.mpr hreal⟩

/-- Converting an S-MSO sentence `φ` to a `k`-SLA over the base alphabet theory `𝒜`
(dropping the empty `(Fin 0 → Bool) × (Fin 0 → Bool)` tag). -/
noncomputable def SMSOSentence.toKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (φ : SMSOSentence Ψ) : KSLA k 𝒜 φ.State where
  init := (SMSOFormula.toKSLA 𝒜 φ).init
  final := (SMSOFormula.toKSLA 𝒜 φ).final
  delta q q' := (SMSOFormula.toKSLA 𝒜 φ).delta q q' (Fin.elim0, Fin.elim0)

/-- `φ.toKSLA 𝒜` on an S-MSO sentence accepts the exact language of `φ`. -/
theorem SMSOSentence.language_toKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (φ : SMSOSentence Ψ) :
    (SMSOSentence.toKSLA 𝒜 φ).language = SMSOSentence.language 𝒜 φ := by
  have hreach : ∀ (q q' : φ.State) (w : List α),
      (SMSOSentence.toKSLA 𝒜 φ).Reachable q (blockList k w) q' ↔
        (SMSOFormula.toKSLA 𝒜 φ).Reachable q
          (blockList k (encodeWord k w Fin.elim0 Fin.elim0)) q' := by
    intro q q' w
    have hlen : (blockList k (encodeWord k w Fin.elim0 Fin.elim0)).length =
        (blockList k w).length := by
      simp [length_blockList, length_encodeWord]
    have hstep : ∀ (q₁ q₂ : φ.State) (t : Fin (blockList k w).length),
        let ht : t.val < (blockList k (encodeWord k w Fin.elim0 Fin.elim0)).length := by
          have := t.isLt; omega
        𝒜.models ((blockList k w)[t.val]'t.isLt) ((SMSOSentence.toKSLA 𝒜 φ).delta q₁ q₂) ↔
          (𝒜.extendVars 0 0).models ((blockList k (encodeWord k w Fin.elim0 Fin.elim0))[t.val]'ht)
            ((SMSOFormula.toKSLA 𝒜 φ).delta q₁ q₂) := by
      intro q₁ q₂ t ht
      rw [AlphabetTheory.models_extendTag]
      have hb := (blockList_encodeWord_tag k w Fin.elim0 Fin.elim0 t).1
      have htag : (((blockList k (encodeWord k w Fin.elim0 Fin.elim0))[t.val]'ht)
          (Fin.last k)).2 = (Fin.elim0, Fin.elim0) := by
        ext x <;> exact Fin.elim0 x
      rw [hb, htag]
      rfl
    rw [KSLA.reachable_iff_exists_seq, KSLA.reachable_iff_exists_seq]
    constructor
    · rintro ⟨r, hr0, hrl, hrstep⟩
      refine ⟨fun i ↦ r (Fin.cast (by rw [hlen]) i), ?_, ?_, ?_⟩
      · simpa using hr0
      · dsimp only
        have hcl : Fin.cast (by rw [hlen])
            (Fin.last (blockList k (encodeWord k w Fin.elim0 Fin.elim0)).length) =
            Fin.last (blockList k w).length := by ext; exact hlen
        rw [hcl]; exact hrl
      · intro t
        exact (hstep _ _ (Fin.cast hlen t)).mp (hrstep (Fin.cast hlen t))
    · rintro ⟨r, hr0, hrl, hrstep⟩
      refine ⟨fun i ↦ r (Fin.cast (by rw [hlen]) i), ?_, ?_, ?_⟩
      · simpa using hr0
      · dsimp only
        have hcl : Fin.cast (by rw [hlen]) (Fin.last (blockList k w).length) =
            Fin.last (blockList k (encodeWord k w Fin.elim0 Fin.elim0)).length := by
          ext; exact hlen.symm
        rw [hcl]; exact hrl
      · intro t
        exact (hstep _ _ t).mpr (hrstep (Fin.cast hlen.symm t))
  ext w
  rw [KSLA.mem_language_iff, SMSOSentence.mem_language_iff]
  constructor
  · rintro ⟨qf, hqf, hlen, hr⟩
    refine ⟨hlen, ?_⟩
    have hmem : encodeWord k w Fin.elim0 Fin.elim0 ∈ (SMSOFormula.toKSLA 𝒜 φ).language := by
      rw [KSLA.mem_language_iff]
      exact ⟨qf, hqf, by rw [length_encodeWord]; exact hlen, (hreach _ _ _).mp hr⟩
    exact (φ.accepts_toKSLA_encodeWord 𝒜 w hlen Fin.elim0 Fin.elim0).mp hmem
  · rintro ⟨hlen, hreal⟩
    have hmem := (φ.accepts_toKSLA_encodeWord 𝒜 w hlen Fin.elim0 Fin.elim0).mpr hreal
    rw [KSLA.mem_language_iff] at hmem
    rcases hmem with ⟨qf, hqf, _, hr⟩
    exact ⟨qf, hqf, hlen, (hreach _ _ _).mpr hr⟩

end SMSOToKSLA

/-! ### Part 2: `k`-SLA to S-MSO (`main.tex:502-508`) -/

section KSLAToSMSO

variable {α Ψ Q : Type*} {k : ℕ} {𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ}

/-- Computable translation from a `k`-SLA on `Fin r` with Boolean acceptance predicate to an
equivalent S-MSO sentence (`main.tex:502-508`). Variable `X_q` marks positions `t` where the
run is in state `q` after reading transition `t`. -/
def kslaFinToSMSO {r : ℕ} (init : Fin r) (final : Fin r → Bool)
    (delta : Fin r → Fin r → Ψ) : SMSOSentence Ψ :=
  let allStates : List (Fin r) := List.finRange r
  let partCov : SMSOFormula Ψ 1 r :=
    SMSOFormula.bigOr (allStates.map fun q ↦ .mem 0 q)
  let partDisj : SMSOFormula Ψ 1 r :=
    SMSOFormula.bigAnd (allStates.flatMap fun q₁ ↦
      (allStates.filter fun q₂ ↦ decide (q₁ ≠ q₂)).map fun q₂ ↦
        .not (.and (.mem 0 q₁) (.mem 0 q₂)))
  let initCond : SMSOFormula Ψ 1 r :=
    SMSOFormula.imp (SMSOFormula.first 0)
      (SMSOFormula.bigOr (allStates.map fun q ↦ .and (.mem 0 q) (.guard (delta init q) 0)))
  let stepCond : SMSOFormula Ψ 2 r :=
    SMSOFormula.imp (SMSOFormula.succ 0 1)
      (SMSOFormula.bigOr (allStates.flatMap fun q₁ ↦
        allStates.map fun q₂ ↦
          .and (.mem 0 q₁) (.and (.mem 1 q₂) (.guard (delta q₁ q₂) 1))))
  let finalCond : SMSOFormula Ψ 1 r :=
    SMSOFormula.imp (SMSOFormula.last 0)
      (SMSOFormula.bigOr ((allStates.filter fun q ↦ final q).map fun q ↦ .mem 0 q))
  SMSOFormula.exSets
    (.and (SMSOFormula.all partCov)
      (.and (SMSOFormula.all partDisj)
        (.and (SMSOFormula.all initCond)
          (.and (SMSOFormula.all (SMSOFormula.all stepCond))
            (SMSOFormula.all finalCond)))))

/-- `kslaFinToSMSO` commutes with uniform guard substitution. -/
theorem kslaFinToSMSO_eq_mapGuard {Ψ₁ Ψ₂ : Type*} {r : ℕ} (f : Ψ₁ → Ψ₂)
    (init : Fin r) (final : Fin r → Bool) (delta : Fin r → Fin r → Ψ₁) :
    kslaFinToSMSO init final (fun q₁ q₂ ↦ f (delta q₁ q₂)) =
      SMSOFormula.mapGuard f (kslaFinToSMSO init final delta) := by
  simp only [kslaFinToSMSO, SMSOFormula.mapGuard_exSets, SMSOFormula.mapGuard_and,
    SMSOFormula.mapGuard_all, SMSOFormula.mapGuard_imp, SMSOFormula.mapGuard_first,
    SMSOFormula.mapGuard_last, SMSOFormula.mapGuard_succ, SMSOFormula.mapGuard_bigOr,
    SMSOFormula.mapGuard_bigAnd, List.map_map, List.map_flatMap]
  rfl

/-- Correctness of `kslaFinToSMSO`: for any `k`-SLA on `Fin r`, the translated S-MSO sentence
accepts the exact same language. -/
theorem language_kslaFinToSMSO {r : ℕ} (S : KSLA k 𝒜 (Fin r)) (finalB : Fin r → Bool)
    (hfin : ∀ q, finalB q = true ↔ q ∈ S.final) :
    SMSOSentence.language 𝒜 (kslaFinToSMSO S.init finalB S.delta) = S.language := by
  have hsnoc1 : ∀ {n : ℕ} (t : Fin n),
      (Fin.snoc (α := fun _ ↦ Fin n) Fin.elim0 t) 0 = t := by
    intro n t
    rw [show (0 : Fin 1) = Fin.last 0 from rfl]
    exact Fin.snoc_last (α := fun _ ↦ Fin n) t Fin.elim0
  have hsnoc20 : ∀ {n : ℕ} (t₁ t₂ : Fin n),
      (Fin.snoc (α := fun _ ↦ Fin n) (Fin.snoc Fin.elim0 t₁) t₂) 0 = t₁ := by
    intro n t₁ t₂
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
      Fin.snoc_castSucc (α := fun _ ↦ Fin n)]
    exact hsnoc1 t₁
  have hsnoc21 : ∀ {n : ℕ} (t₁ t₂ : Fin n),
      (Fin.snoc (α := fun _ ↦ Fin n) (Fin.snoc Fin.elim0 t₁) t₂) 1 = t₂ := by
    intro n t₁ t₂
    rw [show (1 : Fin 2) = Fin.last 1 from rfl]
    exact Fin.snoc_last (α := fun _ ↦ Fin n) t₂ (Fin.snoc Fin.elim0 t₁)
  ext w
  rw [SMSOSentence.mem_language_iff, KSLA.mem_language_iff]
  constructor
  · rintro ⟨hlen, hreal⟩
    have hne : blockList k w ≠ [] := (blockList_ne_nil_iff k w).mpr hlen
    have hpos : 0 < (blockList k w).length := List.length_pos_iff.mpr hne
    rw [SMSOFormula.realize_iff, kslaFinToSMSO, SMSOFormula.realizeBlocks_exSets] at hreal
    rcases hreal with ⟨W, hW⟩
    simp only [SMSOFormula.realizeBlocks_and] at hW
    rcases hW with ⟨hcov, hdisj, hinit, hstep, hlast⟩
    simp only [SMSOFormula.realizeBlocks_all, SMSOFormula.realizeBlocks_bigOr,
      SMSOFormula.realizeBlocks_bigAnd, SMSOFormula.realizeBlocks_imp,
      SMSOFormula.realizeBlocks_first, SMSOFormula.realizeBlocks_last,
      SMSOFormula.realizeBlocks_succ, List.mem_map, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq] at hcov hdisj hinit hstep hlast
    have hexQ : ∀ t : Fin (blockList k w).length, ∃ q : Fin r, t ∈ W q := by
      intro t
      rcases hcov t with ⟨_, ⟨q, rfl⟩, hqt⟩
      rw [SMSOFormula.realizeBlocks_mem, hsnoc1] at hqt
      exact ⟨q, hqt⟩
    have huniqQ : ∀ (t : Fin (blockList k w).length) (q₁ q₂ : Fin r),
        t ∈ W q₁ → t ∈ W q₂ → q₁ = q₂ := by
      intro t q₁ q₂ h1 h2
      by_contra hne_q
      have hbad := hdisj t _ ⟨q₁, ⟨q₂, hne_q, rfl⟩⟩
      rw [SMSOFormula.realizeBlocks_not, SMSOFormula.realizeBlocks_and,
        SMSOFormula.realizeBlocks_mem, SMSOFormula.realizeBlocks_mem, hsnoc1] at hbad
      exact hbad ⟨h1, h2⟩
    let stateAt : Fin (blockList k w).length → Fin r := fun t ↦ Classical.choose (hexQ t)
    have hstateAt : ∀ t, t ∈ W (stateAt t) := fun t ↦ Classical.choose_spec (hexQ t)
    let lastIdx : Fin (blockList k w).length := ⟨(blockList k w).length - 1, by omega⟩
    let runSeq : Fin ((blockList k w).length + 1) → Fin r :=
      Fin.cons S.init stateAt
    have hqf : stateAt lastIdx ∈ S.final := by
      have hl := hlast lastIdx (by rw [hsnoc1]; simp [lastIdx]; omega)
      rcases hl with ⟨_, ⟨q, hqb, rfl⟩, hqt⟩
      rw [SMSOFormula.realizeBlocks_mem, hsnoc1] at hqt
      have heq := huniqQ lastIdx (stateAt lastIdx) q (hstateAt lastIdx) hqt
      rw [heq]
      exact (hfin q).mp hqb
    refine ⟨stateAt lastIdx, hqf, hlen, (S.reachable_iff_exists_seq _ _ _).mpr ?_⟩
    refine ⟨runSeq, rfl, ?_, ?_⟩
    · have : (Fin.last (blockList k w).length : Fin ((blockList k w).length + 1)) =
          lastIdx.succ := by ext; simp [lastIdx]; omega
      rw [this]
      simp [runSeq]
    · intro t
      by_cases ht0 : t.val = 0
      · have ht_eq : t = ⟨0, hpos⟩ := Fin.ext ht0
        have h0 := hinit ⟨0, hpos⟩ (by rw [hsnoc1])
        rcases h0 with ⟨_, ⟨q, rfl⟩, hboth⟩
        rw [SMSOFormula.realizeBlocks_and, SMSOFormula.realizeBlocks_mem,
          SMSOFormula.realizeBlocks_guard, hsnoc1] at hboth
        rcases hboth with ⟨hqt, hmod⟩
        have heq := huniqQ ⟨0, hpos⟩ (stateAt ⟨0, hpos⟩) q (hstateAt ⟨0, hpos⟩) hqt
        have hrun1 : runSeq t.succ = q := by
          rw [ht_eq]
          exact (Fin.cons_succ (α := fun _ ↦ Fin r) S.init stateAt ⟨0, hpos⟩).trans heq
        have hrun0 : runSeq t.castSucc = S.init := by
          have : t.castSucc = 0 := Fin.ext ht0
          rw [this]
          rfl
        rw [hrun0, hrun1, ht_eq]
        exact hmod
      · let prev : Fin (blockList k w).length := ⟨t.val - 1, by omega⟩
        have hs := hstep prev t (by rw [hsnoc20, hsnoc21]; simp [prev]; omega)
        rcases hs with ⟨_, ⟨q₁, q₂, rfl⟩, hall⟩
        rw [SMSOFormula.realizeBlocks_and, SMSOFormula.realizeBlocks_and,
          SMSOFormula.realizeBlocks_mem, SMSOFormula.realizeBlocks_mem,
          SMSOFormula.realizeBlocks_guard, hsnoc20, hsnoc21] at hall
        rcases hall with ⟨hq1, hq2, hmod⟩
        have heq1 := huniqQ prev (stateAt prev) q₁ (hstateAt prev) hq1
        have heq2 := huniqQ t (stateAt t) q₂ (hstateAt t) hq2
        have hr1 : runSeq t.castSucc = q₁ := by
          have : t.castSucc = prev.succ := by ext; simp [prev]; omega
          rw [this]
          simpa [runSeq] using heq1
        have hr2 : runSeq t.succ = q₂ := by
          simpa [runSeq] using heq2
        rw [hr1, hr2]
        exact hmod
  · rintro ⟨qf, hqf, hlen, hr⟩
    refine ⟨hlen, ?_⟩
    rw [S.reachable_iff_exists_seq] at hr
    rcases hr with ⟨runSeq, hr0, hrl, hrstep⟩
    rw [SMSOFormula.realize_iff, kslaFinToSMSO, SMSOFormula.realizeBlocks_exSets]
    let W : Fin r → Set (Fin (blockList k w).length) := fun q ↦ { t | runSeq t.succ = q }
    refine ⟨W, ?_⟩
    simp only [SMSOFormula.realizeBlocks_and, SMSOFormula.realizeBlocks_all,
      SMSOFormula.realizeBlocks_bigOr, SMSOFormula.realizeBlocks_bigAnd,
      SMSOFormula.realizeBlocks_imp, SMSOFormula.realizeBlocks_first,
      SMSOFormula.realizeBlocks_last, SMSOFormula.realizeBlocks_succ,
      List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t
      refine ⟨.mem 0 (runSeq t.succ), ⟨runSeq t.succ, rfl⟩, ?_⟩
      rw [SMSOFormula.realizeBlocks_mem, hsnoc1]
      rfl
    · rintro t _ ⟨q₁, ⟨q₂, hne, rfl⟩⟩
      rw [SMSOFormula.realizeBlocks_not, SMSOFormula.realizeBlocks_and,
        SMSOFormula.realizeBlocks_mem, SMSOFormula.realizeBlocks_mem, hsnoc1]
      rintro ⟨h1, h2⟩
      exact hne (h1.symm.trans h2)
    · intro t ht0
      rw [hsnoc1] at ht0
      refine ⟨.and (.mem 0 (runSeq t.succ)) (.guard (S.delta S.init (runSeq t.succ)) 0),
        ⟨runSeq t.succ, rfl⟩, ?_⟩
      rw [SMSOFormula.realizeBlocks_and, SMSOFormula.realizeBlocks_mem,
        SMSOFormula.realizeBlocks_guard, hsnoc1]
      refine ⟨rfl, ?_⟩
      have h0 := hrstep t
      have hcast : runSeq t.castSucc = S.init := by
        have : t.castSucc = 0 := by ext; exact ht0
        rw [this, hr0]
      rw [hcast] at h0
      exact h0
    · intro t₁ t₂ hsucc
      rw [hsnoc20, hsnoc21] at hsucc
      refine ⟨.and (.mem 0 (runSeq t₁.succ))
        (.and (.mem 1 (runSeq t₂.succ)) (.guard (S.delta (runSeq t₁.succ) (runSeq t₂.succ)) 1)),
        ⟨runSeq t₁.succ, runSeq t₂.succ, rfl⟩, ?_⟩
      rw [SMSOFormula.realizeBlocks_and, SMSOFormula.realizeBlocks_and,
        SMSOFormula.realizeBlocks_mem, SMSOFormula.realizeBlocks_mem,
        SMSOFormula.realizeBlocks_guard, hsnoc20, hsnoc21]
      refine ⟨rfl, rfl, ?_⟩
      have hs := hrstep t₂
      have hcast : t₂.castSucc = t₁.succ := by ext; simp [hsucc]
      rw [hcast] at hs
      exact hs
    · intro t htlast
      rw [hsnoc1] at htlast
      have hsucc_last : t.succ = Fin.last (blockList k w).length := by
        ext; simp [Fin.last, htlast]
      have hfin_t : runSeq t.succ ∈ S.final := by rw [hsucc_last, hrl]; exact hqf
      refine ⟨.mem 0 (runSeq t.succ), ⟨runSeq t.succ, (hfin _).mpr hfin_t, rfl⟩, ?_⟩
      rw [SMSOFormula.realizeBlocks_mem, hsnoc1]
      rfl

/-- Translation from any finite `k`-SLA `S` to an equivalent S-MSO sentence
(`main.tex:502-508`). -/
noncomputable def KSLA.toSMSO [Fintype Q] (S : KSLA k 𝒜 Q) : SMSOSentence Ψ := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  exact kslaFinToSMSO (e S.init) (fun i ↦ decide (e.symm i ∈ S.final))
    (fun i j ↦ S.delta (e.symm i) (e.symm j))

/-- `S.toSMSO` defines the exact same language as `S` (`main.tex:502-508`). -/
theorem KSLA.language_toSMSO [Fintype Q] (S : KSLA k 𝒜 Q) :
    SMSOSentence.language 𝒜 S.toSMSO = S.language := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let S' : KSLA k 𝒜 (Fin (Fintype.card Q)) :=
    { init := e S.init
      final := { i | e.symm i ∈ S.final }
      delta := fun i j ↦ S.delta (e.symm i) (e.symm j) }
  have h1 : SMSOSentence.language 𝒜 S.toSMSO = S'.language := by
    rw [KSLA.toSMSO]
    exact language_kslaFinToSMSO S' (fun i ↦ decide (e.symm i ∈ S.final))
      (fun i ↦ by simp [S'])
  rw [h1]
  have hreach : ∀ (q₁ q₂ : Q) (bs : List (Fin (k + 1) → α)),
      S'.Reachable (e q₁) bs (e q₂) ↔ S.Reachable q₁ bs q₂ := by
    intro q₁ q₂ bs
    induction bs generalizing q₁ with
    | nil => simp
    | cons b bs ih =>
      simp only [KSLA.reachable_cons]
      constructor
      · rintro ⟨i, hi, hrest⟩
        refine ⟨e.symm i, ?_, (ih (e.symm i)).mp (by simpa using hrest)⟩
        simpa [S'] using hi
      · rintro ⟨q, hq, hrest⟩
        exact ⟨e q, by simpa [S'] using hq, (ih q).mpr hrest⟩
  ext w
  rw [KSLA.mem_language_iff, KSLA.mem_language_iff]
  constructor
  · rintro ⟨i, hi, hlen, hr⟩
    refine ⟨e.symm i, hi, hlen, (hreach S.init (e.symm i) _).mp (by simpa [S'] using hr)⟩
  · rintro ⟨qf, hqf, hlen, hr⟩
    exact ⟨e qf, by simpa [S'] using hqf, hlen, (hreach S.init qf _).mpr hr⟩

/-- Expressive equivalence between S-MSO sentences and finite `k`-SLAs (`main.tex:492-508`). -/
theorem smso_iff_ksla_expressive (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (L : Set (List α)) :
    (∃ φ : SMSOSentence Ψ, SMSOSentence.language 𝒜 φ = L) ↔
      ∃ (Q : Type) (_ : Fintype Q) (S : KSLA k 𝒜 Q), S.language = L := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.State, inferInstance, SMSOSentence.toKSLA 𝒜 φ, SMSOSentence.language_toKSLA 𝒜 φ⟩
  · rintro ⟨Q, _, S, rfl⟩
    exact ⟨S.toSMSO, S.language_toSMSO⟩

end KSLAToSMSO

end Papers.arxiv_2209_04244

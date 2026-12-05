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

public import Papers.arxiv_2210_15642.Generator
public import Papers.arxiv_2210_15642.TransducerOps

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear 1-reversal counter simulation of 3-counter machines (Section 3, Step V preliminaries)

This module formalizes the Hartmanis–Hopcroft simulation of nondeterministic input-reading
3-counter machines (`ReadCM3`) by two linear 1-reversal (L1R) counters operating on the
separated generator language `G_# = {0^n 1^n 2}^*` via prime-power encoding `2^{c₀} 3^{c₁} 5^{c₂}`.

* `ReadCM3Instr`, `ReadCM3`, `ReadCM3.Accepts`: 3-counter machines with an input-reading
  instruction.
* `exists_l1r_of_readCM3`: simulates any finite-state `ReadCM3` using two binary rational
  transductions `T₁, T₂` applied to `genLangSep 0 1 2` and an output morphism `α`.
* `mem_genLang_append_ab_iff`, `not_mem_genLang_cons_b`, `mem_genLang_cons_ab_iff`:
  generator-language block decomposition lemmas used in `HartmanisHopcroft.lean`.
-/

public section

namespace Papers.arxiv_2210_15642

section PrimeAndGeneratorHelpers

/-- The three prime bases `2, 3, 5` used to encode three counters into a single register. -/
private def primeOf : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 5

private theorem primeOf_pos (r : Fin 3) : 0 < primeOf r := by
  fin_cases r <;> decide

private theorem primeOf_le_five (r : Fin 3) : primeOf r ≤ 5 := by
  fin_cases r <;> decide

/-- Prime-power encoding `2^{c 0} · 3^{c 1} · 5^{c 2}` of three counter values. -/
private def encode3 (c : Fin 3 → ℕ) : ℕ :=
  2 ^ c 0 * 3 ^ c 1 * 5 ^ c 2

private theorem encode3_update_inc (c : Fin 3 → ℕ) (r : Fin 3) :
    encode3 (Function.update c r (c r + 1)) = primeOf r * encode3 c := by
  fin_cases r <;> simp [encode3, primeOf, pow_succ] <;> ring

private theorem primeOf_dvd_encode3_iff (c : Fin 3 → ℕ) (r : Fin 3) :
    primeOf r ∣ encode3 c ↔ c r ≠ 0 := by
  match r with
  | ⟨0, _⟩ =>
    change 2 ∣ 2 ^ c 0 * 3 ^ c 1 * 5 ^ c 2 ↔ c 0 ≠ 0
    constructor
    · intro hdvd h0
      rw [h0, pow_zero, one_mul] at hdvd
      rcases Nat.prime_two.dvd_mul.mp hdvd with h3 | h5
      · exact absurd (Nat.prime_two.dvd_of_dvd_pow h3) (by decide)
      · exact absurd (Nat.prime_two.dvd_of_dvd_pow h5) (by decide)
    · intro hne
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [hk, pow_succ]
      exact ⟨2 ^ k * 3 ^ c 1 * 5 ^ c 2, by ring⟩
  | ⟨1, _⟩ =>
    change 3 ∣ 2 ^ c 0 * 3 ^ c 1 * 5 ^ c 2 ↔ c 1 ≠ 0
    constructor
    · intro hdvd h0
      rw [h0, pow_zero, mul_one] at hdvd
      rcases Nat.prime_three.dvd_mul.mp hdvd with h2 | h5
      · exact absurd (Nat.prime_three.dvd_of_dvd_pow h2) (by decide)
      · exact absurd (Nat.prime_three.dvd_of_dvd_pow h5) (by decide)
    · intro hne
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [hk, pow_succ]
      exact ⟨2 ^ c 0 * 3 ^ k * 5 ^ c 2, by ring⟩
  | ⟨2, _⟩ =>
    change 5 ∣ 2 ^ c 0 * 3 ^ c 1 * 5 ^ c 2 ↔ c 2 ≠ 0
    constructor
    · intro hdvd h0
      rw [h0, pow_zero, mul_one] at hdvd
      rcases Nat.prime_five.dvd_mul.mp hdvd with h2 | h3
      · exact absurd (Nat.prime_five.dvd_of_dvd_pow h2) (by decide)
      · exact absurd (Nat.prime_five.dvd_of_dvd_pow h3) (by decide)
    · intro hne
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [hk, pow_succ]
      exact ⟨2 ^ c 0 * 3 ^ c 1 * 5 ^ k, by ring⟩

private theorem encode3_div_primeOf (c : Fin 3 → ℕ) (r : Fin 3) (h : c r ≠ 0) :
    encode3 c / primeOf r = encode3 (Function.update c r (c r - 1)) := by
  have heq : encode3 c = primeOf r * encode3 (Function.update c r (c r - 1)) := by
    have hupd : Function.update (Function.update c r (c r - 1)) r ((c r - 1) + 1) = c := by
      funext i
      by_cases hi : i = r
      · subst hi; simp; omega
      · simp [hi]
    have hinc := encode3_update_inc (Function.update c r (c r - 1)) r
    simp only [Function.update_self] at hinc
    rw [hupd] at hinc
    exact hinc
  rw [heq, Nat.mul_div_cancel_left _ (primeOf_pos r)]

private theorem append_cons_eq_of_not_mem {A : Type*} {sep : A} :
    ∀ {p₁ p₂ q₁ q₂ : List A}, sep ∉ p₁ → sep ∉ p₂ →
      p₁ ++ sep :: q₁ = p₂ ++ sep :: q₂ → p₁ = p₂ ∧ q₁ = q₂
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], c :: _, _, _, _, hp₂, h =>
    absurd (List.cons.inj h).1 (fun h' => hp₂ (h' ▸ List.mem_cons_self))
  | c :: _, [], _, _, hp₁, _, h =>
    absurd (List.cons.inj h).1.symm (fun h' => hp₁ (h' ▸ List.mem_cons_self))
  | c₁ :: p₁, c₂ :: p₂, q₁, q₂, hp₁, hp₂, h => by
    rcases List.cons.inj h with ⟨rfl, htail⟩
    have ⟨hp, hq⟩ := append_cons_eq_of_not_mem (fun hm => hp₁ (List.mem_cons_of_mem _ hm))
      (fun hm => hp₂ (List.mem_cons_of_mem _ hm)) htail
    exact ⟨congrArg _ hp, hq⟩

private theorem mem_genLangSep_block_cons {A : Type*} {a b sep : A}
    (hab : a ≠ b) (has : a ≠ sep) (hbs : b ≠ sep) (m n : ℕ) (rest : List A) :
    List.replicate m a ++ List.replicate n b ++ [sep] ++ rest ∈ genLangSep a b sep ↔
      m = n ∧ rest ∈ genLangSep a b sep := by
  classical
  constructor
  · intro h
    obtain ⟨ns, hns⟩ := (mem_genLangSep_iff a b sep _).mp h
    cases ns with
    | nil =>
      simp only [List.map_nil, List.flatten_nil] at hns
      have hmem : sep ∈ ([] : List A) := hns ▸ (by simp)
      simp at hmem
    | cons k ns' =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.singleton_append] at hns
      have hno1 : sep ∉ List.replicate m a ++ List.replicate n b := by
        simp only [List.mem_append, List.mem_replicate, not_or, not_and]
        exact ⟨fun _ h' => has h'.symm, fun _ h' => hbs h'.symm⟩
      have hno2 : sep ∉ List.replicate k a ++ List.replicate k b := by
        simp only [List.mem_append, List.mem_replicate, not_or, not_and]
        exact ⟨fun _ h' => has h'.symm, fun _ h' => hbs h'.symm⟩
      have hsp := append_cons_eq_of_not_mem hno1 hno2 (by simpa [List.append_assoc] using hns)
      have hca := congrArg (List.count a) hsp.1
      have hcb := congrArg (List.count b) hsp.1
      simp only [List.count_append, List.count_replicate_self, List.count_replicate,
        beq_iff_eq, hab, hab.symm, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hca hcb
      refine ⟨hca.trans hcb.symm, (mem_genLangSep_iff a b sep rest).mpr ⟨ns', ?_⟩⟩
      simpa [List.append_assoc] using hsp.2
  · rintro ⟨rfl, hrest⟩
    obtain ⟨ns, rfl⟩ := (mem_genLangSep_iff a b sep rest).mp hrest
    refine (mem_genLangSep_iff a b sep _).mpr ⟨m :: ns, ?_⟩
    simp [List.append_assoc]

private theorem replicate_eq_append_of_head_ne {A : Type*} {x : A} :
    ∀ {r s : ℕ} {t₁ t₂ : List A},
      (t₁ = [] ∨ ∃ c u, t₁ = c :: u ∧ c ≠ x) →
      (t₂ = [] ∨ ∃ c u, t₂ = c :: u ∧ c ≠ x) →
      List.replicate r x ++ t₁ = List.replicate s x ++ t₂ → r = s ∧ t₁ = t₂
  | 0, 0, _, _, _, _, h => ⟨rfl, h⟩
  | 0, s + 1, t₁, _, ht₁, _, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
    rcases ht₁ with rfl | ⟨c, u, rfl, hne⟩
    · simp at h
    · exact absurd (List.cons.inj h).1 hne
  | r + 1, 0, _, t₂, _, ht₂, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
    rcases ht₂ with rfl | ⟨c, u, rfl, hne⟩
    · simp at h
    · exact absurd (List.cons.inj h).1.symm hne
  | r + 1, s + 1, t₁, t₂, ht₁, ht₂, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
    have ⟨hrs, ht⟩ := replicate_eq_append_of_head_ne ht₁ ht₂ h.2
    exact ⟨congrArg Nat.succ hrs, ht⟩

/-- Decompose a leading positive block `a^r b^s` in `genLang a b` when the remainder is empty
or begins with `a`. -/
theorem mem_genLang_append_ab_iff {A : Type*} {a b : A} (hab : a ≠ b)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {rest : List A}
    (hstart : rest = [] ∨ ∃ t, rest = a :: t) :
    List.replicate r a ++ List.replicate s b ++ rest ∈ genLang a b ↔
      r = s ∧ rest ∈ genLang a b := by
  constructor
  · intro h
    obtain ⟨ns, hns⟩ := (mem_genLang_iff a b _).mp h
    let ns' := ns.filter (0 < ·)
    have hflat_eq : (ns'.map fun n => List.replicate n a ++ List.replicate n b).flatten =
        (ns.map fun n => List.replicate n a ++ List.replicate n b).flatten := by
      dsimp only [ns']; clear hns
      induction ns with
      | nil => rfl
      | cons k t ih =>
        cases k with
        | zero => simp [ih]
        | succ k => simp [ih]
    rw [← hflat_eq] at hns
    have hpos : ∀ k ∈ ns', 0 < k := fun k hk => of_decide_eq_true (List.mem_filter.mp hk).2
    cases hns' : ns' with
    | nil =>
      rw [hns'] at hns
      have hlen := congrArg List.length hns
      simp at hlen; omega
    | cons k tail =>
      rw [hns'] at hns hpos
      have hk : 0 < k := hpos k List.mem_cons_self
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hns
      have htail_start :
          (tail.map fun n => List.replicate n a ++ List.replicate n b).flatten = [] ∨
          ∃ t, (tail.map fun n => List.replicate n a ++ List.replicate n b).flatten = a :: t := by
        cases tail with
        | nil => exact Or.inl rfl
        | cons k₂ tail₂ =>
          have hk₂ : 0 < k₂ := hpos k₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk₂)
          exact Or.inr ⟨List.replicate k₂' a ++ List.replicate (k₂' + 1) b ++
            (tail₂.map fun n => List.replicate n a ++ List.replicate n b).flatten,
            by simp [List.replicate_succ, List.append_assoc]⟩
      have hb1 : ∃ c u, List.replicate s b ++ rest = c :: u ∧ c ≠ a := by
        obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
        exact ⟨b, List.replicate s' b ++ rest, by simp [List.replicate_succ], hab.symm⟩
      have hb2 : ∃ c u, List.replicate k b ++
            (tail.map fun n => List.replicate n a ++ List.replicate n b).flatten = c :: u ∧
              c ≠ a := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        exact ⟨b, List.replicate k' b ++
          (tail.map fun n => List.replicate n a ++ List.replicate n b).flatten,
          by simp [List.replicate_succ], hab.symm⟩
      have ⟨hrk, hrest_b⟩ := replicate_eq_append_of_head_ne (Or.inr hb1) (Or.inr hb2) hns
      have hrest1 : rest = [] ∨ ∃ c u, rest = c :: u ∧ c ≠ b :=
        hstart.imp id fun ⟨t, ht⟩ => ⟨a, t, ht, hab⟩
      have hrest2 :
          (tail.map fun n => List.replicate n a ++ List.replicate n b).flatten = [] ∨
          ∃ c u, (tail.map fun n => List.replicate n a ++ List.replicate n b).flatten = c :: u ∧
            c ≠ b :=
        htail_start.imp id fun ⟨t, ht⟩ => ⟨a, t, ht, hab⟩
      have ⟨hsk, hrest_eq⟩ := replicate_eq_append_of_head_ne hrest1 hrest2 hrest_b
      exact ⟨hrk.trans hsk.symm, (mem_genLang_iff a b rest).mpr ⟨tail, hrest_eq⟩⟩
  · rintro ⟨rfl, hrest⟩
    obtain ⟨ns, rfl⟩ := (mem_genLang_iff a b rest).mp hrest
    exact (mem_genLang_iff a b _).mpr ⟨r :: ns, by simp [List.append_assoc]⟩

/-- No word in `genLang a b` begins with `b`. -/
theorem not_mem_genLang_cons_b {A : Type*} {a b : A} (hab : a ≠ b) (t : List A) :
    b :: t ∉ genLang a b := by
  intro h
  obtain ⟨ns, hns⟩ := (mem_genLang_iff a b _).mp h
  have hgen : ∀ l : List ℕ,
      (l.map fun n => List.replicate n a ++ List.replicate n b).flatten ≠ b :: t := by
    intro l
    induction l with
    | nil => simp
    | cons k rest ih =>
      cases k with
      | zero => simpa using ih
      | succ k =>
        simp only [List.map_cons, List.flatten_cons, List.replicate_succ, List.cons_append]
        intro heq; exact hab (List.cons.inj heq).1
  exact hgen ns hns.symm

/-- Prepending a single `[a, b]` pair preserves membership in `genLang a b` for any suffix. -/
theorem mem_genLang_cons_ab_iff {A : Type*} {a b : A} (hab : a ≠ b) (rest : List A) :
    a :: b :: rest ∈ genLang a b ↔ rest ∈ genLang a b := by
  constructor
  · intro h
    obtain ⟨ns, hns⟩ := (mem_genLang_iff a b _).mp h
    let ns' := ns.filter (0 < ·)
    have hflat_eq : (ns'.map fun n => List.replicate n a ++ List.replicate n b).flatten =
        (ns.map fun n => List.replicate n a ++ List.replicate n b).flatten := by
      dsimp only [ns']; clear hns
      induction ns with
      | nil => rfl
      | cons k t ih =>
        cases k with
        | zero => simp [ih]
        | succ k => simp [ih]
    rw [← hflat_eq] at hns
    have hpos : ∀ k ∈ ns', 0 < k := fun k hk => of_decide_eq_true (List.mem_filter.mp hk).2
    cases hns' : ns' with
    | nil => rw [hns'] at hns; simp at hns
    | cons k tail =>
      rw [hns'] at hns hpos
      have hk : 0 < k := hpos k List.mem_cons_self
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          simp only [List.map_cons, List.flatten_cons, List.replicate_succ, List.replicate_zero,
            List.cons_append, List.nil_append, List.cons.injEq] at hns
          exact (mem_genLang_iff a b rest).mpr ⟨tail, hns.2.2⟩
        | succ k'' =>
          simp only [List.map_cons, List.flatten_cons, List.replicate_succ, List.cons_append,
            List.cons.injEq] at hns
          exact absurd hns.2.1 hab.symm
  · intro h
    obtain ⟨ns, rfl⟩ := (mem_genLang_iff a b rest).mp h
    exact (mem_genLang_iff a b _).mpr ⟨1 :: ns, by simp⟩

end PrimeAndGeneratorHelpers

section L1RSimulationSection

/-- Three-counter machine with a nondeterministic input-reading instruction `.read`. -/
inductive ReadCM3Instr (Γ Q : Type*) where
  | inc (r : Fin 3) (next : Q) : ReadCM3Instr Γ Q
  | dec (r : Fin 3) (ifPos ifZero : Q) : ReadCM3Instr Γ Q
  | read (onLetter : Γ → Q) (onEnd : Q) : ReadCM3Instr Γ Q
  | halt : ReadCM3Instr Γ Q

/-- Three-counter machine with an input-reading instruction. -/
@[ext]
structure ReadCM3 (Γ Q : Type*) where
  /-- Initial control state. -/
  init : Q
  /-- Transition function assigning an instruction to each control state. -/
  prog : Q → ReadCM3Instr Γ Q

/-- Multi-step accepting relation `R.Accepts q c w`: starting in `(q, c)`, the machine reads
input word `w` and reaches a `.halt` state. -/
inductive ReadCM3.Accepts {Γ Q : Type*} (R : ReadCM3 Γ Q) :
    Q → (Fin 3 → ℕ) → List Γ → Prop where
  | halt {q : Q} {c : Fin 3 → ℕ} : R.prog q = .halt → R.Accepts q c []
  | inc {q q' : Q} {r : Fin 3} {c : Fin 3 → ℕ} {w : List Γ} :
      R.prog q = .inc r q' → R.Accepts q' (Function.update c r (c r + 1)) w → R.Accepts q c w
  | decPos {q qp qz : Q} {r : Fin 3} {c : Fin 3 → ℕ} {w : List Γ} :
      R.prog q = .dec r qp qz → c r ≠ 0 →
      R.Accepts qp (Function.update c r (c r - 1)) w → R.Accepts q c w
  | decZero {q qp qz : Q} {r : Fin 3} {c : Fin 3 → ℕ} {w : List Γ} :
      R.prog q = .dec r qp qz → c r = 0 → R.Accepts qz c w → R.Accepts q c w
  | readLetter {q : Q} {onL : Γ → Q} {onE : Q} {c : Fin 3 → ℕ} {a : Γ} {w : List Γ} :
      R.prog q = .read onL onE → R.Accepts (onL a) c w → R.Accepts q c (a :: w)
  | readEnd {q : Q} {onL : Γ → Q} {onE : Q} {c : Fin 3 → ℕ} {w : List Γ} :
      R.prog q = .read onL onE → R.Accepts onE c w → R.Accepts q c w

/-- Control states of the 2-L1R-counter automaton simulating a `ReadCM3 Γ Q`. -/
private inductive L1RState (Q : Type*) where
  | start
  | atQ (q : Q)
  | mul1 (r : Fin 3) (next : Q)
  | copyBack (next : Q)
  | div1 (r : Fin 3) (qp qz : Q)
  | restore (r : Fin 3) (rem : Fin 5) (qz : Q)
  | drain
  | accepted
  | dead

/-- Action alphabet of the 2-L1R-counter automaton simulating `ReadCM3 Γ Q`. -/
private inductive L1RAct (Γ Q : Type*) where
  | boot
  | readLet (q : Q) (a : Γ)
  | readEnd (q : Q)
  | enter (q : Q)
  | mul1Loop (r : Fin 3) (next : Q)
  | mul1Done (r : Fin 3) (next : Q)
  | copyLoop (next : Q)
  | copyDone (next : Q)
  | div1Loop (r : Fin 3) (qp qz : Q)
  | div1Zero (r : Fin 3) (qp qz : Q)
  | div1Rem (r : Fin 3) (qp qz : Q) (rem : Fin 5)
  | restoreLoop (r : Fin 3) (rem : Fin 5) (qz : Q)
  | restoreDone (r : Fin 3) (rem : Fin 5) (qz : Q)
  | drainLoop
  | drainDone

private theorem finite_l1rState {Q : Type*} [Finite Q] : Finite (L1RState Q) := by
  have := Fintype.ofFinite Q
  let T := Fin 9 × Option Q × Option Q × Option (Fin 3) × Option (Fin 5)
  have : Finite T := inferInstance
  let f : L1RState Q → T := fun s => match s with
    | .start => (0, none, none, none, none)
    | .atQ q => (1, some q, none, none, none)
    | .mul1 r q => (2, some q, none, some r, none)
    | .copyBack q => (3, some q, none, none, none)
    | .div1 r qp qz => (4, some qp, some qz, some r, none)
    | .restore r rem qz => (5, some qz, none, some r, some rem)
    | .drain => (6, none, none, none, none)
    | .accepted => (7, none, none, none, none)
    | .dead => (8, none, none, none, none)
  let g : T → Option (L1RState Q) := fun t => match t with
    | (0, none, none, none, none) => some .start
    | (1, some q, none, none, none) => some (.atQ q)
    | (2, some q, none, some r, none) => some (.mul1 r q)
    | (3, some q, none, none, none) => some (.copyBack q)
    | (4, some qp, some qz, some r, none) => some (.div1 r qp qz)
    | (5, some qz, none, some r, some rem) => some (.restore r rem qz)
    | (6, none, none, none, none) => some .drain
    | (7, none, none, none, none) => some .accepted
    | (8, none, none, none, none) => some .dead
    | _ => none
  have hgf : ∀ s, g (f s) = some s := by intro s; cases s <;> rfl
  exact Finite.of_injective f fun x y h => Option.some.inj (by rw [← hgf x, ← hgf y, h])

private theorem finite_l1rAct {Γ Q : Type*} [Finite Γ] [Finite Q] : Finite (L1RAct Γ Q) := by
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite Q
  let T := Fin 15 × Option Γ × Option Q × Option Q × Option (Fin 3) × Option (Fin 5)
  have : Finite T := inferInstance
  let f : L1RAct Γ Q → T := fun a => match a with
    | .boot => (0, none, none, none, none, none)
    | .readLet q x => (1, some x, some q, none, none, none)
    | .readEnd q => (2, none, some q, none, none, none)
    | .enter q => (3, none, some q, none, none, none)
    | .mul1Loop r q => (4, none, some q, none, some r, none)
    | .mul1Done r q => (5, none, some q, none, some r, none)
    | .copyLoop q => (6, none, some q, none, none, none)
    | .copyDone q => (7, none, some q, none, none, none)
    | .div1Loop r qp qz => (8, none, some qp, some qz, some r, none)
    | .div1Zero r qp qz => (9, none, some qp, some qz, some r, none)
    | .div1Rem r qp qz rem => (10, none, some qp, some qz, some r, some rem)
    | .restoreLoop r rem qz => (11, none, some qz, none, some r, some rem)
    | .restoreDone r rem qz => (12, none, some qz, none, some r, some rem)
    | .drainLoop => (13, none, none, none, none, none)
    | .drainDone => (14, none, none, none, none, none)
  let g : T → Option (L1RAct Γ Q) := fun t => match t with
    | (0, none, none, none, none, none) => some .boot
    | (1, some x, some q, none, none, none) => some (.readLet q x)
    | (2, none, some q, none, none, none) => some (.readEnd q)
    | (3, none, some q, none, none, none) => some (.enter q)
    | (4, none, some q, none, some r, none) => some (.mul1Loop r q)
    | (5, none, some q, none, some r, none) => some (.mul1Done r q)
    | (6, none, some q, none, none, none) => some (.copyLoop q)
    | (7, none, some q, none, none, none) => some (.copyDone q)
    | (8, none, some qp, some qz, some r, none) => some (.div1Loop r qp qz)
    | (9, none, some qp, some qz, some r, none) => some (.div1Zero r qp qz)
    | (10, none, some qp, some qz, some r, some rem) => some (.div1Rem r qp qz rem)
    | (11, none, some qz, none, some r, some rem) => some (.restoreLoop r rem qz)
    | (12, none, some qz, none, some r, some rem) => some (.restoreDone r rem qz)
    | (13, none, none, none, none, none) => some .drainLoop
    | (14, none, none, none, none, none) => some .drainDone
    | _ => none
  have hgf : ∀ a, g (f a) = some a := by intro a; cases a <;> rfl
  exact Finite.of_injective f fun x y h => Option.some.inj (by rw [← hgf x, ← hgf y, h])

private def l1rAct1 {Γ Q : Type*} : L1RAct Γ Q → List (Fin 3)
  | .boot => [0]
  | .readLet _ _ => []
  | .readEnd _ => []
  | .enter _ => []
  | .mul1Loop _ _ => [1]
  | .mul1Done _ _ => [2]
  | .copyLoop _ => [0]
  | .copyDone _ => []
  | .div1Loop r _ _ => List.replicate (primeOf r) 1
  | .div1Zero _ _ _ => [2]
  | .div1Rem _ _ _ rem => List.replicate rem.val 1 ++ [2]
  | .restoreLoop r _ _ => List.replicate (primeOf r) 0
  | .restoreDone _ rem _ => List.replicate rem.val 0
  | .drainLoop => [1]
  | .drainDone => [2]

private def l1rAct2 {Γ Q : Type*} : L1RAct Γ Q → List (Fin 3)
  | .boot => []
  | .readLet _ _ => []
  | .readEnd _ => []
  | .enter _ => []
  | .mul1Loop r _ => List.replicate (primeOf r) 0
  | .mul1Done _ _ => []
  | .copyLoop _ => [1]
  | .copyDone _ => [2]
  | .div1Loop _ _ _ => [0]
  | .div1Zero _ _ _ => []
  | .div1Rem _ _ _ _ => []
  | .restoreLoop _ _ _ => [1]
  | .restoreDone _ _ _ => [2]
  | .drainLoop => []
  | .drainDone => []

private def l1rAlpha {Γ Q : Type*} : L1RAct Γ Q → List Γ
  | .readLet _ a => [a]
  | _ => []

private def l1rStep {Γ Q : Type*} [DecidableEq Q] (R : ReadCM3 Γ Q) :
    L1RState Q → L1RAct Γ Q → L1RState Q
  | .start, .boot => .atQ R.init
  | .atQ q, .readLet q' a =>
    if q = q' then match R.prog q with | .read onL _ => .atQ (onL a) | _ => .dead else .dead
  | .atQ q, .readEnd q' =>
    if q = q' then match R.prog q with | .read _ onE => .atQ onE | _ => .dead else .dead
  | .atQ q, .enter q' =>
    if q = q' then
      match R.prog q with
      | .inc r next => .mul1 r next
      | .dec r qp qz => .div1 r qp qz
      | .halt => .drain
      | .read _ _ => .dead
    else .dead
  | .mul1 r next, .mul1Loop r' next' =>
    if r = r' ∧ next = next' then .mul1 r next else .dead
  | .mul1 r next, .mul1Done r' next' =>
    if r = r' ∧ next = next' then .copyBack next else .dead
  | .copyBack next, .copyLoop next' =>
    if next = next' then .copyBack next else .dead
  | .copyBack next, .copyDone next' =>
    if next = next' then .atQ next else .dead
  | .div1 r qp qz, .div1Loop r' qp' qz' =>
    if r = r' ∧ qp = qp' ∧ qz = qz' then .div1 r qp qz else .dead
  | .div1 r qp qz, .div1Zero r' qp' qz' =>
    if r = r' ∧ qp = qp' ∧ qz = qz' then .copyBack qp else .dead
  | .div1 r qp qz, .div1Rem r' qp' qz' rem =>
    if r = r' ∧ qp = qp' ∧ qz = qz' ∧ 0 < rem.val ∧ rem.val < primeOf r then
      .restore r rem qz
    else .dead
  | .restore r rem qz, .restoreLoop r' rem' qz' =>
    if r = r' ∧ rem = rem' ∧ qz = qz' then .restore r rem qz else .dead
  | .restore r rem qz, .restoreDone r' rem' qz' =>
    if r = r' ∧ rem = rem' ∧ qz = qz' then .atQ qz else .dead
  | .drain, .drainLoop => .drain
  | .drain, .drainDone => .accepted
  | _, _ => .dead

private def ctrlDFA {Γ Q : Type*} [DecidableEq Q] (R : ReadCM3 Γ Q) :
    DFA (L1RAct Γ Q) (L1RState Q) :=
  { step := l1rStep R
    start := .start
    accept := {.accepted} }

private theorem ctrlDFA_dead {Γ Q : Type*} [DecidableEq Q] (R : ReadCM3 Γ Q)
    (ρ : List (L1RAct Γ Q)) : (ctrlDFA R).evalFrom .dead ρ = .dead := by
  induction ρ with
  | nil => rfl
  | cons t rest ih =>
    rw [DFA.evalFrom_cons]
    have : (ctrlDFA R).step .dead t = .dead := by cases t <;> rfl
    rw [this, ih]

private theorem ctrlDFA_acc_dead {Γ Q : Type*} [DecidableEq Q] (R : ReadCM3 Γ Q)
    (t : L1RAct Γ Q) (ρ : List (L1RAct Γ Q)) :
    (ctrlDFA R).evalFrom .accepted (t :: ρ) = .dead := by
  rw [DFA.evalFrom_cons]
  have : (ctrlDFA R).step .accepted t = .dead := by cases t <;> rfl
  rw [this, ctrlDFA_dead]

private theorem ctrlDFA_evalFrom_replicate {Γ Q : Type*} [DecidableEq Q] (R : ReadCM3 Γ Q)
    {s : L1RState Q} {a : L1RAct Γ Q} (h : (ctrlDFA R).step s a = s) (k : ℕ) :
    (ctrlDFA R).evalFrom s (List.replicate k a) = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, DFA.evalFrom_cons, h, ih]

private theorem flatten_map_replicate_const {α β : Type*} (k : ℕ) (a : α) (f : α → List β)
    (m : ℕ) (x : β) (hf : f a = List.replicate m x) :
    ((List.replicate k a).map f).flatten = List.replicate (m * k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.flatten_cons, hf, ih, ← List.replicate_add]
    congr 1; ring

private theorem flatten_map_replicate_nil {α β : Type*} (k : ℕ) (a : α) (f : α → List β)
    (hf : f a = []) : ((List.replicate k a).map f).flatten = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.map_cons, List.flatten_cons, hf, List.nil_append, ih]

private theorem parse_loop {Γ Q : Type*} [DecidableEq Q] (R : ReadCM3 Γ Q)
    (s_loop s_next : L1RState Q) (a_loop a_done : L1RAct Γ Q)
    (hsne : s_loop ≠ .accepted)
    (hstep : ∀ t, (ctrlDFA R).step s_loop t ≠ .dead →
      (t = a_loop ∧ (ctrlDFA R).step s_loop t = s_loop) ∨
      (t = a_done ∧ (ctrlDFA R).step s_loop t = s_next)) :
    ∀ ρ : List (L1RAct Γ Q), (ctrlDFA R).evalFrom s_loop ρ = .accepted →
      ∃ (k : ℕ) (rest : List (L1RAct Γ Q)),
        ρ = List.replicate k a_loop ++ a_done :: rest ∧
        (ctrlDFA R).evalFrom s_next rest = .accepted := by
  intro ρ
  induction ρ with
  | nil =>
    intro h; simp only [DFA.evalFrom_nil] at h; exact absurd h hsne
  | cons t rest ih =>
    intro h
    rw [DFA.evalFrom_cons] at h
    by_cases hd : (ctrlDFA R).step s_loop t = .dead
    · rw [hd, ctrlDFA_dead] at h; cases h
    · rcases hstep t hd with ⟨rfl, hst⟩ | ⟨rfl, hst⟩
      · rw [hst] at h
        obtain ⟨k, rest', rfl, hrest'⟩ := ih h
        exact ⟨k + 1, rest', by simp [List.replicate_succ], hrest'⟩
      · rw [hst] at h
        exact ⟨0, rest, rfl, h⟩

private theorem l1r_forward {Γ Q : Type*} [DecidableEq Q] (R : ReadCM3 Γ Q)
    {q : Q} {c : Fin 3 → ℕ} {w : List Γ} (hacc : R.Accepts q c w) :
    ∃ ρ : List (L1RAct Γ Q),
      (ctrlDFA R).evalFrom (.atQ q) ρ = .accepted ∧
      List.replicate (encode3 c) (0 : Fin 3) ++ (ρ.map l1rAct1).flatten ∈ genLangSep 0 1 2 ∧
      (ρ.map l1rAct2).flatten ∈ genLangSep 0 1 2 ∧
      (ρ.map l1rAlpha).flatten = w := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  induction hacc with
  | @halt q c hprog =>
    let N := encode3 c
    let ρ : List (L1RAct Γ Q) :=
      L1RAct.enter q :: (List.replicate N L1RAct.drainLoop ++ [L1RAct.drainDone])
    refine ⟨ρ, ?_, ?_, ?_, ?_⟩
    · simp only [ρ, DFA.evalFrom_cons, DFA.evalFrom_of_append, DFA.evalFrom_nil]
      rw [show (ctrlDFA R).step (.atQ q) (.enter q) = .drain by simp [ctrlDFA, l1rStep, hprog],
        ctrlDFA_evalFrom_replicate R rfl N]
      rfl
    · have h1 := flatten_map_replicate_const N (.drainLoop : L1RAct Γ Q) l1rAct1 1 (1 : Fin 3) rfl
      simp only [Nat.one_mul] at h1
      have hG := (mem_genLangSep_block_cons h01 h02 h12 N N []).mpr
        ⟨rfl, (mem_genLangSep_iff 0 1 2 []).mpr ⟨[], rfl⟩⟩
      simpa [ρ, l1rAct1, h1, List.append_assoc] using hG
    · have h2 := flatten_map_replicate_nil N (.drainLoop : L1RAct Γ Q) l1rAct2 rfl
      simpa [ρ, l1rAct2, h2] using (mem_genLangSep_iff (0 : Fin 3) 1 2 []).mpr ⟨[], rfl⟩
    · simp [ρ, l1rAlpha]
  | @inc q q' r c w hprog _ ih =>
    obtain ⟨ρ', hD', hG1', hG2', hα'⟩ := ih
    let N := encode3 c
    let p := primeOf r
    let ρ : List (L1RAct Γ Q) := L1RAct.enter q ::
      (List.replicate N (L1RAct.mul1Loop r q') ++ [L1RAct.mul1Done r q'] ++
       List.replicate (p * N) (L1RAct.copyLoop q') ++ [L1RAct.copyDone q'] ++ ρ')
    have hm1 :=
      flatten_map_replicate_const N (.mul1Loop r q' : L1RAct Γ Q) l1rAct1 1 (1 : Fin 3) rfl
    have hm2 :=
      flatten_map_replicate_const N (.mul1Loop r q' : L1RAct Γ Q) l1rAct2 p (0 : Fin 3) rfl
    have hc1 :=
      flatten_map_replicate_const (p * N) (.copyLoop q' : L1RAct Γ Q) l1rAct1 1 (0 : Fin 3) rfl
    have hc2 :=
      flatten_map_replicate_const (p * N) (.copyLoop q' : L1RAct Γ Q) l1rAct2 1 (1 : Fin 3) rfl
    simp only [Nat.one_mul] at hm1 hc1 hc2
    refine ⟨ρ, ?_, ?_, ?_, ?_⟩
    · simp only [ρ, DFA.evalFrom_cons, DFA.evalFrom_of_append, DFA.evalFrom_nil]
      rw [show (ctrlDFA R).step (.atQ q) (.enter q) = .mul1 r q' by simp [ctrlDFA, l1rStep, hprog],
        ctrlDFA_evalFrom_replicate R (by simp [ctrlDFA, l1rStep]) N,
        show (ctrlDFA R).step (.mul1 r q') (.mul1Done r q') =
          .copyBack q' by simp [ctrlDFA, l1rStep],
        ctrlDFA_evalFrom_replicate R (by simp [ctrlDFA, l1rStep]) (p * N),
        show (ctrlDFA R).step (.copyBack q') (.copyDone q') = .atQ q' by simp [ctrlDFA, l1rStep],
        hD']
    · rw [encode3_update_inc] at hG1'
      have hG := (mem_genLangSep_block_cons h01 h02 h12 N N
        (List.replicate (p * N) 0 ++ (ρ'.map l1rAct1).flatten)).mpr ⟨rfl, hG1'⟩
      simpa [ρ, l1rAct1, hm1, hc1, List.append_assoc, N, p] using hG
    · have hG := (mem_genLangSep_block_cons h01 h02 h12 (p * N) (p * N)
        (ρ'.map l1rAct2).flatten).mpr ⟨rfl, hG2'⟩
      simpa [ρ, l1rAct2, hm2, hc2, List.append_assoc, Nat.mul_comm, p] using hG
    · simp [ρ, l1rAlpha, hα']
  | @decPos q qp qz r c w hprog hne _ ih =>
    obtain ⟨ρ', hD', hG1', hG2', hα'⟩ := ih
    let N := encode3 c
    let p := primeOf r
    let qv := N / p
    have hdiv_eq : p * qv = N := Nat.mul_div_cancel' ((primeOf_dvd_encode3_iff c r).mpr hne)
    have hqv_eq : qv = encode3 (Function.update c r (c r - 1)) := encode3_div_primeOf c r hne
    let ρ : List (L1RAct Γ Q) := L1RAct.enter q ::
      (List.replicate qv (L1RAct.div1Loop r qp qz) ++ [L1RAct.div1Zero r qp qz] ++
       List.replicate qv (L1RAct.copyLoop qp) ++ [L1RAct.copyDone qp] ++ ρ')
    have hd1 :=
      flatten_map_replicate_const qv (.div1Loop r qp qz : L1RAct Γ Q) l1rAct1 p (1 : Fin 3) rfl
    have hd2 :=
      flatten_map_replicate_const qv (.div1Loop r qp qz : L1RAct Γ Q) l1rAct2 1 (0 : Fin 3) rfl
    have hc1 :=
      flatten_map_replicate_const qv (.copyLoop qp : L1RAct Γ Q) l1rAct1 1 (0 : Fin 3) rfl
    have hc2 :=
      flatten_map_replicate_const qv (.copyLoop qp : L1RAct Γ Q) l1rAct2 1 (1 : Fin 3) rfl
    simp only [Nat.one_mul] at hd2 hc1 hc2
    refine ⟨ρ, ?_, ?_, ?_, ?_⟩
    · simp only [ρ, DFA.evalFrom_cons, DFA.evalFrom_of_append, DFA.evalFrom_nil]
      rw [show (ctrlDFA R).step (.atQ q) (.enter q) = .div1 r qp qz by
          simp [ctrlDFA, l1rStep, hprog],
        ctrlDFA_evalFrom_replicate R
          (show (ctrlDFA R).step (.div1 r qp qz) (.div1Loop r qp qz) = .div1 r qp qz by
            simp [ctrlDFA, l1rStep]) qv,
        show (ctrlDFA R).step (.div1 r qp qz) (.div1Zero r qp qz) = .copyBack qp by
          simp [ctrlDFA, l1rStep],
        ctrlDFA_evalFrom_replicate R
          (show (ctrlDFA R).step (.copyBack qp) (.copyLoop qp) = .copyBack qp by
            simp [ctrlDFA, l1rStep]) qv,
        show (ctrlDFA R).step (.copyBack qp) (.copyDone qp) = .atQ qp by simp [ctrlDFA, l1rStep],
        hD']
    · rw [← hqv_eq] at hG1'
      have hG := (mem_genLangSep_block_cons h01 h02 h12 N N
        (List.replicate qv 0 ++ (ρ'.map l1rAct1).flatten)).mpr ⟨rfl, hG1'⟩
      have hdiv_comm : qv * p = N := by rw [Nat.mul_comm]; exact hdiv_eq
      simpa [ρ, l1rAct1, hd1, hc1, hdiv_eq, hdiv_comm, List.append_assoc, N, p] using hG
    · have hG := (mem_genLangSep_block_cons h01 h02 h12 qv qv (ρ'.map l1rAct2).flatten).mpr
        ⟨rfl, hG2'⟩
      simpa [ρ, l1rAct2, hd2, hc2, List.append_assoc] using hG
    · simp [ρ, l1rAlpha, hα']
  | @decZero q qp qz r c w hprog hz _ ih =>
    obtain ⟨ρ', hD', hG1', hG2', hα'⟩ := ih
    let N := encode3 c
    let p := primeOf r
    have hp_le5 : p ≤ 5 := primeOf_le_five r
    have hndvd : ¬ p ∣ N := fun h => ((primeOf_dvd_encode3_iff c r).mp h) hz
    have hrem_pos : 0 < N % p := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    have hrem_lt : N % p < p := Nat.mod_lt N (primeOf_pos r)
    let rem : Fin 5 := ⟨N % p, by omega⟩
    let qv := N / p
    have hdiv_eq : p * qv + rem.val = N := Nat.div_add_mod N (primeOf r)
    let ρ : List (L1RAct Γ Q) := L1RAct.enter q ::
      (List.replicate qv (L1RAct.div1Loop r qp qz) ++ [L1RAct.div1Rem r qp qz rem] ++
       List.replicate qv (L1RAct.restoreLoop r rem qz) ++ [L1RAct.restoreDone r rem qz] ++ ρ')
    have hd1 :=
      flatten_map_replicate_const qv (.div1Loop r qp qz : L1RAct Γ Q) l1rAct1 p (1 : Fin 3) rfl
    have hd2 :=
      flatten_map_replicate_const qv (.div1Loop r qp qz : L1RAct Γ Q) l1rAct2 1 (0 : Fin 3) rfl
    have hr1 :=
      flatten_map_replicate_const qv (.restoreLoop r rem qz : L1RAct Γ Q) l1rAct1 p (0 : Fin 3) rfl
    have hr2 :=
      flatten_map_replicate_const qv (.restoreLoop r rem qz : L1RAct Γ Q) l1rAct2 1 (1 : Fin 3) rfl
    simp only [Nat.one_mul] at hd2 hr2
    refine ⟨ρ, ?_, ?_, ?_, ?_⟩
    · simp only [ρ, DFA.evalFrom_cons, DFA.evalFrom_of_append, DFA.evalFrom_nil]
      have hsRem : (ctrlDFA R).step (.div1 r qp qz) (.div1Rem r qp qz rem) = .restore r rem qz := by
        simp [ctrlDFA, l1rStep, rem, p, hrem_pos, hrem_lt]
      rw [show (ctrlDFA R).step (.atQ q) (.enter q) = .div1 r qp qz by
          simp [ctrlDFA, l1rStep, hprog],
        ctrlDFA_evalFrom_replicate R
          (show (ctrlDFA R).step (.div1 r qp qz) (.div1Loop r qp qz) = .div1 r qp qz by
            simp [ctrlDFA, l1rStep]) qv,
        hsRem,
        ctrlDFA_evalFrom_replicate R
          (show (ctrlDFA R).step (.restore r rem qz) (.restoreLoop r rem qz) = .restore r rem qz by
            simp [ctrlDFA, l1rStep]) qv,
        show (ctrlDFA R).step (.restore r rem qz) (.restoreDone r rem qz) = .atQ qz by
          simp [ctrlDFA, l1rStep],
        hD']
    · have hG := (mem_genLangSep_block_cons h01 h02 h12 N N
        (List.replicate N 0 ++ (ρ'.map l1rAct1).flatten)).mpr ⟨rfl, hG1'⟩
      have hcat1 : List.replicate (p * qv) (1 : Fin 3) ++ List.replicate rem.val 1 =
          List.replicate N 1 := by rw [← List.replicate_add, hdiv_eq]
      have hcat0 : List.replicate (p * qv) (0 : Fin 3) ++ List.replicate rem.val 0 =
          List.replicate N 0 := by rw [← List.replicate_add, hdiv_eq]
      have hrew : (ρ.map l1rAct1).flatten =
          List.replicate N 1 ++ [2] ++ (List.replicate N 0 ++ (ρ'.map l1rAct1).flatten) := by
        simp only [ρ, List.map_cons, List.map_append, List.map_nil, List.flatten_cons,
          List.flatten_append, List.flatten_nil, l1rAct1, hd1, hr1, List.nil_append,
          List.append_nil]
        rw [← List.append_assoc, ← List.append_assoc, hcat1, List.append_assoc, List.append_assoc,
          List.append_assoc, ← List.append_assoc (List.replicate (p * qv) 0), hcat0]
        simp [List.append_assoc]
      rw [hrew]; simpa [List.append_assoc, N] using hG
    · have hG := (mem_genLangSep_block_cons h01 h02 h12 qv qv (ρ'.map l1rAct2).flatten).mpr
        ⟨rfl, hG2'⟩
      simpa [ρ, l1rAct2, hd2, hr2, List.append_assoc] using hG
    · simp [ρ, l1rAlpha, hα']
  | @readLetter q onL onE c a w hprog _ ih =>
    obtain ⟨ρ', hD', hG1', hG2', hα'⟩ := ih
    refine ⟨L1RAct.readLet q a :: ρ', ?_, ?_, ?_, ?_⟩
    · rw [DFA.evalFrom_cons,
        show (ctrlDFA R).step (.atQ q) (.readLet q a) = .atQ (onL a) by
          simp [ctrlDFA, l1rStep, hprog],
        hD']
    · simpa [l1rAct1] using hG1'
    · simpa [l1rAct2] using hG2'
    · simp [l1rAlpha, hα']
  | @readEnd q onL onE c w hprog _ ih =>
    obtain ⟨ρ', hD', hG1', hG2', hα'⟩ := ih
    refine ⟨L1RAct.readEnd q :: ρ', ?_, ?_, ?_, ?_⟩
    · rw [DFA.evalFrom_cons,
        show (ctrlDFA R).step (.atQ q) (.readEnd q) = .atQ onE by
          simp [ctrlDFA, l1rStep, hprog],
        hD']
    · simpa [l1rAct1] using hG1'
    · simpa [l1rAct2] using hG2'
    · simp [l1rAlpha, hα']

private theorem parse_div {Γ Q : Type*} [DecidableEq Q] (R : ReadCM3 Γ Q)
    (r : Fin 3) (qp qz : Q) :
    ∀ l : List (L1RAct Γ Q), (ctrlDFA R).evalFrom (.div1 r qp qz) l = .accepted →
      ∃ (k₁ : ℕ) (rest₁ : List (L1RAct Γ Q)),
        (l = List.replicate k₁ (.div1Loop r qp qz) ++ .div1Zero r qp qz :: rest₁ ∧
          (ctrlDFA R).evalFrom (.copyBack qp) rest₁ = .accepted) ∨
        (∃ (rem : Fin 5), 0 < rem.val ∧ rem.val < primeOf r ∧
          l = List.replicate k₁ (.div1Loop r qp qz) ++ .div1Rem r qp qz rem :: rest₁ ∧
          (ctrlDFA R).evalFrom (.restore r rem qz) rest₁ = .accepted) := by
  intro l
  induction l with
  | nil => intro h; simp [DFA.evalFrom_nil] at h
  | cons x xs ihx =>
    intro h
    rw [DFA.evalFrom_cons] at h
    cases x with
    | div1Loop r' qp' qz' =>
      by_cases he : r = r' ∧ qp = qp' ∧ qz = qz'
      · rcases he with ⟨rfl, rfl, rfl⟩
        rw [show (ctrlDFA R).step (.div1 r qp qz) (.div1Loop r qp qz) = .div1 r qp qz by
          simp [ctrlDFA, l1rStep]] at h
        obtain ⟨k₁, rest₁, hbr⟩ := ihx h
        rcases hbr with ⟨rfl, hacc1⟩ | ⟨rem, h1, h2, rfl, hacc1⟩
        · exact ⟨k₁ + 1, rest₁, Or.inl ⟨by simp [List.replicate_succ], hacc1⟩⟩
        · exact ⟨k₁ + 1, rest₁, Or.inr ⟨rem, h1, h2, by simp [List.replicate_succ], hacc1⟩⟩
      · rw [show (ctrlDFA R).step (.div1 r qp qz) (.div1Loop r' qp' qz') = .dead by
          simp [ctrlDFA, l1rStep, he], ctrlDFA_dead] at h
        cases h
    | div1Zero r' qp' qz' =>
      by_cases he : r = r' ∧ qp = qp' ∧ qz = qz'
      · rcases he with ⟨rfl, rfl, rfl⟩
        rw [show (ctrlDFA R).step (.div1 r qp qz) (.div1Zero r qp qz) = .copyBack qp by
          simp [ctrlDFA, l1rStep]] at h
        exact ⟨0, xs, Or.inl ⟨rfl, h⟩⟩
      · rw [show (ctrlDFA R).step (.div1 r qp qz) (.div1Zero r' qp' qz') = .dead by
          simp [ctrlDFA, l1rStep, he], ctrlDFA_dead] at h
        cases h
    | div1Rem r' qp' qz' rem =>
      by_cases he : r = r' ∧ qp = qp' ∧ qz = qz' ∧ 0 < rem.val ∧ rem.val < primeOf r
      · rcases he with ⟨rfl, rfl, rfl, h1, h2⟩
        rw [show (ctrlDFA R).step (.div1 r qp qz) (.div1Rem r qp qz rem) = .restore r rem qz by
          simp [ctrlDFA, l1rStep, h1, h2]] at h
        exact ⟨0, xs, Or.inr ⟨rem, h1, h2, rfl, h⟩⟩
      · rw [show (ctrlDFA R).step (.div1 r qp qz) (.div1Rem r' qp' qz' rem) = .dead by
          simp only [ctrlDFA, l1rStep]; exact ite_eq_right_iff.mpr fun h' => absurd h' he,
          ctrlDFA_dead] at h
        cases h
    | _ =>
      rw [show (ctrlDFA R).step (.div1 r qp qz) _ = .dead from rfl, ctrlDFA_dead] at h
      cases h

private theorem l1r_backward {Γ Q : Type*} [DecidableEq Q] (R : ReadCM3 Γ Q) :
    ∀ (len : ℕ) (ρ : List (L1RAct Γ Q)), ρ.length ≤ len →
      ∀ (q : Q) (c : Fin 3 → ℕ),
        (ctrlDFA R).evalFrom (.atQ q) ρ = .accepted →
        List.replicate (encode3 c) (0 : Fin 3) ++ (ρ.map l1rAct1).flatten ∈ genLangSep 0 1 2 →
        (ρ.map l1rAct2).flatten ∈ genLangSep 0 1 2 →
        R.Accepts q c (ρ.map l1rAlpha).flatten := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro ρ hlen q c hD hG1 hG2
    cases ρ with
    | nil => simp [DFA.evalFrom_nil] at hD
    | cons t rest =>
      have hlen_rest : rest.length < len := by simp at hlen; omega
      rw [DFA.evalFrom_cons] at hD
      cases t with
      | readLet q' a =>
        by_cases hq : q = q'
        · subst hq
          cases hprog : R.prog q with
          | read onL onE =>
            rw [show (ctrlDFA R).step (.atQ q) (.readLet q a) = .atQ (onL a) by
              simp [ctrlDFA, l1rStep, hprog]] at hD
            have hrec := ih rest.length hlen_rest rest le_rfl (onL a) c hD
              (by simpa [l1rAct1] using hG1) (by simpa [l1rAct2] using hG2)
            simpa [l1rAlpha] using ReadCM3.Accepts.readLetter hprog hrec
          | _ =>
            rw [show (ctrlDFA R).step (.atQ q) (.readLet q a) = .dead by
              simp [ctrlDFA, l1rStep, hprog], ctrlDFA_dead] at hD
            cases hD
        · rw [show (ctrlDFA R).step (.atQ q) (.readLet q' a) = .dead by
            simp [ctrlDFA, l1rStep, hq], ctrlDFA_dead] at hD
          cases hD
      | readEnd q' =>
        by_cases hq : q = q'
        · subst hq
          cases hprog : R.prog q with
          | read onL onE =>
            rw [show (ctrlDFA R).step (.atQ q) (.readEnd q) = .atQ onE by
              simp [ctrlDFA, l1rStep, hprog]] at hD
            have hrec := ih rest.length hlen_rest rest le_rfl onE c hD
              (by simpa [l1rAct1] using hG1) (by simpa [l1rAct2] using hG2)
            simpa [l1rAlpha] using ReadCM3.Accepts.readEnd hprog hrec
          | _ =>
            rw [show (ctrlDFA R).step (.atQ q) (.readEnd q) = .dead by
              simp [ctrlDFA, l1rStep, hprog], ctrlDFA_dead] at hD
            cases hD
        · rw [show (ctrlDFA R).step (.atQ q) (.readEnd q') = .dead by
            simp [ctrlDFA, l1rStep, hq], ctrlDFA_dead] at hD
          cases hD
      | enter q' =>
        by_cases hq : q = q'
        · subst hq
          cases hprog : R.prog q with
          | read _ _ =>
            rw [show (ctrlDFA R).step (.atQ q) (.enter q) = .dead by
              simp [ctrlDFA, l1rStep, hprog], ctrlDFA_dead] at hD
            cases hD
          | halt =>
            rw [show (ctrlDFA R).step (.atQ q) (.enter q) = .drain by
              simp [ctrlDFA, l1rStep, hprog]] at hD
            obtain ⟨k, rest', rfl, hacc'⟩ := parse_loop R .drain .accepted .drainLoop .drainDone
              (by simp) (by
                intro x hx; cases x
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact absurd rfl hx
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩) rest hD
            cases rest' with
            | nil =>
              have hα := flatten_map_replicate_nil k (.drainLoop : L1RAct Γ Q) l1rAlpha rfl
              simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
                l1rAlpha, hα, List.nil_append]
              exact ReadCM3.Accepts.halt hprog
            | cons t' rest'' =>
              rw [ctrlDFA_acc_dead] at hacc'; cases hacc'
          | inc r next =>
            rw [show (ctrlDFA R).step (.atQ q) (.enter q) = .mul1 r next by
              simp [ctrlDFA, l1rStep, hprog]] at hD
            obtain ⟨k₁, rest₁, rfl, hD₁⟩ := parse_loop R (.mul1 r next) (.copyBack next)
              (.mul1Loop r next) (.mul1Done r next) (by simp) (by
                intro x hx
                cases x with
                | mul1Loop r' next' =>
                  simp only [ctrlDFA, l1rStep] at hx ⊢
                  split_ifs at hx with h
                  · rcases h with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, by simp⟩
                  · exact absurd rfl hx
                | mul1Done r' next' =>
                  simp only [ctrlDFA, l1rStep] at hx ⊢
                  split_ifs at hx with h
                  · rcases h with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, by simp⟩
                  · exact absurd rfl hx
                | _ => exact absurd rfl hx) rest hD
            obtain ⟨k₂, rest₂, rfl, hD₂⟩ := parse_loop R (.copyBack next) (.atQ next)
              (.copyLoop next) (.copyDone next) (by simp) (by
                intro x hx
                cases x with
                | copyLoop next' =>
                  simp only [ctrlDFA, l1rStep] at hx ⊢
                  split_ifs at hx with h
                  · subst h; exact Or.inl ⟨rfl, by simp⟩
                  · exact absurd rfl hx
                | copyDone next' =>
                  simp only [ctrlDFA, l1rStep] at hx ⊢
                  split_ifs at hx with h
                  · subst h; exact Or.inr ⟨rfl, by simp⟩
                  · exact absurd rfl hx
                | _ => exact absurd rfl hx) rest₁ hD₁
            have hlen₂ : rest₂.length < len := by
              simp only [List.length_append, List.length_replicate, List.length_cons] at hlen; omega
            have hm1 := flatten_map_replicate_const k₁ (.mul1Loop r next : L1RAct Γ Q)
              l1rAct1 1 (1 : Fin 3) rfl
            have hm2 :=
              flatten_map_replicate_const k₁ (.mul1Loop r next : L1RAct Γ Q) l1rAct2
                (primeOf r) (0 : Fin 3) rfl
            have hc1 :=
              flatten_map_replicate_const k₂ (.copyLoop next : L1RAct Γ Q) l1rAct1 1 (0 : Fin 3) rfl
            have hc2 :=
              flatten_map_replicate_const k₂ (.copyLoop next : L1RAct Γ Q) l1rAct2 1 (1 : Fin 3) rfl
            simp only [Nat.one_mul] at hm1 hc1 hc2
            simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
              l1rAct1, l1rAct2, hm1, hm2, hc1, hc2, List.nil_append] at hG1 hG2
            have hG1' : List.replicate (encode3 c) (0 : Fin 3) ++ List.replicate k₁ 1 ++ [2] ++
                (List.replicate k₂ 0 ++ (rest₂.map l1rAct1).flatten) ∈ genLangSep 0 1 2 := by
              simpa [List.append_assoc] using hG1
            obtain ⟨hk1, hG1_rest⟩ := (mem_genLangSep_block_cons h01 h02 h12 _ _ _).mp hG1'
            have hG2' : List.replicate (primeOf r * k₁) (0 : Fin 3) ++ List.replicate k₂ 1 ++ [2] ++
                (rest₂.map l1rAct2).flatten ∈ genLangSep 0 1 2 := by
              simpa [List.append_assoc] using hG2
            obtain ⟨hk2, hG2_rest⟩ := (mem_genLangSep_block_cons h01 h02 h12 _ _ _).mp hG2'
            have hk2_eq : k₂ = encode3 (Function.update c r (c r + 1)) := by
              rw [← hk2, ← hk1, encode3_update_inc]
            rw [hk2_eq] at hG1_rest
            have hrec := ih rest₂.length hlen₂ rest₂ le_rfl next
              (Function.update c r (c r + 1)) hD₂ hG1_rest hG2_rest
            have ha1 := flatten_map_replicate_nil k₁ (.mul1Loop r next : L1RAct Γ Q) l1rAlpha rfl
            have ha2 := flatten_map_replicate_nil k₂ (.copyLoop next : L1RAct Γ Q) l1rAlpha rfl
            simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
              l1rAlpha, ha1, ha2, List.nil_append]
            exact ReadCM3.Accepts.inc hprog hrec
          | dec r qp qz =>
            rw [show (ctrlDFA R).step (.atQ q) (.enter q) = .div1 r qp qz by
              simp [ctrlDFA, l1rStep, hprog]] at hD
            obtain ⟨k₁, rest₁, hbr⟩ := parse_div R r qp qz rest hD
            rcases hbr with ⟨rfl, hD₁⟩ | ⟨rem, hrem_pos, hrem_lt, rfl, hD₁⟩
            · obtain ⟨k₂, rest₂, rfl, hD₂⟩ := parse_loop R (.copyBack qp) (.atQ qp)
                (.copyLoop qp) (.copyDone qp) (by simp) (by
                  intro x hx
                  cases x with
                  | copyLoop qp' =>
                    simp only [ctrlDFA, l1rStep] at hx ⊢
                    split_ifs at hx with h
                    · subst h; exact Or.inl ⟨rfl, by simp⟩
                    · exact absurd rfl hx
                  | copyDone qp' =>
                    simp only [ctrlDFA, l1rStep] at hx ⊢
                    split_ifs at hx with h
                    · subst h; exact Or.inr ⟨rfl, by simp⟩
                    · exact absurd rfl hx
                  | _ => exact absurd rfl hx) rest₁ hD₁
              have hlen₂ : rest₂.length < len := by
                simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
                omega
              have hd1 := flatten_map_replicate_const k₁ (.div1Loop r qp qz : L1RAct Γ Q)
                l1rAct1 (primeOf r) (1 : Fin 3) rfl
              have hd2 := flatten_map_replicate_const k₁ (.div1Loop r qp qz : L1RAct Γ Q)
                l1rAct2 1 (0 : Fin 3) rfl
              have hc1 :=
                flatten_map_replicate_const k₂ (.copyLoop qp : L1RAct Γ Q) l1rAct1 1 (0 : Fin 3) rfl
              have hc2 :=
                flatten_map_replicate_const k₂ (.copyLoop qp : L1RAct Γ Q) l1rAct2 1 (1 : Fin 3) rfl
              simp only [Nat.one_mul] at hd2 hc1 hc2
              simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
                l1rAct1, l1rAct2, hd1, hd2, hc1, hc2, List.nil_append] at hG1 hG2
              have hG1' : List.replicate (encode3 c) (0 : Fin 3) ++
                  List.replicate (primeOf r * k₁) 1 ++ [2] ++
                  (List.replicate k₂ 0 ++ (rest₂.map l1rAct1).flatten) ∈ genLangSep 0 1 2 := by
                simpa [List.append_assoc] using hG1
              obtain ⟨hk1, hG1_rest⟩ := (mem_genLangSep_block_cons h01 h02 h12 _ _ _).mp hG1'
              have hG2' : List.replicate k₁ (0 : Fin 3) ++ List.replicate k₂ 1 ++ [2] ++
                  (rest₂.map l1rAct2).flatten ∈ genLangSep 0 1 2 := by
                simpa [List.append_assoc] using hG2
              obtain ⟨hk2, hG2_rest⟩ := (mem_genLangSep_block_cons h01 h02 h12 _ _ _).mp hG2'
              have hne : c r ≠ 0 := (primeOf_dvd_encode3_iff c r).mp ⟨k₁, hk1⟩
              have hk2_eq : k₂ = encode3 (Function.update c r (c r - 1)) := by
                rw [← encode3_div_primeOf c r hne, ← hk2, hk1,
                  Nat.mul_div_cancel_left k₁ (primeOf_pos r)]
              rw [hk2_eq] at hG1_rest
              have hrec := ih rest₂.length hlen₂ rest₂ le_rfl qp
                (Function.update c r (c r - 1)) hD₂ hG1_rest hG2_rest
              have ha1 := flatten_map_replicate_nil k₁ (.div1Loop r qp qz : L1RAct Γ Q) l1rAlpha rfl
              have ha2 := flatten_map_replicate_nil k₂ (.copyLoop qp : L1RAct Γ Q) l1rAlpha rfl
              simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
                l1rAlpha, ha1, ha2, List.nil_append]
              exact ReadCM3.Accepts.decPos hprog hne hrec
            · obtain ⟨k₂, rest₂, rfl, hD₂⟩ := parse_loop R (.restore r rem qz) (.atQ qz)
                (.restoreLoop r rem qz) (.restoreDone r rem qz) (by simp) (by
                  intro x hx
                  cases x with
                  | restoreLoop r' rem' qz' =>
                    simp only [ctrlDFA, l1rStep] at hx ⊢
                    split_ifs at hx with h
                    · rcases h with ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, by simp⟩
                    · exact absurd rfl hx
                  | restoreDone r' rem' qz' =>
                    simp only [ctrlDFA, l1rStep] at hx ⊢
                    split_ifs at hx with h
                    · rcases h with ⟨rfl, rfl, rfl⟩; exact Or.inr ⟨rfl, by simp⟩
                    · exact absurd rfl hx
                  | _ => exact absurd rfl hx) rest₁ hD₁
              have hlen₂ : rest₂.length < len := by
                simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
                omega
              have hd1 := flatten_map_replicate_const k₁ (.div1Loop r qp qz : L1RAct Γ Q)
                l1rAct1 (primeOf r) (1 : Fin 3) rfl
              have hd2 := flatten_map_replicate_const k₁ (.div1Loop r qp qz : L1RAct Γ Q)
                l1rAct2 1 (0 : Fin 3) rfl
              have hr1 := flatten_map_replicate_const k₂ (.restoreLoop r rem qz : L1RAct Γ Q)
                l1rAct1 (primeOf r) (0 : Fin 3) rfl
              have hr2 := flatten_map_replicate_const k₂ (.restoreLoop r rem qz : L1RAct Γ Q)
                l1rAct2 1 (1 : Fin 3) rfl
              simp only [Nat.one_mul] at hd2 hr2
              simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
                l1rAct1, l1rAct2, hd1, hd2, hr1, hr2, List.nil_append] at hG1 hG2
              have hG1' : List.replicate (encode3 c) (0 : Fin 3) ++
                  List.replicate (primeOf r * k₁ + rem.val) 1 ++ [2] ++
                  (List.replicate (primeOf r * k₂ + rem.val) 0 ++ (rest₂.map l1rAct1).flatten) ∈
                    genLangSep 0 1 2 := by
                simp only [List.replicate_add, List.append_assoc, List.singleton_append] at hG1 ⊢
                exact hG1
              obtain ⟨hk1, hG1_rest⟩ := (mem_genLangSep_block_cons h01 h02 h12 _ _ _).mp hG1'
              have hG2' : List.replicate k₁ (0 : Fin 3) ++ List.replicate k₂ 1 ++ [2] ++
                  (rest₂.map l1rAct2).flatten ∈ genLangSep 0 1 2 := by
                simpa [List.append_assoc] using hG2
              obtain ⟨hk2, hG2_rest⟩ := (mem_genLangSep_block_cons h01 h02 h12 _ _ _).mp hG2'
              have hz : c r = 0 := by
                by_contra hne
                obtain ⟨q0, hq0⟩ := (primeOf_dvd_encode3_iff c r).mpr hne
                have hmod := congrArg (· % primeOf r) (hk1.symm.trans hq0)
                rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt, Nat.mul_mod_right] at hmod
                omega
              have hrest_eq : primeOf r * k₂ + rem.val = encode3 c := by rw [← hk2, ← hk1]
              rw [hrest_eq] at hG1_rest
              have hrec := ih rest₂.length hlen₂ rest₂ le_rfl qz c hD₂ hG1_rest hG2_rest
              have ha1 := flatten_map_replicate_nil k₁ (.div1Loop r qp qz : L1RAct Γ Q) l1rAlpha rfl
              have ha2 :=
                flatten_map_replicate_nil k₂ (.restoreLoop r rem qz : L1RAct Γ Q) l1rAlpha rfl
              simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
                l1rAlpha, ha1, ha2, List.nil_append]
              exact ReadCM3.Accepts.decZero hprog hz hrec
        · rw [show (ctrlDFA R).step (.atQ q) (.enter q') = .dead by
            simp [ctrlDFA, l1rStep, hq], ctrlDFA_dead] at hD
          cases hD
      | _ =>
        rw [show (ctrlDFA R).step (.atQ q) _ = .dead from rfl, ctrlDFA_dead] at hD
        cases hD

/-- Simulate any finite-state `ReadCM3` using two binary rational transductions `T₁, T₂`
applied to `genLangSep 0 1 2` and an output morphism `α`. -/
theorem exists_l1r_of_readCM3 {Γ Q : Type*} [Finite Γ] [Finite Q]
    (R : ReadCM3 Γ Q) :
    ∃ (m : ℕ) (α : Fin m → List Γ) (T₁ T₂ : List (Fin 3) → List (Fin m) → Prop),
      IsRationalRel T₁ ∧ IsRationalRel T₂ ∧
      ∀ w : List Γ,
        R.Accepts R.init ![0, 0, 0] w ↔
          ∃ ρ : List (Fin m),
            ρ ∈ transductionApply T₁ (genLangSep 0 1 2) ∧
            ρ ∈ transductionApply T₂ (genLangSep 0 1 2) ∧
            w = (ρ.map α).flatten := by
  classical
  have : Finite (L1RState Q) := finite_l1rState
  have : Finite (L1RAct Γ Q) := finite_l1rAct
  obtain ⟨m, ⟨eA⟩⟩ := Finite.exists_equiv_fin (L1RAct Γ Q)
  obtain ⟨nS, ⟨eS⟩⟩ := Finite.exists_equiv_fin (L1RState Q)
  let act1' : Fin m → List (Fin 3) := l1rAct1 ∘ eA.symm
  let act2' : Fin m → List (Fin 3) := l1rAct2 ∘ eA.symm
  let α' : Fin m → List Γ := l1rAlpha ∘ eA.symm
  let D' : DFA (Fin m) (L1RState Q) := (ctrlDFA R).comap eA.symm
  let Dfin : DFA (Fin m) (Fin nS) :=
    { step := fun s x => eS (D'.step (eS.symm s) x)
      start := eS D'.start
      accept := { s | eS.symm s ∈ D'.accept } }
  have hDfin_eval : ∀ (s : L1RState Q) (ρ : List (Fin m)),
      Dfin.evalFrom (eS s) ρ = eS (D'.evalFrom s ρ) := by
    intro s ρ
    induction ρ generalizing s with
    | nil => rfl
    | cons x xs ih =>
      simp only [DFA.evalFrom_cons, Dfin, Equiv.symm_apply_apply]
      exact ih (D'.step s x)
  have hL1_reg : D'.accepts.IsRegular := by
    refine ⟨Fin nS, inferInstance, Dfin, ?_⟩
    ext ρ
    simp only [DFA.mem_accepts, DFA.eval, Dfin, hDfin_eval, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply]
  let univDFA : DFA (Fin m) Unit := { step := fun _ _ => (), start := (), accept := Set.univ }
  have hUniv_reg : Language.IsRegular (Set.univ : Language (Fin m)) :=
    ⟨Unit, inferInstance, univDFA, by ext x; exact ⟨fun _ => trivial, fun _ => Set.mem_univ _⟩⟩
  let T₁ : List (Fin 3) → List (Fin m) → Prop :=
    fun u ρ => ρ ∈ D'.accepts ∧ u = (ρ.map act1').flatten
  let T₂ : List (Fin 3) → List (Fin m) → Prop :=
    fun v ρ => ρ ∈ (Set.univ : Language (Fin m)) ∧ v = (ρ.map act2').flatten
  refine ⟨m, α', T₁, T₂,
    IsRationalRel.invMorphismInterRegular act1' hL1_reg,
    IsRationalRel.invMorphismInterRegular act2' hUniv_reg, fun w => ?_⟩
  constructor
  · intro hacc
    obtain ⟨ρ₀, hD₀, hG1₀, hG2₀, hα₀⟩ := l1r_forward R hacc
    let ρ := (L1RAct.boot :: ρ₀).map eA
    refine ⟨ρ, (mem_transductionApply_iff _ _ _).mpr ⟨_, ?_, ?_, rfl⟩,
      (mem_transductionApply_iff _ _ _).mpr ⟨_, ?_, Set.mem_univ _, rfl⟩, ?_⟩
    · have hmap : (ρ.map act1').flatten = [0] ++ (ρ₀.map l1rAct1).flatten := by
        simp only [ρ, act1', List.map_cons, List.map_map, Function.comp_def, Equiv.symm_apply_apply,
          List.flatten_cons, l1rAct1, List.singleton_append]
        rfl
      rw [hmap]
      simpa [encode3] using hG1₀
    · rw [show D'.accepts = List.map eA.symm ⁻¹' (ctrlDFA R).accepts from
        DFA.accepts_comap (ctrlDFA R) eA.symm]
      change (ρ.map eA.symm) ∈ (ctrlDFA R).accepts
      have hsym : ρ.map eA.symm = L1RAct.boot :: ρ₀ := by
        simp [ρ, List.map_map, Function.comp_def]
      rw [hsym, DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons]
      exact hD₀
    · have hmap : (ρ.map act2').flatten = (ρ₀.map l1rAct2).flatten := by
        simp only [ρ, act2', List.map_cons, List.map_map, Function.comp_def, Equiv.symm_apply_apply,
          List.flatten_cons, l1rAct2, List.nil_append]
        rfl
      rw [hmap]; exact hG2₀
    · rw [← hα₀]
      simp only [ρ, α', List.map_cons, List.map_map, Function.comp_def, Equiv.symm_apply_apply,
        List.flatten_cons, l1rAlpha, List.nil_append]
      rfl
  · rintro ⟨ρ, hT1ρ, hT2ρ, rfl⟩
    obtain ⟨u₁, hu₁, hDρ, rfl⟩ := (mem_transductionApply_iff _ _ _).mp hT1ρ
    obtain ⟨u₂, hu₂, _, rfl⟩ := (mem_transductionApply_iff _ _ _).mp hT2ρ
    let ρ₀ := ρ.map eA.symm
    have hD₀ : (ctrlDFA R).eval ρ₀ = .accepted := by
      have : ρ₀ ∈ (ctrlDFA R).accepts := by
        rw [show D'.accepts = List.map eA.symm ⁻¹' (ctrlDFA R).accepts from
          DFA.accepts_comap (ctrlDFA R) eA.symm] at hDρ
        exact hDρ
      exact this
    have hmap1 : (ρ.map act1').flatten = (ρ₀.map l1rAct1).flatten := by
      simp [ρ₀, act1', List.map_map, Function.comp_def]
    have hmap2 : (ρ.map act2').flatten = (ρ₀.map l1rAct2).flatten := by
      simp [ρ₀, act2', List.map_map, Function.comp_def]
    have hmapα : (ρ.map α').flatten = (ρ₀.map l1rAlpha).flatten := by
      simp [ρ₀, α', List.map_map, Function.comp_def]
    rw [hmap1] at hu₁
    rw [hmap2] at hu₂
    rw [hmapα]
    cases hρ₀ : ρ₀ with
    | nil => simp [hρ₀, DFA.eval, ctrlDFA] at hD₀
    | cons t rest =>
      rw [hρ₀] at hD₀ hu₁ hu₂
      cases t with
      | boot =>
        rw [DFA.eval, DFA.evalFrom_cons] at hD₀
        change (ctrlDFA R).evalFrom (.atQ R.init) rest = .accepted at hD₀
        have hacc := l1r_backward R rest.length rest le_rfl R.init ![0, 0, 0] hD₀
          (by simpa [encode3, l1rAct1] using hu₁) (by simpa [l1rAct2] using hu₂)
        simpa [l1rAlpha] using hacc
      | _ =>
        rw [DFA.eval, DFA.evalFrom_cons] at hD₀
        change (ctrlDFA R).evalFrom .dead rest = .accepted at hD₀
        rw [ctrlDFA_dead] at hD₀
        cases hD₀

end L1RSimulationSection

end Papers.arxiv_2210_15642

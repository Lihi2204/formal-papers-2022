module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "Quasi-deterministic 5' -> 3'
   Watson-Crick Automata", arXiv:2208.14730, https://arxiv.org/abs/2208.14730, DOI:
   https://doi.org/10.4204/EPTCS.367.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14730.Defs
public import Papers.arxiv_2208_14730.RegularRelation
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Main Separation Witnesses (Examples 2–3)

This module constructs explicit step-indexed trace runs (`TraceRun`) and proves the separation
witnesses of Examples 2 and 3 of Section 4 of Benedek Nagy, *Quasi-deterministic $5' \to 3'$
Watson-Crick Automata* (`arXiv:2208.14730`):

- **Example 2** (`ex-stD-nonD`, `main.tex:327-343`):
  $L_o = \{a^m b^n \mid m \le n \le 2m\}$ belongs to `qDNLang` (hence `qDLang`) and is outside
  `twoDetLIN` (even modulo the empty word).
- **Example 3** (`ex-bab+b`, `main.tex:345-355`):
  $b^* a b^* + b^*$ is regular and belongs to `qDF1Lang` (hence `qD1Lang` and `qDLang`), while
  lying outside `sDLang` (even modulo the empty word).
-/

public section

namespace Papers.arxiv_2208_14730

open scoped Computability

universe u v

/-! ### Explicit step-indexed trace runs for pumping arguments -/

/-- A concrete step-indexed realization of an `n`-step computation of a sensing WK automaton. -/
structure TraceRun {T : Type u} {Q : Type v} (A : SensingWKAutomaton T Q) (n : ℕ) where
  /-- Sequence of `n + 1` states visited along the run. -/
  qs : Fin (n + 1) → Q
  /-- String read by the left head at each step `i < n`. -/
  xs : Fin n → List T
  /-- String read by the right head at each step `i < n`. -/
  ys : Fin n → List T
  /-- Validity of each step transition in `A.step`. -/
  step_mem : ∀ i : Fin n, qs i.succ ∈ A.step (qs i.castSucc) (xs i) (ys i)

/-- Left symbols read in steps `[i, i + d)`. -/
def TraceRun.leftSeg {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) : ∀ (i d : ℕ), i + d ≤ n → List T
  | _, 0, _ => []
  | i, d + 1, h => R.xs ⟨i, by omega⟩ ++ R.leftSeg (i + 1) d (by omega)

/-- Right symbols read in steps `[i, i + d)` (in tape order, i.e., later steps first). -/
def TraceRun.rightSeg {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) : ∀ (i d : ℕ), i + d ≤ n → List T
  | _, 0, _ => []
  | i, d + 1, h => R.rightSeg (i + 1) d (by omega) ++ R.ys ⟨i, by omega⟩

/-- Zero-length left segment is empty. -/
theorem TraceRun.leftSeg_zero {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) (i : ℕ) (h : i + 0 ≤ n) : R.leftSeg i 0 h = [] := by
  rfl

/-- One-step unfolding of `TraceRun.leftSeg`. -/
theorem TraceRun.leftSeg_succ {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) (i d : ℕ) (h : i + (d + 1) ≤ n) :
    R.leftSeg i (d + 1) h = R.xs ⟨i, by omega⟩ ++ R.leftSeg (i + 1) d (by omega) := by
  rfl

/-- Zero-length right segment is empty. -/
theorem TraceRun.rightSeg_zero {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) (i : ℕ) (h : i + 0 ≤ n) : R.rightSeg i 0 h = [] := by
  rfl

/-- One-step unfolding of `TraceRun.rightSeg`. -/
theorem TraceRun.rightSeg_succ {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) (i d : ℕ) (h : i + (d + 1) ≤ n) :
    R.rightSeg i (d + 1) h = R.rightSeg (i + 1) d (by omega) ++ R.ys ⟨i, by omega⟩ := by
  rfl

/-- Congruence for `TraceRun.leftSeg` under index equalities. -/
theorem TraceRun.leftSeg_congr {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) {i₁ i₂ d₁ d₂ : ℕ} (hi : i₁ = i₂) (hd : d₁ = d₂)
    (h₁ : i₁ + d₁ ≤ n) (h₂ : i₂ + d₂ ≤ n) :
    R.leftSeg i₁ d₁ h₁ = R.leftSeg i₂ d₂ h₂ := by
  subst hi hd
  rfl

/-- Congruence for `TraceRun.rightSeg` under index equalities. -/
theorem TraceRun.rightSeg_congr {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) {i₁ i₂ d₁ d₂ : ℕ} (hi : i₁ = i₂) (hd : d₁ = d₂)
    (h₁ : i₁ + d₁ ≤ n) (h₂ : i₂ + d₂ ≤ n) :
    R.rightSeg i₁ d₁ h₁ = R.rightSeg i₂ d₂ h₂ := by
  subst hi hd
  rfl

/-- Every interval `[i, i + d)` of a `TraceRun` yields a `SensingWKAutomaton.Trace`. -/
theorem TraceRun.traceSeg {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) : ∀ (i d : ℕ) (h : i + d ≤ n),
      A.Trace d (R.qs ⟨i, by omega⟩) (R.leftSeg i d h) (R.rightSeg i d h) (R.qs ⟨i + d, by omega⟩)
  | i, 0, _ => SensingWKAutomaton.Trace.nil (R.qs ⟨i, by omega⟩)
  | i, d + 1, h => by
    have hstep : R.qs ⟨i + 1, by omega⟩ ∈
        A.step (R.qs ⟨i, by omega⟩) (R.xs ⟨i, by omega⟩) (R.ys ⟨i, by omega⟩) :=
      R.step_mem ⟨i, by omega⟩
    have hrest := R.traceSeg (i + 1) d (by omega)
    have hidx : (⟨i + 1 + d, by omega⟩ : Fin (n + 1)) = ⟨i + (d + 1), by omega⟩ := by
      ext; dsimp only; omega
    rw [hidx] at hrest
    exact SensingWKAutomaton.Trace.cons hstep hrest

/-- Additivity of `TraceRun.leftSeg` over adjacent intervals. -/
theorem TraceRun.leftSeg_add {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) : ∀ (i d₁ d₂ : ℕ) (h : i + (d₁ + d₂) ≤ n),
      R.leftSeg i (d₁ + d₂) h =
        R.leftSeg i d₁ (by omega) ++ R.leftSeg (i + d₁) d₂ (by omega)
  | i, 0, d₂, h => by
    simp only [Nat.zero_add, Nat.add_zero, TraceRun.leftSeg, List.nil_append]
  | i, d₁ + 1, d₂, h => by
    have ih := R.leftSeg_add (i + 1) d₁ d₂ (by omega)
    have hstep : R.leftSeg i (d₁ + 1 + d₂) h =
        R.xs ⟨i, by omega⟩ ++ R.leftSeg (i + 1) (d₁ + d₂) (by omega) :=
      (R.leftSeg_congr rfl (by omega) h (by omega)).trans (R.leftSeg_succ i (d₁ + d₂) (by omega))
    rw [hstep, ih, R.leftSeg_succ i d₁ (by omega), List.append_assoc,
      R.leftSeg_congr (i₁ := i + 1 + d₁) (i₂ := i + (d₁ + 1)) (by omega) rfl (by omega) (by omega)]

/-- Additivity of `TraceRun.rightSeg` over adjacent intervals. -/
theorem TraceRun.rightSeg_add {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) : ∀ (i d₁ d₂ : ℕ) (h : i + (d₁ + d₂) ≤ n),
      R.rightSeg i (d₁ + d₂) h =
        R.rightSeg (i + d₁) d₂ (by omega) ++ R.rightSeg i d₁ (by omega)
  | i, 0, d₂, h => by
    simp only [Nat.zero_add, Nat.add_zero, TraceRun.rightSeg, List.append_nil]
  | i, d₁ + 1, d₂, h => by
    have ih := R.rightSeg_add (i + 1) d₁ d₂ (by omega)
    have hstep : R.rightSeg i (d₁ + 1 + d₂) h =
        R.rightSeg (i + 1) (d₁ + d₂) (by omega) ++ R.ys ⟨i, by omega⟩ :=
      (R.rightSeg_congr rfl (by omega) h (by omega)).trans (R.rightSeg_succ i (d₁ + d₂) (by omega))
    rw [hstep, ih, R.rightSeg_succ i d₁ (by omega), List.append_assoc,
      R.rightSeg_congr (i₁ := i + 1 + d₁) (i₂ := i + (d₁ + 1)) (by omega) rfl (by omega) (by omega)]

/-- Appending one step on the right of `[0, t)` in `leftSeg`. -/
theorem TraceRun.leftSeg_append_one {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) (t : ℕ) (h : 0 + (t + 1) ≤ n) :
    R.leftSeg 0 (t + 1) h = R.leftSeg 0 t (by omega) ++ R.xs ⟨t, by omega⟩ := by
  have h1 := R.leftSeg_add 0 t 1 h
  have h2 : R.leftSeg (0 + t) 1 (by omega) = R.xs ⟨t, by omega⟩ := by
    rw [R.leftSeg_congr (Nat.zero_add t) rfl (by omega) (by omega),
      R.leftSeg_succ t 0 (by omega), R.leftSeg_zero, List.append_nil]
  rw [h1, h2]

/-- Appending one step on the right of `[0, t)` in `rightSeg`. -/
theorem TraceRun.rightSeg_append_one {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q} {n : ℕ}
    (R : TraceRun A n) (t : ℕ) (h : 0 + (t + 1) ≤ n) :
    R.rightSeg 0 (t + 1) h = R.ys ⟨t, by omega⟩ ++ R.rightSeg 0 t (by omega) := by
  have h1 := R.rightSeg_add 0 t 1 h
  have h2 : R.rightSeg (0 + t) 1 (by omega) = R.ys ⟨t, by omega⟩ := by
    rw [R.rightSeg_congr (Nat.zero_add t) rfl (by omega) (by omega),
      R.rightSeg_succ t 0 (by omega), R.rightSeg_zero, List.nil_append]
  rw [h1, h2]

/-- Length bound on `TraceRun.leftSeg`. -/
theorem TraceRun.leftSeg_length_le {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q}
    {n : ℕ} (R : TraceRun A n) (i d : ℕ) (h : i + d ≤ n) :
    (R.leftSeg i d h).length ≤ d * A.maxReadLen :=
  (R.traceSeg i d h).length_left_le

/-- Length bound on `TraceRun.rightSeg`. -/
theorem TraceRun.rightSeg_length_le {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q}
    {n : ℕ} (R : TraceRun A n) (i d : ℕ) (h : i + d ≤ n) :
    (R.rightSeg i d h).length ≤ d * A.maxReadLen :=
  (R.traceSeg i d h).length_right_le

/-- Every `SensingWKAutomaton.Trace` is realized by an explicit `TraceRun`. -/
theorem exists_traceRun_of_trace {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q}
    {n : ℕ} {q q' : Q} {X Y : List T} (htr : A.Trace n q X Y q') :
    ∃ R : TraceRun A n,
      R.qs ⟨0, Nat.zero_lt_succ n⟩ = q ∧
      R.qs ⟨n, Nat.lt_succ_self n⟩ = q' ∧
      R.leftSeg 0 n (by omega) = X ∧
      R.rightSeg 0 n (by omega) = Y := by
  induction htr with
  | nil q₀ =>
    refine ⟨{ qs := fun _ ↦ q₀
              xs := fun i ↦ Fin.elim0 i
              ys := fun i ↦ Fin.elim0 i
              step_mem := fun i ↦ Fin.elim0 i }, rfl, rfl, rfl, rfl⟩
  | @cons m q₀ q₁ q₂ x y Xr Yr hstep _ ih =>
    obtain ⟨R, hq1, hq2, hX, hY⟩ := ih
    let R' : TraceRun A (m + 1) :=
      { qs := Fin.cons q₀ R.qs
        xs := Fin.cons x R.xs
        ys := Fin.cons y R.ys
        step_mem := fun i ↦ by
          refine Fin.cases ?_ ?_ i
          · simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ]
            exact hq1.symm ▸ hstep
          · intro j
            simpa only [Fin.castSucc_succ, Fin.cons_succ] using R.step_mem j }
    have hshiftL : ∀ (i d : ℕ) (h : i + d ≤ m),
        R'.leftSeg (i + 1) d (by omega) = R.leftSeg i d h := by
      intro i d
      induction d generalizing i with
      | zero => intro _; rfl
      | succ d' ihd =>
        intro h
        change R'.xs ⟨i + 1, by omega⟩ ++ R'.leftSeg (i + 2) d' (by omega) =
          R.xs ⟨i, by omega⟩ ++ R.leftSeg (i + 1) d' (by omega)
        have hxs : R'.xs ⟨i + 1, by omega⟩ = R.xs ⟨i, by omega⟩ := rfl
        rw [hxs, ihd (i + 1) (by omega)]
    have hshiftR : ∀ (i d : ℕ) (h : i + d ≤ m),
        R'.rightSeg (i + 1) d (by omega) = R.rightSeg i d h := by
      intro i d
      induction d generalizing i with
      | zero => intro _; rfl
      | succ d' ihd =>
        intro h
        change R'.rightSeg (i + 2) d' (by omega) ++ R'.ys ⟨i + 1, by omega⟩ =
          R.rightSeg (i + 1) d' (by omega) ++ R.ys ⟨i, by omega⟩
        have hys : R'.ys ⟨i + 1, by omega⟩ = R.ys ⟨i, by omega⟩ := rfl
        rw [hys, ihd (i + 1) (by omega)]
    refine ⟨R', rfl, ?_, ?_, ?_⟩
    · exact hq2
    · change x ++ R'.leftSeg 1 m (by omega) = x ++ Xr
      rw [hshiftL 0 m (by omega), hX]
    · change R'.rightSeg 1 m (by omega) ++ y = Yr ++ y
      rw [hshiftR 0 m (by omega), hY]

/-- Minimal-step accepting `TraceRun` for a word `w ∈ A.language`: every internal state repeat
must consume at least one symbol. -/
theorem exists_min_accept_traceRun {T : Type u} {Q : Type v}
    (A : SensingWKAutomaton T Q) {w : List T} (hw : w ∈ A.language) :
    ∃ (n : ℕ) (R : TraceRun A n),
      R.qs ⟨0, Nat.zero_lt_succ n⟩ = A.start ∧
      R.qs ⟨n, Nat.lt_succ_self n⟩ ∈ A.accept ∧
      w = R.leftSeg 0 n (by omega) ++ R.rightSeg 0 n (by omega) ∧
      ∀ (i j : ℕ) (hij : i < j) (hj : j ≤ n),
        R.qs ⟨i, by omega⟩ = R.qs ⟨j, by omega⟩ →
        R.leftSeg i (j - i) (by omega) ≠ [] ∨ R.rightSeg i (j - i) (by omega) ≠ [] := by
  classical
  have hEx : ∃ n : ℕ, ∃ qF ∈ A.accept, ∃ X Y, A.Trace n A.start X Y qF ∧ w = X ++ Y := by
    obtain ⟨qF, hqF, n, X, Y, htr, hwEq⟩ := (A.mem_language_iff_exists_trace w).mp hw
    exact ⟨n, qF, hqF, X, Y, htr, hwEq⟩
  let n := Nat.find hEx
  obtain ⟨qF, hqF, X, Y, htr, hwEq⟩ := Nat.find_spec hEx
  obtain ⟨R, hq0, hqn, hX, hY⟩ := exists_traceRun_of_trace htr
  refine ⟨n, R, hq0, hqn.symm ▸ hqF, by rw [hwEq, hX, hY], ?_⟩
  intro i j hij hj hqij
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hL0, hR0⟩
  have htr1 := R.traceSeg 0 i (by omega)
  have htr2 := R.traceSeg j (n - j) (by omega)
  have htr2' : A.Trace (n - j) (R.qs ⟨i, by omega⟩)
      (R.leftSeg j (n - j) (by omega)) (R.rightSeg j (n - j) (by omega))
      (R.qs ⟨n, Nat.lt_succ_self n⟩) := by
    rw [hqij]
    have hjn : j + (n - j) = n := by omega
    simpa only [hjn] using htr2
  have h0i : (⟨0 + i, by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ := by ext; dsimp only; omega
  have hcomb' : A.Trace (i + (n - j)) A.start
      (R.leftSeg 0 i (by omega) ++ R.leftSeg j (n - j) (by omega))
      (R.rightSeg j (n - j) (by omega) ++ R.rightSeg 0 i (by omega)) qF := by
    have htr1' : A.Trace i (R.qs ⟨0, Nat.zero_lt_succ n⟩)
        (R.leftSeg 0 i (by omega)) (R.rightSeg 0 i (by omega)) (R.qs ⟨i, by omega⟩) := by
      simpa only [h0i] using htr1
    have htrc := htr1'.trans htr2'
    rw [hq0, hqn] at htrc
    exact htrc
  have hLsplit : R.leftSeg 0 n (by omega) =
      R.leftSeg 0 i (by omega) ++ R.leftSeg j (n - j) (by omega) := by
    have h1 := R.leftSeg_add 0 i (n - i) (by omega)
    have h2 := R.leftSeg_add i (j - i) (n - j) (by omega)
    have heq1 : i + (n - i) = n := by omega
    have heq2 : j - i + (n - j) = n - i := by omega
    have heq3 : i + (j - i) = j := by omega
    have h1' : R.leftSeg 0 n (by omega) =
        R.leftSeg 0 i (by omega) ++ R.leftSeg i (n - i) (by omega) := by
      simpa only [heq1, Nat.zero_add] using h1
    have h2' : R.leftSeg i (n - i) (by omega) =
        R.leftSeg i (j - i) (by omega) ++ R.leftSeg j (n - j) (by omega) := by
      simpa only [heq2, heq3] using h2
    rw [h1', h2', hL0, List.nil_append]
  have hRsplit : R.rightSeg 0 n (by omega) =
      R.rightSeg j (n - j) (by omega) ++ R.rightSeg 0 i (by omega) := by
    have h1 := R.rightSeg_add 0 i (n - i) (by omega)
    have h2 := R.rightSeg_add i (j - i) (n - j) (by omega)
    have heq1 : i + (n - i) = n := by omega
    have heq2 : j - i + (n - j) = n - i := by omega
    have heq3 : i + (j - i) = j := by omega
    have h1' : R.rightSeg 0 n (by omega) =
        R.rightSeg i (n - i) (by omega) ++ R.rightSeg 0 i (by omega) := by
      simpa only [heq1, Nat.zero_add] using h1
    have h2' : R.rightSeg i (n - i) (by omega) =
        R.rightSeg j (n - j) (by omega) ++ R.rightSeg i (j - i) (by omega) := by
      simpa only [heq2, heq3] using h2
    rw [h1', h2', hR0, List.append_nil]
  have hw' : w = (R.leftSeg 0 i (by omega) ++ R.leftSeg j (n - j) (by omega)) ++
      (R.rightSeg j (n - j) (by omega) ++ R.rightSeg 0 i (by omega)) :=
    hwEq.trans (by rw [← hX, ← hY, hLsplit, hRsplit])
  have hlt : i + (n - j) < n := by omega
  exact Nat.find_min hEx hlt ⟨qF, hqF, _, _, hcomb', hw'⟩

/-- Splitting a word `a^m b^c` into prefix `X`, middle `M`, and suffix `Y` when `|X| ≤ m` and
`|Y| ≤ c`. -/
theorem replicate_a_b_split {T : Type u} {a b : T} {m c : ℕ} {X M Y : List T}
    (heq : X ++ M ++ Y = List.replicate m a ++ List.replicate c b)
    (hX : X.length ≤ m) (hY : Y.length ≤ c) :
    X = List.replicate X.length a ∧
    Y = List.replicate Y.length b ∧
    M = List.replicate (m - X.length) a ++ List.replicate (c - Y.length) b := by
  have hXeq : X = List.replicate X.length a := by
    have htake := congrArg (List.take X.length) heq
    rw [List.append_assoc, List.take_left,
      List.take_append_of_le_length (by simpa only [List.length_replicate] using hX),
      List.take_replicate, Nat.min_eq_left hX] at htake
    exact htake
  have hYeq : Y = List.replicate Y.length b := by
    have hrev := congrArg List.reverse heq
    simp only [List.reverse_append, List.reverse_replicate, List.append_assoc] at hrev
    have htake := congrArg (List.take Y.length) hrev
    rw [show Y.length = Y.reverse.length from (List.length_reverse).symm, List.take_left,
      List.length_reverse,
      List.take_append_of_le_length (by simpa only [List.length_replicate] using hY),
      List.take_replicate, Nat.min_eq_left hY] at htake
    have hrev2 := congrArg List.reverse htake
    simpa only [List.reverse_reverse, List.reverse_replicate] using hrev2
  refine ⟨hXeq, hYeq, ?_⟩
  have hm : List.replicate m a = List.replicate X.length a ++ List.replicate (m - X.length) a := by
    rw [← List.replicate_add, Nat.add_sub_of_le hX]
  have hc : List.replicate c b = List.replicate (c - Y.length) b ++ List.replicate Y.length b := by
    rw [← List.replicate_add, Nat.sub_add_cancel hY]
  have h1 : X ++ (M ++ Y) =
      X ++ ((List.replicate (m - X.length) a ++ List.replicate (c - Y.length) b) ++ Y) := by
    calc X ++ (M ++ Y) = X ++ M ++ Y := (List.append_assoc X M Y).symm
      _ = List.replicate m a ++ List.replicate c b := heq
      _ = (List.replicate X.length a ++ List.replicate (m - X.length) a) ++
            (List.replicate (c - Y.length) b ++ List.replicate Y.length b) := by rw [hm, hc]
      _ = X ++ ((List.replicate (m - X.length) a ++ List.replicate (c - Y.length) b) ++ Y) := by
            rw [← hXeq, ← hYeq]; simp only [List.append_assoc]
  exact List.append_cancel_right (List.append_cancel_left h1)

/-- If a sensing WK automaton accepts any nonempty word, its `maxReadLen` is positive. -/
theorem maxReadLen_pos_of_mem_nonempty {T : Type u} {Q : Type v}
    (A : SensingWKAutomaton T Q) {w : List T} (hw : w ∈ A.language) (hwNe : w ≠ []) :
    0 < A.maxReadLen := by
  obtain ⟨qF, _, n, X, Y, htr, rfl⟩ := (A.mem_language_iff_exists_trace w).mp hw
  by_contra h0
  have hr0 : A.maxReadLen = 0 := by omega
  have hX0 := htr.length_left_le
  have hY0 := htr.length_right_le
  rw [hr0, Nat.mul_zero] at hX0 hY0
  have hlen : (X ++ Y).length = 0 := by rw [List.length_append]; omega
  exact hwNe (List.eq_nil_of_length_eq_zero hlen)

/-! ### Example 2 (`ex-stD-nonD`, `main.tex:327-343`): `L_o ∈ qDN \ 2detLIN` -/

/-- The language $L_o = \{a^m b^n \mid m \le n \le 2m\}$ of Example 2 (`ex-stD-nonD`). -/
def langLo {T : Type u} (a b : T) : Language T :=
  {w : List T | ∃ m n : ℕ, m ≤ n ∧ n ≤ 2 * m ∧ w = List.replicate m a ++ List.replicate n b}

/-- **Section 4, Example 2 (part 1, `ex-stD-nonD`, `main.tex:328`)**:
$L_o = \{a^m b^n \mid m \le n \le 2m\}$ is accepted by a 1-state `qDN` sensing $5' \to 3'$ WK
automaton with two loop transitions `(a, b)` and `(a, bb)`. -/
theorem langLo_mem_qDNLang {T : Type u} (a b : T) : langLo a b ∈ qDNLang T := by
  classical
  let A : SensingWKAutomaton T Unit :=
    { start := ()
      accept := Set.univ
      step := fun _ u v ↦
        if (u = [a] ∧ v = [b]) ∨ (u = [a] ∧ v = [b, b]) then Set.univ else ∅
      finite_support := by
        let S : Set (Unit × List T × List T) := {((), [a], [b]), ((), [a], [b, b])}
        have hfin : S.Finite := Set.Finite.insert _ (Set.finite_singleton _)
        refine hfin.subset ?_
        rintro ⟨q, u, v⟩ hne
        cases q
        change Set.Nonempty (if (u = [a] ∧ v = [b]) ∨ (u = [a] ∧ v = [b, b])
          then (Set.univ : Set Unit) else ∅) at hne
        split_ifs at hne with h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact False.elim (Set.not_nonempty_empty hne) }
  have hN : A.IsStateless := A.isStateless_iff.mpr ⟨fun q ↦ by cases q; rfl, rfl⟩
  rw [mem_qDNLang_iff]
  refine ⟨Unit, inferInstance, A,
    A.isQDN_iff.mpr ⟨A.isQuasiDeterministic_of_isStateless hN, hN⟩, ?_⟩
  ext w
  rw [A.mem_language_iff_exists_trace]
  constructor
  · rintro ⟨_, _, k, X, Y, htr, rfl⟩
    have hxy : ∀ {m : ℕ} {q₁ q₂ : Unit} {X' Y' : List T}, A.Trace m q₁ X' Y' q₂ →
        ∃ n : ℕ, m ≤ n ∧ n ≤ 2 * m ∧ X' = List.replicate m a ∧ Y' = List.replicate n b := by
      intro m q₁ q₂ X' Y' h
      induction h with
      | nil _ => exact ⟨0, le_rfl, le_rfl, rfl, rfl⟩
      | @cons k' _ _ _ x y Xr Yr hstep _ ih =>
        obtain ⟨n, h1, h2, rfl, rfl⟩ := ih
        dsimp only [A] at hstep
        split_ifs at hstep with hc
        · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨n + 1, by omega, by omega,
              by rw [List.replicate_succ, List.singleton_append], by rw [List.replicate_succ']⟩
          · refine ⟨n + 2, by omega, by omega,
              by rw [List.replicate_succ, List.singleton_append], ?_⟩
            rw [List.replicate_succ', List.replicate_succ', List.append_assoc]
            rfl
        · exact False.elim hstep
    obtain ⟨n, h1, h2, rfl, rfl⟩ := hxy htr
    exact ⟨k, n, h1, h2, rfl⟩
  · rintro ⟨m, n, h1, h2, rfl⟩
    have htr : ∀ (m n : ℕ), m ≤ n → n ≤ 2 * m →
        A.Trace m () (List.replicate m a) (List.replicate n b) () := by
      intro m
      induction m with
      | zero =>
        intro n h1 h2
        have hn : n = 0 := by omega
        subst hn
        exact SensingWKAutomaton.Trace.nil ()
      | succ k ih =>
        intro n h1 h2
        by_cases hle : n ≤ 2 * k + 1
        · have hstep : () ∈ A.step () [a] [b] := by
            simp only [A, and_self, true_or, ↓reduceIte, Set.mem_univ]
          have hsub := ih (n - 1) (by omega) (by omega)
          have hcomb := SensingWKAutomaton.Trace.cons hstep hsub
          have hn1 : n - 1 + 1 = n := by omega
          rw [List.singleton_append, ← List.replicate_succ, ← List.replicate_succ', hn1] at hcomb
          exact hcomb
        · have hstep : () ∈ A.step () [a] [b, b] := by
            simp only [A, and_self, or_true, ↓reduceIte, Set.mem_univ]
          have hsub := ih (n - 2) (by omega) (by omega)
          have hcomb := SensingWKAutomaton.Trace.cons hstep hsub
          have hn2 : n - 2 + 2 = n := by omega
          have hrep : List.replicate (n - 2) b ++ [b, b] = List.replicate n b := by
            rw [show ([b, b] : List T) = [b] ++ [b] from rfl, ← List.append_assoc,
              ← List.replicate_succ', ← List.replicate_succ']
            have : n - 2 + 1 + 1 = n := by omega
            rw [this]
          rw [List.singleton_append, ← List.replicate_succ, hrep] at hcomb
          exact hcomb
    exact ⟨(), Set.mem_univ (), m, List.replicate m a, List.replicate n b, htr m n h1 h2, rfl⟩

/-- **Section 4, Example 2 (part 2, `ex-stD-nonD`, `main.tex:328-343`)**:
For `a ≠ b`, $L_o = \{a^m b^n \mid m \le n \le 2m\}$ is not accepted by any deterministic
sensing $5' \to 3'$ WK automaton (`2detLIN`), even modulo the empty word. -/
theorem langLo_not_mem_twoDetLIN_modEmpty {T : Type u} {a b : T} (hab : a ≠ b) :
    langLo a b ∉ modEmptyClass (twoDetLIN T) := by
  rw [mem_modEmptyClass_iff]
  rintro ⟨L, hLdet, heq⟩
  rw [mem_twoDetLIN_iff] at hLdet
  rcases hLdet with ⟨Q, hfin, A, hdet, rfl⟩
  let k := Fintype.card Q
  let r := A.maxReadLen
  have hkpos : 0 < k := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hrpos : 0 < r := by
    have habMem : [a, b] ∈ langLo a b := ⟨1, 1, le_rfl, by omega, rfl⟩
    have habA : [a, b] ∈ A.language :=
      (langEquivModEmpty_iff.mp heq [a, b] (List.cons_ne_nil a [b])).mp habMem
    exact maxReadLen_pos_of_mem_nonempty A habA (List.cons_ne_nil a [b])
  have hr_le_kr : r ≤ k * r := Nat.le_mul_of_pos_left r hkpos
  let m := 3 * (k * r) + 1
  let u := List.replicate m a ++ List.replicate m b
  let v := List.replicate m a ++ List.replicate (2 * m) b
  have huNe : u ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [u, List.length_append, List.length_replicate, List.length_nil, m] at hl
    omega
  have hvNe : v ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [v, List.length_append, List.length_replicate, List.length_nil, m] at hl
    omega
  have huA : u ∈ A.language :=
    (langEquivModEmpty_iff.mp heq u huNe).mp ⟨m, m, le_rfl, by omega, rfl⟩
  have hvA : v ∈ A.language :=
    (langEquivModEmpty_iff.mp heq v hvNe).mp ⟨m, 2 * m, by omega, le_rfl, rfl⟩
  obtain ⟨nu, Ru, hRu0, hRun, huEq, hRumin⟩ := exists_min_accept_traceRun A huA
  obtain ⟨qFv, hqFv, nv, Xv, Yv, htrv, hvEq0⟩ := (A.mem_language_iff_exists_trace v).mp hvA
  obtain ⟨Rv, hRv0, hRvn, hXv, hYv⟩ := exists_traceRun_of_trace htrv
  have hvEq : v = Rv.leftSeg 0 nv (by omega) ++ Rv.rightSeg 0 nv (by omega) := by
    rw [hvEq0, hXv, hYv]
  have hnu_gt : k < nu := by
    have hl := congrArg List.length huEq
    have hL := Ru.leftSeg_length_le 0 nu (by omega)
    have hR := Ru.rightSeg_length_le 0 nu (by omega)
    simp only [u, List.length_append, List.length_replicate, m] at hl
    nlinarith
  have hnv_gt : k < nv := by
    have hl := congrArg List.length hvEq
    have hL := Rv.leftSeg_length_le 0 nv (by omega)
    have hR := Rv.rightSeg_length_le 0 nv (by omega)
    simp only [v, List.length_append, List.length_replicate, m] at hl
    nlinarith
  have hagree : ∀ (t : ℕ) (ht : t ≤ k),
      Ru.qs ⟨t, by omega⟩ = Rv.qs ⟨t, by omega⟩ ∧
      Ru.leftSeg 0 t (by omega) = Rv.leftSeg 0 t (by omega) ∧
      Ru.rightSeg 0 t (by omega) = Rv.rightSeg 0 t (by omega) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨hRu0.trans hRv0.symm, rfl, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨hqt, hLt, hRt⟩ := ih (by omega)
      -- Split `u` and `v` after `t` steps
      have hLu_add := Ru.leftSeg_add 0 t (nu - t) (by omega)
      have hRu_add := Ru.rightSeg_add 0 t (nu - t) (by omega)
      have hLv_add := Rv.leftSeg_add 0 t (nv - t) (by omega)
      have hRv_add := Rv.rightSeg_add 0 t (nv - t) (by omega)
      have hu_decomp : Ru.leftSeg 0 t (by omega) ++
          (Ru.leftSeg t (nu - t) (by omega) ++ Ru.rightSeg t (nu - t) (by omega)) ++
          Ru.rightSeg 0 t (by omega) = u := by
        have h1 : t + (nu - t) = nu := by omega
        have hL' : Ru.leftSeg 0 nu (by omega) =
            Ru.leftSeg 0 t (by omega) ++ Ru.leftSeg t (nu - t) (by omega) := by
          simpa only [h1, Nat.zero_add] using hLu_add
        have hR' : Ru.rightSeg 0 nu (by omega) =
            Ru.rightSeg t (nu - t) (by omega) ++ Ru.rightSeg 0 t (by omega) := by
          simpa only [h1, Nat.zero_add] using hRu_add
        rw [huEq, hL', hR']
        simp only [List.append_assoc]
      have hv_decomp : Rv.leftSeg 0 t (by omega) ++
          (Rv.leftSeg t (nv - t) (by omega) ++ Rv.rightSeg t (nv - t) (by omega)) ++
          Rv.rightSeg 0 t (by omega) = v := by
        have h1 : t + (nv - t) = nv := by omega
        have hL' : Rv.leftSeg 0 nv (by omega) =
            Rv.leftSeg 0 t (by omega) ++ Rv.leftSeg t (nv - t) (by omega) := by
          simpa only [h1, Nat.zero_add] using hLv_add
        have hR' : Rv.rightSeg 0 nv (by omega) =
            Rv.rightSeg t (nv - t) (by omega) ++ Rv.rightSeg 0 t (by omega) := by
          simpa only [h1, Nat.zero_add] using hRv_add
        rw [hvEq, hL', hR']
        simp only [List.append_assoc]
      have hLt_le : (Ru.leftSeg 0 t (by omega)).length ≤ t * r :=
        Ru.leftSeg_length_le 0 t (by omega)
      have hRt_le : (Ru.rightSeg 0 t (by omega)).length ≤ t * r :=
        Ru.rightSeg_length_le 0 t (by omega)
      have htr_le : t * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
      obtain ⟨_, _, hMu⟩ := replicate_a_b_split hu_decomp (by omega) (by omega)
      obtain ⟨_, _, hMv⟩ := replicate_a_b_split hv_decomp
        (by rw [← hLt]; omega) (by rw [← hRt]; omega)
      rw [← hLt, ← hRt] at hMv
      -- Decompose step `t` on `u`
      have hstepU := Ru.step_mem ⟨t, by omega⟩
      have hstepV := Rv.step_mem ⟨t, by omega⟩
      have hMu_step : Ru.xs ⟨t, by omega⟩ ++
          (Ru.leftSeg (t + 1) (nu - (t + 1)) (by omega) ++
            Ru.rightSeg (t + 1) (nu - (t + 1)) (by omega)) ++
          Ru.ys ⟨t, by omega⟩ =
          List.replicate (m - (Ru.leftSeg 0 t (by omega)).length) a ++
          List.replicate (m - (Ru.rightSeg 0 t (by omega)).length) b := by
        rw [← hMu]
        have hLu1 : Ru.leftSeg t (nu - t) (by omega) =
            Ru.xs ⟨t, by omega⟩ ++ Ru.leftSeg (t + 1) (nu - (t + 1)) (by omega) :=
          (Ru.leftSeg_congr rfl (by omega) (by omega) (by omega)).trans
            (Ru.leftSeg_succ t (nu - (t + 1)) (by omega))
        have hRu1 : Ru.rightSeg t (nu - t) (by omega) =
            Ru.rightSeg (t + 1) (nu - (t + 1)) (by omega) ++ Ru.ys ⟨t, by omega⟩ :=
          (Ru.rightSeg_congr rfl (by omega) (by omega) (by omega)).trans
            (Ru.rightSeg_succ t (nu - (t + 1)) (by omega))
        rw [hLu1, hRu1]
        simp only [List.append_assoc]
      have hxu_le : (Ru.xs ⟨t, by omega⟩).length ≤ r := A.length_left_le_maxReadLen hstepU
      have hyu_le : (Ru.ys ⟨t, by omega⟩).length ≤ r := A.length_right_le_maxReadLen hstepU
      obtain ⟨hxu_eq, hyu_eq, _⟩ := replicate_a_b_split hMu_step (by omega) (by omega)
      -- Step `t` of `Ru` also applies to remaining tape `Mv` of `Rv`
      have hMv_u : List.replicate (m - (Ru.leftSeg 0 t (by omega)).length) a ++
          List.replicate (2 * m - (Ru.rightSeg 0 t (by omega)).length) b =
          Ru.xs ⟨t, by omega⟩ ++
          (List.replicate (m - (Ru.leftSeg 0 t (by omega)).length - (Ru.xs ⟨t, by omega⟩).length) a
            ++ List.replicate
              (2 * m - (Ru.rightSeg 0 t (by omega)).length - (Ru.ys ⟨t, by omega⟩).length) b) ++
          Ru.ys ⟨t, by omega⟩ := by
        have ha1 : m - (Ru.leftSeg 0 t (by omega)).length =
            (Ru.xs ⟨t, by omega⟩).length +
              (m - (Ru.leftSeg 0 t (by omega)).length - (Ru.xs ⟨t, by omega⟩).length) := by
          omega
        have hb1 : 2 * m - (Ru.rightSeg 0 t (by omega)).length =
            (2 * m - (Ru.rightSeg 0 t (by omega)).length - (Ru.ys ⟨t, by omega⟩).length) +
              (Ru.ys ⟨t, by omega⟩).length := by
          omega
        conv_lhs => rw [ha1, hb1, List.replicate_add, List.replicate_add]
        rw [← hxu_eq, ← hyu_eq]
        simp only [List.append_assoc]
      -- Step `t` of `Rv` applies to the same remaining tape `Mv`
      have hMv_v : List.replicate (m - (Ru.leftSeg 0 t (by omega)).length) a ++
          List.replicate (2 * m - (Ru.rightSeg 0 t (by omega)).length) b =
          Rv.xs ⟨t, by omega⟩ ++
          (Rv.leftSeg (t + 1) (nv - (t + 1)) (by omega) ++
            Rv.rightSeg (t + 1) (nv - (t + 1)) (by omega)) ++
          Rv.ys ⟨t, by omega⟩ := by
        rw [← hMv]
        have hLv1 : Rv.leftSeg t (nv - t) (by omega) =
            Rv.xs ⟨t, by omega⟩ ++ Rv.leftSeg (t + 1) (nv - (t + 1)) (by omega) :=
          (Rv.leftSeg_congr rfl (by omega) (by omega) (by omega)).trans
            (Rv.leftSeg_succ t (nv - (t + 1)) (by omega))
        have hRv1 : Rv.rightSeg t (nv - t) (by omega) =
            Rv.rightSeg (t + 1) (nv - (t + 1)) (by omega) ++ Rv.ys ⟨t, by omega⟩ :=
          (Rv.rightSeg_congr rfl (by omega) (by omega) (by omega)).trans
            (Rv.rightSeg_succ t (nv - (t + 1)) (by omega))
        rw [hLv1, hRv1]
        simp only [List.append_assoc]
      have hstepV' : Rv.qs ⟨t + 1, by omega⟩ ∈
          A.step (Ru.qs ⟨t, by omega⟩) (Rv.xs ⟨t, by omega⟩) (Rv.ys ⟨t, by omega⟩) := by
        rw [hqt]; exact hstepV
      obtain ⟨hx_eq, hy_eq, hq_eq⟩ := (A.isDeterministic_iff.mp hdet)
        (Ru.qs ⟨t, by omega⟩) (Ru.qs ⟨t + 1, by omega⟩) (Rv.qs ⟨t + 1, by omega⟩)
        _ _ _ _ _ _ _ hstepU hstepV' hMv_u hMv_v
      refine ⟨hq_eq, ?_, ?_⟩
      · rw [Ru.leftSeg_append_one t (by omega), Rv.leftSeg_append_one t (by omega), hLt, hx_eq]
      · rw [Ru.rightSeg_append_one t (by omega), Rv.rightSeg_append_one t (by omega), hRt, hy_eq]
  -- Pigeonhole on the first `k + 1` states of `Ru`
  let f : Fin (k + 1) → Q := fun i ↦ Ru.qs ⟨i.1, by omega⟩
  have hcard : Fintype.card Q < Fintype.card (Fin (k + 1)) := by
    simp only [Fintype.card_fin, k]; omega
  obtain ⟨a₁, a₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have horder : ∃ (t₁ t₂ : ℕ), ∃ (ht1 : t₁ < t₂) (ht2 : t₂ ≤ k),
      Ru.qs ⟨t₁, by omega⟩ = Ru.qs ⟨t₂, by omega⟩ := by
    have ha1 := a₁.isLt
    have ha2 := a₂.isLt
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a₁.1, a₂.1, hlt, by omega, hfeq⟩
    · exact ⟨a₂.1, a₁.1, hgt, by omega, hfeq.symm⟩
  obtain ⟨t₁, t₂, ht12, ht2k, hqt12⟩ := horder
  -- Decompose `u` and `v` at `t₁` and `t₂`
  let X1 := Ru.leftSeg 0 t₁ (by omega)
  let Y1 := Ru.rightSeg 0 t₁ (by omega)
  let Xc := Ru.leftSeg t₁ (t₂ - t₁) (by omega)
  let Yc := Ru.rightSeg t₁ (t₂ - t₁) (by omega)
  let X2u := Ru.leftSeg t₂ (nu - t₂) (by omega)
  let Y2u := Ru.rightSeg t₂ (nu - t₂) (by omega)
  let X2v := Rv.leftSeg t₂ (nv - t₂) (by omega)
  let Y2v := Rv.rightSeg t₂ (nv - t₂) (by omega)
  have hXcYc_ne : Xc ≠ [] ∨ Yc ≠ [] := hRumin t₁ t₂ ht12 (by omega) hqt12
  have hLu_t12 : Ru.leftSeg 0 nu (by omega) = X1 ++ Xc ++ X2u := by
    have h1 := Ru.leftSeg_add 0 t₂ (nu - t₂) (by omega)
    have h2 := Ru.leftSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have e1 : t₂ + (nu - t₂) = nu := by omega
    have e2 : t₁ + (t₂ - t₁) = t₂ := by omega
    have h1' : Ru.leftSeg 0 nu (by omega) = Ru.leftSeg 0 t₂ (by omega) ++ X2u := by
      simpa only [e1, Nat.zero_add] using h1
    have h2' : Ru.leftSeg 0 t₂ (by omega) = X1 ++ Xc := by
      simpa only [e2, Nat.zero_add] using h2
    rw [h1', h2']
  have hRu_t12 : Ru.rightSeg 0 nu (by omega) = Y2u ++ Yc ++ Y1 := by
    have h1 := Ru.rightSeg_add 0 t₂ (nu - t₂) (by omega)
    have h2 := Ru.rightSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have e1 : t₂ + (nu - t₂) = nu := by omega
    have e2 : t₁ + (t₂ - t₁) = t₂ := by omega
    have h1' : Ru.rightSeg 0 nu (by omega) = Y2u ++ Ru.rightSeg 0 t₂ (by omega) := by
      simpa only [e1, Nat.zero_add] using h1
    have h2' : Ru.rightSeg 0 t₂ (by omega) = Yc ++ Y1 := by
      simpa only [e2, Nat.zero_add] using h2
    rw [h1', h2', List.append_assoc]
  have hLv_t12 : Rv.leftSeg 0 nv (by omega) = X1 ++ Xc ++ X2v := by
    have h1 := Rv.leftSeg_add 0 t₂ (nv - t₂) (by omega)
    have h2 := Rv.leftSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have e1 : t₂ + (nv - t₂) = nv := by omega
    have e2 : t₁ + (t₂ - t₁) = t₂ := by omega
    have h1' : Rv.leftSeg 0 nv (by omega) = Rv.leftSeg 0 t₂ (by omega) ++ X2v := by
      simpa only [e1, Nat.zero_add] using h1
    rw [h1', ← (hagree t₂ ht2k).2.1]
    have h2u := Ru.leftSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have h2u' : Ru.leftSeg 0 t₂ (by omega) = X1 ++ Xc := by
      simpa only [e2, Nat.zero_add] using h2u
    rw [h2u']
  have hRv_t12 : Rv.rightSeg 0 nv (by omega) = Y2v ++ Yc ++ Y1 := by
    have h1 := Rv.rightSeg_add 0 t₂ (nv - t₂) (by omega)
    have e1 : t₂ + (nv - t₂) = nv := by omega
    have e2 : t₁ + (t₂ - t₁) = t₂ := by omega
    have h1' : Rv.rightSeg 0 nv (by omega) = Y2v ++ Rv.rightSeg 0 t₂ (by omega) := by
      simpa only [e1, Nat.zero_add] using h1
    rw [h1', ← (hagree t₂ ht2k).2.2]
    have h2u := Ru.rightSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have h2u' : Ru.rightSeg 0 t₂ (by omega) = Yc ++ Y1 := by
      simpa only [e2, Nat.zero_add] using h2u
    rw [h2u', List.append_assoc]
  -- Extract `X1 ++ Xc = a^{|X1| + |Xc|}` and `Yc ++ Y1 = b^{|Yc| + |Y1|}`
  have hLt2_le : (X1 ++ Xc).length ≤ k * r := by
    have h2u := Ru.leftSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have e2 : t₁ + (t₂ - t₁) = t₂ := by omega
    have h2u' : Ru.leftSeg 0 t₂ (by omega) = X1 ++ Xc := by
      simpa only [e2, Nat.zero_add] using h2u
    rw [← h2u']
    exact (Ru.leftSeg_length_le 0 t₂ (by omega)).trans (Nat.mul_le_mul_right r ht2k)
  have hRt2_le : (Yc ++ Y1).length ≤ k * r := by
    have h2u := Ru.rightSeg_add 0 t₁ (t₂ - t₁) (by omega)
    have e2 : t₁ + (t₂ - t₁) = t₂ := by omega
    have h2u' : Ru.rightSeg 0 t₂ (by omega) = Yc ++ Y1 := by
      simpa only [e2, Nat.zero_add] using h2u
    rw [← h2u']
    exact (Ru.rightSeg_length_le 0 t₂ (by omega)).trans (Nat.mul_le_mul_right r ht2k)
  have hu_split : (X1 ++ Xc) ++ (X2u ++ Y2u) ++ (Yc ++ Y1) =
      List.replicate m a ++ List.replicate m b := by
    change (X1 ++ Xc) ++ (X2u ++ Y2u) ++ (Yc ++ Y1) = u
    rw [huEq, hLu_t12, hRu_t12]
    simp only [List.append_assoc]
  have hv_split : (X1 ++ Xc) ++ (X2v ++ Y2v) ++ (Yc ++ Y1) =
      List.replicate m a ++ List.replicate (2 * m) b := by
    change (X1 ++ Xc) ++ (X2v ++ Y2v) ++ (Yc ++ Y1) = v
    rw [hvEq, hLv_t12, hRv_t12]
    simp only [List.append_assoc]
  obtain ⟨hX1Xc_eq, hYcY1_eq, hM2u⟩ := replicate_a_b_split hu_split (by omega) (by omega)
  obtain ⟨_, _, hM2v⟩ := replicate_a_b_split hv_split (by omega) (by omega)
  have hX1_eq : X1 = List.replicate X1.length a := by
    have htake := congrArg (List.take X1.length) hX1Xc_eq
    rw [List.take_left, List.take_replicate,
      Nat.min_eq_left (by rw [List.length_append]; omega)] at htake
    exact htake
  have hXc_eq : Xc = List.replicate Xc.length a := by
    have hdrop := congrArg (List.drop X1.length) hX1Xc_eq
    rw [List.drop_left, List.drop_replicate, List.length_append, Nat.add_sub_cancel_left] at hdrop
    exact hdrop
  have hYc_eq : Yc = List.replicate Yc.length b := by
    have htake := congrArg (List.take Yc.length) hYcY1_eq
    rw [List.take_left, List.take_replicate,
      Nat.min_eq_left (by rw [List.length_append]; omega)] at htake
    exact htake
  have hY1_eq : Y1 = List.replicate Y1.length b := by
    have hdrop := congrArg (List.drop Yc.length) hYcY1_eq
    rw [List.drop_left, List.drop_replicate, List.length_append, Nat.add_sub_cancel_left] at hdrop
    exact hdrop
  let da := Xc.length
  let db := Yc.length
  have hdapos : 0 < da + db := by
    rcases hXcYc_ne with h1 | h2
    · have := List.length_pos_iff.mpr h1; omega
    · have := List.length_pos_iff.mpr h2; omega
  have hda_le : da ≤ k * r := by rw [List.length_append] at hLt2_le; omega
  have hdb_le : db ≤ k * r := by rw [List.length_append] at hRt2_le; omega
  -- Helper traces on `Ru` and `Rv`
  have htr_u1 : A.Trace t₁ A.start X1 Y1 (Ru.qs ⟨t₁, by omega⟩) := by
    have h := Ru.traceSeg 0 t₁ (by omega)
    have e0 : (⟨0 + t₁, by omega⟩ : Fin (nu + 1)) = ⟨t₁, by omega⟩ := by ext; dsimp only; omega
    rw [hRu0, e0] at h
    exact h
  have htr_cyc : A.Trace (t₂ - t₁) (Ru.qs ⟨t₁, by omega⟩) Xc Yc (Ru.qs ⟨t₁, by omega⟩) := by
    have h := Ru.traceSeg t₁ (t₂ - t₁) (by omega)
    have e1 : (⟨t₁ + (t₂ - t₁), by omega⟩ : Fin (nu + 1)) = ⟨t₂, by omega⟩ := by
      ext; dsimp only; omega
    rw [e1, ← hqt12] at h
    exact h
  have htr_u2 :
      A.Trace (nu - t₂) (Ru.qs ⟨t₁, by omega⟩) X2u Y2u (Ru.qs ⟨nu, Nat.lt_succ_self nu⟩) := by
    have h := Ru.traceSeg t₂ (nu - t₂) (by omega)
    have e1 : (⟨t₂ + (nu - t₂), by omega⟩ : Fin (nu + 1)) = ⟨nu, Nat.lt_succ_self nu⟩ := by
      ext; dsimp only; omega
    rw [e1, ← hqt12] at h
    exact h
  have htr_v2 : A.Trace (nv - t₂) (Ru.qs ⟨t₁, by omega⟩) X2v Y2v qFv := by
    have h := Rv.traceSeg t₂ (nv - t₂) (by omega)
    have e1 : (⟨t₂ + (nv - t₂), by omega⟩ : Fin (nv + 1)) = ⟨nv, Nat.lt_succ_self nv⟩ := by
      ext; dsimp only; omega
    rw [e1, hRvn, ← (hagree t₂ ht2k).1, ← hqt12] at h
    exact h
  -- Three-way case split on `da` vs `db`
  rcases lt_trichotomy da db with hlt | hEq | hgt
  · -- Case `da < db`: omit cycle from `u`, accepting `a^{m - da} b^{m - db} ∉ L_o`
    have htr_short := htr_u1.trans htr_u2
    have hmemA : (X1 ++ X2u) ++ (Y2u ++ Y1) ∈ A.language :=
      (A.mem_language_iff_exists_trace _).mpr ⟨_, hRun, _, _, _, htr_short, rfl⟩
    have hword : (X1 ++ X2u) ++ (Y2u ++ Y1) =
        List.replicate (m - da) a ++ List.replicate (m - db) b := by
      have ha_eq : X1.length + (m - (X1 ++ Xc).length) = m - da := by
        rw [List.length_append] at hLt2_le ⊢; omega
      have hb_eq : (m - (Yc ++ Y1).length) + Y1.length = m - db := by
        rw [List.length_append] at hRt2_le ⊢; omega
      calc (X1 ++ X2u) ++ (Y2u ++ Y1) = X1 ++ (X2u ++ Y2u) ++ Y1 := by
            simp only [List.append_assoc]
        _ = List.replicate X1.length a ++
              (List.replicate (m - (X1 ++ Xc).length) a ++
                List.replicate (m - (Yc ++ Y1).length) b) ++
              List.replicate Y1.length b := by conv_lhs => rw [hX1_eq, hY1_eq, hM2u]
        _ = (List.replicate X1.length a ++ List.replicate (m - (X1 ++ Xc).length) a) ++
              (List.replicate (m - (Yc ++ Y1).length) b ++ List.replicate Y1.length b) := by
            simp only [List.append_assoc]
        _ = List.replicate (m - da) a ++ List.replicate (m - db) b := by
            rw [← List.replicate_add, ← List.replicate_add, ha_eq, hb_eq]
    have hne : (X1 ++ X2u) ++ (Y2u ++ Y1) ≠ [] := by
      intro h0
      have hl := congrArg List.length h0
      rw [hword] at hl
      simp only [List.length_append, List.length_replicate, List.length_nil] at hl
      omega
    obtain ⟨m', n', hm1, _, hw'⟩ := (langEquivModEmpty_iff.mp heq _ hne).mpr hmemA
    rw [hword] at hw'
    obtain ⟨rfl, rfl⟩ := replicate_append_replicate_inj hab hw'
    omega
  · -- Case `da = db > 0`: omit cycle from `v`, accepting `a^{m - da} b^{2m - da} ∉ L_o`
    have htr_short := htr_u1.trans htr_v2
    have hmemA : (X1 ++ X2v) ++ (Y2v ++ Y1) ∈ A.language :=
      (A.mem_language_iff_exists_trace _).mpr ⟨_, hqFv, _, _, _, htr_short, rfl⟩
    have hword : (X1 ++ X2v) ++ (Y2v ++ Y1) =
        List.replicate (m - da) a ++ List.replicate (2 * m - db) b := by
      have ha_eq : X1.length + (m - (X1 ++ Xc).length) = m - da := by
        rw [List.length_append] at hLt2_le ⊢; omega
      have hb_eq : (2 * m - (Yc ++ Y1).length) + Y1.length = 2 * m - db := by
        rw [List.length_append] at hRt2_le ⊢; omega
      calc (X1 ++ X2v) ++ (Y2v ++ Y1) = X1 ++ (X2v ++ Y2v) ++ Y1 := by
            simp only [List.append_assoc]
        _ = List.replicate X1.length a ++
              (List.replicate (m - (X1 ++ Xc).length) a ++
                List.replicate (2 * m - (Yc ++ Y1).length) b) ++
              List.replicate Y1.length b := by conv_lhs => rw [hX1_eq, hY1_eq, hM2v]
        _ = (List.replicate X1.length a ++ List.replicate (m - (X1 ++ Xc).length) a) ++
              (List.replicate (2 * m - (Yc ++ Y1).length) b ++ List.replicate Y1.length b) := by
            simp only [List.append_assoc]
        _ = List.replicate (m - da) a ++ List.replicate (2 * m - db) b := by
            rw [← List.replicate_add, ← List.replicate_add, ha_eq, hb_eq]
    have hne : (X1 ++ X2v) ++ (Y2v ++ Y1) ≠ [] := by
      intro h0
      have hl := congrArg List.length h0
      rw [hword] at hl
      simp only [List.length_append, List.length_replicate, List.length_nil] at hl
      omega
    obtain ⟨m', n', _, hm2, hw'⟩ := (langEquivModEmpty_iff.mp heq _ hne).mpr hmemA
    rw [hword] at hw'
    obtain ⟨rfl, rfl⟩ := replicate_append_replicate_inj hab hw'
    omega
  · -- Case `da > db`: repeat cycle once in `u`, accepting `a^{m + da} b^{m + db} ∉ L_o`
    have htr_long := htr_u1.trans (htr_cyc.trans (htr_cyc.trans htr_u2))
    have hmemA : (X1 ++ (Xc ++ (Xc ++ X2u))) ++ (((Y2u ++ Yc) ++ Yc) ++ Y1) ∈ A.language :=
      (A.mem_language_iff_exists_trace _).mpr ⟨_, hRun, _, _, _, htr_long, rfl⟩
    have hword : (X1 ++ (Xc ++ (Xc ++ X2u))) ++ (((Y2u ++ Yc) ++ Yc) ++ Y1) =
        List.replicate (m + da) a ++ List.replicate (m + db) b := by
      have ha_eq : X1.length + da + da + (m - (X1 ++ Xc).length) = m + da := by
        rw [List.length_append] at hLt2_le ⊢; omega
      have hb_eq : (m - (Yc ++ Y1).length) + db + db + Y1.length = m + db := by
        rw [List.length_append] at hRt2_le ⊢; omega
      calc (X1 ++ (Xc ++ (Xc ++ X2u))) ++ (((Y2u ++ Yc) ++ Yc) ++ Y1)
          = ((X1 ++ Xc) ++ Xc) ++ (X2u ++ Y2u) ++ ((Yc ++ Yc) ++ Y1) := by
            simp only [List.append_assoc]
        _ = ((List.replicate X1.length a ++ List.replicate da a) ++ List.replicate da a) ++
              (List.replicate (m - (X1 ++ Xc).length) a ++
                List.replicate (m - (Yc ++ Y1).length) b) ++
              ((List.replicate db b ++ List.replicate db b) ++ List.replicate Y1.length b) := by
            conv_lhs => rw [hX1_eq, hXc_eq, hYc_eq, hY1_eq, hM2u]
        _ = (((List.replicate X1.length a ++ List.replicate da a) ++ List.replicate da a) ++
                List.replicate (m - (X1 ++ Xc).length) a) ++
              (((List.replicate (m - (Yc ++ Y1).length) b ++ List.replicate db b) ++
                List.replicate db b) ++ List.replicate Y1.length b) := by
            simp only [List.append_assoc]
        _ = List.replicate (m + da) a ++ List.replicate (m + db) b := by
            rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
              ← List.replicate_add, ← List.replicate_add, ← List.replicate_add, ha_eq, hb_eq]
    have hne : (X1 ++ (Xc ++ (Xc ++ X2u))) ++ (((Y2u ++ Yc) ++ Yc) ++ Y1) ≠ [] := by
      intro h0
      have hl := congrArg List.length h0
      rw [hword] at hl
      simp only [List.length_append, List.length_replicate, List.length_nil] at hl
      omega
    obtain ⟨m', n', hm1, _, hw'⟩ := (langEquivModEmpty_iff.mp heq _ hne).mpr hmemA
    rw [hword] at hw'
    obtain ⟨rfl, rfl⟩ := replicate_append_replicate_inj hab hw'
    omega

/-- Exact form of Example 2: for `a ≠ b`, $L_o \notin \mathrm{2detLIN}$. -/
theorem langLo_not_mem_twoDetLIN {T : Type u} {a b : T} (hab : a ≠ b) :
    langLo a b ∉ twoDetLIN T :=
  fun h ↦ langLo_not_mem_twoDetLIN_modEmpty hab
    (mem_modEmptyClass_iff.mpr ⟨langLo a b, h, langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩)

/-! ### Example 3 (`ex-bab+b`, `main.tex:345-355`): `b^* a b^* + b^* ∈ qDF1 \ sD` -/

/-- The regular language $b^* a b^* + b^*$ of Example 3 (`ex-bab+b`). -/
def langBabOrB {T : Type u} (a b : T) : Language T :=
  {w : List T | (∃ m n : ℕ, w = List.replicate m b ++ [a] ++ List.replicate n b) ∨
    (∃ n : ℕ, w = List.replicate n b)}

/-- `langBabOrB a b` is regular (`langBab a b + {[b]}∗`). -/
theorem langBabOrB_isRegular {T : Type u} (a b : T) : (langBabOrB a b).IsRegular := by
  have hEq : langBabOrB a b = langBab a b + ({[b]} : Language T)∗ := by
    ext w
    rw [Language.mem_add, mem_langBab_iff, mem_kstar_singleton_char_iff]
    exact Iff.rfl
  rw [hEq]
  exact Cslib.Language.IsRegular.add (langBab_isRegular a b)
    (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char b))

/-- **Section 4, Example 3 (membership, `ex-bab+b`, `main.tex:352-353`)**:
For `a ≠ b`, `langBabOrB a b` is accepted by a 2-state `qDF1` (hence `qD1` and `qD`) automaton. -/
theorem langBabOrB_mem_qDF1Lang {T : Type u} {a b : T} (hab : a ≠ b) :
    langBabOrB a b ∈ qDF1Lang T := by
  classical
  let A : SensingWKAutomaton T Bool :=
    { start := false
      accept := Set.univ
      step := fun s u v ↦ match s with
        | false =>
          if u = [b] ∧ v = [] then {false}
          else if u = [a] ∧ v = [] then {true}
          else ∅
        | true => if u = [b] ∧ v = [] then {true} else ∅
      finite_support := by
        let S : Set (Bool × List T × List T) :=
          {(false, [b], []), (false, [a], []), (true, [b], [])}
        have hfin : S.Finite :=
          Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
        refine hfin.subset ?_
        rintro ⟨s, u, v⟩ hne
        cases s with
        | false =>
          change Set.Nonempty (if u = [b] ∧ v = [] then {false}
            else if u = [a] ∧ v = [] then {true} else ∅) at hne
          split_ifs at hne with h1 h2
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl rfl
          · rcases h2 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl rfl)
          · exact False.elim (Set.not_nonempty_empty hne)
        | true =>
          change Set.Nonempty (if u = [b] ∧ v = [] then {true} else ∅) at hne
          split_ifs at hne with h1
          · rcases h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr rfl)
          · exact False.elim (Set.not_nonempty_empty hne) }
  have h1 : A.IsOneLimited := by
    rw [A.isOneLimited_iff]
    intro s s' u v hp
    cases s with
    | false =>
      dsimp only [A] at hp
      split_ifs at hp with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      · rcases h2 with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim hp
    | true =>
      dsimp only [A] at hp
      split_ifs at hp with h1
      · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim hp
  have hdet : A.IsDeterministic := by
    rw [A.isDeterministic_iff]
    intro s s₁ s₂ w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
    cases s with
    | false =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ with h1b h1a <;> split_ifs at hp₂ with h2b h2a
      · rcases h1b with ⟨rfl, rfl⟩; rcases h2b with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · rcases h1b with ⟨rfl, rfl⟩; rcases h2a with ⟨rfl, rfl⟩
        have h := hw₁.symm.trans hw₂
        simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at h
        exact False.elim (hab h.1.symm)
      · exact False.elim hp₂
      · rcases h1a with ⟨rfl, rfl⟩; rcases h2b with ⟨rfl, rfl⟩
        have h := hw₁.symm.trans hw₂
        simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at h
        exact False.elim (hab h.1)
      · rcases h1a with ⟨rfl, rfl⟩; rcases h2a with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
      · exact False.elim hp₁
    | true =>
      dsimp only [A] at hp₁ hp₂
      split_ifs at hp₁ with h1 <;> split_ifs at hp₂ with h2
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, (Set.mem_singleton_iff.mp hp₁).trans (Set.mem_singleton_iff.mp hp₂).symm⟩
      · exact False.elim hp₂
      · exact False.elim hp₁
      · exact False.elim hp₁
  have htrue : ∀ w : List T,
      (∃ qF, A.Reaches (true, w) (qF, [])) ↔ ∃ n : ℕ, w = List.replicate n b := by
    intro w
    induction w with
    | nil => exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨true, Relation.ReflTransGen.refl⟩⟩
    | cons c u ih =>
      constructor
      · rintro ⟨qF, hr⟩
        rcases Relation.ReflTransGen.cases_head hr with hEq | ⟨s₁, hstep, hrest⟩
        · cases (Prod.mk.inj hEq).2
        · rcases (A.step_iff _ _).mp hstep with ⟨x, y, hst, hw⟩
          dsimp only [A] at hst
          split_ifs at hst with h1
          · rcases h1 with ⟨rfl, rfl⟩
            have hs₁ : s₁.1 = true := hst
            simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hw
            rcases hw with ⟨rfl, hu⟩
            rcases s₁ with ⟨st, wr⟩
            simp only at hs₁ hu
            subst hs₁ hu
            obtain ⟨n, rfl⟩ := ih.mp ⟨qF, hrest⟩
            exact ⟨n + 1, by rw [List.replicate_succ]⟩
          · exact False.elim hst
      · rintro ⟨n, hn⟩
        cases n with
        | zero => cases hn
        | succ k =>
          rw [List.replicate_succ] at hn
          rcases List.cons.inj hn with ⟨hc, hu⟩
          rw [hc, hu]
          obtain ⟨qF, hrest⟩ := ih.mpr ⟨k, hu⟩
          have hst : true ∈ A.step true [b] [] := by
            simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
          exact ⟨qF, Relation.ReflTransGen.head
            (SensingWKAutomaton.Step.mk hst
              (by simp only [List.cons_append, List.nil_append, List.append_nil]))
            (hu ▸ hrest)⟩
  have hfalse : ∀ w : List T, (∃ qF, A.Reaches (false, w) (qF, [])) ↔ w ∈ langBabOrB a b := by
    intro w
    induction w with
    | nil =>
      exact ⟨fun _ ↦ Or.inr ⟨0, rfl⟩, fun _ ↦ ⟨false, Relation.ReflTransGen.refl⟩⟩
    | cons c u ih =>
      constructor
      · rintro ⟨qF, hr⟩
        rcases Relation.ReflTransGen.cases_head hr with hEq | ⟨s₁, hstep, hrest⟩
        · cases (Prod.mk.inj hEq).2
        · rcases (A.step_iff _ _).mp hstep with ⟨x, y, hst, hw⟩
          dsimp only [A] at hst
          split_ifs at hst with hb ha
          · rcases hb with ⟨rfl, rfl⟩
            have hs₁ : s₁.1 = false := hst
            simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hw
            rcases hw with ⟨rfl, hu⟩
            rcases s₁ with ⟨st, wr⟩
            simp only at hs₁ hu
            subst hs₁ hu
            rcases ih.mp ⟨qF, hrest⟩ with ⟨m, n, rfl⟩ | ⟨n, rfl⟩
            · exact Or.inl ⟨m + 1, n, by simp only [List.replicate_succ, List.cons_append]⟩
            · exact Or.inr ⟨n + 1, by rw [List.replicate_succ]⟩
          · rcases ha with ⟨rfl, rfl⟩
            have hs₁ : s₁.1 = true := hst
            simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hw
            rcases hw with ⟨rfl, hu⟩
            rcases s₁ with ⟨st, wr⟩
            simp only at hs₁ hu
            subst hs₁ hu
            obtain ⟨n, rfl⟩ := (htrue u).mp ⟨qF, hrest⟩
            exact Or.inl ⟨0, n, rfl⟩
          · exact False.elim hst
      · intro hw
        rcases hw with ⟨m, n, h⟩ | ⟨n, h⟩
        · cases m with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, List.cons_append] at h
            rcases List.cons.inj h with ⟨hc, hu⟩
            rw [hc, hu]
            obtain ⟨qF, hrest⟩ := (htrue _).mpr ⟨n, rfl⟩
            have hst : true ∈ A.step false [a] [] := by
              dsimp only [A]
              split_ifs with h1 h2
              · exact False.elim (hab (List.cons.inj h1.1).1)
              · exact Set.mem_singleton _
              · exact False.elim (h2 ⟨rfl, rfl⟩)
            exact ⟨qF, Relation.ReflTransGen.head
              (SensingWKAutomaton.Step.mk hst
                (by simp only [List.cons_append, List.nil_append, List.append_nil])) hrest⟩
          | succ k =>
            simp only [List.replicate_succ, List.cons_append] at h
            rcases List.cons.inj h with ⟨hc, hu⟩
            rw [hc, hu]
            obtain ⟨qF, hrest⟩ := ih.mpr (Or.inl ⟨k, n, hu⟩)
            have hst : false ∈ A.step false [b] [] := by
              simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
            exact ⟨qF, Relation.ReflTransGen.head
              (SensingWKAutomaton.Step.mk hst
                (by simp only [List.cons_append, List.nil_append, List.append_nil]))
              (hu ▸ hrest)⟩
        · cases n with
          | zero => cases h
          | succ k =>
            rw [List.replicate_succ] at h
            rcases List.cons.inj h with ⟨hc, hu⟩
            rw [hc, hu]
            obtain ⟨qF, hrest⟩ := ih.mpr (Or.inr ⟨k, hu⟩)
            have hst : false ∈ A.step false [b] [] := by
              simp only [A, and_self, ↓reduceIte, Set.mem_singleton_iff]
            exact ⟨qF, Relation.ReflTransGen.head
              (SensingWKAutomaton.Step.mk hst
                (by simp only [List.cons_append, List.nil_append, List.append_nil]))
              (hu ▸ hrest)⟩
  rw [mem_qDF1Lang_iff]
  refine ⟨Bool, inferInstance, A,
    A.isQDF1_iff.mpr ⟨A.isQuasiDeterministic_of_isDeterministic hdet,
      A.isAllFinal_iff.mpr rfl, h1⟩, ?_⟩
  ext w
  rw [A.mem_language_iff]
  simp only [A, Set.mem_univ, true_and]
  exact hfalse w

/-- Helper: if `a` occurs in the left or right segment `[i, i + d)` of a `TraceRun`, then `a`
occurs in `xs t` or `ys t` at some step `t ∈ [i, i + d)`. -/
private theorem TraceRun.exists_step_mem {T : Type u} {Q : Type v} {A : SensingWKAutomaton T Q}
    {n : ℕ} (R : TraceRun A n) (a : T) :
    ∀ (i d : ℕ) (h : i + d ≤ n),
      a ∈ R.leftSeg i d h ++ R.rightSeg i d h →
      ∃ (t : ℕ) (ht : t < n), i ≤ t ∧ t < i + d ∧ (a ∈ R.xs ⟨t, ht⟩ ∨ a ∈ R.ys ⟨t, ht⟩)
  | _, 0, _, ha => by
    simp only [TraceRun.leftSeg, TraceRun.rightSeg, List.append_nil] at ha
    exact False.elim (List.not_mem_nil ha)
  | i, d + 1, h, ha => by
    simp only [TraceRun.leftSeg, TraceRun.rightSeg, List.mem_append] at ha
    rcases ha with (h1 | h2) | (h3 | h4)
    · exact ⟨i, by omega, le_rfl, by omega, Or.inl h1⟩
    · obtain ⟨t, ht, hi1, hid, hmem⟩ :=
        R.exists_step_mem a (i + 1) d (by omega) (List.mem_append_left _ h2)
      exact ⟨t, ht, by omega, by omega, hmem⟩
    · obtain ⟨t, ht, hi1, hid, hmem⟩ :=
        R.exists_step_mem a (i + 1) d (by omega) (List.mem_append_right _ h3)
      exact ⟨t, ht, by omega, by omega, hmem⟩
    · exact ⟨i, by omega, le_rfl, by omega, Or.inr h4⟩

/-- **Section 4, Example 3 (non-membership, `ex-bab+b`, `main.tex:345-351`)**:
For `a ≠ b`, $b^* a b^* + b^*$ is not accepted by any state-deterministic sensing $5' \to 3'$ WK
automaton (`sD`), even modulo the empty word. -/
theorem langBabOrB_not_mem_sDLang_modEmpty {T : Type u} {a b : T} (hab : a ≠ b) :
    langBabOrB a b ∉ modEmptyClass (sDLang T) := by
  classical
  rw [mem_modEmptyClass_iff]
  rintro ⟨L, hLsd, heq⟩
  rw [mem_sDLang_iff] at hLsd
  rcases hLsd with ⟨Q, hfin, A, hsd, rfl⟩
  have hsd' := A.isStateDeterministic_iff.mp hsd
  let k := Fintype.card Q
  let r := A.maxReadLen
  let N := (k + 1) * r + 1
  let w := List.replicate N b ++ [a] ++ List.replicate N b
  have hwNe : w ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [w, List.length_append, List.length_replicate, List.length_singleton,
      List.length_nil] at hl
    omega
  have hwA : w ∈ A.language :=
    (langEquivModEmpty_iff.mp heq w hwNe).mp (Or.inl ⟨N, N, rfl⟩)
  obtain ⟨qF, hqF, n, X, Y, htr, hwEq0⟩ := (A.mem_language_iff_exists_trace w).mp hwA
  obtain ⟨R, hR0, hRn, hX, hY⟩ := exists_traceRun_of_trace htr
  have hwEq : w = R.leftSeg 0 n (by omega) ++ R.rightSeg 0 n (by omega) := by
    rw [hwEq0, hX, hY]
  have ha_mem : a ∈ R.leftSeg 0 n (by omega) ++ R.rightSeg 0 n (by omega) := by
    rw [← hwEq]
    simp only [w, List.mem_append, List.mem_singleton, true_or, or_true]
  obtain ⟨t, htn, _, _, hat⟩ := R.exists_step_mem a 0 n (by omega) ha_mem
  -- Prove `t ≥ k + 1` since `a` sits at distance `N` from both ends of `w`
  have ht_ge : k + 1 ≤ t := by
    by_contra hlt
    have ht_le : t + 1 ≤ k + 1 := by omega
    rcases hat with hax | hay
    · have hpref : R.leftSeg 0 (t + 1) (by omega) <+: w := by
        have hadd := R.leftSeg_add 0 (t + 1) (n - (t + 1)) (by omega)
        have e1 : t + 1 + (n - (t + 1)) = n := by omega
        have hadd' : R.leftSeg 0 n (by omega) =
            R.leftSeg 0 (t + 1) (by omega) ++ R.leftSeg (t + 1) (n - (t + 1)) (by omega) := by
          simpa only [e1, Nat.zero_add] using hadd
        exact ⟨R.leftSeg (t + 1) (n - (t + 1)) (by omega) ++ R.rightSeg 0 n (by omega),
          by rw [hwEq, hadd', List.append_assoc]⟩
      have hlen_le : (R.leftSeg 0 (t + 1) (by omega)).length ≤ N := by
        have h1 : (R.leftSeg 0 (t + 1) (by omega)).length ≤ (t + 1) * r :=
          R.leftSeg_length_le 0 (t + 1) (by omega)
        have h2 : (t + 1) * r ≤ (k + 1) * r := Nat.mul_le_mul_right r ht_le
        omega
      have ha_seg : a ∈ R.leftSeg 0 (t + 1) (by omega) := by
        rw [R.leftSeg_append_one t (by omega)]
        exact List.mem_append_right _ hax
      have htake := congrArg (List.take (R.leftSeg 0 (t + 1) (by omega)).length) hpref.choose_spec
      dsimp only [w] at htake
      rw [List.take_left, List.append_assoc,
        List.take_append_of_le_length
          (by simpa only [List.length_replicate] using hlen_le)] at htake
      have ha' : a ∈ (List.replicate N b).take (R.leftSeg 0 (t + 1) (by omega)).length :=
        htake ▸ ha_seg
      exact hab (List.eq_of_mem_replicate (List.mem_of_mem_take ha'))
    · have hsuff : R.rightSeg 0 (t + 1) (by omega) <:+ w := by
        have hadd := R.rightSeg_add 0 (t + 1) (n - (t + 1)) (by omega)
        have e1 : t + 1 + (n - (t + 1)) = n := by omega
        have hadd' : R.rightSeg 0 n (by omega) =
            R.rightSeg (t + 1) (n - (t + 1)) (by omega) ++ R.rightSeg 0 (t + 1) (by omega) := by
          simpa only [e1, Nat.zero_add] using hadd
        exact ⟨R.leftSeg 0 n (by omega) ++ R.rightSeg (t + 1) (n - (t + 1)) (by omega),
          by rw [hwEq, hadd', List.append_assoc]⟩
      have hlen_le : (R.rightSeg 0 (t + 1) (by omega)).length ≤ N := by
        have h1 : (R.rightSeg 0 (t + 1) (by omega)).length ≤ (t + 1) * r :=
          R.rightSeg_length_le 0 (t + 1) (by omega)
        have h2 : (t + 1) * r ≤ (k + 1) * r := Nat.mul_le_mul_right r ht_le
        omega
      have ha_seg : a ∈ R.rightSeg 0 (t + 1) (by omega) := by
        rw [R.rightSeg_append_one t (by omega)]
        exact List.mem_append_left _ hay
      have hrev := List.reverse_prefix.mpr hsuff
      have hwrev : w.reverse = List.replicate N b ++ [a] ++ List.replicate N b := by
        simp only [w, List.reverse_append, List.reverse_replicate, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.append_assoc]
      rw [hwrev] at hrev
      have htake :=
        congrArg (List.take (R.rightSeg 0 (t + 1) (by omega)).reverse.length) hrev.choose_spec
      rw [List.take_left, List.append_assoc,
        List.take_append_of_le_length
          (by simpa only [List.length_reverse, List.length_replicate] using hlen_le)] at htake
      have ha' : a ∈ (List.replicate N b).take (R.rightSeg 0 (t + 1) (by omega)).reverse.length :=
        htake ▸ List.mem_reverse.mpr ha_seg
      exact hab (List.eq_of_mem_replicate (List.mem_of_mem_take ha'))
  -- Pigeonhole on the first `k + 1` states `0, ..., k`
  let f : Fin (k + 1) → Q := fun i ↦ R.qs ⟨i.1, by omega⟩
  have hcard : Fintype.card Q < Fintype.card (Fin (k + 1)) := by
    simp only [Fintype.card_fin, k]; omega
  obtain ⟨a₁, a₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have horder : ∃ (i j : ℕ), ∃ (hij : i < j) (hjk : j ≤ k),
      R.qs ⟨i, by omega⟩ = R.qs ⟨j, by omega⟩ := by
    have ha1 := a₁.isLt
    have ha2 := a₂.isLt
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a₁.1, a₂.1, hlt, by omega, hfeq⟩
    · exact ⟨a₂.1, a₁.1, hgt, by omega, hfeq.symm⟩
  obtain ⟨i, j, hij, hjk, hqij⟩ := horder
  let d := j - i
  have hdpos : 0 < d := by omega
  -- Periodicity of `R.qs` after index `i` by state-determinism
  have hper : ∀ (m : ℕ) (hm : i + m ≤ n),
      R.qs ⟨i + m, by omega⟩ =
        R.qs ⟨i + m % d, by have := Nat.mod_lt m hdpos; omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.zero_mod]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hmodlt : m % d < d := Nat.mod_lt m hdpos
      have hst1 := R.step_mem ⟨i + m, by omega⟩
      have hst2 := R.step_mem ⟨i + m % d, by omega⟩
      have hnext : R.qs ⟨i + m + 1, by omega⟩ = R.qs ⟨i + m % d + 1, by omega⟩ :=
        hsd' (R.qs ⟨i + m, by omega⟩) _ _ _ _ _ _ hst1 (by rw [hprev]; exact hst2)
      have hdiv : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
      by_cases hwrap : m % d + 1 < d
      · have hmod : (m + 1) % d = m % d + 1 := by
          have heq' : m + 1 = (m % d + 1) + d * (m / d) := by omega
          rw [heq', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
        have hidx1 : (⟨i + (m + 1), by omega⟩ : Fin (n + 1)) = ⟨i + m + 1, by omega⟩ := by
          ext; dsimp only; omega
        have hidx2 : (⟨i + (m + 1) % d, by omega⟩ : Fin (n + 1)) =
            ⟨i + m % d + 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx1, hidx2]
        exact hnext
      · have heqd : m % d + 1 = d := by omega
        have hmod : (m + 1) % d = 0 := by
          have heq' : m + 1 = d * (m / d + 1) := by nlinarith
          rw [heq', Nat.mul_mod_right]
        have hidx1 : (⟨i + (m + 1), by omega⟩ : Fin (n + 1)) = ⟨i + m + 1, by omega⟩ := by
          ext; dsimp only; omega
        have hidx2 : (⟨i + m % d + 1, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := by
          ext; dsimp only; omega
        have hidx3 : (⟨i + (m + 1) % d, by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx1, hidx3, hnext, hidx2, ← hqij]
  -- Let `s₀ = i + (t - i) % d ∈ [i, j)`: then `R.qs t = R.qs s₀` and `R.qs (t + 1) = R.qs (s₀ + 1)`
  let s₀ := i + (t - i) % d
  have hs0_lt : s₀ < j := by
    have := Nat.mod_lt (t - i) hdpos
    omega
  have hqt_s0 : R.qs ⟨t, by omega⟩ = R.qs ⟨s₀, by omega⟩ := by
    have h := hper (t - i) (by omega)
    have e1 : i + (t - i) = t := by omega
    simpa only [e1] using h
  have hqt1_s01 : R.qs ⟨t + 1, by omega⟩ = R.qs ⟨s₀ + 1, by omega⟩ :=
    hsd' (R.qs ⟨t, by omega⟩) _ _ _ _ _ _
      (R.step_mem ⟨t, htn⟩) (by rw [hqt_s0]; exact R.step_mem ⟨s₀, by omega⟩)
  -- Build a cycle at `R.qs t` containing step `t` (which reads `a`)
  have htr_a : A.Trace (j - (s₀ + 1)) (R.qs ⟨t + 1, by omega⟩)
      (R.leftSeg (s₀ + 1) (j - (s₀ + 1)) (by omega))
      (R.rightSeg (s₀ + 1) (j - (s₀ + 1)) (by omega))
      (R.qs ⟨i, by omega⟩) := by
    have h := R.traceSeg (s₀ + 1) (j - (s₀ + 1)) (by omega)
    have e1 : (⟨s₀ + 1 + (j - (s₀ + 1)), by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := by
      ext; dsimp only; omega
    rw [e1, ← hqij, ← hqt1_s01] at h
    exact h
  have htr_b : A.Trace (s₀ - i) (R.qs ⟨i, by omega⟩)
      (R.leftSeg i (s₀ - i) (by omega))
      (R.rightSeg i (s₀ - i) (by omega))
      (R.qs ⟨t, by omega⟩) := by
    have h := R.traceSeg i (s₀ - i) (by omega)
    have e1 : (⟨i + (s₀ - i), by omega⟩ : Fin (n + 1)) = ⟨s₀, by omega⟩ := by
      ext; dsimp only; omega
    rw [e1, ← hqt_s0] at h
    exact h
  have htr_cyc : A.Trace (1 + ((j - (s₀ + 1)) + (s₀ - i))) (R.qs ⟨t, by omega⟩)
      (R.xs ⟨t, htn⟩ ++
        (R.leftSeg (s₀ + 1) (j - (s₀ + 1)) (by omega) ++ R.leftSeg i (s₀ - i) (by omega)))
      ((R.rightSeg i (s₀ - i) (by omega) ++ R.rightSeg (s₀ + 1) (j - (s₀ + 1)) (by omega)) ++
        R.ys ⟨t, htn⟩)
      (R.qs ⟨t, by omega⟩) :=
    (SensingWKAutomaton.Trace.single (R.step_mem ⟨t, htn⟩)).trans (htr_a.trans htr_b)
  have htr_pre : A.Trace t A.start
      (R.leftSeg 0 t (by omega)) (R.rightSeg 0 t (by omega)) (R.qs ⟨t, by omega⟩) := by
    have h := R.traceSeg 0 t (by omega)
    have e0 : (⟨0 + t, by omega⟩ : Fin (n + 1)) = ⟨t, by omega⟩ := by ext; dsimp only; omega
    rw [hR0, e0] at h
    exact h
  have htr_post : A.Trace (n - t) (R.qs ⟨t, by omega⟩)
      (R.leftSeg t (n - t) (by omega)) (R.rightSeg t (n - t) (by omega)) qF := by
    have h := R.traceSeg t (n - t) (by omega)
    have e1 : (⟨t + (n - t), by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := by
      ext; dsimp only; omega
    rw [e1, hRn] at h
    exact h
  have htr_pumped := htr_pre.trans (htr_cyc.trans htr_post)
  let w' :=
    (R.leftSeg 0 t (by omega) ++
      ((R.xs ⟨t, htn⟩ ++
        (R.leftSeg (s₀ + 1) (j - (s₀ + 1)) (by omega) ++ R.leftSeg i (s₀ - i) (by omega))) ++
        R.leftSeg t (n - t) (by omega))) ++
    ((R.rightSeg t (n - t) (by omega) ++
      ((R.rightSeg i (s₀ - i) (by omega) ++ R.rightSeg (s₀ + 1) (j - (s₀ + 1)) (by omega)) ++
        R.ys ⟨t, htn⟩)) ++
      R.rightSeg 0 t (by omega))
  have hw'A : w' ∈ A.language :=
    (A.mem_language_iff_exists_trace w').mpr ⟨qF, hqF, _, _, _, htr_pumped, rfl⟩
  -- `w'` contains at least two occurrences of `a` (one from `htr_cyc` and one from `htr_post`)
  have hcnt_step : 1 ≤ List.count a (R.xs ⟨t, htn⟩) + List.count a (R.ys ⟨t, htn⟩) := by
    rcases hat with hax | hay
    · have := List.count_pos_iff.mpr hax; omega
    · have := List.count_pos_iff.mpr hay; omega
  have hcnt_post : 1 ≤ List.count a (R.leftSeg t (n - t) (by omega)) +
      List.count a (R.rightSeg t (n - t) (by omega)) := by
    have hL1 : R.leftSeg t (n - t) (by omega) =
        R.xs ⟨t, htn⟩ ++ R.leftSeg (t + 1) (n - (t + 1)) (by omega) :=
      (R.leftSeg_congr rfl (by omega) (by omega) (by omega)).trans
        (R.leftSeg_succ t (n - (t + 1)) (by omega))
    have hR1 : R.rightSeg t (n - t) (by omega) =
        R.rightSeg (t + 1) (n - (t + 1)) (by omega) ++ R.ys ⟨t, htn⟩ :=
      (R.rightSeg_congr rfl (by omega) (by omega) (by omega)).trans
        (R.rightSeg_succ t (n - (t + 1)) (by omega))
    rw [hL1, hR1, List.count_append, List.count_append]
    omega
  have hcnt_w' : 2 ≤ List.count a w' := by
    dsimp only [w']
    simp only [List.count_append]
    omega
  have hw'Ne : w' ≠ [] := by
    intro h0
    rw [h0, List.count_nil] at hcnt_w'
    omega
  have hw'Mem := (langEquivModEmpty_iff.mp heq w' hw'Ne).mpr hw'A
  rcases hw'Mem with ⟨m1, n1, hw1⟩ | ⟨n1, hw1⟩
  · rw [hw1] at hcnt_w'
    simp only [List.count_append, List.count_replicate, List.count_singleton, beq_self_eq_true,
      ↓reduceIte, beq_iff_eq, hab.symm] at hcnt_w'
    omega
  · rw [hw1] at hcnt_w'
    simp only [List.count_replicate, beq_iff_eq, hab.symm, ↓reduceIte] at hcnt_w'
    omega

/-- Exact form of Example 3: for `a ≠ b`, $b^* a b^* + b^* \notin L(\mathrm{sD})$. -/
theorem langBabOrB_not_mem_sDLang {T : Type u} {a b : T} (hab : a ≠ b) :
    langBabOrB a b ∉ sDLang T :=
  fun h ↦ langBabOrB_not_mem_sDLang_modEmpty hab
    (mem_modEmptyClass_iff.mpr ⟨langBabOrB a b, h, langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩)

end Papers.arxiv_2208_14730

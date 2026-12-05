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

public import Papers.arxiv_2209_04837.DatalogBoundedness
public import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Strict Separation `DATALOG* ⊂ DATALOG^r` (Corollary 3)

This module formalizes **Corollary 3** (`revisedhorn.tex:886-893`) of Section 3 of Feng and Zhao
(`arXiv:2209.04837`): on finite structures, `DATALOG*` is strictly less expressive than `DATALOG^r`.

Rather than taking a shortcut through an unproved external theorem, we prove the separation
unconditionally:
* A single `DATALOG^r` sentence `dagFormula` over directed graphs (`digraphLang`) tests
  acyclicity / well-foundedness of the edge relation (`¬ ∃ x, x` reaches a cycle, equivalently
  every vertex reaches no cycle).
* `dagFormula` holds on every finite directed path `P_M` and fails on every disjoint union
  `P_M ⊔ C_N` (`N ≥ 1`) of a directed path and a directed cycle.
* Using an explicit `q`-round Ehrenfeucht–Fraïssé back-and-forth system reusing
  `Cslib.Logic.FO.IsBackAndForth` and `Cslib.Logic.FO.DuplicatorWins.formula_realize_iff` from
  `CslibFrontier`, every first-order formula of quantifier rank `≤ q` is preserved along
  `Sum.inl : P_M → P_M ⊔ C_N` once `M` and `N` are sufficiently large relative to `q` and the
  number of free variables.
* By induction on stages of simultaneous evaluation, every `DATALOG*` sentence satisfied on `P_M`
  is also satisfied on `P_M ⊔ C_N`, so `dagFormula` is not definable in `DATALOG*`.

Combined with `cor2_datalogStar_subset_datalogR` (`DATALOG* ⊆ DATALOG^r`), this establishes
`DATALOG* ⊂ DATALOG^r` (`cor3_datalogStar_ssubset_datalogR`).
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

/-! ### Digraph vocabulary, directed paths, and directed path + cycle -/

section Separation

/-- Vocabulary of directed graphs with a single binary edge relation `dirEdge`. -/
@[expose]
def digraphLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- `digraphLang` is a relational language. -/
instance : digraphLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The binary directed edge symbol of `digraphLang`. -/
@[expose]
def dirEdge : digraphLang.Relations 2 := ()

/-- Directed path `P_M` on `Fin M` with edges `i → i + 1`. -/
@[expose, instance_reducible]
def directedPathStruct (M : ℕ) : digraphLang.Structure (Fin M) where
  RelMap {n} r x :=
    match n, r with
    | 2, () => (x 0).val + 1 = (x 1).val

/-- Disjoint union `P_M ⊔ C_N` of a directed path `P_M` on `Fin M` and a directed `N`-cycle
`C_N` on `Fin N`. -/
@[expose, instance_reducible]
def directedPathSumCycleStruct (M N : ℕ) : digraphLang.Structure (Fin M ⊕ Fin N) where
  RelMap {n} r x :=
    match n, r with
    | 2, () =>
      match x 0, x 1 with
      | .inl a, .inl b => a.val + 1 = b.val
      | .inr a, .inr b => (a.val + 1) % N = b.val
      | _, _ => False

private theorem directedPath_relMap (M : ℕ) (x : Fin 2 → Fin M) :
    (directedPathStruct M).RelMap dirEdge x ↔ (x 0).val + 1 = (x 1).val :=
  Iff.rfl

private theorem directedPathSumCycle_relMap (M N : ℕ) (x : Fin 2 → Fin M ⊕ Fin N) :
    (directedPathSumCycleStruct M N).RelMap dirEdge x ↔
      match x 0, x 1 with
      | .inl a, .inl b => a.val + 1 = b.val
      | .inr a, .inr b => (a.val + 1) % N = b.val
      | _, _ => False :=
  Iff.rfl

/-! ### The `DATALOG^r` sentence `DAG` -/

/-- Arities of the 3 IDB predicates (`Ok`, `WF`, `DAG`) of `dagProg`. -/
abbrev dagArity : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

/-- Base rule `Ok(y, x) ← ¬ E(x, y)`. -/
abbrev dagRule1 : DatalogRule digraphLang dagArity where
  width := 2
  head := ⟨0, ![.var 1, .var 0]⟩
  body := []
  lits := [⟨false, .rel dirEdge ![.var 0, .var 1]⟩]
  foGuards := []

/-- Propagation rule `Ok(y, x) ← WF(y)`. -/
abbrev dagRule2 : DatalogRule digraphLang dagArity where
  width := 2
  head := ⟨0, ![.var 1, .var 0]⟩
  body := [RevisedAtom.ofAtom ⟨1, ![.var 1]⟩]
  lits := []
  foGuards := []

/-- Universal well-foundedness rule `WF(x) ← ∀ y, Ok(y, x)`. -/
abbrev dagRule3 : DatalogRule digraphLang dagArity where
  width := 1
  head := ⟨1, ![.var 0]⟩
  body := [⟨1, 0, ![.var (.inr 0), .var (.inl 0)]⟩]
  lits := []
  foGuards := []

/-- Final DAG rule `DAG() ← ∀ x, WF(x)`. -/
abbrev dagRule4 : DatalogRule digraphLang dagArity where
  width := 0
  head := ⟨2, Fin.elim0⟩
  body := [⟨1, 1, ![.var (.inr 0)]⟩]
  lits := []
  foGuards := []

/-- A `DATALOG^r` program whose nullary target `DAG` (index `2`) holds iff every vertex has
no forward infinite path (in finite directed graphs, iff the graph is a DAG). -/
abbrev dagProg : DatalogProgram digraphLang where
  numIDB := 3
  arity := dagArity
  rules := [dagRule1, dagRule2, dagRule3, dagRule4]

theorem dagProg_numIDB : dagProg.numIDB = 3 := rfl
theorem dagProg_arity : dagProg.arity = dagArity := rfl
theorem dagProg_rules : dagProg.rules = [dagRule1, dagRule2, dagRule3, dagRule4] := rfl

theorem dagProg_isDatalogR : dagProg.IsDatalogR := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

/-- The `DATALOG^r` sentence `(dagProg, DAG)` over `digraphLang`. -/
abbrev dagFormula : DatalogFormula digraphLang 0 where
  prog := dagProg
  target := 2
  arity_target := rfl

/-- `dagFormula` holds on every finite directed path `P_M`. -/
theorem realize_dagFormula_directedPath (M : ℕ) :
    let _ := directedPathStruct M
    dagFormula.Realize (M := Fin M) Fin.elim0 := by
  let _ := directedPathStruct M
  have hWF : ∀ k : ℕ, ∀ x : Fin M, M - x.val ≤ k → ![x] ∈ dagProg.lfp (Fin M) 1 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hxlt : x.val < M := x.isLt
      omega
    | succ k ih =>
      intro x hx
      have hOk : ∀ y : Fin M, ![y, x] ∈ dagProg.lfp (Fin M) 0 := by
        intro y
        rw [DatalogProgram.lfp_def, ← (dagProg.step (Fin M)).map_lfp]
        by_cases hxy : x.val + 1 = y.val
        · refine ⟨dagRule2, by simp, ![x, y], ⟨?_, ?_, ?_⟩, ?_⟩
          · intro α hα
            rw [List.mem_singleton] at hα
            subst hα
            rw [RevisedAtom.holds_ofAtom, RelAtom.holds_def, ← DatalogProgram.lfp_def]
            have hwy : ![y] ∈ dagProg.lfp (Fin M) 1 := ih y (by omega)
            convert hwy using 1
            funext j; fin_cases j; rfl
          · intro l hl; simp at hl
          · intro φ hφ; simp at hφ
          · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
            fin_cases j <;> rfl
        · refine ⟨dagRule1, by simp, ![x, y], ⟨?_, ?_, ?_⟩, ?_⟩
          · intro α hα; simp at hα
          · intro l hl
            rw [List.mem_singleton] at hl
            subst hl
            intro he
            apply hxy
            rw [AtomFormula.realize_rel] at he
            rw [directedPath_relMap] at he
            exact he
          · intro φ hφ; simp at hφ
          · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
            fin_cases j <;> rfl
      rw [DatalogProgram.lfp_def, ← (dagProg.step (Fin M)).map_lfp]
      refine ⟨dagRule3, by simp, ![x], ⟨?_, ?_, ?_⟩, ?_⟩
      · intro α hα u
        rw [List.mem_singleton] at hα
        subst hα
        rw [← DatalogProgram.lfp_def]
        have hu : ![u 0, x] ∈ dagProg.lfp (Fin M) 0 := hOk (u 0)
        convert hu using 1
        funext j; fin_cases j <;> rfl
      · intro l hl; simp at hl
      · intro φ hφ; simp at hφ
      · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
        fin_cases j; rfl
  rw [DatalogFormula.realize_def, DatalogProgram.lfp_def, ← (dagProg.step (Fin M)).map_lfp]
  refine ⟨dagRule4, by simp, Fin.elim0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro α hα u
    rw [List.mem_singleton] at hα
    subst hα
    rw [← DatalogProgram.lfp_def]
    have hu : ![u 0] ∈ dagProg.lfp (Fin M) 1 :=
      hWF M (u 0) (Nat.sub_le M (u 0).val)
    convert hu using 1
    funext j; fin_cases j; rfl
  · intro l hl; simp at hl
  · intro φ hφ; simp at hφ
  · refine Sigma.ext rfl (heq_of_eq (funext fun j => j.elim0))

/-- `dagFormula` fails on every `P_M ⊔ C_N` with `N ≥ 1`. -/
theorem not_realize_dagFormula_directedPathSumCycle (M N : ℕ) (hN : 0 < N) :
    let _ := directedPathSumCycleStruct M N
    ¬ dagFormula.Realize (M := Fin M ⊕ Fin N) Fin.elim0 := by
  let _ := directedPathSumCycleStruct M N
  let R0 : Set (Fin 2 → Fin M ⊕ Fin N) :=
    {t | ¬ RelMap dirEdge ![t 1, t 0] ∨ ∃ u, t 0 = .inl u}
  let R1 : Set (Fin 1 → Fin M ⊕ Fin N) := {t | ∃ u, t 0 = .inl u}
  let R2 : Set (Fin 0 → Fin M ⊕ Fin N) := ∅
  let Rbad : RelInterp dagArity (Fin M ⊕ Fin N)
    | ⟨0, _⟩ => R0
    | ⟨1, _⟩ => R1
    | ⟨2, _⟩ => R2
  have hpre : dagProg.step (Fin M ⊕ Fin N) Rbad ≤ Rbad := by
    intro i t ht
    rw [DatalogProgram.mem_step_iff] at ht
    obtain ⟨r, hr, v, hbody, hhead⟩ := ht
    have hrc : r = dagRule1 ∨ r = dagRule2 ∨ r = dagRule3 ∨ r = dagRule4 := by
      simpa using hr
    rcases hrc with rfl | rfl | rfl | rfl
    · have hi : (0 : Fin 3) = i := (Sigma.ext_iff.mp hhead).1
      subst hi
      have ht' : ![v 1, v 0] = t := by
        have he := eq_of_heq (Sigma.ext_iff.mp hhead).2
        funext j
        have := congrFun he j
        fin_cases j <;> simpa using this
      subst ht'
      have hl := hbody.2.1 ⟨false, .rel dirEdge ![.var 0, .var 1]⟩ (by simp)
      left
      intro he
      apply hl
      rw [AtomFormula.realize_rel]
      convert he using 2
      rename_i j
      fin_cases j <;> rfl
    · have hi : (0 : Fin 3) = i := (Sigma.ext_iff.mp hhead).1
      subst hi
      have ht' : ![v 1, v 0] = t := by
        have he := eq_of_heq (Sigma.ext_iff.mp hhead).2
        funext j
        have := congrFun he j
        fin_cases j <;> simpa using this
      subst ht'
      have hb := hbody.1 (RevisedAtom.ofAtom ⟨1, ![.var 1]⟩) (by simp)
      rw [RevisedAtom.holds_ofAtom] at hb
      right
      exact hb
    · have hi : (1 : Fin 3) = i := (Sigma.ext_iff.mp hhead).1
      subst hi
      have ht' : ![v 0] = t := by
        have he := eq_of_heq (Sigma.ext_iff.mp hhead).2
        funext j
        have := congrFun he j
        fin_cases j; simpa using this
      subst ht'
      have hb := hbody.1 ⟨1, 0, ![.var (.inr 0), .var (.inl 0)]⟩ (by simp)
      cases hx : v 0 with
      | inl u => exact ⟨u, rfl⟩
      | inr a =>
        let y : Fin M ⊕ Fin N := .inr ⟨(a.val + 1) % N, Nat.mod_lt _ hN⟩
        have hy := hb ![y]
        change ![y, v 0] ∈ R0 at hy
        rw [hx] at hy
        rcases hy with hne | ⟨u, hu⟩
        · exfalso
          apply hne
          rw [directedPathSumCycle_relMap]
          rfl
        · simp [y] at hu
    · have hi : (2 : Fin 3) = i := (Sigma.ext_iff.mp hhead).1
      subst hi
      have hb := hbody.1 ⟨1, 1, ![.var (.inr 0)]⟩ (by simp)
      have hy := hb ![.inr ⟨0, hN⟩]
      change ![.inr ⟨0, hN⟩] ∈ R1 at hy
      obtain ⟨u, hu⟩ := hy
      simp at hu
  intro _ hreal
  rw [DatalogFormula.realize_def] at hreal
  have hle : dagProg.lfp (Fin M ⊕ Fin N) ≤ Rbad :=
    OrderHom.lfp_le (dagProg.step (Fin M ⊕ Fin N)) hpre
  have hmem := hle 2 hreal
  change Fin.elim0 ∈ R2 at hmem
  exact hmem

/-! ### Ehrenfeucht–Fraïssé preservation from `P_M` to `P_M ⊔ C_N` -/

private def efRad (j : ℕ) : ℕ :=
  2 ^ (j + 1) - 1

private theorem efRad_pos (j : ℕ) : 1 ≤ efRad j := by
  dsimp [efRad]
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

private theorem efRad_succ (j : ℕ) : efRad (j + 1) = 2 * efRad j + 1 := by
  dsimp [efRad]
  have hpow : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

private theorem efRad_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : efRad j₁ ≤ efRad j₂ := by
  dsimp [efRad]
  have hp : 2 ^ (j₁ + 1) ≤ 2 ^ (j₂ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Local offset relation on `Fin M ⊕ Fin N` up to cycle wraparound by `±N`. -/
private def RelClose {M N : ℕ} (p q : Fin M ⊕ Fin N) (δ : ℤ) : Prop :=
  match p, q with
  | .inl u, .inl v => (v.val : ℤ) - (u.val : ℤ) = δ
  | .inr u, .inr v => ∃ t : ℤ, -1 ≤ t ∧ t ≤ 1 ∧ (v.val : ℤ) - (u.val : ℤ) = δ + t * N
  | _, _ => False

private theorem relClose_symm {M N : ℕ} {p q : Fin M ⊕ Fin N} {δ : ℤ} :
    RelClose p q δ ↔ RelClose q p (-δ) := by
  cases p with
  | inl u =>
    cases q with
    | inl v => simp only [RelClose]; constructor <;> intro h <;> omega
    | inr v => simp [RelClose]
  | inr u =>
    cases q with
    | inl v => simp [RelClose]
    | inr v =>
      simp only [RelClose]
      constructor
      · rintro ⟨t, ht1, ht2, heq⟩
        exact ⟨-t, by omega, by omega, by rw [Int.neg_mul]; omega⟩
      · rintro ⟨t, ht1, ht2, heq⟩
        exact ⟨-t, by omega, by omega, by rw [Int.neg_mul]; omega⟩

private theorem relClose_self_zero {M N : ℕ} (d : Fin M ⊕ Fin N) : RelClose d d 0 := by
  cases d <;> [simp [RelClose]; exact ⟨0, by omega, by omega, by simp⟩]

private theorem relClose_self_eq_zero {M N : ℕ} {d : Fin M ⊕ Fin N} {δ : ℤ}
    (hδlo : -(N : ℤ) < δ) (hδhi : δ < N) (h : RelClose d d δ) : δ = 0 := by
  cases d with
  | inl u => simp only [RelClose] at h; omega
  | inr y =>
    rcases h with ⟨t, ht1, ht2, heq⟩
    have ht0 : t = 0 := by
      by_contra hne
      rcases (by omega : t = 1 ∨ t = -1) with rfl | rfl <;> simp at heq <;> omega
    rw [ht0, zero_mul] at heq
    omega

private theorem relClose_trans {M N : ℕ} {p q r : Fin M ⊕ Fin N} {δ₁ δ₂ : ℤ}
    (h1 : RelClose p q δ₁) (h2 : RelClose q r δ₂)
    (hbound₁ : -(N : ℤ) < δ₁ + δ₂) (hbound₂ : δ₁ + δ₂ < N) :
    RelClose p r (δ₁ + δ₂) := by
  cases p with
  | inl u =>
    cases q with
    | inl v =>
      cases r with
      | inl w => simp only [RelClose] at h1 h2 ⊢; omega
      | inr w => simp [RelClose] at h2
    | inr v => simp [RelClose] at h1
  | inr u =>
    cases q with
    | inl v => simp [RelClose] at h1
    | inr v =>
      cases r with
      | inl w => simp [RelClose] at h2
      | inr w =>
        rcases h1 with ⟨t₁, ht₁a, ht₁b, h1⟩
        rcases h2 with ⟨t₂, ht₂a, ht₂b, h2⟩
        have hw := w.isLt
        have hu := u.isLt
        have hsum : (w.val : ℤ) - (u.val : ℤ) = (δ₁ + δ₂) + (t₁ + t₂) * N := by
          simp only [Int.add_mul]
          omega
        have hlt2 : -2 < t₁ + t₂ ∧ t₁ + t₂ < 2 := by
          have hlo : -(2 * (N : ℤ)) < (t₁ + t₂) * N := by omega
          have hhi : (t₁ + t₂) * N < 2 * (N : ℤ) := by omega
          have hts :
              t₁ + t₂ = -2 ∨ t₁ + t₂ = -1 ∨ t₁ + t₂ = 0 ∨ t₁ + t₂ = 1 ∨ t₁ + t₂ = 2 := by
            omega
          rcases hts with h | h | h | h | h
          · rw [h] at hlo; omega
          · omega
          · omega
          · omega
          · rw [h] at hhi; omega
        exact ⟨t₁ + t₂, by omega, by omega, hsum⟩

private theorem relClose_inr_zero {N : ℕ} {u v : Fin N}
    (h : RelClose (M := 0) (.inr u) (.inr v) 0) : u = v := by
  rcases h with ⟨t, ht1, ht2, heq⟩
  have hu := u.isLt
  have hv := v.isLt
  have ht0 : t = 0 := by
    by_contra hne
    rcases (by omega : t = 1 ∨ t = -1) with rfl | rfl <;> omega
  subst ht0
  exact Fin.ext (by omega)

private theorem relClose_inr_one {N : ℕ} {u v : Fin N} :
    RelClose (M := 0) (.inr u) (.inr v) 1 ↔ (u.val + 1) % N = v.val := by
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · rintro ⟨t, ht1, ht2, heq⟩
    have ht_cases : t = -1 ∨ t = 0 ∨ t = 1 := by omega
    rcases ht_cases with rfl | rfl | rfl
    · have huv : u.val + 1 = N ∧ v.val = 0 := by omega
      rw [huv.1, huv.2, Nat.mod_self]
    · have huv : u.val + 1 = v.val := by omega
      rw [huv, Nat.mod_eq_of_lt hv]
    · omega
  · intro hmod
    by_cases hwrap : u.val + 1 < N
    · rw [Nat.mod_eq_of_lt hwrap] at hmod
      exact ⟨0, by omega, by omega, by omega⟩
    · have htop : u.val + 1 = N := by omega
      rw [htop, Nat.mod_self] at hmod
      exact ⟨-1, by omega, by omega, by omega⟩

private def extPath {M k : ℕ} (hM : 0 < M) (a : Fin k → Fin M) : Fin (k + 2) → Fin M
  | ⟨0, _⟩ => ⟨0, hM⟩
  | ⟨1, _⟩ => ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  | ⟨i + 2, hi⟩ => a ⟨i, by omega⟩

private def extSum {M N k : ℕ} (hM : 0 < M) (b : Fin k → Fin M ⊕ Fin N) :
    Fin (k + 2) → Fin M ⊕ Fin N
  | ⟨0, _⟩ => .inl ⟨0, hM⟩
  | ⟨1, _⟩ => .inl ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  | ⟨i + 2, hi⟩ => b ⟨i, by omega⟩

private theorem extPath_snoc {M k : ℕ} (hM : 0 < M) (a : Fin k → Fin M) (c : Fin M) :
    extPath hM (Fin.snoc a c) = Fin.snoc (extPath hM a) c := by
  funext ⟨i, hi⟩
  rcases i with _ | _ | i
  · rfl
  · rfl
  · by_cases hik : i < k
    · have h1 : i + 2 < k + 2 := by omega
      simp only [extPath, Fin.snoc, h1, ↓reduceDIte, hik, cast_eq]
      rfl
    · have hieq : i = k := by omega
      have h1 : ¬ i + 2 < k + 2 := by omega
      have h2 : ¬ i < k := hik
      simp only [extPath, Fin.snoc, h1, ↓reduceDIte, h2, cast_eq]

private theorem extSum_snoc {M N k : ℕ} (hM : 0 < M) (b : Fin k → Fin M ⊕ Fin N)
    (d : Fin M ⊕ Fin N) :
    extSum hM (Fin.snoc b d) = Fin.snoc (extSum hM b) d := by
  funext ⟨i, hi⟩
  rcases i with _ | _ | i
  · rfl
  · rfl
  · by_cases hik : i < k
    · have h1 : i + 2 < k + 2 := by omega
      simp only [extSum, Fin.snoc, h1, ↓reduceDIte, hik, cast_eq]
      rfl
    · have hieq : i = k := by omega
      have h1 : ¬ i + 2 < k + 2 := by omega
      have h2 : ¬ i < k := hik
      simp only [extSum, Fin.snoc, h1, ↓reduceDIte, h2, cast_eq]

private def PathSim {M N : ℕ} (hM : 0 < M) (R : ℕ) {k : ℕ}
    (a : Fin k → Fin M) (b : Fin k → Fin M ⊕ Fin N) : Prop :=
  ∀ i j : Fin (k + 2), ∀ δ : ℤ, -(R : ℤ) ≤ δ → δ ≤ R →
    (((extPath hM a j).val : ℤ) - ((extPath hM a i).val : ℤ) = δ ↔
      RelClose (extSum hM b i) (extSum hM b j) δ)

private theorem pathSim_partialIso {M N : ℕ} (hM : 0 < M) {R k : ℕ}
    (hR : 1 ≤ R) {a : Fin k → Fin M} {b : Fin k → Fin M ⊕ Fin N} (hs : PathSim hM R a b) :
    let _ := directedPathStruct M
    let _ := directedPathSumCycleStruct M N
    PartialIso digraphLang a b := by
  let _ := directedPathStruct M
  let _ := directedPathSumCycleStruct M N
  refine ⟨fun i j => ?_, fun {l} r f => ?_⟩
  · have h := hs ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ 0 (by omega) (by omega)
    change ((a j).val : ℤ) - ((a i).val : ℤ) = 0 ↔ RelClose (b i) (b j) 0 at h
    have ha : a i = a j ↔ ((a j).val : ℤ) - ((a i).val : ℤ) = 0 := by
      constructor
      · intro heq; simp [heq]
      · intro heq; exact Fin.ext (by omega)
    have hb : b i = b j ↔ RelClose (b i) (b j) 0 := by
      cases hbi : b i with
      | inl u =>
        cases hbj : b j with
        | inl v =>
          simp only [RelClose, Sum.inl.injEq]
          exact ⟨fun heq => by simp [heq], fun heq => Fin.ext (by omega)⟩
        | inr v => simp [RelClose]
      | inr u =>
        cases hbj : b j with
        | inl v => simp [RelClose]
        | inr v =>
          simp only [Sum.inr.injEq]
          exact ⟨fun heq => ⟨0, by omega, by omega, by simp [heq]⟩,
            fun hr => relClose_inr_zero hr⟩
    exact ha.trans (h.trans hb.symm)
  · match l, r with
    | 2, () =>
      have h := hs ⟨(f 0).val + 2, by omega⟩ ⟨(f 1).val + 2, by omega⟩ 1 (by omega) (by omega)
      change ((a (f 1)).val : ℤ) - ((a (f 0)).val : ℤ) = 1 ↔ RelClose (b (f 0)) (b (f 1)) 1 at h
      have ha : RelMap dirEdge (a ∘ f) ↔ ((a (f 1)).val : ℤ) - ((a (f 0)).val : ℤ) = 1 := by
        rw [show (RelMap (M := Fin M) dirEdge (a ∘ f) ↔ _) ↔
          ((directedPathStruct M).RelMap dirEdge (a ∘ f) ↔ _) from Iff.rfl]
        rw [directedPath_relMap]
        change (a (f 0)).val + 1 = (a (f 1)).val ↔ _
        omega
      have hb : RelMap dirEdge (b ∘ f) ↔ RelClose (b (f 0)) (b (f 1)) 1 := by
        rw [show (RelMap (M := Fin M ⊕ Fin N) dirEdge (b ∘ f) ↔ _) ↔
          ((directedPathSumCycleStruct M N).RelMap dirEdge (b ∘ f) ↔ _) from Iff.rfl]
        rw [directedPathSumCycle_relMap]
        dsimp only [Function.comp_apply]
        cases b (f 0) with
        | inl u =>
          cases b (f 1) with
          | inl v => simp only [RelClose]; omega
          | inr v => simp [RelClose]
        | inr u =>
          cases b (f 1) with
          | inl v => simp [RelClose]
          | inr v => exact relClose_inr_one.symm
      exact ha.trans (h.trans hb.symm)

private theorem exists_good_path_point {M k : ℕ} (hM : 0 < M) (R : ℕ)
    (hBig : (k + 2) * (2 * R + 1) < M) (a : Fin k → Fin M) :
    ∃ c : Fin M, ∀ j : Fin (k + 2),
      ¬ (-(R : ℤ) ≤ (c.val : ℤ) - ((extPath hM a j).val : ℤ) ∧
        (c.val : ℤ) - ((extPath hM a j).val : ℤ) ≤ R) := by
  let clamp (z : ℤ) : Fin M :=
    if h1 : 0 ≤ z then
      if h2 : z.toNat < M then ⟨z.toNat, h2⟩ else ⟨0, hM⟩
    else ⟨0, hM⟩
  let bad : Fin (k + 2) × Fin (2 * R + 1) → Fin M := fun p =>
    clamp (((extPath hM a p.1).val : ℤ) + (p.2.val : ℤ) - R)
  have hcard : (Finset.univ.image bad).card < (Finset.univ : Finset (Fin M)).card := by
    calc (Finset.univ.image bad).card
      _ ≤ (Finset.univ : Finset (Fin (k + 2) × Fin (2 * R + 1))).card :=
          Finset.card_image_le
      _ = (k + 2) * (2 * R + 1) := by simp
      _ < M := hBig
      _ = (Finset.univ : Finset (Fin M)).card := by simp
  have hne : (Finset.univ \ Finset.univ.image bad).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_image] at hc
  refine ⟨c, fun j ⟨hlo, hhi⟩ => hc.2 ⟨(j, ⟨((c.val : ℤ) - ((extPath hM a j).val : ℤ) + R).toNat,
    by omega⟩), Finset.mem_univ _, ?_⟩⟩
  have hz : ((extPath hM a j).val : ℤ) +
      (((c.val : ℤ) - ((extPath hM a j).val : ℤ) + R).toNat : ℤ) - R = (c.val : ℤ) := by
    omega
  dsimp only [bad, clamp]
  rw [hz]
  split_ifs with h1 h2
  · apply Fin.ext
    simp only
    omega
  · exfalso; apply h2; simp only [Int.toNat_natCast, Fin.isLt]
  · exfalso; apply h1; omega

private theorem exists_good_cycle_point {M N k : ℕ} (hN : 0 < N) (R : ℕ)
    (hR : R < N) (hBig : k * (2 * R + 1) < N) (b : Fin k → Fin M ⊕ Fin N) :
    ∃ y : Fin N, ∀ i : Fin k, ∀ δ : ℤ, -(R : ℤ) ≤ δ → δ ≤ R → ¬ RelClose (b i) (.inr y) δ := by
  let wrap (z : ℤ) : Fin N :=
    if h1 : 0 ≤ z ∧ z < N then ⟨z.toNat, by omega⟩
    else if h2 : 0 ≤ z + N ∧ z + N < N then ⟨(z + N).toNat, by omega⟩
    else if h3 : 0 ≤ z - N ∧ z - N < N then ⟨(z - N).toNat, by omega⟩
    else ⟨0, hN⟩
  let bad : Fin k × Fin (2 * R + 1) → Fin N := fun p =>
    match b p.1 with
    | .inl _ => ⟨0, hN⟩
    | .inr u => wrap ((u.val : ℤ) + (p.2.val : ℤ) - R)
  have hcard : (Finset.univ.image bad).card < (Finset.univ : Finset (Fin N)).card := by
    calc (Finset.univ.image bad).card
      _ ≤ (Finset.univ : Finset (Fin k × Fin (2 * R + 1))).card := Finset.card_image_le
      _ = k * (2 * R + 1) := by simp
      _ < N := hBig
      _ = (Finset.univ : Finset (Fin N)).card := by simp
  have hne : (Finset.univ \ Finset.univ.image bad).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨y, hy⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_image] at hy
  refine ⟨y, fun i δ hδlo hδhi hrel => ?_⟩
  cases hbi : b i with
  | inl _ => rw [hbi] at hrel; simp [RelClose] at hrel
  | inr u =>
    rw [hbi] at hrel
    rcases hrel with ⟨t, ht1, ht2, heq⟩
    refine hy.2 ⟨(i, ⟨(δ + R).toNat, by omega⟩), Finset.mem_univ _, ?_⟩
    dsimp only [bad]
    rw [hbi]
    apply Fin.ext
    dsimp only [wrap]
    have hz : (u.val : ℤ) + (((δ + R).toNat : ℤ)) - R = (y.val : ℤ) - t * N := by omega
    rw [hz]
    have hyLt : (y.val : ℤ) < N := Int.ofNat_lt.mpr y.isLt
    have htcases : t = -1 ∨ t = 0 ∨ t = 1 := by omega
    rcases htcases with rfl | rfl | rfl
    · simp only [neg_mul, one_mul, sub_neg_eq_add]
      split_ifs with h1 h2 h3 <;> dsimp only <;> omega
    · simp only [zero_mul, sub_zero]
      split_ifs with h1 h2 h3 <;> dsimp only <;> omega
    · simp only [one_mul]
      split_ifs with h1 h2 h3 <;> dsimp only <;> omega

private theorem pathSim_backAndForth (q w M N : ℕ)
    (hM_big : (w + q + 3) * (2 * efRad q + 1) < M)
    (hN_big : (w + q + 3) * (2 * efRad q + 1) < N) :
    let hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM_big
    let _ := directedPathStruct M
    let _ := directedPathSumCycleStruct M N
    IsBackAndForth digraphLang (M := Fin M) (N := Fin M ⊕ Fin N)
      (fun j k a b => j ≤ q ∧ k + j ≤ w + q ∧ PathSim hM (efRad j) a b) := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM_big
  let _ := directedPathStruct M
  let _ := directedPathSumCycleStruct M N
  refine ⟨?_, ?_, ?_⟩
  · intro j k a b ⟨_, _, hs⟩
    exact pathSim_partialIso hM (efRad_pos j) hs
  · intro j k a b ⟨hjq, hkj, hs⟩ c
    have hjq' : j ≤ q := by omega
    have hkj' : k + 1 + j ≤ w + q := by omega
    have hRad : efRad j ≤ efRad q := efRad_mono hjq'
    have hRadStep : 2 * efRad j + 1 ≤ 2 * efRad q + 1 := by omega
    have hN_rad : 2 * efRad j + 1 < N := by
      have h1 : 1 * (2 * efRad q + 1) ≤ (w + q + 3) * (2 * efRad q + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hN_small : k * (2 * efRad j + 1) < N := by
      have h1 : k * (2 * efRad j + 1) ≤ (w + q + 3) * (2 * efRad q + 1) :=
        Nat.mul_le_mul (by omega) hRadStep
      omega
    by_cases hnear : ∃ i₀ : Fin (k + 2),
        -(efRad j : ℤ) ≤ (c.val : ℤ) - ((extPath hM a i₀).val : ℤ) ∧
        (c.val : ℤ) - ((extPath hM a i₀).val : ℤ) ≤ efRad j
    · obtain ⟨i₀, hδlo, hδhi⟩ := hnear
      let δ₀ : ℤ := (c.val : ℤ) - ((extPath hM a i₀).val : ℤ)
      have hex_d : ∃ d : Fin M ⊕ Fin N, RelClose (extSum hM b i₀) d δ₀ := by
        cases hbi : extSum hM b i₀ with
        | inl u₀ =>
          have hu_bound : 0 ≤ (u₀.val : ℤ) + δ₀ ∧ (u₀.val : ℤ) + δ₀ < M := by
            constructor
            · by_contra hneg
              have hR : (efRad j : ℤ) ≤ efRad (j + 1) := by
                exact_mod_cast efRad_mono (Nat.le_succ j)
              have h0 := hs ⟨0, Nat.zero_lt_succ _⟩ i₀ (u₀.val : ℤ) (by omega) (by omega)
              have hrel0 : RelClose (extSum hM b ⟨0, Nat.zero_lt_succ _⟩) (extSum hM b i₀)
                  (u₀.val : ℤ) := by
                change RelClose (.inl ⟨0, hM⟩) (extSum hM b i₀) (u₀.val : ℤ)
                rw [hbi]
                simp [RelClose]
              have ha0 := h0.mpr hrel0
              change ((extPath hM a i₀).val : ℤ) - (0 : ℤ) = (u₀.val : ℤ) at ha0
              omega
            · by_contra hhi
              have hR : (efRad j : ℤ) ≤ efRad (j + 1) := by
                exact_mod_cast efRad_mono (Nat.le_succ j)
              have h1 := hs i₀ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
                ((M - 1 : ℕ) - (u₀.val : ℤ)) (by omega) (by omega)
              have hrel1 : RelClose (extSum hM b i₀)
                  (extSum hM b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩)
                  ((M - 1 : ℕ) - (u₀.val : ℤ)) := by
                change RelClose (extSum hM b i₀) (.inl ⟨M - 1, _⟩) _
                rw [hbi]
                simp [RelClose]
              have ha1 := h1.mpr hrel1
              change ((M - 1 : ℕ) : ℤ) - ((extPath hM a i₀).val : ℤ) =
                ((M - 1 : ℕ) : ℤ) - (u₀.val : ℤ) at ha1
              omega
          refine ⟨.inl ⟨((u₀.val : ℤ) + δ₀).toNat, by omega⟩, ?_⟩
          change (((((u₀.val : ℤ) + δ₀).toNat : ℕ) : ℤ)) - (u₀.val : ℤ) = δ₀
          omega
        | inr y₀ =>
          have hyLt : (y₀.val : ℤ) < N := Int.ofNat_lt.mpr y₀.isLt
          dsimp only [δ₀] at *
          by_cases hneg : (y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) < 0
          · have hpos : 0 ≤ (y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) + N := by
              omega
            refine ⟨.inr ⟨((y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) + N).toNat,
              by omega⟩, ⟨1, by omega, by omega, ?_⟩⟩
            dsimp only [δ₀]
            rw [show ((((y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) + N).toNat :
                ℕ) : ℤ) = (y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) + N from
              Int.toNat_of_nonneg hpos]
            omega
          · by_cases hbig : (N : ℤ) ≤ (y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ))
            · have hpos : 0 ≤ (y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) - N := by
                omega
              refine ⟨.inr ⟨((y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) - N).toNat,
                by omega⟩, ⟨-1, by omega, by omega, ?_⟩⟩
              dsimp only [δ₀]
              rw [show ((((y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) - N).toNat :
                  ℕ) : ℤ) = (y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) - N from
                Int.toNat_of_nonneg hpos]
              omega
            · have hpos : 0 ≤ (y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) := by
                omega
              refine ⟨.inr ⟨((y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ))).toNat,
                by omega⟩, ⟨0, by omega, by omega, ?_⟩⟩
              dsimp only [δ₀]
              rw [show ((((y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ))).toNat :
                  ℕ) : ℤ) = (y₀.val : ℤ) + ((c.val : ℤ) - ((extPath hM a i₀).val : ℤ)) from
                Int.toNat_of_nonneg hpos]
              omega
      obtain ⟨d, hd⟩ := hex_d
      refine ⟨d, hjq', hkj', fun p q' δ hδlo hδhi => ?_⟩
      rw [extPath_snoc, extSum_snoc]
      refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q'' => ?_) q'
      · simp only [Fin.snoc_last]
        constructor
        · intro heq
          have h0 : δ = 0 := by omega
          rw [h0]
          exact relClose_self_zero d
        · intro hr
          have h0 := relClose_self_eq_zero (by omega) (by omega) hr
          omega
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have hstep := hs i₀ q'' (δ + δ₀) (by rw [efRad_succ]; omega) (by rw [efRad_succ]; omega)
        have haeq : (((extPath hM a q'').val : ℤ) - (c.val : ℤ) = δ) ↔
            (((extPath hM a q'').val : ℤ) - ((extPath hM a i₀).val : ℤ) = δ + δ₀) := by
          constructor <;> intro h <;> omega
        rw [haeq, hstep]
        constructor
        · intro hr
          have hrev := relClose_symm.mp hd
          have ht := relClose_trans hrev hr (by omega) (by omega)
          simpa [neg_add_cancel_left] using ht
        · intro hr
          have ht := relClose_trans hd hr (by omega) (by omega)
          rwa [add_comm δ₀ δ] at ht
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hstep := hs p' i₀ (δ - δ₀) (by rw [efRad_succ]; omega) (by rw [efRad_succ]; omega)
        have haeq : ((c.val : ℤ) - ((extPath hM a p').val : ℤ) = δ) ↔
            (((extPath hM a i₀).val : ℤ) - ((extPath hM a p').val : ℤ) = δ - δ₀) := by
          constructor <;> intro h <;> omega
        rw [haeq, hstep]
        constructor
        · intro hr
          have ht := relClose_trans hr hd (by omega) (by omega)
          simpa [sub_add_cancel] using ht
        · intro hr
          have hrev := relClose_symm.mp hd
          exact relClose_trans hr hrev (by omega) (by omega)
      · simp only [Fin.snoc_castSucc]
        have hR : (efRad j : ℤ) ≤ efRad (j + 1) := by exact_mod_cast efRad_mono (Nat.le_succ j)
        exact hs p' q'' δ (by omega) (by omega)
    · push Not at hnear
      obtain ⟨y, hy⟩ := exists_good_cycle_point (M := M) (by omega) (efRad j) (by omega) hN_small b
      refine ⟨.inr y, hjq', hkj', fun p q' δ hδlo hδhi => ?_⟩
      rw [extPath_snoc, extSum_snoc]
      refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q'' => ?_) q'
      · simp only [Fin.snoc_last]
        exact ⟨fun heq => by
            have h0 : δ = 0 := by omega
            subst h0
            exact relClose_self_zero (.inr y),
          fun hr => by have h0 := relClose_self_eq_zero (by omega) (by omega) hr; omega⟩
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have hfar := hnear q''
        have hno_a : ¬ ((extPath hM a q'').val : ℤ) - (c.val : ℤ) = δ := by
          intro heq
          have := hfar (by omega)
          omega
        have hno_b : ¬ RelClose (.inr y) (extSum hM b q'') δ := by
          intro hr
          rw [relClose_symm] at hr
          rcases q'' with ⟨idx, hidx⟩
          rcases idx with _ | _ | idx'
          · simp [extSum, RelClose] at hr
          · simp [extSum, RelClose] at hr
          · exact hy ⟨idx', by omega⟩ (-δ) (by omega) (by omega) hr
        simp [hno_a, hno_b]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hfar := hnear p'
        have hno_a : ¬ (c.val : ℤ) - ((extPath hM a p').val : ℤ) = δ := by
          intro heq
          have := hfar (by omega)
          omega
        have hno_b : ¬ RelClose (extSum hM b p') (.inr y) δ := by
          intro hr
          rcases p' with ⟨idx, hidx⟩
          rcases idx with _ | _ | idx'
          · simp [extSum, RelClose] at hr
          · simp [extSum, RelClose] at hr
          · exact hy ⟨idx', by omega⟩ δ hδlo hδhi hr
        simp [hno_a, hno_b]
      · simp only [Fin.snoc_castSucc]
        have hR : (efRad j : ℤ) ≤ efRad (j + 1) := by exact_mod_cast efRad_mono (Nat.le_succ j)
        exact hs p' q'' δ (by omega) (by omega)
  · intro j k a b ⟨hjq, hkj, hs⟩ d
    have hjq' : j ≤ q := by omega
    have hkj' : k + 1 + j ≤ w + q := by omega
    have hRad : efRad j ≤ efRad q := efRad_mono hjq'
    have hRadStep : 2 * efRad j + 1 ≤ 2 * efRad q + 1 := by omega
    have hM_small : (k + 2) * (2 * efRad j + 1) < M := by
      have h1 : (k + 2) * (2 * efRad j + 1) ≤ (w + q + 3) * (2 * efRad q + 1) :=
        Nat.mul_le_mul (by omega) hRadStep
      omega
    have hN_rad : 2 * efRad j + 1 < N := by
      have h1 : 1 * (2 * efRad q + 1) ≤ (w + q + 3) * (2 * efRad q + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    by_cases hnear : ∃ i₀ : Fin (k + 2), ∃ δ₀ : ℤ,
        -(efRad j : ℤ) ≤ δ₀ ∧ δ₀ ≤ efRad j ∧ RelClose (extSum hM b i₀) d δ₀
    · obtain ⟨i₀, δ₀, hδlo, hδhi, hd⟩ := hnear
      have hc_bound : 0 ≤ ((extPath hM a i₀).val : ℤ) + δ₀ ∧
          ((extPath hM a i₀).val : ℤ) + δ₀ < M := by
        constructor
        · by_contra hneg
          have hR : (efRad j : ℤ) ≤ efRad (j + 1) := by exact_mod_cast efRad_mono (Nat.le_succ j)
          have h0 := hs ⟨0, Nat.zero_lt_succ _⟩ i₀ ((extPath hM a i₀).val : ℤ)
            (by omega) (by omega)
          have hrel0 : RelClose (extSum hM b ⟨0, Nat.zero_lt_succ _⟩) (extSum hM b i₀)
              ((extPath hM a i₀).val : ℤ) :=
            h0.mp (by change _ - (0 : ℤ) = _; omega)
          have hd0 := relClose_trans hrel0 hd (by omega) (by omega)
          cases d with
          | inl u =>
            change (u.val : ℤ) - (0 : ℤ) = ((extPath hM a i₀).val : ℤ) + δ₀ at hd0
            omega
          | inr y => simp [extSum, RelClose] at hd0
        · by_contra hhi
          have hR : (efRad j : ℤ) ≤ efRad (j + 1) := by exact_mod_cast efRad_mono (Nat.le_succ j)
          have h1 := hs i₀ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
            ((M - 1 : ℕ) - ((extPath hM a i₀).val : ℤ)) (by omega) (by omega)
          have hrel1 : RelClose (extSum hM b i₀)
              (extSum hM b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩)
              ((M - 1 : ℕ) - ((extPath hM a i₀).val : ℤ)) :=
            h1.mp rfl
          have hd1 := relClose_trans (relClose_symm.mp hd) hrel1 (by omega) (by omega)
          cases d with
          | inl u =>
            change ((M - 1 : ℕ) : ℤ) - (u.val : ℤ) = _ at hd1
            omega
          | inr y => simp [extSum, RelClose] at hd1
      have hz0 : 0 ≤ ((extPath hM a i₀).val : ℤ) + δ₀ := hc_bound.1
      have hzM : ((extPath hM a i₀).val : ℤ) + δ₀ < M := hc_bound.2
      let c : Fin M := ⟨(((extPath hM a i₀).val : ℤ) + δ₀).toNat, by omega⟩
      have hc_eq : (c.val : ℤ) = ((extPath hM a i₀).val : ℤ) + δ₀ := by
        change ((((extPath hM a i₀).val : ℤ) + δ₀).toNat : ℤ) = _
        omega
      refine ⟨c, hjq', hkj', fun p q' δ hδlo hδhi => ?_⟩
      rw [extPath_snoc, extSum_snoc]
      refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q'' => ?_) q'
      · simp only [Fin.snoc_last]
        constructor
        · intro heq
          have h0 : δ = 0 := by omega
          rw [h0]
          exact relClose_self_zero d
        · intro hr
          have h0 := relClose_self_eq_zero (by omega) (by omega) hr
          omega
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have hstep := hs i₀ q'' (δ + δ₀) (by rw [efRad_succ]; omega) (by rw [efRad_succ]; omega)
        have haeq : (((extPath hM a q'').val : ℤ) - (c.val : ℤ) = δ) ↔
            (((extPath hM a q'').val : ℤ) - ((extPath hM a i₀).val : ℤ) = δ + δ₀) := by
          omega
        rw [haeq, hstep]
        constructor
        · intro hr
          have hrev := relClose_symm.mp hd
          have ht := relClose_trans hrev hr (by omega) (by omega)
          simpa [neg_add_cancel_left] using ht
        · intro hr
          have ht := relClose_trans hd hr (by omega) (by omega)
          rwa [add_comm δ₀ δ] at ht
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hstep := hs p' i₀ (δ - δ₀) (by rw [efRad_succ]; omega) (by rw [efRad_succ]; omega)
        have haeq : ((c.val : ℤ) - ((extPath hM a p').val : ℤ) = δ) ↔
            (((extPath hM a i₀).val : ℤ) - ((extPath hM a p').val : ℤ) = δ - δ₀) := by
          omega
        rw [haeq, hstep]
        constructor
        · intro hr
          have ht := relClose_trans hr hd (by omega) (by omega)
          simpa [sub_add_cancel] using ht
        · intro hr
          have hrev := relClose_symm.mp hd
          exact relClose_trans hr hrev (by omega) (by omega)
      · simp only [Fin.snoc_castSucc]
        have hR : (efRad j : ℤ) ≤ efRad (j + 1) := by exact_mod_cast efRad_mono (Nat.le_succ j)
        exact hs p' q'' δ (by omega) (by omega)
    · obtain ⟨c, hc⟩ := exists_good_path_point hM (efRad j) hM_small a
      refine ⟨c, hjq', hkj', fun p q' δ hδlo hδhi => ?_⟩
      rw [extPath_snoc, extSum_snoc]
      refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q'' => ?_) q'
      · simp only [Fin.snoc_last]
        constructor
        · intro heq
          have h0 : δ = 0 := by omega
          rw [h0]
          exact relClose_self_zero d
        · intro hr
          have h0 := relClose_self_eq_zero (by omega) (by omega) hr
          omega
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have hfar := hc q''
        have hno_a : ¬ ((extPath hM a q'').val : ℤ) - (c.val : ℤ) = δ := by
          intro heq
          exact hfar ⟨by omega, by omega⟩
        have hno_b : ¬ RelClose d (extSum hM b q'') δ := by
          intro hr
          exact hnear ⟨q'', -δ, by omega, by omega, relClose_symm.mp hr⟩
        simp [hno_a, hno_b]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hfar := hc p'
        have hno_a : ¬ (c.val : ℤ) - ((extPath hM a p').val : ℤ) = δ := by
          intro heq
          exact hfar ⟨by omega, by omega⟩
        have hno_b : ¬ RelClose (extSum hM b p') d δ := by
          intro hr
          exact hnear ⟨p', δ, hδlo, hδhi, hr⟩
        simp [hno_a, hno_b]
      · simp only [Fin.snoc_castSucc]
        have hR : (efRad j : ℤ) ≤ efRad (j + 1) := by exact_mod_cast efRad_mono (Nat.le_succ j)
        exact hs p' q'' δ (by omega) (by omega)

private theorem duplicatorWins_path_vs_pathSumCycle (q w M N : ℕ)
    (hM_big : (w + q + 3) * (2 * efRad q + 1) < M)
    (hN_big : (w + q + 3) * (2 * efRad q + 1) < N)
    {k : ℕ} (hk : k ≤ w) (v : Fin k → Fin M) :
    let _ := directedPathStruct M
    let _ := directedPathSumCycleStruct M N
    DuplicatorWins digraphLang q v (Sum.inl ∘ v : Fin k → Fin M ⊕ Fin N) := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM_big
  let _ := directedPathStruct M
  let _ := directedPathSumCycleStruct M N
  refine (pathSim_backAndForth q w M N hM_big hN_big).duplicatorWins ⟨le_rfl, by omega, ?_⟩
  intro i j δ _ _
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [extPath, extSum, RelClose]

/-- Maximum width plus first-order guard quantifier rank of a Datalog program. -/
private def progMaxWidth (P : DatalogProgram digraphLang) : ℕ :=
  P.rules.foldr (fun r acc => max r.width acc) 0

private def progMaxRank (P : DatalogProgram digraphLang) : ℕ :=
  P.rules.foldr
    (fun r acc => max (r.foGuards.foldr (fun φ acc' => max (quantifierRank φ) acc') 0) acc) 0

private theorem width_le_progMaxWidth {P : DatalogProgram digraphLang}
    {r : DatalogRule digraphLang P.arity} (hr : r ∈ P.rules) : r.width ≤ progMaxWidth P := by
  have hgen : ∀ rs : List (DatalogRule digraphLang P.arity), r ∈ rs →
      r.width ≤ rs.foldr (fun r acc => max r.width acc) 0 := by
    intro rs hrs
    induction rs with
    | nil => simp at hrs
    | cons r₀ rs ih =>
      simp only [List.mem_cons] at hrs
      rcases hrs with rfl | hrs
      · exact le_max_left _ _
      · exact (ih hrs).trans (le_max_right _ _)
  exact hgen P.rules hr

private theorem rank_le_progMaxRank {P : DatalogProgram digraphLang}
    {r : DatalogRule digraphLang P.arity} (hr : r ∈ P.rules)
    {φ : digraphLang.Formula (Fin r.width)} (hφ : φ ∈ r.foGuards) :
    quantifierRank φ ≤ progMaxRank P := by
  have h1 : ∀ fs : List (digraphLang.Formula (Fin r.width)), φ ∈ fs →
      quantifierRank φ ≤ fs.foldr (fun ψ acc => max (quantifierRank ψ) acc) 0 := by
    intro fs hfs
    induction fs with
    | nil => simp at hfs
    | cons ψ fs ih =>
      simp only [List.mem_cons] at hfs
      rcases hfs with rfl | hfs
      · exact le_max_left _ _
      · exact (ih hfs).trans (le_max_right _ _)
  have h2 := h1 r.foGuards hφ
  have hgen : ∀ rs : List (DatalogRule digraphLang P.arity), r ∈ rs →
      quantifierRank φ ≤
        rs.foldr
          (fun r acc => max (r.foGuards.foldr (fun ψ acc' => max (quantifierRank ψ) acc') 0) acc)
          0 := by
    intro rs hrs
    induction rs with
    | nil => simp at hrs
    | cons r₀ rs ih =>
      simp only [List.mem_cons] at hrs
      rcases hrs with rfl | hrs
      · exact h2.trans (le_max_left _ _)
      · exact (ih hrs).trans (le_max_right _ _)
  exact hgen P.rules hr

private theorem term_realize_inl_comp {M N : ℕ} {α : Type}
    (v : α → Fin M) (t : digraphLang.Term α) :
    @Term.realize digraphLang (Fin M ⊕ Fin N) (directedPathSumCycleStruct M N) _
      (Sum.inl ∘ v) t =
    Sum.inl (@Term.realize digraphLang (Fin M) (directedPathStruct M) _ v t) := by
  cases t with
  | var a => rfl
  | func f _ => exact Empty.elim f

private theorem datalogStar_monotone_path_to_pathSumCycle
    (P : DatalogProgram digraphLang) (hStar : P.IsDatalogStar) :
    ∃ M N : ℕ, 0 < N ∧
      ∀ (i : Fin P.numIDB) (t : Fin (P.arity i) → Fin M),
        (@DatalogProgram.lfp _ P (Fin M) (directedPathStruct M) i).Mem t →
        (@DatalogProgram.lfp _ P (Fin M ⊕ Fin N) (directedPathSumCycleStruct M N) i).Mem
          (Sum.inl ∘ t) := by
  let w := progMaxWidth P
  let q := progMaxRank P
  let M := (w + q + 3) * (2 * efRad q + 1) + 1
  refine ⟨M, M, Nat.succ_pos _, fun i t ht => ?_⟩
  let _ := directedPathStruct M
  let _ := directedPathSumCycleStruct M M
  have hst : ∀ s : ℕ, ∀ (i : Fin P.numIDB) (t : Fin (P.arity i) → Fin M),
      t ∈ P.stage (Fin M) s i → Sum.inl ∘ t ∈ P.stage (Fin M ⊕ Fin M) s i := by
    intro s
    induction s with
    | zero =>
      intro i t ht
      simp [DatalogProgram.stage_zero] at ht
    | succ s ih =>
      intro i t ht
      rw [DatalogProgram.stage_succ, DatalogProgram.mem_step_iff] at ht ⊢
      obtain ⟨r, hr, v, hbody, hhead⟩ := ht
      have hDW := duplicatorWins_path_vs_pathSumCycle q w M M (Nat.lt_succ_self _)
        (Nat.lt_succ_self _) (width_le_progMaxWidth hr) v
      refine ⟨r, hr, Sum.inl ∘ v, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro α hα u
        have hAt : α.bound = 0 := hStar r hr α hα
        have hbody_α := hbody.1 α hα (fun x => Fin.elim0 (hAt ▸ x))
        have ih_α := ih α.rel _ hbody_α
        have hsub : Sum.elim (Sum.inl ∘ v) u =
            Sum.inl ∘ Sum.elim v (fun x => Fin.elim0 (hAt ▸ x)) := by
          funext idx
          cases idx with
          | inl _ => rfl
          | inr b => exact Fin.elim0 (hAt ▸ b)
        convert ih_α using 1
        funext j
        rw [Function.comp_apply, hsub, term_realize_inl_comp]
      · intro l hl
        have hbody_l := hbody.2.1 l hl
        cases l with
        | mk pos atom =>
          cases atom with
          | equal t₁ t₂ =>
            have ht₁ := term_realize_inl_comp (M := M) (N := M) v t₁
            have ht₂ := term_realize_inl_comp (M := M) (N := M) v t₂
            cases pos <;>
              simpa [Literal.realize_mk, AtomFormula.realize_equal, ht₁, ht₂, Sum.inl.injEq]
                using hbody_l
          | rel rs args =>
            rename_i kl
            rcases kl with _ | _ | _ | k'
            · exact Empty.elim rs
            · exact Empty.elim rs
            · rw [Literal.realize_mk] at hbody_l ⊢
              have h0 := term_realize_inl_comp (M := M) (N := M) v (args 0)
              have h1 := term_realize_inl_comp (M := M) (N := M) v (args 1)
              cases pos <;>
                simp only [Bool.false_eq_true, ↓reduceIte, AtomFormula.realize_rel] at hbody_l ⊢
              all_goals
                cases rs
                have hRel : @RelMap digraphLang (Fin M ⊕ Fin M) (directedPathSumCycleStruct M M) 2
                    (dirEdge : digraphLang.Relations 2)
                    (fun j => @Term.realize _ _ (directedPathSumCycleStruct M M) _
                      (Sum.inl ∘ v) (args j)) ↔
                  @RelMap digraphLang (Fin M) (directedPathStruct M) 2
                    (dirEdge : digraphLang.Relations 2)
                    (fun j => @Term.realize _ _ (directedPathStruct M) _ v (args j)) := by
                  rw [directedPathSumCycle_relMap, directedPath_relMap, h0, h1]
              · exact fun h => hbody_l (hRel.1 h)
              · exact hRel.2 hbody_l
            · exact Empty.elim rs
      · intro φ hφ
        exact (hDW.formula_realize_iff (rank_le_progMaxRank hr hφ)).1 (hbody.2.2 φ hφ)
      · have hi : r.head.rel = i := (Sigma.ext_iff.mp hhead).1
        subst hi
        refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
        have h2 := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) j
        dsimp only
        rw [term_realize_inl_comp]
        exact congrArg Sum.inl h2
  obtain ⟨s, hs⟩ := (P.mem_lfp_iff_exists_stage (Fin M) i t).1 ht
  exact P.stage_le_lfp (Fin M ⊕ Fin M) s i (hst s i t hs)

/-- **Corollary 3** (`revisedhorn.tex:891-893`):
On finite structures, `DATALOG*` is strictly less expressive than `DATALOG^r`: every `DATALOG*`
formula is equivalent to a `DATALOG^r` formula (`cor2_datalogStar_subset_datalogR`), while the
`DATALOG^r` sentence `dagFormula` (acyclicity of finite directed graphs) is not definable by any
`DATALOG*` formula. -/
theorem cor3_datalogStar_ssubset_datalogR :
    (∀ {L : Language.{0, 0}} {free : ℕ} (F : DatalogFormula L free), F.prog.IsDatalogStar →
      ∃ F' : DatalogFormula L free, F'.prog.IsDatalogR ∧
        ∀ (M : Type) [L.Structure M] [Finite M] (a : Fin free → M),
          F'.Realize a ↔ F.Realize a) ∧
    (∃ F : DatalogFormula digraphLang 0, F.prog.IsDatalogR ∧
      ¬ ∃ G : DatalogFormula digraphLang 0, G.prog.IsDatalogStar ∧
        ∀ (M : Type) [digraphLang.Structure M] [Finite M] (a : Fin 0 → M),
          G.Realize a ↔ F.Realize a) := by
  refine ⟨fun F hStar => ?_, ?_⟩
  · obtain ⟨F', hR, hEq⟩ := cor2_datalogStar_subset_datalogR F hStar
    exact ⟨F', hR, fun M _ _ a => hEq M a⟩
  · refine ⟨dagFormula, by dsimp only [dagFormula]; exact dagProg_isDatalogR, ?_⟩
    rintro ⟨G, hStar, hEq⟩
    obtain ⟨M, N, hN, hMono⟩ := datalogStar_monotone_path_to_pathSumCycle G.prog hStar
    let _ := directedPathStruct M
    have hDagM : dagFormula.Realize (M := Fin M) Fin.elim0 := realize_dagFormula_directedPath M
    have hGM : G.Realize (M := Fin M) Fin.elim0 := (hEq (Fin M) Fin.elim0).2 hDagM
    let _ := directedPathSumCycleStruct M N
    have hGMN : G.Realize (M := Fin M ⊕ Fin N) Fin.elim0 := by
      have h' := hMono G.target (Fin.elim0 ∘ Fin.cast G.arity_target) hGM
      change (G.prog.lfp (Fin M ⊕ Fin N) G.target).Mem (Fin.elim0 ∘ Fin.cast G.arity_target)
      convert h' using 1
      funext j
      exact (G.arity_target ▸ j).elim0
    have hDagMN : dagFormula.Realize (M := Fin M ⊕ Fin N) Fin.elim0 :=
      (hEq (Fin M ⊕ Fin N) Fin.elim0).1 hGMN
    exact not_realize_dagFormula_directedPathSumCycle M N hN hDagMN

end Separation

end Papers.arxiv_2209_04837

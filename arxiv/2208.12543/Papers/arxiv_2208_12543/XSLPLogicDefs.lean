module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2208_12543.FirstOrder
public import Papers.arxiv_2208_12543.ListColoringTD
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic Characterization of `XSLP`: Core Definitions (Section 4.2)

Defines binary signatures (`sig₅`, `sig₅_eq`), forest-shaped finite relational structures,
`∀`-guided first-order sentences, the parameterized model-checking problem `ForestFOMC sig`, helper
functions for `BinCSPTD → ForestFOMC sig₅`, and the compiling witness
`tex782_conjunction_counterexample`.
-/


namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Binary Signatures, Forest-Shaped Structures, and `∀`-Guided Sentences -/

public section

/-- A relational signature is *binary* if every relation symbol has arity at most `2`. -/
@[expose] def IsBinarySig (sig : RelSig) : Prop :=
  ∀ a ∈ sig, a ≤ 2

/-- A binary signature containing the binary parent relation `pr` at index `0` and the unary root
relation `rt` at index `1`. -/
@[expose] def IsForestBinarySig (sig : RelSig) : Prop :=
  IsBinarySig sig ∧ 2 ≤ sig.length ∧ sig.getD 0 0 = 2 ∧ sig.getD 1 0 = 1

/-- The 5-relation binary signature `Σ = {pr, rt, forb, dm, forest}` used in Theorem
`thm:logic-characterization` (`arXiv:2208.12543` lines 760–761). -/
@[expose] def sig₅ : RelSig := [2, 1, 2, 2, 1]

theorem sig₅_eq : sig₅ = [2, 1, 2, 2, 1] := rfl

theorem isForestBinarySig_sig₅ : IsForestBinarySig sig₅ := by
  refine ⟨?_, by decide, rfl, rfl⟩
  intro a ha
  simp only [sig₅, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega

/-- A finite relational structure `A` over `sig` is *forest-shaped* if `A.IsValidFor sig`,
relation `0` (`pr`) is the parent relation `(parent, child)` of a rooted forest on `A.univ`,
and relation `1` (`rt`) is its set of roots. -/
@[expose] def FinRelStruct.IsForestShaped (A : FinRelStruct) (sig : RelSig) : Prop :=
  A.IsValidFor sig ∧
  (∀ u ∈ A.univ, (A.holds 1 [u] ∧ ∀ p ∈ A.univ, ¬ A.holds 0 [p, u]) ∨
    (¬ A.holds 1 [u] ∧ ∃ p ∈ A.univ, A.holds 0 [p, u] ∧
      ∀ p' ∈ A.univ, A.holds 0 [p', u] → p' = p)) ∧
  ∃ rank : ℕ → ℕ, ∀ p c, A.holds 0 [p, c] → rank p < rank c

theorem FinRelStruct.IsForestShaped_eq (A : FinRelStruct) (sig : RelSig) :
    FinRelStruct.IsForestShaped A sig = (
  A.IsValidFor sig ∧
  (∀ u ∈ A.univ, (A.holds 1 [u] ∧ ∀ p ∈ A.univ, ¬ A.holds 0 [p, u]) ∨
    (¬ A.holds 1 [u] ∧ ∃ p ∈ A.univ, A.holds 0 [p, u] ∧
      ∀ p' ∈ A.univ, A.holds 0 [p', u] → p' = p)) ∧
  ∃ rank : ℕ → ℕ, ∀ p c, A.holds 0 [p, c] → rank p < rank c
    ) := rfl

/-- A `∀`-guided first-order sentence:
`∀ x₁ ∃ y₁ ... ∀ x_k ∃ y_k, (rt(x₁) ∧ pr(x₁, x₂) ∧ ... ∧ pr(x_{k-1}, x_k)) → ψ(...)`
where variable `2 * i` represents `x_{i+1}` and `2 * i + 1` represents `y_{i+1}`. -/
@[ext]
structure ForallGuidedSentence where
  /-- Number of `∀ x_i ∃ y_i` quantifier blocks `k`. -/
  blocks : ℕ
  /-- Quantifier-free matrix `ψ`. -/
  matrix : QFFormula
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ForallGuidedSentence`, with `blocks` in unary so `blocks ≤ ‖φ‖` matches
the length of the sentence syntax `∀ x₁ ∃ y₁ ... ∀ x_k ∃ y_k ...`. -/
@[expose] def encForallGuided : ForallGuidedSentence ↪ List Bool :=
  ⟨fun φ => encPair encUnary encQFFormula (φ.blocks, φ.matrix), fun φ₁ φ₂ h => by
      have h' := (encPair encUnary encQFFormula).injective h
      cases φ₁; cases φ₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩

/-- Well-formedness of a `∀`-guided sentence over signature `sig`. -/
@[expose] def ForallGuidedSentence.IsValidFor (φ : ForallGuidedSentence) (sig : RelSig) : Prop :=
  φ.matrix.UsesSig sig ∧ ∀ v ∈ φ.matrix.freeVars, v < 2 * φ.blocks

theorem ForallGuidedSentence.IsValidFor_unfold_eq (φ : ForallGuidedSentence) (sig : RelSig) :
    ForallGuidedSentence.IsValidFor φ sig =
      (φ.matrix.UsesSig sig ∧ ∀ v ∈ φ.matrix.freeVars, v < 2 * φ.blocks) := rfl

/-- Guard conjunction `rt(x₁) ∧ pr(x₁, x₂) ∧ ... ∧ pr(x_{k-1}, x_k)` evaluated under `val`. -/
@[expose] def guidedGuard (A : FinRelStruct) (val : ℕ → ℕ) : ℕ → Prop
  | 0 => True
  | 1 => A.holds 1 [val 0]
  | k + 2 => guidedGuard A val (k + 1) ∧ A.holds 0 [val (2 * k), val (2 * (k + 1))]

theorem guidedGuard_zero (A : FinRelStruct) (val : ℕ → ℕ) : guidedGuard A val 0 = True := rfl
theorem guidedGuard_one (A : FinRelStruct) (val : ℕ → ℕ) :
    guidedGuard A val 1 = A.holds 1 [val 0] := rfl
theorem guidedGuard_succ_succ (A : FinRelStruct) (val : ℕ → ℕ) (k : ℕ) :
    guidedGuard A val (k + 2) =
      (guidedGuard A val (k + 1) ∧ A.holds 0 [val (2 * k), val (2 * (k + 1))]) := rfl

/-- Exact prenex semantics `∀ x₁ ∈ U, ∃ y₁ ∈ U, ... ∀ x_k ∈ U, ∃ y_k ∈ U, guard → ψ`. -/
@[expose] def evalPrenex (A : FinRelStruct) (k : ℕ) (ψ : QFFormula) :
    ℕ → (ℕ → ℕ) → Prop
  | 0, val => guidedGuard A val k → ψ.eval A val
  | rem + 1, val =>
    let i := k - (rem + 1)
    ∀ x ∈ A.univ, ∃ y ∈ A.univ,
      evalPrenex A k ψ rem (Function.update (Function.update val (2 * i) x) (2 * i + 1) y)

theorem evalPrenex_zero (A : FinRelStruct) (k : ℕ) (ψ : QFFormula) (val : ℕ → ℕ) :
    evalPrenex A k ψ 0 val = (guidedGuard A val k → ψ.eval A val) := rfl

theorem evalPrenex_succ (A : FinRelStruct) (k : ℕ) (ψ : QFFormula) (rem : ℕ) (val : ℕ → ℕ) :
    evalPrenex A k ψ (rem + 1) val = (
      let i := k - (rem + 1)
      ∀ x ∈ A.univ, ∃ y ∈ A.univ,
        evalPrenex A k ψ rem (Function.update (Function.update val (2 * i) x) (2 * i + 1) y)
    ) := rfl

/-- Semantics of a `∀`-guided sentence on `A`. -/
@[expose] def ForallGuidedSentence.holds (φ : ForallGuidedSentence) (A : FinRelStruct) : Prop :=
  evalPrenex A φ.blocks φ.matrix φ.blocks (fun _ => 0)

theorem ForallGuidedSentence.holds_unfold_eq (φ : ForallGuidedSentence) (A : FinRelStruct) :
    ForallGuidedSentence.holds φ A = (evalPrenex A φ.blocks φ.matrix φ.blocks (fun _ => 0)) := rfl

/-- Equivalent step-by-step guarded semantics (pruning invalid `pr`/`rt` choices immediately). -/
@[expose] def evalStepGuided (A : FinRelStruct) (k : ℕ) (ψ : QFFormula) :
    ℕ → Option ℕ → (ℕ → ℕ) → Prop
  | 0, _, val => ψ.eval A val
  | rem + 1, prev, val =>
    let i := k - (rem + 1)
    ∀ x ∈ A.univ, (match prev with | none => A.holds 1 [x] | some p => A.holds 0 [p, x]) →
      ∃ y ∈ A.univ, evalStepGuided A k ψ rem (some x)
          (Function.update (Function.update val (2 * i) x) (2 * i + 1) y)

theorem evalStepGuided_zero (A : FinRelStruct) (k : ℕ) (ψ : QFFormula) (prev : Option ℕ)
    (val : ℕ → ℕ) : evalStepGuided A k ψ 0 prev val = ψ.eval A val := rfl

theorem evalStepGuided_succ (A : FinRelStruct) (k : ℕ) (ψ : QFFormula) (rem : ℕ)
    (prev : Option ℕ) (val : ℕ → ℕ) :
    evalStepGuided A k ψ (rem + 1) prev val = (
      let i := k - (rem + 1)
      ∀ x ∈ A.univ, (match prev with | none => A.holds 1 [x] | some p => A.holds 0 [p, x]) →
        ∃ y ∈ A.univ, evalStepGuided A k ψ rem (some x)
            (Function.update (Function.update val (2 * i) x) (2 * i + 1) y)
    ) := rfl

private theorem evalPrenex_of_not_guard (A : FinRelStruct) (k : ℕ) (ψ : QFFormula)
    (u₀ : ℕ) (hu₀ : u₀ ∈ A.univ) :
    ∀ (rem : ℕ) (val : ℕ → ℕ), rem ≤ k →
      (∀ val', (∀ j < k - rem, val' (2 * j) = val (2 * j)) → ¬ guidedGuard A val' k) →
      evalPrenex A k ψ rem val
  | 0, val, _, hng => fun hg =>
      False.elim (hng val (fun _ _ => rfl) hg)
  | rem + 1, val, hle, hng => fun x _ =>
      ⟨u₀, hu₀, evalPrenex_of_not_guard A k ψ u₀ hu₀ rem _ (by omega) fun val' hagree =>
        hng val' fun j hj => by
          have hj' : j < k - rem := by omega
          have h1 := hagree j hj'
          have hne1 : 2 * j ≠ 2 * (k - (rem + 1)) + 1 := by omega
          have hne2 : 2 * j ≠ 2 * (k - (rem + 1)) := by omega
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2] at h1
          exact h1⟩

private theorem guidedGuard_mono {A : FinRelStruct} {val : ℕ → ℕ} :
    ∀ {m k : ℕ}, m ≤ k → guidedGuard A val k → guidedGuard A val m := by
  intro m k hmk hg
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact hg
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
    · exact hg
    · cases k with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0; trivial
      | succ k' => exact ih (by omega) hg.1

private theorem guidedGuard_congr {A : FinRelStruct} {v₁ v₂ : ℕ → ℕ} :
    ∀ {m : ℕ}, (∀ j < m, v₁ (2 * j) = v₂ (2 * j)) →
      (guidedGuard A v₁ m ↔ guidedGuard A v₂ m)
  | 0, _ => Iff.rfl
  | 1, h => by simp only [guidedGuard]; rw [h 0 (by omega)]
  | m + 2, h => by
    simp only [guidedGuard]
    rw [guidedGuard_congr (m := m + 1) (fun j hj => h j (by omega)),
      h m (by omega), h (m + 1) (by omega)]

private theorem evalPrenex_iff_evalStepGuided_aux (A : FinRelStruct) (k : ℕ) (ψ : QFFormula) :
    ∀ (rem : ℕ) (val : ℕ → ℕ), rem ≤ k →
      (rem < k → guidedGuard A val (k - rem) ∧ val (2 * (k - rem - 1)) ∈ A.univ) →
      (evalPrenex A k ψ rem val ↔
        evalStepGuided A k ψ rem
          (if rem < k then some (val (2 * (k - rem - 1))) else none) val)
  | 0, val, _, hpre => by
    cases k with
    | zero => simp [evalPrenex, evalStepGuided, guidedGuard]
    | succ k' =>
      have hg := (hpre (Nat.succ_pos k')).1
      simp only [Nat.sub_zero] at hg
      simp only [evalPrenex, evalStepGuided]
      exact ⟨fun h => h hg, fun h _ => h⟩
  | rem + 1, val, hle, hpre => by
    set i := k - (rem + 1)
    have hik : k - rem = i + 1 := by omega
    have hi_sub : k - rem - 1 = i := by omega
    by_cases hlt : rem + 1 < k
    · obtain ⟨hg_prev, hu_prev⟩ := hpre hlt
      simp only [evalPrenex, evalStepGuided, hlt, ↓reduceIte]
      have hprev_idx : 2 * (k - (rem + 1) - 1) = 2 * (i - 1) := by omega
      constructor
      · intro hp x hx hstep
        obtain ⟨y, hy, hrest⟩ := hp x hx
        refine ⟨y, hy, ?_⟩
        have hlt' : rem < k := by omega
        set val' := Function.update (Function.update val (2 * i) x) (2 * i + 1) y
        have hval'_i : val' (2 * i) = x := by simp [val']
        have hg_next : guidedGuard A val' (k - rem) := by
          rw [hik]
          have hi_pos : 0 < i := by omega
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
          rw [hj]; simp only [guidedGuard]
          have hval'_j : val' (2 * j) = val (2 * j) := by
            simp only [val']
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hg_j : guidedGuard A val' (j + 1) := by
            refine (guidedGuard_congr (m := j + 1) (v₁ := val) (v₂ := val') fun l hl => ?_).1
              (by simpa [i, hj] using hg_prev)
            simp only [val']
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hstep' : A.holds 0 [val (2 * j), x] := by
            have : i - 1 = j := by omega
            simpa [this] using hstep
          have hval'_j1 : val' (2 * (j + 1)) = x := by
            have : j + 1 = i := by omega
            rw [this]; exact hval'_i
          exact ⟨hg_j, by simpa [hval'_j, hval'_j1] using hstep'⟩
        have hih := (evalPrenex_iff_evalStepGuided_aux A k ψ rem val' (by omega)
          (fun _ => ⟨hg_next, by rw [hi_sub, hval'_i]; exact hx⟩)).1 hrest
        simpa [hlt', hi_sub, hval'_i] using hih
      · intro hs x hx
        by_cases hstep : A.holds 0 [val (2 * (k - (rem + 1) - 1)), x]
        · obtain ⟨y, hy, hrest⟩ := hs x hx hstep
          refine ⟨y, hy, ?_⟩
          have hlt' : rem < k := by omega
          set val' := Function.update (Function.update val (2 * i) x) (2 * i + 1) y
          have hval'_i : val' (2 * i) = x := by simp [val']
          have hg_next : guidedGuard A val' (k - rem) := by
            rw [hik]
            have hi_pos : 0 < i := by omega
            obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
            rw [hj]; simp only [guidedGuard]
            have hval'_j : val' (2 * j) = val (2 * j) := by
              simp only [val']
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            have hg_j : guidedGuard A val' (j + 1) := by
              refine (guidedGuard_congr (m := j + 1) (v₁ := val) (v₂ := val') fun l hl => ?_).1
                (by simpa [i, hj] using hg_prev)
              simp only [val']
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            have hstep' : A.holds 0 [val (2 * j), x] := by
              have : k - (rem + 1) - 1 = j := by omega
              simpa [this] using hstep
            have hval'_j1 : val' (2 * (j + 1)) = x := by
              have : j + 1 = i := by omega
              rw [this]; exact hval'_i
            exact ⟨hg_j, by simpa [hval'_j, hval'_j1] using hstep'⟩
          exact (evalPrenex_iff_evalStepGuided_aux A k ψ rem val' (by omega)
            (fun _ => ⟨hg_next, by rw [hi_sub, hval'_i]; exact hx⟩)).2
            (by simpa [hlt', hi_sub, hval'_i] using hrest)
        · refine ⟨x, hx, evalPrenex_of_not_guard A k ψ x hx rem _ (by omega)
            fun val'' hagree hg => ?_⟩
          have hgm := guidedGuard_mono (m := i + 1) (by omega) hg
          have hi_pos : 0 < i := by omega
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
          rw [hj] at hgm
          have hpr := hgm.2
          have hj_eq : val'' (2 * j) = val (2 * j) := by
            have h1 := hagree j (by omega)
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h1
            exact h1
          have hi_eq : val'' (2 * (j + 1)) = x := by
            have h1 := hagree (j + 1) (by omega)
            have heqj : j + 1 = k - (rem + 1) := by omega
            rw [Function.update_of_ne (by omega), heqj, Function.update_self] at h1
            simpa [heqj] using h1
          rw [hj_eq, hi_eq] at hpr
          have : k - (rem + 1) - 1 = j := by omega
          exact hstep (by simpa [this] using hpr)
    · have hk_eq : rem + 1 = k := by omega
      have hi0 : i = 0 := by omega
      simp only [evalPrenex, evalStepGuided, hlt, ↓reduceIte]
      constructor
      · intro hp x hx hrt
        obtain ⟨y, hy, hrest⟩ := hp x hx
        refine ⟨y, hy, ?_⟩
        set val' := Function.update (Function.update val (2 * i) x) (2 * i + 1) y
        have hval'_0 : val' 0 = x := by
          simp [val', hi0]
        have hlt' : rem < k := by omega
        have hih := (evalPrenex_iff_evalStepGuided_aux A k ψ rem val' (by omega)
          (fun _ => ⟨by simpa [hik, hi0, guidedGuard, hval'_0] using hrt,
            by simpa [hi_sub, hi0, hval'_0] using hx⟩)).1 hrest
        simpa [hlt', hi_sub, hi0, hval'_0] using hih
      · intro hs x hx
        by_cases hrt : A.holds 1 [x]
        · obtain ⟨y, hy, hrest⟩ := hs x hx hrt
          refine ⟨y, hy, ?_⟩
          set val' := Function.update (Function.update val (2 * i) x) (2 * i + 1) y
          have hval'_0 : val' 0 = x := by simp [val', hi0]
          have hlt' : rem < k := by omega
          exact (evalPrenex_iff_evalStepGuided_aux A k ψ rem val' (by omega)
            (fun _ => ⟨by simpa [hik, hi0, guidedGuard, hval'_0] using hrt,
              by simpa [hi_sub, hi0, hval'_0] using hx⟩)).2
            (by simpa [hlt', hi_sub, hi0, hval'_0] using hrest)
        · refine ⟨x, hx, evalPrenex_of_not_guard A k ψ x hx rem _ (by omega)
            fun val'' hagree hg => ?_⟩
          have hgm := guidedGuard_mono (m := 1) (by omega) hg
          simp only [guidedGuard] at hgm
          have h0 := hagree 0 (by omega)
          have hkr : k - (rem + 1) = 0 := by omega
          simp only [Nat.mul_zero, hkr] at h0
          rw [Function.update_of_ne (by omega), Function.update_self] at h0
          exact hrt (h0 ▸ hgm)

/-- Exact equivalence between the prenex implication semantics `φ.holds A` and the step-by-step
guarded game semantics `evalStepGuided`. -/
theorem ForallGuidedSentence.holds_iff_stepGuided (φ : ForallGuidedSentence) (A : FinRelStruct) :
    φ.holds A ↔ evalStepGuided A φ.blocks φ.matrix φ.blocks none (fun _ => 0) := by
  have h := evalPrenex_iff_evalStepGuided_aux A φ.blocks φ.matrix φ.blocks (fun _ => 0) le_rfl
    (fun hlt => absurd hlt (lt_irrefl _))
  simpa [ForallGuidedSentence.holds] using h

/-- An instance of **Forest-Shaped `∀`-Guided FO Model Checking** (`ForestFOMC`). -/
@[ext]
structure ForestFOMCInstance where
  /-- The finite relational structure `A`. -/
  struct : FinRelStruct
  /-- The `∀`-guided sentence `φ`. -/
  sentence : ForallGuidedSentence
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ForestFOMCInstance`. -/
@[expose] def encForestFOMC : ForestFOMCInstance ↪ List Bool :=
  ⟨fun I => encPair encFinRelStruct encForallGuided (I.struct, I.sentence), fun I₁ I₂ h => by
      have h' := (encPair encFinRelStruct encForallGuided).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩

/-- Parameter `‖φ‖`: the binary encoding length of the `∀`-guided sentence `φ`. -/
@[expose] def ForestFOMCInstance.param (I : ForestFOMCInstance) : ℕ :=
  (encForallGuided I.sentence).length

theorem ForestFOMCInstance.param_unfold_eq (I : ForestFOMCInstance) :
    ForestFOMCInstance.param I = ((encForallGuided I.sentence).length) := rfl

/-- The parameterized model-checking problem for `∀`-guided sentences on forest-shaped
`sig`-structures (`arXiv:2208.12543`, Section 4.2). -/
@[expose] def ForestFOMC (sig : RelSig) : Set ForestFOMCInstance :=
  { I | I.struct.IsForestShaped sig ∧ I.sentence.IsValidFor sig ∧ I.sentence.holds I.struct }

/-- Trivial YES instance of `ForestFOMC sig₅`. -/
@[expose] def yesForestFOMC : ForestFOMCInstance :=
  ⟨⟨[], [[], [], [], [], []]⟩, ⟨0, .top⟩⟩

/-- Trivial NO instance of `ForestFOMC sig₅`. -/
@[expose] def noForestFOMC : ForestFOMCInstance :=
  ⟨⟨[0], [[], [[0]], [], [], []]⟩, ⟨1, .bot⟩⟩

theorem yesForestFOMC_mem : yesForestFOMC ∈ ForestFOMC sig₅ := by
  refine ⟨⟨⟨rfl, fun r hr t ht => ?_⟩, fun u hu => False.elim (List.not_mem_nil hu),
    ⟨fun _ => 0, fun p c h => ?_⟩⟩, ⟨trivial, fun v hv => False.elim (List.not_mem_nil hv)⟩, ?_⟩
  · exfalso
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by simp [sig₅] at hr; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> exact List.not_mem_nil ht
  · exact False.elim (List.not_mem_nil h)
  · simp [ForallGuidedSentence.holds, yesForestFOMC, evalPrenex, QFFormula.eval_top]

theorem noForestFOMC_not_mem : noForestFOMC ∉ ForestFOMC sig₅ := by
  intro ⟨_, _, h⟩
  rw [ForallGuidedSentence.holds_iff_stepGuided] at h
  obtain ⟨_, _, hbot⟩ := h 0 List.mem_cons_self (by simp [FinRelStruct.holds_eq, noForestFOMC])
  exact hbot

/-! ### Part 2: Direction `(1) ⇒ (2)` (`BinCSPTD → ForestFOMC sig₅`) -/

/-- Index of the first occurrence of `v` in `V` (returning `V.length` if absent). -/
@[expose] def firstIdxOf (V : List ℕ) (v : ℕ) : ℕ :=
  match (List.range V.length).find? fun i => V.getD i 0 == v with
  | some i => i
  | none => V.length

theorem firstIdxOf_eq (V : List ℕ) (v : ℕ) :
    firstIdxOf V v = (
  match (List.range V.length).find? fun i => V.getD i 0 == v with
  | some i => i
  | none => V.length
    ) := rfl

theorem firstIdxOf_lt_iff {V : List ℕ} {v : ℕ} :
    firstIdxOf V v < V.length ↔ v ∈ V := by
  unfold firstIdxOf
  cases hf : (List.range V.length).find? (fun i => V.getD i 0 == v) with
  | none =>
    simp only [lt_self_iff_false, false_iff]
    intro hv
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
    have hfalse := List.find?_eq_none.1 hf i (List.mem_range.2 hi)
    rw [List.getD_eq_getElem V 0 hi, hiv, beq_self_eq_true] at hfalse
    exact hfalse rfl
  | some i =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    rw [List.mem_range] at hmem
    rw [beq_iff_eq, List.getD_eq_getElem V 0 hmem] at hpred
    exact ⟨fun _ => hpred ▸ List.getElem_mem hmem, fun _ => hmem⟩

theorem getD_firstIdxOf {V : List ℕ} {v : ℕ} (hv : v ∈ V) :
    V.getD (firstIdxOf V v) 0 = v := by
  unfold firstIdxOf
  cases hf : (List.range V.length).find? (fun i => V.getD i 0 == v) with
  | none =>
    exfalso
    have hlt := firstIdxOf_lt_iff.2 hv
    unfold firstIdxOf at hlt
    rw [hf] at hlt
    exact lt_irrefl _ hlt
  | some i =>
    simpa [beq_iff_eq] using List.find?_some hf

theorem firstIdxOf_getD_eq_self_iff {V : List ℕ} {i : ℕ} (hi : i < V.length) :
    firstIdxOf V (V.getD i 0) = i ↔ ∀ j < i, V.getD j 0 ≠ V.getD i 0 := by
  unfold firstIdxOf
  cases hf : (List.range V.length).find? (fun j => V.getD j 0 == V.getD i 0) with
  | none =>
    exfalso
    have h := List.find?_eq_none.1 hf i (List.mem_range.2 hi)
    simp at h
  | some k =>
    have hk_mem := List.mem_of_find?_eq_some hf
    have hk_eqB := List.find?_some hf
    have hk_eq : V.getD k 0 = V.getD i 0 := beq_iff_eq.1 hk_eqB
    rw [List.mem_range] at hk_mem
    have hmin : ∀ j < k, V.getD j 0 ≠ V.getD i 0 := by
      intro j hjk heq
      have hidx : (List.range V.length)[j]'(by simp; omega) = j := List.getElem_range _
      have hne := List.find?_eq_some_iff_getElem.1 hf
      obtain ⟨_, r, hr, hget, hbefore⟩ := hne
      have hrk : r = k := by simpa using hget
      subst hrk
      have hb := hbefore j (by omega)
      simp only [List.getElem_range, heq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true] at hb
    constructor
    · rintro rfl; exact hmin
    · intro hno
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hno k hlt hk_eq
      · exact hmin i hgt rfl

/-- Depth (number of strict ancestors) of vertex `u` in valid `ElimForestData` `F` on `G`. -/
@[expose] def elimDepthOf (F : ElimForestData) (G : Cslib.Complexity.Graph) (u : ℕ) : ℕ :=
  let k' := min F.depth G.vertices.length
  match (List.range k').find? fun m =>
      F.parentOf ((F.parentOf)^[m] u) == (F.parentOf)^[m] u with
  | some m => m
  | none => k'

theorem elimDepthOf_eq (F : ElimForestData) (G : Cslib.Complexity.Graph) (u : ℕ) :
    elimDepthOf F G u = (
  let k' := min F.depth G.vertices.length
  match (List.range k').find? fun m =>
      F.parentOf ((F.parentOf)^[m] u) == (F.parentOf)^[m] u with
  | some m => m
  | none => k'
    ) := rfl

theorem iter_parentOf_fix {F : ElimForestData} {u : ℕ} :
    ∀ {m : ℕ}, F.parentOf ((F.parentOf)^[m] u) = (F.parentOf)^[m] u →
      ∀ r, (F.parentOf)^[m + r] u = (F.parentOf)^[m] u := by
  intro m hfix r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show m + (r + 1) = (m + r) + 1 by omega, Function.iterate_succ_apply', ih, hfix]

theorem elimDepthOf_spec {F : ElimForestData} {G : Cslib.Complexity.Graph}
    (hF : F.IsValidFor G) {u : ℕ} (hu : u ∈ G.vertices) :
    elimDepthOf F G u < min F.depth G.vertices.length ∧
    F.parentOf ((F.parentOf)^[elimDepthOf F G u] u) = (F.parentOf)^[elimDepthOf F G u] u ∧
    ∀ m < elimDepthOf F G u, F.parentOf ((F.parentOf)^[m] u) ≠ (F.parentOf)^[m] u := by
  have hex : ∃ m < min F.depth G.vertices.length,
      F.parentOf ((F.parentOf)^[m] u) = (F.parentOf)^[m] u := by
    obtain ⟨m, hm, hfix⟩ := hF.2.1 u hu
    -- Also show `m < G.vertices.length` by taking the minimal such `m`.
    classical
    let P : ℕ → Prop := fun m => F.parentOf ((F.parentOf)^[m] u) = (F.parentOf)^[m] u
    have hP : ∃ m, P m := ⟨m, hfix⟩
    let m₀ := Nat.find hP
    have hm₀_fix : P m₀ := Nat.find_spec hP
    have hm₀_le : m₀ ≤ m := Nat.find_min' hP hfix
    have hm₀_lt_len : m₀ < G.vertices.length := by
      -- All `(F.parentOf)^[j] u` for `j ≤ m₀` are distinct elements of `G.vertices`.
      have hmem : ∀ j, (F.parentOf)^[j] u ∈ G.vertices := by
        intro j; induction j with
        | zero => exact hu
        | succ j ih => rw [Function.iterate_succ_apply']; exact hF.1 _ ih
      have hinj : ∀ i ≤ m₀, ∀ j ≤ m₀, (F.parentOf)^[i] u = (F.parentOf)^[j] u → i = j := by
        intro i hi j hj heq
        by_contra hne
        wlog hlt : i < j generalizing i j
        · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
        -- If `p^[i] u = p^[j] u` with `i < j ≤ m₀`, then the cycle never reaches a fixed point,
        -- contradicting `hm₀_fix`!
        have hcyc : ∀ r, (F.parentOf)^[i + r * (j - i)] u = (F.parentOf)^[i] u := by
          intro r; induction r with
          | zero => simp
          | succ r ih =>
            rw [show i + (r + 1) * (j - i) = (j - i) + (i + r * (j - i)) by ring,
              Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
              show (j - i) + i = j by omega, heq]
        have hge : m₀ ≤ i + (m₀ + 1) * (j - i) := by
          have : 1 ≤ j - i := by omega
          nlinarith
        have hfix_i : (F.parentOf)^[i] u = (F.parentOf)^[m₀] u := by
          rw [← hcyc (m₀ + 1), show i + (m₀ + 1) * (j - i) = m₀ + (i + (m₀ + 1) * (j - i) - m₀)
            by omega, iter_parentOf_fix hm₀_fix]
        have hPi : P i := by dsimp [P]; rw [hfix_i]; exact hm₀_fix
        exact Nat.find_min hP (by omega) hPi
      have hnodup : ((List.range (m₀ + 1)).map fun j => (F.parentOf)^[j] u).Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb hab
        rw [List.mem_range] at ha hb
        exact hinj a (by omega) b (by omega) hab
      have hsub : ∀ x ∈ (List.range (m₀ + 1)).map (fun j => (F.parentOf)^[j] u),
          x ∈ G.vertices := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        exact hmem j
      have hcard : m₀ + 1 ≤ G.vertices.length := by
        calc m₀ + 1 = ((List.range (m₀ + 1)).map fun j => (F.parentOf)^[j] u).length := by simp
          _ = (((List.range (m₀ + 1)).map fun j => (F.parentOf)^[j] u).toFinset).card :=
              (List.toFinset_card_of_nodup hnodup).symm
          _ ≤ G.vertices.toFinset.card := Finset.card_le_card fun x hx =>
              List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx))
          _ ≤ G.vertices.length := List.toFinset_card_le _
      omega
    exact ⟨m₀, Nat.lt_min.2 ⟨by omega, hm₀_lt_len⟩, hm₀_fix⟩
  unfold elimDepthOf
  dsimp only
  cases hf : (List.range (min F.depth G.vertices.length)).find?
      (fun m => F.parentOf ((F.parentOf)^[m] u) == (F.parentOf)^[m] u) with
  | none =>
    exfalso
    obtain ⟨m, hm, hfix⟩ := hex
    have hnone := List.find?_eq_none.1 hf m (List.mem_range.2 hm)
    simp [hfix] at hnone
  | some m =>
    have hmem := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    have hfixB := List.find?_some hf
    have hfix : F.parentOf ((F.parentOf)^[m] u) = (F.parentOf)^[m] u := beq_iff_eq.1 hfixB
    refine ⟨hmem, hfix, fun j hj hfixj => ?_⟩
    obtain ⟨_, r, hr, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.1 hf
    have hrm : r = m := by simpa using hget
    subst hrm
    have hb := hbefore j hj
    simp [hfixj] at hb

theorem elimDepthOf_parent {F : ElimForestData} {G : Cslib.Complexity.Graph}
    (hF : F.IsValidFor G) {u : ℕ} (hu : u ∈ G.vertices) (hroot : F.parentOf u ≠ u) :
    elimDepthOf F G u = elimDepthOf F G (F.parentOf u) + 1 := by
  have hp : F.parentOf u ∈ G.vertices := hF.1 u hu
  obtain ⟨hdu, hfixu, hminu⟩ := elimDepthOf_spec hF hu
  obtain ⟨hdp, hfixp, hminp⟩ := elimDepthOf_spec hF hp
  have hdu_pos : 0 < elimDepthOf F G u := by
    by_contra h0
    have h0' : elimDepthOf F G u = 0 := by omega
    rw [h0'] at hfixu
    exact hroot hfixu
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdu_pos.ne'
  have hfix_pm :
      F.parentOf ((F.parentOf)^[m] (F.parentOf u)) = (F.parentOf)^[m] (F.parentOf u) := by
    rw [← Function.iterate_succ_apply, ← hm]; exact hfixu
  have hle1 : elimDepthOf F G (F.parentOf u) ≤ m := by
    by_contra hgt
    exact hminp m (by omega) hfix_pm
  have hle2 : m ≤ elimDepthOf F G (F.parentOf u) := by
    by_contra hgt
    have hfix' : F.parentOf ((F.parentOf)^[elimDepthOf F G (F.parentOf u) + 1] u) =
        (F.parentOf)^[elimDepthOf F G (F.parentOf u) + 1] u := by
      rw [Function.iterate_succ_apply]; exact hfixp
    exact hminu (elimDepthOf F G (F.parentOf u) + 1) (by omega) hfix'
  omega

/-- Construct the `∀`-guided sentence for `BinCSPTD → ForestFOMC sig₅` of block count `k`. -/
@[expose] def cspToGuidedSentence (k : ℕ) : ForallGuidedSentence :=
  let dmAtoms : List QFFormula :=
    (List.range k).map fun i => .rel 3 [2 * i, 2 * i + 1]
  let forbAtoms : List QFFormula :=
    (List.range k).flatMap fun i =>
      (List.range k).flatMap fun j =>
        if i < j then [.neg (.rel 2 [2 * i + 1, 2 * j + 1])] else []
  ⟨k, .or (.neg (.rel 4 [0])) (.and (QFFormula.bigAnd dmAtoms) (QFFormula.bigAnd forbAtoms))⟩

theorem cspToGuidedSentence_eq (k : ℕ) :
    cspToGuidedSentence k = (
  let dmAtoms : List QFFormula :=
    (List.range k).map fun i => .rel 3 [2 * i, 2 * i + 1]
  let forbAtoms : List QFFormula :=
    (List.range k).flatMap fun i =>
      (List.range k).flatMap fun j =>
        if i < j then [.neg (.rel 2 [2 * i + 1, 2 * j + 1])] else []
  ⟨k, .or (.neg (.rel 4 [0])) (.and (QFFormula.bigAnd dmAtoms) (QFFormula.bigAnd forbAtoms))⟩
    ) := rfl

theorem cspToGuidedSentence_valid (k : ℕ) (hk : 1 ≤ k) :
    (cspToGuidedSentence k).IsValidFor sig₅ := by
  unfold cspToGuidedSentence ForallGuidedSentence.IsValidFor
  dsimp only
  have hUses_and : ∀ fs : List QFFormula, (∀ φ ∈ fs, φ.UsesSig sig₅) →
      (QFFormula.bigAnd fs).UsesSig sig₅ := by
    intro fs h; induction fs with
    | nil => trivial
    | cons f fs ih => exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩
  have hFree_and : ∀ fs : List QFFormula, (∀ φ ∈ fs, ∀ v ∈ φ.freeVars, v < 2 * k) →
      ∀ v ∈ (QFFormula.bigAnd fs).freeVars, v < 2 * k := by
    intro fs h; induction fs with
    | nil => intro v hv; exact False.elim (List.not_mem_nil hv)
    | cons f fs ih =>
      intro v hv
      rcases List.mem_append.1 hv with h1 | h2
      · exact h f List.mem_cons_self v h1
      · exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) v h2
  refine ⟨⟨⟨by decide, rfl⟩, hUses_and _ ?_, hUses_and _ ?_⟩, ?_⟩
  · intro φ hφ
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hφ
    exact ⟨by decide, rfl⟩
  · intro φ hφ
    simp only [List.mem_flatMap, List.mem_range] at hφ
    obtain ⟨i, _, j, _, hif⟩ := hφ
    split_ifs at hif with hij
    · simp only [List.mem_singleton] at hif; subst hif; exact ⟨by decide, rfl⟩
    · exact False.elim (List.not_mem_nil hif)
  · intro v hv
    simp only [QFFormula.freeVars_rel, QFFormula.freeVars_neg, QFFormula.freeVars_and,
      QFFormula.freeVars_or, List.mem_append] at hv
    rcases hv with h0 | hdm | hforb
    · simp only [List.mem_singleton] at h0; omega
    · refine hFree_and _ (fun φ hφ w hw => ?_) v hdm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
      rw [List.mem_range] at hi
      simp only [QFFormula.freeVars_rel, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega
    · refine hFree_and _ (fun φ hφ w hw => ?_) v hforb
      simp only [List.mem_flatMap, List.mem_range] at hφ
      obtain ⟨i, hi, j, hj, hif⟩ := hφ
      split_ifs at hif with hij
      · simp only [List.mem_singleton] at hif; subst hif
        simp only [QFFormula.freeVars_rel, QFFormula.freeVars_neg,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega
      · exact False.elim (List.not_mem_nil hif)

/-- **Formalization Note (Section 4.2, TeX line 782)**: when `k = 1`, the literal conjunction
`ψ_paper(x₁, y₁) = forest(x₁) ∧ dm(x₁, y₁)` evaluates to `False` on the structure `A` of TeX lines
765–774 for a satisfiable 1-vertex `BinCSPTD` instance, because isolated domain elements lie in
`rt^A \ forest^A`. Replacing `forest(x₁) ∧ (...)` by `¬forest(x₁) ∨ (...)` fixes this edge case. -/
theorem tex782_conjunction_counterexample :
    let A : FinRelStruct := ⟨[0, 2], [[], [[0], [2]], [], [[0, 2]], [[0]]]⟩
    let φ_conj : ForallGuidedSentence := ⟨1, .and (.rel 4 [0]) (.rel 3 [0, 1])⟩
    let φ_imp : ForallGuidedSentence := ⟨1, .or (.neg (.rel 4 [0])) (.rel 3 [0, 1])⟩
    A.IsForestShaped sig₅ ∧ ¬ φ_conj.holds A ∧ φ_imp.holds A := by
  refine ⟨⟨⟨rfl, fun r hr t ht => ?_⟩, fun u hu => ?_, ⟨fun _ => 0, fun _ _ h => ?_⟩⟩, ?_, ?_⟩
  · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by simp [sig₅] at hr; omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (List.not_mem_nil ht)
    · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl <;> simp [sig₅]
    · exact False.elim (List.not_mem_nil ht)
    · simp_all [List.getD, sig₅]
    · simp_all [List.getD, sig₅]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> [left; left] <;> simp [FinRelStruct.holds_eq]
  · exact False.elim (List.not_mem_nil h)
  · intro h
    rw [ForallGuidedSentence.holds_iff_stepGuided] at h
    obtain ⟨_, _, hfor, _⟩ := h 2 (by simp) (by simp [FinRelStruct.holds_eq])
    simp [QFFormula.eval_rel, FinRelStruct.holds_eq] at hfor
  · rw [ForallGuidedSentence.holds_iff_stepGuided]
    intro x hx _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨2, by simp, Or.inr (by simp [FinRelStruct.holds_eq, QFFormula.eval_rel])⟩
    · exact ⟨0, by simp, Or.inl (by simp [FinRelStruct.holds_eq,
      QFFormula.eval_rel, QFFormula.eval_neg])⟩


end

end Papers.arxiv_2208_12543

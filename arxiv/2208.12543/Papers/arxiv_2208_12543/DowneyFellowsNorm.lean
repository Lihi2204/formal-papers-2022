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

public import Papers.arxiv_2208_12543.NormalizedSAT
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.Weft
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Downey–Fellows Circuit Normalization (Structural Core)

This module implements the inductive normalization of bounded-weft, bounded-depth circuits over the
unbounded fan-in basis into `GenNorm t` (alternating `t`-layer formulas whose leaves are
constant-size DNFs over the input variables).

Every wire `(w, pol)` of depth `≤ r` and weft `≤ s` is normalized simultaneously to a bounded-length
conjunctive form `CF s` (`⋀_i (P_i ∨ Q_i)`) and disjunctive form `DF s` (`⋁_i (P_i ∧ Q_i)`) with
`P_i ∈ Π_s`, `Q_i ∈ Σ_s`, list lengths `≤ normCap r`, and leaf DNF sizes `≤ leafCap r`, in
polynomial time for every fixed `(s, r)`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### DNF-leaf generalized `s`-normalized formulas -/

/-- A small DNF over input variables `(var, pos)`. -/
abbrev SmallDNF := List (List (ℕ × Bool))

/-- Generalized `s`-normalized formula with `SmallDNF` leaves. -/
abbrev GenNorm : ℕ → Type
  | 0 => SmallDNF
  | s + 1 => List (GenNorm s)

/-- Binary encoding of `SmallDNF` with variable indices in unary (`< n`). -/
@[expose] def encSmallDNF : SmallDNF ↪ List Bool :=
  encList (encList (encPair encUnary encBool))

/-- Binary encoding of `GenNorm s`. -/
@[expose] def encGenNorm : (s : ℕ) → GenNorm s ↪ List Bool
  | 0 => encSmallDNF
  | s + 1 => encList (encGenNorm s)

/-- Evaluate a `SmallDNF` under `α : ℕ → Bool`. -/
@[expose] def evalDNF (D : SmallDNF) (α : ℕ → Bool) : Bool :=
  D.any fun term => term.all fun lit => if lit.2 then α lit.1 else !(α lit.1)

theorem evalDNF_eq (D : SmallDNF) (α : ℕ → Bool) :
    evalDNF D α =
      (D.any fun term => term.all fun lit => if lit.2 then α lit.1 else !(α lit.1)) := rfl

/-- Evaluate `GenNorm s` as `Π_s` (`topAnd = true`) or `Σ_s` (`topAnd = false`). -/
@[expose] def evalGen (topAnd : Bool) : {s : ℕ} → GenNorm s → (ℕ → Bool) → Bool
  | 0, D, α => evalDNF D α
  | _ + 1, fs, α =>
    if topAnd then fs.all (fun f => evalGen false f α)
    else fs.any (fun f => evalGen true f α)

theorem evalGen_zero (topAnd : Bool) (D : GenNorm 0) (α : ℕ → Bool) :
    evalGen topAnd (s := 0) D α = evalDNF D α := rfl

theorem evalGen_succ (topAnd : Bool) {s : ℕ} (fs : GenNorm (s + 1)) (α : ℕ → Bool) :
    evalGen topAnd (s := s + 1) fs α =
      (if topAnd then fs.all (fun f => evalGen false f α)
       else fs.any (fun f => evalGen true f α)) := rfl

/-- Conjunction of two `SmallDNF`s via distribution. -/
@[expose] def dnfAnd (D₁ D₂ : SmallDNF) : SmallDNF :=
  D₁.flatMap fun c₁ => D₂.map fun c₂ => c₁ ++ c₂

theorem dnfAnd_eq (D₁ D₂ : SmallDNF) :
    dnfAnd D₁ D₂ = (D₁.flatMap fun c₁ => D₂.map fun c₂ => c₁ ++ c₂) := rfl

/-- Size measure `∑ (|c| + 1)` of a `SmallDNF`, submultiplicative under `dnfAnd`. -/
@[expose] def dnfSize (D : SmallDNF) : ℕ :=
  (D.map fun c => c.length + 1).sum

theorem dnfSize_eq (D : SmallDNF) :
    dnfSize D = ((D.map fun c => c.length + 1).sum) := rfl

/-- Every leaf `SmallDNF` in `f : GenNorm s` has `dnfSize ≤ B` and variables `< n`. -/
@[expose] def GenLeafBound (n B : ℕ) : {s : ℕ} → GenNorm s → Prop
  | 0, D => dnfSize D ≤ B ∧ ∀ c ∈ D, ∀ lit ∈ c, lit.1 < n
  | _ + 1, fs => ∀ f ∈ fs, GenLeafBound n B f

theorem evalDNF_append (D₁ D₂ : SmallDNF) (α : ℕ → Bool) :
    evalDNF (D₁ ++ D₂) α = (evalDNF D₁ α || evalDNF D₂ α) := by
  simp [evalDNF, List.any_append]

theorem evalDNF_dnfAnd (D₁ D₂ : SmallDNF) (α : ℕ → Bool) :
    evalDNF (dnfAnd D₁ D₂) α = (evalDNF D₁ α && evalDNF D₂ α) := by
  rw [Bool.eq_iff_iff]
  simp only [evalDNF, dnfAnd, Bool.and_eq_true, List.any_eq_true, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, h⟩
    rw [List.all_append, Bool.and_eq_true] at h
    exact ⟨⟨c₁, hc₁, h.1⟩, ⟨c₂, hc₂, h.2⟩⟩
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    exact ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, by rw [List.all_append, h₁, h₂]; rfl⟩

theorem dnfSize_append (D₁ D₂ : SmallDNF) :
    dnfSize (D₁ ++ D₂) = dnfSize D₁ + dnfSize D₂ := by
  simp [dnfSize]

theorem dnfSize_dnfAnd_le (D₁ D₂ : SmallDNF) :
    dnfSize (dnfAnd D₁ D₂) ≤ dnfSize D₁ * dnfSize D₂ := by
  induction D₁ with
  | nil => simp [dnfAnd, dnfSize]
  | cons c₁ rest ih =>
    have hhd : dnfSize (c₁ :: rest) = (c₁.length + 1) + dnfSize rest := rfl
    rw [dnfAnd, List.flatMap_cons, dnfSize_append, hhd, Nat.add_mul]
    have hmap : dnfSize (D₂.map fun c₂ => c₁ ++ c₂) ≤ (c₁.length + 1) * dnfSize D₂ := by
      clear ih
      induction D₂ with
      | nil => simp [dnfSize]
      | cons c₂ r₂ ih₂ =>
        have h1 : dnfSize ((c₁ ++ c₂) :: r₂.map (fun c => c₁ ++ c)) =
            (c₁.length + c₂.length + 1) + dnfSize (r₂.map fun c => c₁ ++ c) := by
          simp [dnfSize, List.length_append]
        have h2 : dnfSize (c₂ :: r₂) = (c₂.length + 1) + dnfSize r₂ := rfl
        rw [List.map_cons, h1, h2, Nat.mul_add]
        have hstep : c₁.length + c₂.length + 1 ≤ (c₁.length + 1) * (c₂.length + 1) := by nlinarith
        exact Nat.add_le_add hstep ih₂
    exact Nat.add_le_add hmap ih

theorem dnfVars_lt_dnfAnd {n : ℕ} {D₁ D₂ : SmallDNF}
    (h₁ : ∀ c ∈ D₁, ∀ lit ∈ c, lit.1 < n) (h₂ : ∀ c ∈ D₂, ∀ lit ∈ c, lit.1 < n) :
    ∀ c ∈ dnfAnd D₁ D₂, ∀ lit ∈ c, lit.1 < n := by
  intro c hc lit hlit
  simp only [dnfAnd, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
  rcases List.mem_append.1 hlit with h | h
  · exact h₁ c₁ hc₁ lit h
  · exact h₂ c₂ hc₂ lit h

/-! ### Algebraic closure operations on `Π_s` and `Σ_s` -/

/-- `Π_s` constant `true`. -/
@[expose] def truePi : {s : ℕ} → GenNorm s
  | 0 => [[]]
  | _ + 1 => []

/-- `Σ_s` constant `false`. -/
@[expose] def falseSi : {s : ℕ} → GenNorm s
  | 0 => []
  | _ + 1 => []

/-- `Π_s` constant `false`. -/
@[expose] def falsePi : {s : ℕ} → GenNorm s
  | 0 => []
  | _ + 1 => [falseSi]

/-- `Σ_s` constant `true`. -/
@[expose] def trueSi : {s : ℕ} → GenNorm s
  | 0 => [[]]
  | _ + 1 => [truePi]

/-- Conjunction of two `Π_s` formulas. -/
@[expose] def andPi : {s : ℕ} → GenNorm s → GenNorm s → GenNorm s
  | 0, A, B => dnfAnd A B
  | _ + 1, A, B => A ++ B

/-- Disjunction of two `Σ_s` formulas. -/
@[expose] def orSi : {s : ℕ} → GenNorm s → GenNorm s → GenNorm s
  | 0, A, B => A ++ B
  | _ + 1, A, B => A ++ B

/-- Disjunction of two `Π_s` formulas (by top-level distribution). -/
@[expose] def orPi : {s : ℕ} → GenNorm s → GenNorm s → GenNorm s
  | 0, A, B => A ++ B
  | _ + 1, A, B => A.flatMap fun a => B.map fun b => orSi a b

/-- Conjunction of two `Σ_s` formulas (by top-level distribution). -/
@[expose] def andSi : {s : ℕ} → GenNorm s → GenNorm s → GenNorm s
  | 0, A, B => dnfAnd A B
  | _ + 1, A, B => A.flatMap fun a => B.map fun b => andPi a b

mutual
  /-- Embed `Π_s` into `Π_{s+1}` preserving semantics. -/
  @[expose] def liftPi : {s : ℕ} → GenNorm s → GenNorm (s + 1)
    | 0, D => [D]
    | _ + 1, P => P.map liftSi

  /-- Embed `Σ_s` into `Σ_{s+1}` preserving semantics. -/
  @[expose] def liftSi : {s : ℕ} → GenNorm s → GenNorm (s + 1)
    | 0, D => [D]
    | _ + 1, Q => Q.map liftPi
end

/-- Lift a `SmallDNF` to `Π_s`. -/
@[expose] def liftFromZero : (s : ℕ) → SmallDNF → GenNorm s
  | 0, D => D
  | s + 1, D => liftPi (liftFromZero s D)

/-- Combine `P ∈ Π_s` and `Q ∈ Σ_s` into `P ∨ Q ∈ Π_{s+1}`. -/
@[expose] def orPiSi : {s : ℕ} → GenNorm s → GenNorm s → GenNorm (s + 1)
  | 0, P, Q => [P ++ Q]
  | _ + 1, P, Q => P.map fun r => orSi (liftSi r) Q

/-- Combine `P ∈ Π_s` and `Q ∈ Σ_s` into `P ∧ Q ∈ Σ_{s+1}`. -/
@[expose] def andPiSi : {s : ℕ} → GenNorm s → GenNorm s → GenNorm (s + 1)
  | 0, P, Q => [dnfAnd P Q]
  | _ + 1, P, Q => Q.map fun r => andPi P (liftPi r)

theorem evalGen_truePi {s : ℕ} (α : ℕ → Bool) : evalGen true (truePi (s := s)) α = true := by
  cases s <;> simp [truePi, evalGen, evalDNF]

theorem evalGen_falseSi {s : ℕ} (α : ℕ → Bool) : evalGen false (falseSi (s := s)) α = false := by
  cases s <;> simp [falseSi, evalGen, evalDNF]

theorem evalGen_falsePi {s : ℕ} (α : ℕ → Bool) : evalGen true (falsePi (s := s)) α = false := by
  cases s <;> simp [falsePi, evalGen, evalDNF, evalGen_falseSi]

theorem evalGen_trueSi {s : ℕ} (α : ℕ → Bool) : evalGen false (trueSi (s := s)) α = true := by
  cases s <;> simp [trueSi, evalGen, evalDNF, evalGen_truePi]

theorem evalGen_andPi {s : ℕ} (A B : GenNorm s) (α : ℕ → Bool) :
    evalGen true (andPi A B) α = (evalGen true A α && evalGen true B α) := by
  cases s with
  | zero => exact evalDNF_dnfAnd A B α
  | succ s => simp [andPi, evalGen, List.all_append]

theorem evalGen_orSi {s : ℕ} (A B : GenNorm s) (α : ℕ → Bool) :
    evalGen false (orSi A B) α = (evalGen false A α || evalGen false B α) := by
  cases s with
  | zero => exact evalDNF_append A B α
  | succ s => simp [orSi, evalGen, List.any_append]

theorem evalGen_orPi {s : ℕ} (A B : GenNorm s) (α : ℕ → Bool) :
    evalGen true (orPi A B) α = (evalGen true A α || evalGen true B α) := by
  cases s with
  | zero => exact evalDNF_append A B α
  | succ s =>
    rw [Bool.eq_iff_iff]
    simp only [orPi, evalGen, ↓reduceIte, Bool.or_eq_true, List.all_eq_true, List.mem_flatMap,
      List.mem_map]
    constructor
    · intro h
      by_cases hA : ∀ a ∈ A, evalGen false a α = true
      · exact Or.inl hA
      · right
        push Not at hA
        obtain ⟨a, ha, hna⟩ := hA
        intro b hb
        have hab := h (orSi a b) ⟨a, ha, b, hb, rfl⟩
        rw [evalGen_orSi, Bool.or_eq_true] at hab
        exact hab.resolve_left hna
    · rintro (hA | hB) _ ⟨a, ha, b, hb, rfl⟩
      · rw [evalGen_orSi, hA a ha, Bool.true_or]
      · rw [evalGen_orSi, hB b hb, Bool.or_true]

theorem evalGen_andSi {s : ℕ} (A B : GenNorm s) (α : ℕ → Bool) :
    evalGen false (andSi A B) α = (evalGen false A α && evalGen false B α) := by
  cases s with
  | zero => exact evalDNF_dnfAnd A B α
  | succ s =>
    rw [Bool.eq_iff_iff]
    simp only [andSi, evalGen, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.any_eq_true,
      List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩
      rw [evalGen_andPi, Bool.and_eq_true] at hab
      exact ⟨⟨a, ha, hab.1⟩, ⟨b, hb, hab.2⟩⟩
    · rintro ⟨⟨a, ha, hA⟩, ⟨b, hb, hB⟩⟩
      exact ⟨andPi a b, ⟨a, ha, b, hb, rfl⟩, by rw [evalGen_andPi, hA, hB]; rfl⟩

theorem evalGen_lift (α : ℕ → Bool) :
    ∀ {s : ℕ},
      (∀ P : GenNorm s, evalGen true (liftPi P) α = evalGen true P α) ∧
      (∀ Q : GenNorm s, evalGen false (liftSi Q) α = evalGen false Q α)
  | 0 => ⟨fun D => by simp [liftPi, evalGen], fun D => by simp [liftSi, evalGen]⟩
  | s + 1 => by
    have ⟨ihPi, ihSi⟩ := evalGen_lift α (s := s)
    refine ⟨fun P => ?_, fun Q => ?_⟩
    · simp only [liftPi, evalGen, ↓reduceIte, List.all_map]
      congr 1; funext x; exact ihSi x
    · simp only [liftSi, evalGen, Bool.false_eq_true, ↓reduceIte, List.any_map]
      congr 1; funext x; exact ihPi x

theorem evalGen_liftPi {s : ℕ} (P : GenNorm s) (α : ℕ → Bool) :
    evalGen true (liftPi P) α = evalGen true P α :=
  (evalGen_lift α).1 P

theorem evalGen_liftSi {s : ℕ} (Q : GenNorm s) (α : ℕ → Bool) :
    evalGen false (liftSi Q) α = evalGen false Q α :=
  (evalGen_lift α).2 Q

theorem evalGen_liftFromZero (s : ℕ) (D : SmallDNF) (α : ℕ → Bool) :
    evalGen true (liftFromZero s D) α = evalDNF D α := by
  induction s with
  | zero => rfl
  | succ s ih => rw [liftFromZero, evalGen_liftPi, ih]

theorem evalGen_orPiSi {s : ℕ} (P Q : GenNorm s) (α : ℕ → Bool) :
    evalGen true (orPiSi P Q) α = (evalGen true P α || evalGen false Q α) := by
  cases s with
  | zero => simp [orPiSi, evalGen, evalDNF_append]
  | succ s =>
    rw [Bool.eq_iff_iff]
    change ((P.map fun r => orSi (liftSi r) Q).all (fun f => evalGen false f α) = true) ↔
      ((P.all fun r => evalGen false r α) || evalGen false Q α) = true
    simp only [Bool.or_eq_true, List.all_map, List.all_eq_true, Function.comp_apply]
    constructor
    · intro h
      by_cases hQ : evalGen false Q α = true
      · exact Or.inr hQ
      · left
        intro r hr
        have := h r hr
        rw [evalGen_orSi, evalGen_liftSi, Bool.or_eq_true] at this
        exact this.resolve_right hQ
    · rintro (hP | hQ) r hr
      · rw [evalGen_orSi, evalGen_liftSi, hP r hr, Bool.true_or]
      · rw [evalGen_orSi, hQ, Bool.or_true]

theorem evalGen_andPiSi {s : ℕ} (P Q : GenNorm s) (α : ℕ → Bool) :
    evalGen false (andPiSi P Q) α = (evalGen true P α && evalGen false Q α) := by
  cases s with
  | zero => simp [andPiSi, evalGen, evalDNF_dnfAnd]
  | succ s =>
    rw [Bool.eq_iff_iff]
    change ((Q.map fun r => andPi P (liftPi r)).any (fun f => evalGen true f α) = true) ↔
      (evalGen true P α && (Q.any fun r => evalGen true r α)) = true
    simp only [Bool.and_eq_true, List.any_map, List.any_eq_true, Function.comp_apply]
    constructor
    · rintro ⟨r, hr, h⟩
      rw [evalGen_andPi, evalGen_liftPi, Bool.and_eq_true] at h
      exact ⟨h.1, ⟨r, hr, h.2⟩⟩
    · rintro ⟨hP, ⟨r, hr, hQ⟩⟩
      exact ⟨r, hr, by rw [evalGen_andPi, evalGen_liftPi, hP, hQ]; rfl⟩

/-! ### `GenLeafBound` preservation -/

theorem genLeafBound_mono {n B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ {s : ℕ} {f : GenNorm s}, GenLeafBound n B₁ f → GenLeafBound n B₂ f
  | 0, _, ⟨h₁, h₂⟩ => ⟨h₁.trans hB, h₂⟩
  | _ + 1, _, h => fun f hf => genLeafBound_mono hB (h f hf)

theorem genLeafBound_truePi {n B : ℕ} (hB : 1 ≤ B) :
    ∀ {s : ℕ}, GenLeafBound n B (truePi (s := s))
  | 0 => ⟨by simp [truePi, dnfSize]; omega, by simp [truePi]⟩
  | _ + 1 => by simp [truePi, GenLeafBound]

theorem genLeafBound_falseSi {n B : ℕ} :
    ∀ {s : ℕ}, GenLeafBound n B (falseSi (s := s))
  | 0 => ⟨by simp [falseSi, dnfSize], by simp [falseSi]⟩
  | _ + 1 => by simp [falseSi, GenLeafBound]

theorem genLeafBound_falsePi {n B : ℕ} :
    ∀ {s : ℕ}, GenLeafBound n B (falsePi (s := s))
  | 0 => ⟨by simp [falsePi, dnfSize], by simp [falsePi]⟩
  | _ + 1 => by simp [falsePi, GenLeafBound, genLeafBound_falseSi]

theorem genLeafBound_trueSi {n B : ℕ} (hB : 1 ≤ B) :
    ∀ {s : ℕ}, GenLeafBound n B (trueSi (s := s))
  | 0 => ⟨by simp [trueSi, dnfSize]; omega, by simp [trueSi]⟩
  | _ + 1 => by simp [trueSi, GenLeafBound, genLeafBound_truePi hB]

theorem genLeafBound_andPi {n B₁ B₂ : ℕ} :
    ∀ {s : ℕ} {A B : GenNorm s},
      GenLeafBound n B₁ A → GenLeafBound n B₂ B →
      GenLeafBound n (max (B₁ * B₂) (max B₁ B₂)) (andPi A B)
  | 0, A, B, ⟨hA₁, hA₂⟩, ⟨hB₁, hB₂⟩ =>
    ⟨(dnfSize_dnfAnd_le A B).trans ((Nat.mul_le_mul hA₁ hB₁).trans (le_max_left _ _)),
      dnfVars_lt_dnfAnd hA₂ hB₂⟩
  | _ + 1, A, B, hA, hB => fun f hf => by
    rcases List.mem_append.1 hf with h | h
    · exact genLeafBound_mono ((le_max_left _ _).trans (le_max_right _ _)) (hA f h)
    · exact genLeafBound_mono ((le_max_right _ _).trans (le_max_right _ _)) (hB f h)

theorem genLeafBound_orSi {n B₁ B₂ : ℕ} :
    ∀ {s : ℕ} {A B : GenNorm s},
      GenLeafBound n B₁ A → GenLeafBound n B₂ B → GenLeafBound n (B₁ + B₂) (orSi A B)
  | 0, A, B, ⟨hA₁, hA₂⟩, ⟨hB₁, hB₂⟩ =>
    ⟨by dsimp only [orSi]; rw [dnfSize_append]; omega, fun c hc => by
      rcases List.mem_append.1 hc with h | h
      · exact hA₂ c h
      · exact hB₂ c h⟩
  | _ + 1, A, B, hA, hB => fun f hf => by
    rcases List.mem_append.1 hf with h | h
    · exact genLeafBound_mono (Nat.le_add_right _ _) (hA f h)
    · exact genLeafBound_mono (Nat.le_add_left _ _) (hB f h)

theorem genLeafBound_orPi {n B₁ B₂ : ℕ} :
    ∀ {s : ℕ} {A B : GenNorm s},
      GenLeafBound n B₁ A → GenLeafBound n B₂ B → GenLeafBound n (B₁ + B₂) (orPi A B)
  | 0, A, B, hA, hB => genLeafBound_orSi (s := 0) hA hB
  | _ + 1, A, B, hA, hB => fun f hf => by
    simp only [orPi, List.mem_flatMap, List.mem_map] at hf
    obtain ⟨a, ha, b, hb, rfl⟩ := hf
    exact genLeafBound_orSi (hA a ha) (hB b hb)

theorem genLeafBound_andSi {n B₁ B₂ : ℕ} :
    ∀ {s : ℕ} {A B : GenNorm s},
      GenLeafBound n B₁ A → GenLeafBound n B₂ B →
      GenLeafBound n (max (B₁ * B₂) (max B₁ B₂)) (andSi A B)
  | 0, A, B, hA, hB => genLeafBound_andPi (s := 0) hA hB
  | _ + 1, A, B, hA, hB => fun f hf => by
    simp only [andSi, List.mem_flatMap, List.mem_map] at hf
    obtain ⟨a, ha, b, hb, rfl⟩ := hf
    exact genLeafBound_andPi (hA a ha) (hB b hb)

theorem genLeafBound_lift {n B : ℕ} :
    ∀ {s : ℕ},
      (∀ {P : GenNorm s}, GenLeafBound n B P → GenLeafBound n B (liftPi P)) ∧
      (∀ {Q : GenNorm s}, GenLeafBound n B Q → GenLeafBound n B (liftSi Q))
  | 0 => ⟨fun h f hf => by simp only [liftPi, List.mem_singleton] at hf; subst hf; exact h,
    fun h f hf => by simp only [liftSi, List.mem_singleton] at hf; subst hf; exact h⟩
  | s + 1 => by
    have ⟨ihPi, ihSi⟩ := genLeafBound_lift (n := n) (B := B) (s := s)
    refine ⟨fun h f hf => ?_, fun h f hf => ?_⟩
    · simp only [liftPi, List.mem_map] at hf
      obtain ⟨x, hx, rfl⟩ := hf
      exact ihSi (h x hx)
    · simp only [liftSi, List.mem_map] at hf
      obtain ⟨x, hx, rfl⟩ := hf
      exact ihPi (h x hx)

theorem genLeafBound_liftFromZero {n B : ℕ} (s : ℕ) {D : SmallDNF}
    (hD : GenLeafBound n B (s := 0) D) : GenLeafBound n B (liftFromZero s D) := by
  induction s with
  | zero => exact hD
  | succ s ih => exact (genLeafBound_lift).1 ih

theorem genLeafBound_orPiSi {n B : ℕ} :
    ∀ {s : ℕ} {P Q : GenNorm s},
      GenLeafBound n B P → GenLeafBound n B Q → GenLeafBound n (B + B) (orPiSi P Q)
  | 0, P, Q, hP, hQ => fun f hf => by
    simp only [orPiSi, List.mem_singleton] at hf; subst hf
    exact genLeafBound_orSi (s := 0) hP hQ
  | _ + 1, P, Q, hP, hQ => fun f hf => by
    simp only [orPiSi, List.mem_map] at hf
    obtain ⟨r, hr, rfl⟩ := hf
    exact genLeafBound_orSi ((genLeafBound_lift).2 (hP r hr)) hQ

theorem genLeafBound_andPiSi {n B : ℕ} :
    ∀ {s : ℕ} {P Q : GenNorm s},
      GenLeafBound n B P → GenLeafBound n B Q →
      GenLeafBound n (max (B * B) B) (andPiSi P Q)
  | 0, P, Q, hP, hQ => fun f hf => by
    simp only [andPiSi, List.mem_singleton] at hf; subst hf
    have := genLeafBound_andPi (s := 0) hP hQ
    simpa [andPi, max_self] using this
  | _ + 1, P, Q, hP, hQ => fun f hf => by
    simp only [andPiSi, List.mem_map] at hf
    obtain ⟨r, hr, rfl⟩ := hf
    have := genLeafBound_andPi hP ((genLeafBound_lift).1 (hQ r hr))
    simpa [max_self] using this

/-! ### Bounded `CF` / `DF` pairs and distribution -/

/-- Conjunctive / disjunctive list of `(Π_s, Σ_s)` pairs. -/
abbrev PairList (s : ℕ) := List (GenNorm s × GenNorm s)

/-- Binary encoding of `PairList s`. -/
abbrev encPairList (s : ℕ) : PairList s ↪ List Bool :=
  encList (encPair (encGenNorm s) (encGenNorm s))

/-- Evaluate a `PairList s` as a conjunction `⋀ (P ∨ Q)`. -/
@[expose] def evalCF {s : ℕ} (L : PairList s) (α : ℕ → Bool) : Bool :=
  L.all fun p => evalGen true p.1 α || evalGen false p.2 α

/-- Evaluate a `PairList s` as a disjunction `⋁ (P ∧ Q)`. -/
@[expose] def evalDF {s : ℕ} (L : PairList s) (α : ℕ → Bool) : Bool :=
  L.any fun p => evalGen true p.1 α && evalGen false p.2 α

theorem evalDF_eq {s : ℕ} (L : PairList s) (α : ℕ → Bool) :
    evalDF L α = (L.any fun p => evalGen true p.1 α && evalGen false p.2 α) := rfl

/-- Distribute a `CF` of length `≤ k` into an equivalent `DF` of length `≤ 2 ^ k`. -/
@[expose] def cfToDf {s : ℕ} : ℕ → PairList s → PairList s
  | 0, _ => [(truePi, trueSi)]
  | _, [] => [(truePi, trueSi)]
  | k + 1, (P, Q) :: rest =>
    let ds := cfToDf k rest
    ds.map (fun p => (andPi P p.1, p.2)) ++ ds.map (fun p => (p.1, andSi Q p.2))

/-- Distribute a `DF` of length `≤ k` into an equivalent `CF` of length `≤ 2 ^ k`. -/
@[expose] def dfToCf {s : ℕ} : ℕ → PairList s → PairList s
  | 0, _ => [(falsePi, falseSi)]
  | _, [] => [(falsePi, falseSi)]
  | k + 1, (P, Q) :: rest =>
    let cs := dfToCf k rest
    cs.map (fun p => (orPi P p.1, p.2)) ++ cs.map (fun p => (p.1, orSi Q p.2))

theorem length_cfToDf_le {s : ℕ} : ∀ (k : ℕ) (L : PairList s), (cfToDf k L).length ≤ 2 ^ k
  | 0, _ => by simp [cfToDf]
  | k + 1, [] => by simp only [cfToDf, List.length_singleton]; exact Nat.one_le_two_pow
  | k + 1, _ :: rest => by
    simp only [cfToDf, List.length_append, List.length_map]
    have ih := length_cfToDf_le k rest
    rw [Nat.pow_succ]; omega

theorem length_dfToCf_le {s : ℕ} : ∀ (k : ℕ) (L : PairList s), (dfToCf k L).length ≤ 2 ^ k
  | 0, _ => by simp [dfToCf]
  | k + 1, [] => by simp only [dfToCf, List.length_singleton]; exact Nat.one_le_two_pow
  | k + 1, _ :: rest => by
    simp only [dfToCf, List.length_append, List.length_map]
    have ih := length_dfToCf_le k rest
    rw [Nat.pow_succ]; omega

theorem evalDF_cfToDf {s : ℕ} :
    ∀ (k : ℕ) (L : PairList s), L.length ≤ k →
      ∀ α, evalDF (cfToDf k L) α = evalCF L α
  | 0, [], _, α => by simp [cfToDf, evalDF, evalCF, evalGen_truePi, evalGen_trueSi]
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, [], _, α => by simp [cfToDf, evalDF, evalCF, evalGen_truePi, evalGen_trueSi]
  | k + 1, (P, Q) :: rest, h, α => by
    have ih := evalDF_cfToDf k rest (by simp at h; omega) α
    rw [Bool.eq_iff_iff]
    have hcf : evalCF ((P, Q) :: rest) α =
        ((evalGen true P α || evalGen false Q α) && evalCF rest α) := rfl
    rw [hcf, ← ih]
    simp only [cfToDf, evalDF, List.any_append, List.any_map, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, Function.comp_apply]
    constructor
    · rintro (⟨p, hp, hP, hp2⟩ | ⟨p, hp, hp1, hQ⟩)
      · rw [evalGen_andPi, Bool.and_eq_true] at hP
        exact ⟨Or.inl hP.1, ⟨p, hp, hP.2, hp2⟩⟩
      · rw [evalGen_andSi, Bool.and_eq_true] at hQ
        exact ⟨Or.inr hQ.1, ⟨p, hp, hp1, hQ.2⟩⟩
    · rintro ⟨hP | hQ, ⟨p, hp, hp1, hp2⟩⟩
      · left; exact ⟨p, hp, by rw [evalGen_andPi, hP, hp1]; rfl, hp2⟩
      · right; exact ⟨p, hp, hp1, by rw [evalGen_andSi, hQ, hp2]; rfl⟩

theorem evalCF_dfToCf {s : ℕ} :
    ∀ (k : ℕ) (L : PairList s), L.length ≤ k →
      ∀ α, evalCF (dfToCf k L) α = evalDF L α
  | 0, [], _, α => by simp [dfToCf, evalCF, evalDF, evalGen_falsePi, evalGen_falseSi]
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, [], _, α => by simp [dfToCf, evalCF, evalDF, evalGen_falsePi, evalGen_falseSi]
  | k + 1, (P, Q) :: rest, h, α => by
    have ih := evalCF_dfToCf k rest (by simp at h; omega) α
    rw [Bool.eq_iff_iff]
    have hdf : evalDF ((P, Q) :: rest) α =
        ((evalGen true P α && evalGen false Q α) || evalDF rest α) := rfl
    rw [hdf, ← ih]
    simp only [dfToCf, evalCF, List.all_append, List.all_map, Bool.and_eq_true, Bool.or_eq_true,
      List.all_eq_true, Function.comp_apply]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hPQ : evalGen true P α = true ∧ evalGen false Q α = true
      · exact Or.inl hPQ
      · right
        intro p hp
        rcases not_and_or.1 hPQ with hP | hQ
        · have := h1 p hp
          rw [evalGen_orPi, Bool.or_eq_true] at this
          rcases this with (hPt | hp1) | hp2
          · exact (hP hPt).elim
          · exact Or.inl hp1
          · exact Or.inr hp2
        · have := h2 p hp
          rw [evalGen_orSi, Bool.or_eq_true] at this
          rcases this with hp1 | (hQt | hp2)
          · exact Or.inl hp1
          · exact (hQ hQt).elim
          · exact Or.inr hp2
    · rintro (⟨hP, hQ⟩ | hrest)
      · refine ⟨fun p _ => Or.inl (by rw [evalGen_orPi, hP, Bool.true_or]),
          fun p _ => Or.inr (by rw [evalGen_orSi, hQ, Bool.true_or])⟩
      · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · rcases hrest p hp with hp1 | hp2
          · exact Or.inl (by rw [evalGen_orPi, hp1, Bool.or_true])
          · exact Or.inr hp2
        · rcases hrest p hp with hp1 | hp2
          · exact Or.inl hp1
          · exact Or.inr (by rw [evalGen_orSi, hp2, Bool.or_true])

theorem genLeafBound_cfToDf {s n B : ℕ} (hB : 1 ≤ B) :
    ∀ (k : ℕ) (L : PairList s),
      (∀ p ∈ L, GenLeafBound n B p.1 ∧ GenLeafBound n B p.2) →
      ∀ p ∈ cfToDf k L, GenLeafBound n (B ^ (k + 1)) p.1 ∧ GenLeafBound n (B ^ (k + 1)) p.2
  | 0, _, _ => fun p hp => by
    simp only [cfToDf, List.mem_singleton] at hp; subst hp
    have h1 : 1 ≤ B ^ 1 := by simpa using hB
    exact ⟨genLeafBound_truePi h1, genLeafBound_trueSi h1⟩
  | k + 1, [], _ => fun p hp => by
    simp only [cfToDf, List.mem_singleton] at hp; subst hp
    have h1 : 1 ≤ B ^ (k + 2) := Nat.one_le_pow _ _ hB
    exact ⟨genLeafBound_truePi h1, genLeafBound_trueSi h1⟩
  | k + 1, (P, Q) :: rest, hL => fun p hp => by
    have hPQ := hL (P, Q) List.mem_cons_self
    have ih := genLeafBound_cfToDf hB k rest (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    have hpow_le : B ^ (k + 1) ≤ B ^ (k + 2) := Nat.pow_le_pow_right hB (by omega)
    have hB_le : B ≤ B ^ (k + 2) := by
      calc B = B ^ 1 := (Nat.pow_one B).symm
        _ ≤ B ^ (k + 2) := Nat.pow_le_pow_right hB (by omega)
    have hmul_eq : B * B ^ (k + 1) = B ^ (k + 2) := by rw [← pow_succ']
    have hmax : max (B * B ^ (k + 1)) (max B (B ^ (k + 1))) ≤ B ^ (k + 2) := by
      rw [hmul_eq]; exact max_le le_rfl (max_le hB_le hpow_le)
    simp only [cfToDf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hqB := ih q hq
      exact ⟨genLeafBound_mono hmax (genLeafBound_andPi hPQ.1 hqB.1),
        genLeafBound_mono hpow_le hqB.2⟩
    · have hqB := ih q hq
      exact ⟨genLeafBound_mono hpow_le hqB.1,
        genLeafBound_mono hmax (genLeafBound_andSi hPQ.2 hqB.2)⟩

theorem genLeafBound_dfToCf {s n B : ℕ} (hB : 1 ≤ B) :
    ∀ (k : ℕ) (L : PairList s),
      (∀ p ∈ L, GenLeafBound n B p.1 ∧ GenLeafBound n B p.2) →
      ∀ p ∈ dfToCf k L, GenLeafBound n ((k + 1) * B) p.1 ∧ GenLeafBound n ((k + 1) * B) p.2
  | 0, _, _ => fun p hp => by
    simp only [dfToCf, List.mem_singleton] at hp; subst hp
    exact ⟨genLeafBound_falsePi, genLeafBound_falseSi⟩
  | k + 1, [], _ => fun p hp => by
    simp only [dfToCf, List.mem_singleton] at hp; subst hp
    exact ⟨genLeafBound_falsePi, genLeafBound_falseSi⟩
  | k + 1, (P, Q) :: rest, hL => fun p hp => by
    have hPQ := hL (P, Q) List.mem_cons_self
    have ih := genLeafBound_dfToCf hB k rest (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    have hadd : B + (k + 1) * B ≤ (k + 1 + 1) * B := Nat.le_of_eq (by ring)
    have hle : (k + 1) * B ≤ (k + 1 + 1) * B := Nat.mul_le_mul_right B (by omega)
    simp only [dfToCf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hqB := ih q hq
      exact ⟨genLeafBound_mono hadd (genLeafBound_orPi hPQ.1 hqB.1),
        genLeafBound_mono hle hqB.2⟩
    · have hqB := ih q hq
      exact ⟨genLeafBound_mono hle hqB.1,
        genLeafBound_mono hadd (genLeafBound_orSi hPQ.2 hqB.2)⟩

/-! ### Circuit normalization by bounded recursion on depth `r` -/

/-- Constant upper bound on `CF`/`DF` list length at depth `r`. -/
@[expose] def normCap : ℕ → ℕ
  | 0 => 1
  | r + 1 => 2 ^ (2 * normCap r)

/-- Constant upper bound on leaf `dnfSize` at depth `r`. -/
@[expose] def leafCap : ℕ → ℕ
  | 0 => 2
  | r + 1 => (leafCap r) ^ (2 * normCap r + 1)

theorem normCap_pos : ∀ r, 1 ≤ normCap r
  | 0 => le_rfl
  | _ + 1 => Nat.one_le_two_pow

theorem normCap_le_succ (r : ℕ) : normCap r ≤ normCap (r + 1) := by
  have h1 : normCap r < 2 ^ normCap r := Nat.lt_two_pow_self
  have h2 : 2 ^ normCap r ≤ 2 ^ (2 * normCap r) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  dsimp [normCap]; omega

theorem leafCap_ge_two : ∀ r, 2 ≤ leafCap r
  | 0 => le_rfl
  | r + 1 => by
    have ih := leafCap_ge_two r
    dsimp [leafCap]
    calc 2 ≤ leafCap r := ih
      _ = (leafCap r) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (leafCap r) ^ (2 * normCap r + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem leafCap_sq_le_succ (r : ℕ) : leafCap r * leafCap r ≤ leafCap (r + 1) := by
  have hB := leafCap_ge_two r
  have hc := normCap_pos r
  dsimp [leafCap]
  calc leafCap r * leafCap r = (leafCap r) ^ 2 := (sq _).symm
    _ ≤ (leafCap r) ^ (2 * normCap r + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem leafCap_add_le_succ (r : ℕ) : leafCap r + leafCap r ≤ leafCap (r + 1) := by
  have hB := leafCap_ge_two r
  have hsq := leafCap_sq_le_succ r
  nlinarith

theorem leafCap_mul_cap_le_succ (r : ℕ) :
    (2 * normCap r + 1) * leafCap r ≤ leafCap (r + 1) := by
  have hB := leafCap_ge_two r
  have hc := normCap_pos r
  have hlt : 2 * normCap r + 1 ≤ 2 ^ (2 * normCap r) := by
    have : ∀ m : ℕ, 1 ≤ m → 2 * m + 1 ≤ 2 ^ (2 * m) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hne
        · decide
        · have := ih (by omega)
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_add]
          omega
    exact this (normCap r) hc
  have hpow : 2 ^ (2 * normCap r) ≤ (leafCap r) ^ (2 * normCap r) :=
    Nat.pow_le_pow_left hB _
  dsimp [leafCap]
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul (hlt.trans hpow) le_rfl

/-- Normalize wire `w` with polarity `pol` in circuit `(n, gates)` of depth `≤ r` and weft `≤ s`,
returning `(CF s, DF s)`. -/
@[expose] def normalize :
    (s r : ℕ) → (n : ℕ) → List (Unbounded.Op × List ℕ) → ℕ → Bool → PairList s × PairList s
  | s, 0, n, _, w, pol =>
    let d : GenNorm s := liftFromZero s [[(min n w, pol)]]
    ([(d, falseSi)], [(d, trueSi)])
  | s, r + 1, n, gates, w, pol =>
    if w < n then
      let d : GenNorm s := liftFromZero s [[(min n w, pol)]]
      ([(d, falseSi)], [(d, trueSi)])
    else
      let g := gates.getD (w - n) (Unbounded.Op.not, [])
      let code := g.1.toNat
      if code == 0 then
        normalize s r n gates (g.2.getD 0 0) (!pol)
      else if code == 1 then
        if pol then ([(truePi, falseSi)], [(truePi, trueSi)])
        else ([(falsePi, falseSi)], [(falsePi, trueSi)])
      else if code == 2 then
        if pol then ([(falsePi, falseSi)], [(falsePi, trueSi)])
        else ([(truePi, falseSi)], [(truePi, trueSi)])
      else if code == 3 || code == 4 then
        normalize s r n gates (g.2.getD 0 0) pol
      else if (code == 5 && pol) || (code == 6 && !pol) then
        let res₁ := normalize s r n gates (g.2.getD 0 0) pol
        let res₂ := normalize s r n gates (g.2.getD 1 0) pol
        let cf := res₁.1 ++ res₂.1
        (cf, cfToDf (2 * normCap r) cf)
      else if (code == 6 && pol) || (code == 5 && !pol) then
        let res₁ := normalize s r n gates (g.2.getD 0 0) pol
        let res₂ := normalize s r n gates (g.2.getD 1 0) pol
        let df := res₁.2 ++ res₂.2
        (dfToCf (2 * normCap r) df, df)
      else
        match s with
        | 0 => ([(falsePi, falseSi)], [(falsePi, trueSi)])
        | s' + 1 =>
          if ((code % 2 == 1) && pol) || ((code % 2 == 0) && !pol) then
            let P : GenNorm (s' + 1) :=
              g.2.flatMap fun u =>
                (normalize s' r n gates u pol).1.flatMap fun p => orPiSi p.1 p.2
            ([(P, falseSi)], [(P, trueSi)])
          else
            let Q : GenNorm (s' + 1) :=
              g.2.flatMap fun u =>
                (normalize s' r n gates u pol).2.flatMap fun p => andPiSi p.1 p.2
            ([(falsePi, Q)], [(truePi, Q)])

theorem normalize_zero (s n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (w : ℕ) (pol : Bool) :
    normalize s 0 n gates w pol = (
      let d : GenNorm s := liftFromZero s [[(min n w, pol)]]
      ([(d, falseSi)], [(d, trueSi)])
    ) := rfl

theorem normalize_succ (s r n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (w : ℕ) (pol : Bool) :
    normalize s (r + 1) n gates w pol = (
      if w < n then
        let d : GenNorm s := liftFromZero s [[(min n w, pol)]]
        ([(d, falseSi)], [(d, trueSi)])
      else
        let g := gates.getD (w - n) (Unbounded.Op.not, [])
        let code := g.1.toNat
        if code == 0 then
          normalize s r n gates (g.2.getD 0 0) (!pol)
        else if code == 1 then
          if pol then ([(truePi, falseSi)], [(truePi, trueSi)])
          else ([(falsePi, falseSi)], [(falsePi, trueSi)])
        else if code == 2 then
          if pol then ([(falsePi, falseSi)], [(falsePi, trueSi)])
          else ([(truePi, falseSi)], [(truePi, trueSi)])
        else if code == 3 || code == 4 then
          normalize s r n gates (g.2.getD 0 0) pol
        else if (code == 5 && pol) || (code == 6 && !pol) then
          let res₁ := normalize s r n gates (g.2.getD 0 0) pol
          let res₂ := normalize s r n gates (g.2.getD 1 0) pol
          let cf := res₁.1 ++ res₂.1
          (cf, cfToDf (2 * normCap r) cf)
        else if (code == 6 && pol) || (code == 5 && !pol) then
          let res₁ := normalize s r n gates (g.2.getD 0 0) pol
          let res₂ := normalize s r n gates (g.2.getD 1 0) pol
          let df := res₁.2 ++ res₂.2
          (dfToCf (2 * normCap r) df, df)
        else
          match s with
          | 0 => ([(falsePi, falseSi)], [(falsePi, trueSi)])
          | s' + 1 =>
            if ((code % 2 == 1) && pol) || ((code % 2 == 0) && !pol) then
              let P : GenNorm (s' + 1) :=
                g.2.flatMap fun u =>
                  (normalize s' r n gates u pol).1.flatMap fun p => orPiSi p.1 p.2
              ([(P, falseSi)], [(P, trueSi)])
            else
              let Q : GenNorm (s' + 1) :=
                g.2.flatMap fun u =>
                  (normalize s' r n gates u pol).2.flatMap fun p => andPiSi p.1 p.2
              ([(falsePi, Q)], [(truePi, Q)])
    ) := rfl

/-! ### Correctness, size bounds, and leaf bounds of `normalize` -/

private theorem op_toNat_cases (op : Unbounded.Op) :
    (op = .not ∧ op.toNat = 0) ∨
    (op = .and 0 ∧ op.toNat = 1) ∨
    (op = .or 0 ∧ op.toNat = 2) ∨
    (op = .and 1 ∧ op.toNat = 3) ∨
    (op = .or 1 ∧ op.toNat = 4) ∨
    (op = .and 2 ∧ op.toNat = 5) ∨
    (op = .or 2 ∧ op.toNat = 6) ∨
    (∃ m > 2, op = .and m ∧ op.toNat = 2 * m + 1) ∨
    (∃ m > 2, op = .or m ∧ op.toNat = 2 * m + 2) := by
  cases op with
  | not => exact Or.inl ⟨rfl, rfl⟩
  | and m =>
    match m with
    | 0 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    | m + 3 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨m + 3, by omega, rfl, rfl⟩)))))))
  | or m =>
    match m with
    | 0 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    | m + 3 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨m + 3, by omega, rfl, rfl⟩)))))))

/-- Specification for a normalized pair `(cf, df)` representing `target : BitString n → Bool`. -/
private def NormSpec {n s : ℕ} (r : ℕ) (target : Cslib.BitString n → Bool)
    (res : PairList s × PairList s) : Prop :=
  res.1.length ≤ normCap r ∧
  res.2.length ≤ normCap r ∧
  (∀ q ∈ res.1, GenLeafBound n (leafCap r) q.1 ∧ GenLeafBound n (leafCap r) q.2) ∧
  (∀ q ∈ res.2, GenLeafBound n (leafCap r) q.1 ∧ GenLeafBound n (leafCap r) q.2) ∧
  ∀ x : Cslib.BitString n,
    evalCF res.1 (bitAssign x) = target x ∧ evalDF res.2 (bitAssign x) = target x

private theorem normSpec_mono {n s r : ℕ} {target : Cslib.BitString n → Bool}
    {res : PairList s × PairList s} (h : NormSpec r target res) :
    NormSpec (r + 1) target res := by
  have hl_le : leafCap r ≤ leafCap (r + 1) := by have := leafCap_add_le_succ r; omega
  exact ⟨h.1.trans (normCap_le_succ r), h.2.1.trans (normCap_le_succ r),
    fun q hq => ⟨genLeafBound_mono hl_le (h.2.2.1 q hq).1,
      genLeafBound_mono hl_le (h.2.2.1 q hq).2⟩,
    fun q hq => ⟨genLeafBound_mono hl_le (h.2.2.2.1 q hq).1,
      genLeafBound_mono hl_le (h.2.2.2.1 q hq).2⟩,
    h.2.2.2.2⟩

private theorem normSpec_constTrue {n s r : ℕ} :
    NormSpec (n := n) (s := s) r (fun _ => true) ([(truePi, falseSi)], [(truePi, trueSi)]) := by
  have hcap := normCap_pos r
  have hl1 : 1 ≤ leafCap r := by have := leafCap_ge_two r; omega
  refine ⟨by simpa using hcap, by simpa using hcap,
    fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨genLeafBound_truePi hl1, genLeafBound_falseSi⟩,
    fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨genLeafBound_truePi hl1, genLeafBound_trueSi hl1⟩,
    fun x => by simp [evalCF, evalDF, evalGen_truePi, evalGen_falseSi, evalGen_trueSi]⟩

private theorem normSpec_constFalse {n s r : ℕ} :
    NormSpec (n := n) (s := s) r (fun _ => false) ([(falsePi, falseSi)], [(falsePi, trueSi)]) := by
  have hcap := normCap_pos r
  have hl1 : 1 ≤ leafCap r := by have := leafCap_ge_two r; omega
  refine ⟨by simpa using hcap, by simpa using hcap,
    fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨genLeafBound_falsePi, genLeafBound_falseSi⟩,
    fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨genLeafBound_falsePi, genLeafBound_trueSi hl1⟩,
    fun x => by simp [evalCF, evalDF, evalGen_falsePi, evalGen_falseSi, evalGen_trueSi]⟩

private theorem normSpec_binAnd {n s r : ℕ} {t0 t1 : Cslib.BitString n → Bool}
    {res0 res1 : PairList s × PairList s}
    (h0 : NormSpec r t0 res0) (h1 : NormSpec r t1 res1) :
    NormSpec (r + 1) (fun x => t0 x && t1 x)
      (res0.1 ++ res1.1, cfToDf (2 * normCap r) (res0.1 ++ res1.1)) := by
  have hlen : (res0.1 ++ res1.1).length ≤ 2 * normCap r := by
    have := h0.1; have := h1.1; simp only [List.length_append]; omega
  have h2le : 2 * normCap r ≤ normCap (r + 1) := by
    have := Nat.lt_two_pow_self (n := 2 * normCap r); dsimp [normCap]; omega
  have hl_le : leafCap r ≤ leafCap (r + 1) := by have := leafCap_add_le_succ r; omega
  have hl1r : 1 ≤ leafCap r := by have := leafCap_ge_two r; omega
  have hleaf_cf : ∀ q ∈ res0.1 ++ res1.1,
      GenLeafBound n (leafCap r) q.1 ∧ GenLeafBound n (leafCap r) q.2 := by
    intro q hq
    rcases List.mem_append.1 hq with h | h
    · exact h0.2.2.1 q h
    · exact h1.2.2.1 q h
  refine ⟨hlen.trans h2le, length_cfToDf_le _ _,
    fun q hq => ⟨genLeafBound_mono hl_le (hleaf_cf q hq).1,
      genLeafBound_mono hl_le (hleaf_cf q hq).2⟩,
    fun q hq => genLeafBound_cfToDf hl1r (2 * normCap r) _ hleaf_cf q hq,
    fun x => ?_⟩
  rw [evalDF_cfToDf _ _ hlen]
  have hx0 := (h0.2.2.2.2 x).1
  have hx1 := (h1.2.2.2.2 x).1
  simp only [evalCF, List.all_append] at hx0 hx1 ⊢
  rw [hx0, hx1]; exact ⟨rfl, rfl⟩

private theorem normSpec_binOr {n s r : ℕ} {t0 t1 : Cslib.BitString n → Bool}
    {res0 res1 : PairList s × PairList s}
    (h0 : NormSpec r t0 res0) (h1 : NormSpec r t1 res1) :
    NormSpec (r + 1) (fun x => t0 x || t1 x)
      (dfToCf (2 * normCap r) (res0.2 ++ res1.2), res0.2 ++ res1.2) := by
  have hlen : (res0.2 ++ res1.2).length ≤ 2 * normCap r := by
    have := h0.2.1; have := h1.2.1; simp only [List.length_append]; omega
  have h2le : 2 * normCap r ≤ normCap (r + 1) := by
    have := Nat.lt_two_pow_self (n := 2 * normCap r); dsimp [normCap]; omega
  have hl_le : leafCap r ≤ leafCap (r + 1) := by have := leafCap_add_le_succ r; omega
  have hl1r : 1 ≤ leafCap r := by have := leafCap_ge_two r; omega
  have hleaf_df : ∀ q ∈ res0.2 ++ res1.2,
      GenLeafBound n (leafCap r) q.1 ∧ GenLeafBound n (leafCap r) q.2 := by
    intro q hq
    rcases List.mem_append.1 hq with h | h
    · exact h0.2.2.2.1 q h
    · exact h1.2.2.2.1 q h
  refine ⟨length_dfToCf_le _ _, hlen.trans h2le,
    fun q hq => by
      have hq' := genLeafBound_dfToCf hl1r (2 * normCap r) _ hleaf_df q hq
      exact ⟨genLeafBound_mono (leafCap_mul_cap_le_succ r) hq'.1,
        genLeafBound_mono (leafCap_mul_cap_le_succ r) hq'.2⟩,
    fun q hq => ⟨genLeafBound_mono hl_le (hleaf_df q hq).1,
      genLeafBound_mono hl_le (hleaf_df q hq).2⟩,
    fun x => ?_⟩
  rw [evalCF_dfToCf _ _ hlen]
  have hx0 := (h0.2.2.2.2 x).2
  have hx1 := (h1.2.2.2.2 x).2
  simp only [evalDF, List.any_append] at hx0 hx1 ⊢
  rw [hx0, hx1]; exact ⟨rfl, rfl⟩

private theorem normSpec_largeAnd {n s' r m : ℕ} {ws : Fin m → ℕ}
    {fsub : ℕ → PairList s' × PairList s'} {ts : Fin m → Cslib.BitString n → Bool}
    (hsub : ∀ a : Fin m, NormSpec r (ts a) (fsub (ws a))) :
    let P : GenNorm (s' + 1) :=
      (List.ofFn ws).flatMap fun u => (fsub u).1.flatMap fun p => orPiSi p.1 p.2
    NormSpec (r + 1) (fun x => decide (∀ a : Fin m, ts a x = true))
      ([(P, falseSi)], [(P, trueSi)]) := by
  intro P
  have hcap := normCap_pos (r + 1)
  have hl1 : 1 ≤ leafCap (r + 1) := by have := leafCap_ge_two (r + 1); omega
  have hP_leaf : GenLeafBound n (leafCap (r + 1)) P := by
    intro f hf
    simp only [P, List.mem_flatMap, List.mem_ofFn] at hf
    obtain ⟨u, ⟨a, rfl⟩, q, hq, hf⟩ := hf
    have hqB := (hsub a).2.2.1 q hq
    exact genLeafBound_mono (leafCap_add_le_succ r) (genLeafBound_orPiSi hqB.1 hqB.2 f hf)
  refine ⟨by simpa using hcap, by simpa using hcap,
    fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨hP_leaf, genLeafBound_falseSi⟩,
    fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨hP_leaf, genLeafBound_trueSi hl1⟩,
    fun x => ?_⟩
  have hP_eval : evalGen true P (bitAssign x) = decide (∀ a : Fin m, ts a x = true) := by
    rw [Bool.eq_iff_iff]
    simp only [P, evalGen, ↓reduceIte, List.all_eq_true, List.mem_flatMap, List.mem_ofFn,
      decide_eq_true_eq]
    constructor
    · intro h a
      have hcf : evalCF (fsub (ws a)).1 (bitAssign x) = true := by
        simp only [evalCF, List.all_eq_true]
        intro q hq
        rw [← evalGen_orPiSi]
        simp only [evalGen, ↓reduceIte, List.all_eq_true]
        exact fun f hf => h f ⟨ws a, ⟨a, rfl⟩, q, hq, hf⟩
      rw [(hsub a).2.2.2.2 x |>.1] at hcf
      exact hcf
    · rintro hall f ⟨_, ⟨a, rfl⟩, q, hq, hf⟩
      have hcf : evalCF (fsub (ws a)).1 (bitAssign x) = true := by
        rw [(hsub a).2.2.2.2 x |>.1, hall a]
      simp only [evalCF, List.all_eq_true] at hcf
      have hor : evalGen true (orPiSi q.1 q.2) (bitAssign x) = true := by
        rw [evalGen_orPiSi]; exact hcf q hq
      simp only [evalGen, ↓reduceIte, List.all_eq_true] at hor
      exact hor f hf
  simp [evalCF, evalDF, evalGen_falseSi, evalGen_trueSi, hP_eval]

private theorem normSpec_largeOr {n s' r m : ℕ} {ws : Fin m → ℕ}
    {fsub : ℕ → PairList s' × PairList s'} {ts : Fin m → Cslib.BitString n → Bool}
    (hsub : ∀ a : Fin m, NormSpec r (ts a) (fsub (ws a))) :
    let Q : GenNorm (s' + 1) :=
      (List.ofFn ws).flatMap fun u => (fsub u).2.flatMap fun p => andPiSi p.1 p.2
    NormSpec (r + 1) (fun x => decide (∃ a : Fin m, ts a x = true))
      ([(falsePi, Q)], [(truePi, Q)]) := by
  intro Q
  have hcap := normCap_pos (r + 1)
  have hl1 : 1 ≤ leafCap (r + 1) := by have := leafCap_ge_two (r + 1); omega
  have hl_le : leafCap r ≤ leafCap (r + 1) := by have := leafCap_add_le_succ r; omega
  have hQ_leaf : GenLeafBound n (leafCap (r + 1)) Q := by
    intro f hf
    simp only [Q, List.mem_flatMap, List.mem_ofFn] at hf
    obtain ⟨u, ⟨a, rfl⟩, q, hq, hf⟩ := hf
    have hqB := (hsub a).2.2.2.1 q hq
    exact genLeafBound_mono (max_le (leafCap_sq_le_succ r) hl_le)
      (genLeafBound_andPiSi hqB.1 hqB.2 f hf)
  refine ⟨by simpa using hcap, by simpa using hcap,
    fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨genLeafBound_falsePi, hQ_leaf⟩,
    fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨genLeafBound_truePi hl1, hQ_leaf⟩,
    fun x => ?_⟩
  have hQ_eval : evalGen false Q (bitAssign x) = decide (∃ a : Fin m, ts a x = true) := by
    rw [Bool.eq_iff_iff]
    simp only [Q, evalGen, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_flatMap,
      List.mem_ofFn, decide_eq_true_eq]
    constructor
    · rintro ⟨f, ⟨_, ⟨a, rfl⟩, q, hq, hf⟩, hfe⟩
      have hand : evalGen false (andPiSi q.1 q.2) (bitAssign x) = true := by
        simp only [evalGen, Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
        exact ⟨f, hf, hfe⟩
      rw [evalGen_andPiSi, Bool.and_eq_true] at hand
      have hdf : evalDF (fsub (ws a)).2 (bitAssign x) = true := by
        simp only [evalDF, List.any_eq_true, Bool.and_eq_true]
        exact ⟨q, hq, hand⟩
      rw [(hsub a).2.2.2.2 x |>.2] at hdf
      exact ⟨a, hdf⟩
    · rintro ⟨a, ha⟩
      have hdf : evalDF (fsub (ws a)).2 (bitAssign x) = true := by
        rw [(hsub a).2.2.2.2 x |>.2, ha]
      simp only [evalDF, List.any_eq_true, Bool.and_eq_true] at hdf
      obtain ⟨q, hq, hq1, hq2⟩ := hdf
      have hand : evalGen false (andPiSi q.1 q.2) (bitAssign x) = true := by
        rw [evalGen_andPiSi, hq1, hq2]; rfl
      simp only [evalGen, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hand
      obtain ⟨f, hf, hfe⟩ := hand
      exact ⟨f, ⟨ws a, ⟨a, rfl⟩, q, hq, hf⟩, hfe⟩
  simp [evalCF, evalDF, evalGen_falsePi, evalGen_truePi, hQ_eval]

private theorem normSpec_input {n g s r : ℕ} (p : Program Unbounded.signature n g)
    (i : Fin n) (pol : Bool) :
    let d : GenNorm s := liftFromZero s [[(min n i.val, pol)]]
    NormSpec r (fun x =>
      let v := p.trace Unbounded.interpretation x (.input i)
      if pol then v else !v) ([(d, falseSi)], [(d, trueSi)]) := by
  intro d
  have hi : i.val < n := i.isLt
  have hmin : min n i.val = i.val := Nat.min_eq_right hi.le
  have hcap := normCap_pos r
  have hl2 := leafCap_ge_two r
  have hleaf : GenLeafBound n (leafCap r) d := by
    apply genLeafBound_liftFromZero
    refine ⟨by simp [dnfSize]; omega, fun c hc lit hlit => ?_⟩
    simp only [List.mem_singleton] at hc; subst hc
    simp only [List.mem_singleton] at hlit; subst hlit
    omega
  refine ⟨by simpa using hcap, by simpa using hcap,
    fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨hleaf, genLeafBound_falseSi⟩,
    fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨hleaf, genLeafBound_trueSi (by omega)⟩,
    fun x => ?_⟩
  simp only [d, evalCF, evalDF, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    Bool.and_true, Bool.or_false, evalGen_falseSi, evalGen_trueSi, evalGen_liftFromZero,
    evalDNF, hmin, Program.trace_input, bitAssign_eq, hi, ↓reduceDIte]
  cases pol <;> simp

private theorem interp_not {op : Unbounded.Op} (hop : op = .not)
    (f : Fin (Unbounded.signature.Arity op) → Bool) (a0 : Fin (Unbounded.signature.Arity op)) :
    Unbounded.interpretation op f = !(f a0) := by
  subst hop; rw [Fin.eq_zero a0]; rfl

private theorem interp_and1 {op : Unbounded.Op} (hop : op = .and 1)
    (f : Fin (Unbounded.signature.Arity op) → Bool) (a0 : Fin (Unbounded.signature.Arity op)) :
    Unbounded.interpretation op f = f a0 := by
  subst hop; rw [Fin.eq_zero a0]; simp [Unbounded.interpretation, Fin.forall_fin_one]

private theorem interp_or1 {op : Unbounded.Op} (hop : op = .or 1)
    (f : Fin (Unbounded.signature.Arity op) → Bool) (a0 : Fin (Unbounded.signature.Arity op)) :
    Unbounded.interpretation op f = f a0 := by
  subst hop; rw [Fin.eq_zero a0]; simp [Unbounded.interpretation, Fin.exists_fin_one]

private theorem interp_and2 {op : Unbounded.Op} (hop : op = .and 2)
    (f : Fin (Unbounded.signature.Arity op) → Bool)
    (a0 a1 : Fin (Unbounded.signature.Arity op)) (h0 : a0.val = 0) (h1 : a1.val = 1) :
    Unbounded.interpretation op f = (f a0 && f a1) := by
  subst hop
  have e0 : a0 = 0 := Fin.ext h0
  have e1 : a1 = 1 := Fin.ext h1
  subst e0; subst e1
  simp [Unbounded.interpretation, Fin.forall_fin_two]

private theorem interp_or2 {op : Unbounded.Op} (hop : op = .or 2)
    (f : Fin (Unbounded.signature.Arity op) → Bool)
    (a0 a1 : Fin (Unbounded.signature.Arity op)) (h0 : a0.val = 0) (h1 : a1.val = 1) :
    Unbounded.interpretation op f = (f a0 || f a1) := by
  subst hop
  have e0 : a0 = 0 := Fin.ext h0
  have e1 : a1 = 1 := Fin.ext h1
  subst e0; subst e1
  simp [Unbounded.interpretation, Fin.exists_fin_two]

/-- Correctness and bounds of `normalize` on any wire `w` of a `Program Unbounded.signature n g`. -/
theorem normalize_spec :
    ∀ (r s : ℕ) {n g : ℕ} (p : Program Unbounded.signature n g) (w : Wire n g) (pol : Bool),
      p.wireDepths w ≤ r →
      p.wireDepthsWith (largeGateCost Unbounded.signature) w ≤ s →
      let res := normalize s r n p.code w.toNat pol
      res.1.length ≤ normCap r ∧
      res.2.length ≤ normCap r ∧
      (∀ q ∈ res.1, GenLeafBound n (leafCap r) q.1 ∧ GenLeafBound n (leafCap r) q.2) ∧
      (∀ q ∈ res.2, GenLeafBound n (leafCap r) q.1 ∧ GenLeafBound n (leafCap r) q.2) ∧
      ∀ x : Cslib.BitString n,
        let v := p.trace Unbounded.interpretation x w
        let target := if pol then v else !v
        evalCF res.1 (bitAssign x) = target ∧ evalDF res.2 (bitAssign x) = target
  | 0, s, n, g, p, w, pol, hdep, _ => by
    cases w with
    | input i => exact normSpec_input p i pol
    | gate k =>
      have hpos := p.depths_pos k
      dsimp only [Program.wireDepths, Wire.elim] at hdep
      omega
  | r + 1, s, n, g, p, w, pol, hdep, hweft => by
    cases w with
    | input i =>
      have hi : (Wire.input i : Wire n g).toNat < n := i.isLt
      change NormSpec (r + 1) _ (normalize s (r + 1) n p.code (Wire.input i).toNat pol)
      simp only [normalize, hi, ↓reduceIte]
      exact normSpec_input p i pol
    | gate k =>
      change NormSpec (r + 1) _ (normalize s (r + 1) n p.code (Wire.gate k).toNat pol)
      have hnotlt : ¬ (Wire.gate k : Wire n g).toNat < n := by simp [Wire.toNat]
      have hsub : (Wire.gate k : Wire n g).toNat - n = k.val := by simp [Wire.toNat]
      have hget : p.code.getD k.val (Unbounded.Op.not, []) = (p.lines k).code := p.getD_code k _
      have hline_dep : ∀ a : Fin (Unbounded.signature.Arity (p.lines k).op),
          p.wireDepths ((p.lines k).wires a) ≤ r := fun a => by
        have hlt := p.wireDepths_lines_lt k a
        dsimp only [Program.wireDepths, Wire.elim] at hdep
        omega
      have hline_weft : ∀ a : Fin (Unbounded.signature.Arity (p.lines k).op),
          p.wireDepthsWith (largeGateCost Unbounded.signature) ((p.lines k).wires a) +
            largeGateCost Unbounded.signature (p.lines k).op ≤ s := fun a => by
        have hle := p.wireDepthsWith_lines_add_le (largeGateCost Unbounded.signature) k a
        simp only [Program.wireDepthsWith_gateWire] at hweft
        omega
      have harg_getD : ∀ a : Fin (Unbounded.signature.Arity (p.lines k).op),
          (p.lines k).code.2.getD a.val 0 = ((p.lines k).wires a).toNat := fun a => by
        simp [Line.code, a.isLt]
      have heval_gate : ∀ x : Cslib.BitString n,
          p.trace Unbounded.interpretation x (.gate k) =
            Unbounded.interpretation (p.lines k).op
              (fun a => p.trace Unbounded.interpretation x ((p.lines k).wires a)) := fun x =>
        (p.lines_eval Unbounded.interpretation x k).symm
      rcases op_toNat_cases (p.lines k).op with
        ⟨hop, hcode⟩ | ⟨hop, hcode⟩ | ⟨hop, hcode⟩ | ⟨hop, hcode⟩ | ⟨hop, hcode⟩ |
        ⟨hop, hcode⟩ | ⟨hop, hcode⟩ | ⟨m, hm, hop, hcode⟩ | ⟨m, hm, hop, hcode⟩
      · -- `.not`
        have ha0 : 0 < Unbounded.signature.Arity (p.lines k).op := by rw [hop]; decide
        let a0 : Fin (Unbounded.signature.Arity (p.lines k).op) := ⟨0, ha0⟩
        have ha0v : (p.lines k).code.2.getD 0 0 = ((p.lines k).wires a0).toNat := harg_getD a0
        have hcost0 : largeGateCost Unbounded.signature (p.lines k).op = 0 := by rw [hop]; decide
        have ih : NormSpec r _ _ := normalize_spec r s p ((p.lines k).wires a0) (!pol)
          (hline_dep a0) (by have := hline_weft a0; omega)
        have ht : (fun x => if pol then p.trace Unbounded.interpretation x (.gate k)
            else !p.trace Unbounded.interpretation x (.gate k)) =
            (fun x => if !pol then p.trace Unbounded.interpretation x ((p.lines k).wires a0)
              else !p.trace Unbounded.interpretation x ((p.lines k).wires a0)) := by
          funext x
          rw [heval_gate x, interp_not hop _ a0]; cases pol <;> simp
        dsimp only [normalize]
        simp only [hnotlt, ↓reduceIte, hsub, hget, Line.code_fst, hcode, ha0v]
        rw [ht]; exact normSpec_mono ih
      · -- `.and 0`
        have hand0 : ∀ x, p.trace Unbounded.interpretation x (.gate k) = true := fun x => by
          rw [heval_gate x]
          have : ∀ f, Unbounded.interpretation (p.lines k).op f = true := by
            rw [hop]; intro f; simp [Unbounded.interpretation]
          exact this _
        dsimp only [normalize]
        simp only [hnotlt, ↓reduceIte, hsub, hget, Line.code_fst, hcode, hand0]
        cases pol <;> simp [normSpec_constTrue, normSpec_constFalse]
      · -- `.or 0`
        have hor0 : ∀ x, p.trace Unbounded.interpretation x (.gate k) = false := fun x => by
          rw [heval_gate x]
          have : ∀ f, Unbounded.interpretation (p.lines k).op f = false := by
            rw [hop]; intro f; simp [Unbounded.interpretation]
          exact this _
        dsimp only [normalize]
        simp only [hnotlt, ↓reduceIte, hsub, hget, Line.code_fst, hcode, hor0]
        cases pol <;> simp [normSpec_constTrue, normSpec_constFalse]
      · -- `.and 1`
        have ha0 : 0 < Unbounded.signature.Arity (p.lines k).op := by rw [hop]; decide
        let a0 : Fin (Unbounded.signature.Arity (p.lines k).op) := ⟨0, ha0⟩
        have ha0v : (p.lines k).code.2.getD 0 0 = ((p.lines k).wires a0).toNat := harg_getD a0
        have hcost0 : largeGateCost Unbounded.signature (p.lines k).op = 0 := by rw [hop]; decide
        have ih : NormSpec r _ _ := normalize_spec r s p ((p.lines k).wires a0) pol
          (hline_dep a0) (by have := hline_weft a0; omega)
        have h1 : ∀ x, p.trace Unbounded.interpretation x (.gate k) =
            p.trace Unbounded.interpretation x ((p.lines k).wires a0) := fun x => by
          rw [heval_gate x, interp_and1 hop _ a0]
        dsimp only [normalize]
        simp only [hnotlt, ↓reduceIte, hsub, hget, Line.code_fst, hcode, ha0v, h1]
        simpa using normSpec_mono ih
      · -- `.or 1`
        have ha0 : 0 < Unbounded.signature.Arity (p.lines k).op := by rw [hop]; decide
        let a0 : Fin (Unbounded.signature.Arity (p.lines k).op) := ⟨0, ha0⟩
        have ha0v : (p.lines k).code.2.getD 0 0 = ((p.lines k).wires a0).toNat := harg_getD a0
        have hcost0 : largeGateCost Unbounded.signature (p.lines k).op = 0 := by rw [hop]; decide
        have ih : NormSpec r _ _ := normalize_spec r s p ((p.lines k).wires a0) pol
          (hline_dep a0) (by have := hline_weft a0; omega)
        have h1 : ∀ x, p.trace Unbounded.interpretation x (.gate k) =
            p.trace Unbounded.interpretation x ((p.lines k).wires a0) := fun x => by
          rw [heval_gate x, interp_or1 hop _ a0]
        dsimp only [normalize]
        simp only [hnotlt, ↓reduceIte, hsub, hget, Line.code_fst, hcode, ha0v, h1]
        simpa using normSpec_mono ih
      · -- `.and 2`
        have ha0 : 0 < Unbounded.signature.Arity (p.lines k).op := by rw [hop]; decide
        have ha1 : 1 < Unbounded.signature.Arity (p.lines k).op := by rw [hop]; decide
        let a0 : Fin (Unbounded.signature.Arity (p.lines k).op) := ⟨0, ha0⟩
        let a1 : Fin (Unbounded.signature.Arity (p.lines k).op) := ⟨1, ha1⟩
        have ha0v : (p.lines k).code.2.getD 0 0 = ((p.lines k).wires a0).toNat := harg_getD a0
        have ha1v : (p.lines k).code.2.getD 1 0 = ((p.lines k).wires a1).toNat := harg_getD a1
        have hcost0 : largeGateCost Unbounded.signature (p.lines k).op = 0 := by rw [hop]; decide
        have ih0 : NormSpec r _ _ := normalize_spec r s p ((p.lines k).wires a0) pol
          (hline_dep a0) (by have := hline_weft a0; omega)
        have ih1 : NormSpec r _ _ := normalize_spec r s p ((p.lines k).wires a1) pol
          (hline_dep a1) (by have := hline_weft a1; omega)
        have hand2 : ∀ x, p.trace Unbounded.interpretation x (.gate k) =
            (p.trace Unbounded.interpretation x ((p.lines k).wires a0) &&
             p.trace Unbounded.interpretation x ((p.lines k).wires a1)) := fun x => by
          rw [heval_gate x, interp_and2 hop _ a0 a1 rfl rfl]
        dsimp only [normalize]
        simp only [hnotlt, ↓reduceIte, hsub, hget, Line.code_fst, hcode, ha0v, ha1v, hand2]
        cases pol
        · simpa [Bool.not_and] using normSpec_binOr ih0 ih1
        · simpa using normSpec_binAnd ih0 ih1
      · -- `.or 2`
        have ha0 : 0 < Unbounded.signature.Arity (p.lines k).op := by rw [hop]; decide
        have ha1 : 1 < Unbounded.signature.Arity (p.lines k).op := by rw [hop]; decide
        let a0 : Fin (Unbounded.signature.Arity (p.lines k).op) := ⟨0, ha0⟩
        let a1 : Fin (Unbounded.signature.Arity (p.lines k).op) := ⟨1, ha1⟩
        have ha0v : (p.lines k).code.2.getD 0 0 = ((p.lines k).wires a0).toNat := harg_getD a0
        have ha1v : (p.lines k).code.2.getD 1 0 = ((p.lines k).wires a1).toNat := harg_getD a1
        have hcost0 : largeGateCost Unbounded.signature (p.lines k).op = 0 := by rw [hop]; decide
        have ih0 : NormSpec r _ _ := normalize_spec r s p ((p.lines k).wires a0) pol
          (hline_dep a0) (by have := hline_weft a0; omega)
        have ih1 : NormSpec r _ _ := normalize_spec r s p ((p.lines k).wires a1) pol
          (hline_dep a1) (by have := hline_weft a1; omega)
        have hor2 : ∀ x, p.trace Unbounded.interpretation x (.gate k) =
            (p.trace Unbounded.interpretation x ((p.lines k).wires a0) ||
             p.trace Unbounded.interpretation x ((p.lines k).wires a1)) := fun x => by
          rw [heval_gate x, interp_or2 hop _ a0 a1 rfl rfl]
        dsimp only [normalize]
        simp only [hnotlt, ↓reduceIte, hsub, hget, Line.code_fst, hcode, ha0v, ha1v, hor2]
        cases pol
        · simpa [Bool.not_or] using normSpec_binAnd ih0 ih1
        · simpa using normSpec_binOr ih0 ih1
      · -- `.and m`, `m > 2`
        have hcost1 : largeGateCost Unbounded.signature (p.lines k).op = 1 := by
          rw [hop]; simp [largeGateCost]; omega
        cases s with
        | zero =>
          have h0 : 0 < Unbounded.signature.Arity (p.lines k).op := by
            rw [hop]; change 0 < m; omega
          have := hline_weft ⟨0, h0⟩
          omega
        | succ s' =>
          have ih_all : ∀ a, NormSpec r _ _ := fun a =>
            normalize_spec r s' p ((p.lines k).wires a) pol
              (hline_dep a) (by have := hline_weft a; omega)
          have hmod1 : (p.lines k).op.toNat % 2 = 1 := by omega
          have hne0 : ((p.lines k).op.toNat == 0) = false := beq_false_of_ne (by omega)
          have hne1 : ((p.lines k).op.toNat == 1) = false := beq_false_of_ne (by omega)
          have hne2 : ((p.lines k).op.toNat == 2) = false := beq_false_of_ne (by omega)
          have hne3 : ((p.lines k).op.toNat == 3) = false := beq_false_of_ne (by omega)
          have hne4 : ((p.lines k).op.toNat == 4) = false := beq_false_of_ne (by omega)
          have hne5 : ((p.lines k).op.toNat == 5) = false := beq_false_of_ne (by omega)
          have hne6 : ((p.lines k).op.toNat == 6) = false := beq_false_of_ne (by omega)
          have hand_eval : ∀ x, p.trace Unbounded.interpretation x (.gate k) =
              decide (∀ a, p.trace Unbounded.interpretation x ((p.lines k).wires a) = true) :=
            fun x => by
              rw [heval_gate x]
              have : ∀ f : Fin (Unbounded.signature.Arity (p.lines k).op) → Bool,
                  Unbounded.interpretation (p.lines k).op f = decide (∀ a, f a = true) := by
                rw [hop]; intro f; simp [Unbounded.interpretation]
              exact this _
          dsimp only [normalize]
          simp only [hnotlt, ↓reduceIte, hsub, hget, Line.code_fst, hne0, hne1, hne2, hne3, hne4,
            hne5, hne6, Bool.false_eq_true, Bool.false_or, Bool.false_and, hmod1]
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_or]
            have ht : (fun x => !p.trace Unbounded.interpretation x (.gate k)) =
                (fun x => decide (∃ a,
                  (!p.trace Unbounded.interpretation x ((p.lines k).wires a)) = true)) := by
              funext x; rw [hand_eval x, Bool.eq_iff_iff]; simp
            rw [ht]
            exact normSpec_largeOr (ws := fun a => ((p.lines k).wires a).toNat) ih_all
          · simp only [↓reduceIte, Bool.and_true, hand_eval]
            exact normSpec_largeAnd (ws := fun a => ((p.lines k).wires a).toNat) ih_all
      · -- `.or m`, `m > 2`
        have hcost1 : largeGateCost Unbounded.signature (p.lines k).op = 1 := by
          rw [hop]; simp [largeGateCost]; omega
        cases s with
        | zero =>
          have h0 : 0 < Unbounded.signature.Arity (p.lines k).op := by
            rw [hop]; change 0 < m; omega
          have := hline_weft ⟨0, h0⟩
          omega
        | succ s' =>
          have ih_all : ∀ a, NormSpec r _ _ := fun a =>
            normalize_spec r s' p ((p.lines k).wires a) pol
              (hline_dep a) (by have := hline_weft a; omega)
          have hmod0 : (p.lines k).op.toNat % 2 = 0 := by omega
          have hne0 : ((p.lines k).op.toNat == 0) = false := beq_false_of_ne (by omega)
          have hne1 : ((p.lines k).op.toNat == 1) = false := beq_false_of_ne (by omega)
          have hne2 : ((p.lines k).op.toNat == 2) = false := beq_false_of_ne (by omega)
          have hne3 : ((p.lines k).op.toNat == 3) = false := beq_false_of_ne (by omega)
          have hne4 : ((p.lines k).op.toNat == 4) = false := beq_false_of_ne (by omega)
          have hne5 : ((p.lines k).op.toNat == 5) = false := beq_false_of_ne (by omega)
          have hne6 : ((p.lines k).op.toNat == 6) = false := beq_false_of_ne (by omega)
          have hor_eval : ∀ x, p.trace Unbounded.interpretation x (.gate k) =
              decide (∃ a, p.trace Unbounded.interpretation x ((p.lines k).wires a) = true) :=
            fun x => by
              rw [heval_gate x]
              have : ∀ f : Fin (Unbounded.signature.Arity (p.lines k).op) → Bool,
                  Unbounded.interpretation (p.lines k).op f = decide (∃ a, f a = true) := by
                rw [hop]; intro f; simp [Unbounded.interpretation]
              exact this _
          dsimp only [normalize]
          simp only [hnotlt, ↓reduceIte, hsub, hget, Line.code_fst, hne0, hne1, hne2, hne3, hne4,
            hne5, hne6, Bool.false_eq_true, Bool.false_or, Bool.false_and, hmod0]
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
            have ht : (fun x => !p.trace Unbounded.interpretation x (.gate k)) =
                (fun x => decide (∀ a,
                  (!p.trace Unbounded.interpretation x ((p.lines k).wires a)) = true)) := by
              funext x; rw [hor_eval x, Bool.eq_iff_iff]; simp
            rw [ht]
            exact normSpec_largeAnd (ws := fun a => ((p.lines k).wires a).toNat) ih_all
          · simp only [↓reduceIte, Bool.not_true, Bool.and_false, Bool.or_false, hor_eval]
            exact normSpec_largeOr (ws := fun a => ((p.lines k).wires a).toNat) ih_all

end

end Papers.arxiv_2208_12543

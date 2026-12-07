module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.Planning
public import CslibFrontier.Computability.Complexity.Classes.Alternation
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Complexity.Classes.Alternation.DeterministicTime
import CslibFrontier.Computability.Complexity.Classes.Alternation.TimeInSpace
import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Foundations.Data.BitString.List.Binary.Clock
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Classes `TwoEXP`, `AEXPSPACE`, `EXPPoly`, and Non-Compilability Transfer

This module defines the double-exponential time class `TwoEXP`, the alternating exponential-space
class `AEXPSPACE`, and the non-uniform exponential-time class `EXPPoly` (`EXP/poly`), proves:
1. `TwoEXP_eq_AEXPSPACE`: `TwoEXP enc = AEXPSPACE enc` via Chandra–Kozen–Stockmeyer alternation
   simulations from `CslibFrontier`.
2. `setOf_mem_TwoEXP_of_computableInPolyTime_doublePad`: double-exponential unary padding puts
   poly-time padded predicates into `TwoEXP`.
3. `TwoEXP_not_subset_EXPPoly`: an unconditional separation `∃ L ∈ TwoEXP encBits, L ∉ EXPPoly`
   by direct diagonalization in `TwoEXP` over `(TM description, exponent)` and all candidate
   advice strings of length `≤ n ^ k`.
4. `no_poly_compilation_of_uniform_reduction`: a reusable transfer theorem showing that any eKAB
   domain class admitting a uniform 1-step reduction from a language `L ∉ EXPPoly` (where `Δ_n`
   depends only on `n = |w|` and has polynomial size) cannot admit a polynomial compilation scheme
   to PDDL preserving plan size polynomially, given `EXP` membership of bounded-step PDDL planning.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.Complexity Cslib.BitString Filter

/-! ### `TwoEXP`, `AEXPSPACE`, and `EXPPoly` -/

/-- Double-exponential deterministic time `2EXP = ⋃ k, DTIME(2 ^ (2 ^ n ^ k))`. -/
@[expose]
def TwoEXP {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, DTIME enc fun n => 2 ^ (2 ^ n ^ k)

/-- Alternating exponential space `AEXPSPACE = ⋃ k, ASPACE(2 ^ n ^ k)`. -/
@[expose]
def AEXPSPACE {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, ASPACE enc fun n => 2 ^ n ^ k

/-- Non-uniform exponential time `EXP/poly`: bit languages decided in `EXP` given an arbitrary
advice string of length bounded polynomially in the input length (`no-compilation.tex:37`). -/
@[expose]
def EXPPoly : Set (Set (List Bool)) :=
  { L | ∃ (advice : ℕ → List Bool) (c d : ℕ),
      (∀ n, (advice n).length ≤ c * (n + 1) ^ d) ∧
      ∃ A ∈ EXP (encPair encBits encBits),
        ∀ x, x ∈ L ↔ (advice x.length, x) ∈ A }

/-- Polynomial-step planning problem for PDDL with derived predicates
(`no-compilation.tex:12`, Theorem 3). -/
@[expose]
def polyStepPDDLPlan (p : ℕ → ℕ) : Set PDDLTask :=
  { t | t.WellFormed ∧ ∃ π, t.IsPlan π ∧ π.length ≤ p (encPDDLTask t).length }

/-- 1-step planning problem for PDDL with derived predicates (`no-compilation.tex:12`). -/
@[expose]
def oneStepPDDLPlan : Set PDDLTask :=
  polyStepPDDLPlan (fun _ => 1)

/-- Polynomial-step planning problem for full FO-rule PDDL with derived predicates
(`preliminaries.tex:190`, `no-compilation.tex:12`). -/
@[expose]
def polyStepPDDLFOPlan (p : ℕ → ℕ) : Set PDDLFOTask :=
  { t | t.WellFormed ∧ ∃ π, t.IsPlan π ∧ π.length ≤ p (encPDDLFOTask t).length }

/-- 1-step planning problem for full FO-rule PDDL with derived predicates. -/
@[expose]
def oneStepPDDLFOPlan : Set PDDLFOTask :=
  polyStepPDDLFOPlan (fun _ => 1)

theorem mem_TwoEXP_iff {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ TwoEXP enc ↔ ∃ k, A ∈ DTIME enc fun n => 2 ^ (2 ^ n ^ k) :=
  Set.mem_iUnion

theorem mem_AEXPSPACE_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ AEXPSPACE enc ↔ ∃ k, A ∈ ASPACE enc fun n => 2 ^ n ^ k :=
  Set.mem_iUnion

theorem DTIME_two_pow_two_pow_subset_TwoEXP {α : Type*} {enc : α ↪ List Bool}
    {h : ℕ → ℕ} (hh : Cslib.PolynomiallyBounded h) :
    DTIME enc (fun n => 2 ^ (2 ^ h n)) ⊆ TwoEXP enc := fun _ hA =>
  let ⟨k, hk⟩ := hh
  mem_TwoEXP_iff.mpr ⟨k, DTIME_mono_of_eventually_le
    (hk.mono fun _ hn => Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) hn)) hA⟩

theorem EXP_subset_TwoEXP {α : Type*} {enc : α ↪ List Bool} : EXP enc ⊆ TwoEXP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_EXP_iff.mp hA
  refine mem_TwoEXP_iff.mpr ⟨k, DTIME_mono (fun n => ?_) hk⟩
  exact Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le

theorem compl_mem_TwoEXP {α : Type} {enc : α ↪ List Bool} {A : Set α} (h : A ∈ TwoEXP enc) :
    Aᶜ ∈ TwoEXP enc :=
  let ⟨k, hk⟩ := mem_TwoEXP_iff.mp h
  mem_TwoEXP_iff.mpr ⟨k, compl_mem_DTIME hk⟩

theorem compl_mem_EXPPoly {L : Set (List Bool)} (h : L ∈ EXPPoly) : Lᶜ ∈ EXPPoly := by
  obtain ⟨advice, c, d, hlen, A, hA, hLA⟩ := h
  exact ⟨advice, c, d, hlen, Aᶜ, compl_mem_EXP hA, fun x => not_congr (hLA x)⟩

theorem PolyTimeReducible.mem_TwoEXP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hAB : PolyTimeReducible encA encB A B) (hB : B ∈ TwoEXP encB) :
    A ∈ TwoEXP encA := by
  obtain ⟨f, hf, hred⟩ := hAB
  obtain ⟨k, hk⟩ := mem_TwoEXP_iff.mp hB
  obtain ⟨T, S, hT, -, hfO⟩ := hf.exists_computableInO
  obtain ⟨c, d, hcd⟩ := (hT.add hf.polyBounded_length).exists_le
  have hpre : f ⁻¹' B ∈ DTIME encA
      (fun n => c * (n + 1) ^ d + 2 ^ (2 ^ (c * (n + 1) ^ d) ^ k)) := by
    refine preimage_mem_DTIME (C := 1) hk hfO fun a => ?_
    have hca := hcd a
    have hpow : 2 ^ (2 ^ (encB (f a)).length ^ k) ≤
        2 ^ (2 ^ (c * ((encA a).length + 1) ^ d) ^ k) :=
      Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (by omega) k))
    omega
  have hA_eq : A = f ⁻¹' B := Set.ext hred
  rw [hA_eq]
  refine DTIME_two_pow_two_pow_subset_TwoEXP
    (h := fun n => c * (n + 1) ^ d + (c * (n + 1) ^ d) ^ k + 1)
    (by fun_prop) (DTIME_mono (fun n => ?_) hpre)
  set P := c * (n + 1) ^ d
  set Q := P + P ^ k
  have h1 : P ≤ 2 ^ (2 ^ Q) :=
    (Nat.le_add_right P (P ^ k)).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have h2 : 2 ^ (2 ^ P ^ k) ≤ 2 ^ (2 ^ Q) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  have h3 : 2 ^ Q + 2 ^ Q = 2 ^ (Q + 1) := by rw [← two_mul, pow_succ']
  have h4 : 2 ^ (2 ^ Q) + 2 ^ (2 ^ Q) ≤ 2 ^ (2 ^ (Q + 1)) := by
    rw [← two_mul, ← pow_succ']
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [pow_succ']
    have := Nat.one_le_two_pow (n := Q)
    omega
  exact (Nat.add_le_add h1 h2).trans h4

/-! ### Double-Exponential Padding into `TwoEXP` -/

/-- Padding a problem by `2 ^ (2 ^ L b)` in unary for a poly-time unary exponent `L` puts it in
`TwoEXP`. -/
theorem setOf_mem_TwoEXP_of_computableInPolyTime_doublePad {β : Type} {encB : β ↪ List Bool}
    {Ψ : β × ℕ → Bool} (hΨ : ComputableInPolyTime Ψ (encPair encB encUnary) encBool)
    {L : β → ℕ} (hL : ComputableInPolyTime L encB encUnary) :
    {b | Ψ (b, 2 ^ (2 ^ L b)) = true} ∈ TwoEXP encB := by
  obtain ⟨T_L, S_L, hTL, hSL, hLO⟩ := hL.exists_computableInO
  obtain ⟨T_Ψ, S_Ψ, hTΨ, hSΨ, hΨO⟩ := hΨ.exists_computableInO
  obtain ⟨cL, dL, hLle⟩ := hL.polyBounded.exists_le
  obtain ⟨c1, d1, hT1⟩ := hTL.exists_le
  obtain ⟨c1', d1', hS1⟩ := hSL.exists_le
  obtain ⟨c2, d2, hT2⟩ := hTΨ.exists_le
  obtain ⟨c2', d2', hS2⟩ := hSΨ.exists_le
  have h1 := ComputableInO.unary_two_pow.comp hLO
  have h2 := ComputableInO.unary_two_pow.comp h1
  have hpad := (ComputableInO.of_eq (f := fun b : β => b) (encMid := encB) fun _ => rfl).prod h2
  have hcomp := hΨO.comp hpad
  set D := max (max d1 d1') (max d2 d2') + 2
  set C := (c1 + c1' + c2 + c2' + 10) * 16 ^ D
  have hbound : ∀ b : β,
      (encB b).length +
          (T_L b + (L b + 1) * 2 ^ L b + (2 ^ L b + 1) * 2 ^ (2 ^ L b)) +
          T_Ψ (b, 2 ^ (2 ^ L b)) ≤
        C * (2 ^ (D * 2 ^ L b) * ((encB b).length + 1) ^ D) ∧
      (encB b).length + (S_L b + 2 ^ L b + 2 ^ (2 ^ L b)) +
          S_Ψ (b, 2 ^ (2 ^ L b)) ≤
        C * (2 ^ (D * 2 ^ L b) * ((encB b).length + 1) ^ D) := by
    intro b
    set n := (encB b).length
    set E := 2 ^ L b
    set M := 2 ^ E
    set P := M * (n + 1)
    have hE1 : 1 ≤ E := Nat.one_le_two_pow
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    have hP1 : 1 ≤ P := Nat.mul_pos hM1 (Nat.succ_pos n)
    have hPD_eq : 2 ^ (D * E) * (n + 1) ^ D = P ^ D := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E D]
    rw [hPD_eq]
    have h1P : n + 1 ≤ P := Nat.le_mul_of_pos_left _ hM1
    have hMP : M ≤ P := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    have hEP : E + 1 ≤ 2 * M := by
      have := Nat.lt_two_pow_self (n := E); omega
    have hLP : L b + 1 ≤ E := Nat.lt_two_pow_self
    have hT1_le : T_L b ≤ c1 * P ^ D :=
      (hT1 b).trans (Nat.mul_le_mul_left c1
        ((Nat.pow_le_pow_left h1P d1).trans (Nat.pow_le_pow_right hP1 (by omega))))
    have hS1_le : S_L b ≤ c1' * P ^ D :=
      (hS1 b).trans (Nat.mul_le_mul_left c1'
        ((Nat.pow_le_pow_left h1P d1').trans (Nat.pow_le_pow_right hP1 (by omega))))
    have hlen_pair : (encPair encB encUnary (b, M)).length + 1 ≤ 4 * P := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
    have h4PD : (4 * P) ^ D ≤ 16 ^ D * P ^ D := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) D)
    have hT2_le : T_Ψ (b, M) ≤ c2 * 16 ^ D * P ^ D := by
      calc T_Ψ (b, M) ≤ c2 * ((encPair encB encUnary (b, M)).length + 1) ^ d2 := hT2 _
        _ ≤ c2 * (4 * P) ^ d2 := Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left hlen_pair d2)
        _ ≤ c2 * (4 * P) ^ D :=
            Nat.mul_le_mul_left c2 (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ c2 * (16 ^ D * P ^ D) := Nat.mul_le_mul_left c2 h4PD
        _ = c2 * 16 ^ D * P ^ D := by ring
    have hS2_le : S_Ψ (b, M) ≤ c2' * 16 ^ D * P ^ D := by
      calc S_Ψ (b, M) ≤ c2' * ((encPair encB encUnary (b, M)).length + 1) ^ d2' := hS2 _
        _ ≤ c2' * (4 * P) ^ d2' := Nat.mul_le_mul_left c2' (Nat.pow_le_pow_left hlen_pair d2')
        _ ≤ c2' * (4 * P) ^ D :=
            Nat.mul_le_mul_left c2' (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ c2' * (16 ^ D * P ^ D) := Nat.mul_le_mul_left c2' h4PD
        _ = c2' * 16 ^ D * P ^ D := by ring
    have hPP : P * P ≤ P ^ D := pow_two P ▸ Nat.pow_le_pow_right hP1 (by omega)
    have hmid1 : (L b + 1) * E ≤ 4 * P ^ D := by
      have hEE : E * E ≤ 4 * (M * M) := by
        have hEM : E ≤ M := Nat.lt_two_pow_self.le
        nlinarith
      have hMM : M * M ≤ P * P := Nat.mul_le_mul hMP hMP
      nlinarith
    have hmid2 : (E + 1) * M ≤ 2 * P ^ D := by
      have hMM : M * M ≤ P * P := Nat.mul_le_mul hMP hMP
      nlinarith
    have h16 : 1 ≤ 16 ^ D := Nat.one_le_pow D 16 (by norm_num)
    have hPD1 : P ≤ P ^ D := Nat.le_self_pow (by omega) P
    constructor
    · have hn_le : n ≤ P ^ D := by omega
      have hsum : n + (T_L b + (L b + 1) * E + (E + 1) * M) + T_Ψ (b, M) ≤
          ((c1 + 7) + c2 * 16 ^ D) * P ^ D := by
        calc n + (T_L b + (L b + 1) * E + (E + 1) * M) + T_Ψ (b, M)
            ≤ 1 * P ^ D + (c1 * P ^ D + 4 * P ^ D + 2 * P ^ D) + c2 * 16 ^ D * P ^ D := by
              omega
          _ = ((c1 + 7) + c2 * 16 ^ D) * P ^ D := by ring
      have hC_ge : (c1 + 7) + c2 * 16 ^ D ≤ C := by
        dsimp only [C]
        calc (c1 + 7) + c2 * 16 ^ D
            ≤ (c1 + 7) * 16 ^ D + c2 * 16 ^ D :=
              Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h16) _
          _ = (c1 + c2 + 7) * 16 ^ D := by ring
          _ ≤ (c1 + c1' + c2 + c2' + 10) * 16 ^ D :=
              Nat.mul_le_mul_right _ (by omega)
      exact hsum.trans (Nat.mul_le_mul_right _ hC_ge)
    · have hm1 : n ≤ P ^ D := by omega
      have hm2 : E ≤ P ^ D := by
        have : E ≤ M := Nat.lt_two_pow_self.le; omega
      have hm3 : M ≤ P ^ D := by omega
      have hsum : n + (S_L b + E + M) + S_Ψ (b, M) ≤
          ((c1' + 3) + c2' * 16 ^ D) * P ^ D := by
        calc n + (S_L b + E + M) + S_Ψ (b, M)
            ≤ 1 * P ^ D + (c1' * P ^ D + 1 * P ^ D + 1 * P ^ D) + c2' * 16 ^ D * P ^ D := by
              omega
          _ = ((c1' + 3) + c2' * 16 ^ D) * P ^ D := by ring
      have hC_ge : (c1' + 3) + c2' * 16 ^ D ≤ C := by
        dsimp only [C]
        calc (c1' + 3) + c2' * 16 ^ D
            ≤ (c1' + 3) * 16 ^ D + c2' * 16 ^ D :=
              Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h16) _
          _ = (c1' + c2' + 3) * 16 ^ D := by ring
          _ ≤ (c1 + c1' + c2 + c2' + 10) * 16 ^ D :=
              Nat.mul_le_mul_right _ (by omega)
      exact hsum.trans (Nat.mul_le_mul_right _ hC_ge)
  have hcomp' : ComputableInO (fun b => Ψ (b, 2 ^ (2 ^ L b))) encB encBool
      (fun b => C * (2 ^ (D * 2 ^ L b) * ((encB b).length + 1) ^ D))
      (fun b => C * (2 ^ (D * 2 ^ L b) * ((encB b).length + 1) ^ D)) :=
    hcomp.mono_le (fun b => by
      simpa only [Function.comp_apply] using (hbound b).1)
      (fun b => by
      simpa only [Function.comp_apply] using (hbound b).2)
  refine DTIME_two_pow_two_pow_subset_TwoEXP
    (h := fun n => C + D * (n + 1) + (cL * (n + 1) ^ dL) + 1) (by fun_prop)
    (setOf_mem_DTIME_of_computableInO hcomp' fun b => ?_)
  set n := (encB b).length
  have hL_le : L b ≤ cL * (n + 1) ^ dL := hLle b
  set K := C + D * (n + 1) + cL * (n + 1) ^ dL
  have hpowD : (n + 1) ^ D ≤ 2 ^ (D * (n + 1)) := by
    rw [Nat.mul_comm D (n + 1), Nat.pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le D
  have h1_le : C * (2 ^ (D * 2 ^ L b) * (n + 1) ^ D) ≤
      2 ^ C * (2 ^ (D * 2 ^ L b) * 2 ^ (D * (n + 1))) :=
    Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_left _ hpowD)
  have h2_eq : 2 ^ C * (2 ^ (D * 2 ^ L b) * 2 ^ (D * (n + 1))) =
      2 ^ (C + D * 2 ^ L b + D * (n + 1)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf
  refine h1_le.trans (h2_eq.le.trans (Nat.pow_le_pow_right (by norm_num) ?_))
  have hD_le : D ≤ 2 ^ (C + D * (n + 1)) := by
    have : D ≤ C + D * (n + 1) := by nlinarith
    exact this.trans Nat.lt_two_pow_self.le
  have hA : C + D * (n + 1) ≤ 2 ^ K :=
    (Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le
  have hB : D * 2 ^ L b ≤ 2 ^ K := by
    calc D * 2 ^ L b ≤ 2 ^ (C + D * (n + 1)) * 2 ^ (cL * (n + 1) ^ dL) :=
          Nat.mul_le_mul hD_le (Nat.pow_le_pow_right (by norm_num) hL_le)
      _ = 2 ^ K := by rw [← Nat.pow_add]
  have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ', two_mul]
  omega

/-! ### `TwoEXP = AEXPSPACE` -/

private theorem spaceConstructible_two_pow_succ_pow (k : ℕ) :
    SpaceConstructible fun n => 2 ^ ((n + 1) ^ k) := by
  rcases k with _ | k
  · simpa using spaceConstructible_const 2
  · have hpoly : ComputableInPolyTime (fun x : List Bool => (x.length + 1) ^ (k + 1))
        encBits encUnary := by fun_prop
    obtain ⟨T, S, hT, hS, hO⟩ := hpoly.exists_computableInO
    have hbin := ((ComputableInDegree.two_pow_length encUnary).inO_one.comp hO).of_enc_eq
      (encC := encNat) (g := fun x : List Bool => 2 ^ ((x.length + 1) ^ (k + 1))) fun x => by
        simp only [Function.comp_apply, encUnary_apply, List.length_replicate]
    obtain ⟨cS, dS, hSle⟩ := hS.exists_le
    have hev := Cslib.PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => cS * (n + 1) ^ dS + (n + 1) ^ (k + 1)) (by fun_prop)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    set C := cS * (N + 1) ^ dS + (N + 1) ^ (k + 1) + 1
    refine SpaceConstructible.of_computableInO C hbin fun x => ?_
    simp only [encUnary_apply, List.length_replicate]
    have hSn : S x ≤ cS * (x.length + 1) ^ dS := by simpa only [encBits_apply] using hSle x
    by_cases hn : N ≤ x.length
    · have hlt := hN x.length hn
      have hpow : 2 ^ x.length ≤ 2 ^ ((x.length + 1) ^ (k + 1)) :=
        Nat.pow_le_pow_right (by norm_num)
          (le_trans (Nat.le_succ x.length)
            (Nat.le_self_pow (Nat.succ_ne_zero k) (x.length + 1)))
      have : 2 ^ x.length ≤ C * 2 ^ ((x.length + 1) ^ (k + 1)) :=
        hpow.trans (Nat.le_mul_of_pos_left _ (by omega))
      omega
    · have hle1 : cS * (x.length + 1) ^ dS ≤ cS * (N + 1) ^ dS :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) dS)
      have hle2 : (x.length + 1) ^ (k + 1) ≤ (N + 1) ^ (k + 1) :=
        Nat.pow_le_pow_left (by omega) (k + 1)
      omega

/-- **Chandra–Kozen–Stockmeyer equivalence `2EXP = AEXPSPACE`**. -/
theorem TwoEXP_eq_AEXPSPACE {α : Type} {enc : α ↪ List Bool} :
    TwoEXP enc = AEXPSPACE enc := by
  ext A
  constructor
  · intro hA
    obtain ⟨k, hk⟩ := mem_TwoEXP_iff.mp hA
    have hk' : A ∈ DTIME enc fun n => 2 ^ (1 * 2 ^ ((n + 1) ^ (k + 1))) := by
      refine DTIME_mono (fun n => ?_) hk
      simp only [one_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
        ((Nat.pow_le_pow_left (Nat.le_succ n) k).trans
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k))))
    have hlog : ∀ n, Nat.log2 n ≤ 2 ^ ((n + 1) ^ (k + 1)) := fun n =>
      (Nat.log2_le_self n).trans <|
        (Nat.le_succ n).trans <|
          (Nat.le_self_pow (Nat.succ_ne_zero k) (n + 1)).trans Nat.lt_two_pow_self.le
    have hasp : A ∈ ASPACE enc fun n => 2 ^ ((n + 1) ^ (k + 1)) :=
      DTIME_two_pow_mul_subset_ASPACE_of_spaceConstructible
        (spaceConstructible_two_pow_succ_pow (k + 1)) hlog 1 hk'
    refine mem_AEXPSPACE_iff.mpr ⟨k + 2, ASPACE_mono_of_eventually_le ?_ hasp⟩
    filter_upwards [eventually_ge_atTop (2 ^ (k + 1))] with n hn
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_two_pow) hn
    have h2 : n + 1 ≤ 2 * n := by omega
    calc (n + 1) ^ (k + 1) ≤ (2 * n) ^ (k + 1) := Nat.pow_le_pow_left h2 (k + 1)
      _ = 2 ^ (k + 1) * n ^ (k + 1) := Nat.mul_pow 2 n (k + 1)
      _ ≤ n * n ^ (k + 1) := Nat.mul_le_mul_right _ hn
      _ = n ^ (k + 2) := by rw [← pow_succ']
  · intro hA
    obtain ⟨k, hk⟩ := mem_AEXPSPACE_iff.mp hA
    have hk' : A ∈ ASPACE enc fun n => 2 ^ ((n + 1) ^ (k + 1)) :=
      ASPACE_mono (fun n => Nat.pow_le_pow_right (by norm_num)
        ((Nat.pow_le_pow_left (Nat.le_succ n) k).trans
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)))) hk
    have hlog : ∀ n, Nat.log2 n ≤ 2 ^ ((n + 1) ^ (k + 1)) := fun n =>
      (Nat.log2_le_self n).trans <|
        (Nat.le_succ n).trans <|
          (Nat.le_self_pow (Nat.succ_ne_zero k) (n + 1)).trans Nat.lt_two_pow_self.le
    obtain ⟨c, hc⟩ := exists_mem_DTIME_of_mem_ASPACE_of_log2_le hlog hk'
    refine DTIME_two_pow_two_pow_subset_TwoEXP (h := fun n => c + (n + 1) ^ (k + 1))
      (by fun_prop) (DTIME_mono (fun n => ?_) hc)
    refine Nat.pow_le_pow_right (by norm_num) ?_
    calc c * 2 ^ ((n + 1) ^ (k + 1)) ≤ 2 ^ c * 2 ^ ((n + 1) ^ (k + 1)) :=
          Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (c + (n + 1) ^ (k + 1)) := (Nat.pow_add 2 c _).symm

/-! ### Unconditional Separation `TwoEXP ⊈ EXPPoly` -/

/-- Capped exponentiation `min (cap + 1) (base ^ exp)` via bounded fold in unary. -/
@[expose]
def powCapped (cap base exp : ℕ) : ℕ :=
  (List.range exp).foldl (fun acc _ => min (cap + 1) (acc * base)) (min (cap + 1) 1)

private theorem foldl_powCapped (cap base : ℕ) (l : List ℕ) (init : ℕ) (hinit : init ≤ cap + 1) :
    l.foldl (fun acc _ => min (cap + 1) (acc * base)) init =
      min (cap + 1) (init * base ^ l.length) := by
  induction l generalizing init with
  | nil => simp [Nat.min_eq_right hinit]
  | cons _ t ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ', ← Nat.mul_assoc]
    rw [ih _ (Nat.min_le_left _ _)]
    by_cases h : init * base ≤ cap + 1
    · rw [Nat.min_eq_right h]
    · rw [Nat.min_eq_left (le_of_not_ge h)]
      rcases Nat.eq_zero_or_pos (base ^ t.length) with h0 | hpos
      · exfalso
        have : base = 0 := by
          rcases Nat.eq_zero_or_pos base with rfl | hb
          · rfl
          · exact absurd h0 (Nat.ne_of_gt (Nat.pow_pos hb))
        subst this
        simp at h
      · have h1 : cap + 1 ≤ (cap + 1) * base ^ t.length := Nat.le_mul_of_pos_right _ hpos
        have h2 : cap + 1 ≤ init * base * base ^ t.length :=
          le_trans (le_of_not_ge h) (Nat.le_mul_of_pos_right _ hpos)
        rw [Nat.min_eq_left h1, Nat.min_eq_left h2]

theorem powCapped_eq (cap base exp : ℕ) :
    powCapped cap base exp = min (cap + 1) (base ^ exp) := by
  unfold powCapped
  rw [foldl_powCapped _ _ _ _ (Nat.min_le_left _ _), List.length_range]
  have hcap : 1 ≤ cap + 1 := Nat.succ_pos cap
  rw [Nat.min_eq_right hcap, one_mul]

theorem powCapped_le_cap_iff (cap base exp : ℕ) :
    powCapped cap base exp ≤ cap ↔ base ^ exp ≤ cap := by
  rw [powCapped_eq]
  omega

theorem powCapped_eq_of_le (cap base exp : ℕ) (h : base ^ exp ≤ cap) :
    powCapped cap base exp = base ^ exp := by
  rw [powCapped_eq]
  omega

theorem computableInPolyTime_powCapped :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => powCapped p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => min (q.1.1.1.1 + 1) (q.1.2 * q.1.1.1.2))
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
      encUnary := by
    have hcap : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1 + 1)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encUnary := by fun_prop
    have hmul : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.2 * q.1.1.1.2)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encUnary := by fun_prop
    exact ComputableInPolyTime.unary_min.comp (hcap.prod hmul)
  have hinit : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min (p.1.1 + 1) 1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((by fun_prop : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1 + 1) _ encUnary).prod
        (ComputableInPolyTime.const 1))
  refine ComputableInPolyTime.foldlWith
    (encP := encPair (encPair encUnary encUnary) encUnary)
    (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (par := id) (list := fun p => List.range p.2) (init := fun p => min (p.1.1 + 1) 1)
    (step := fun p acc _ => min (p.1.1 + 1) (acc * p.1.2))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (by fun_prop))
    hinit hstep
    (B := fun p => (encPair (encPair encUnary encUnary) encUnary p).length)
    .self
    fun p j _ => ?_
  simp only [id]
  rw [foldl_powCapped _ _ _ _ (Nat.min_le_left _ _)]
  simp only [encUnary_apply, List.length_replicate, length_encPair]
  have hle : min (p.1.1 + 1) (min (p.1.1 + 1) 1 * p.1.2 ^ ((List.range p.2).take j).length) ≤
      p.1.1 + 1 := Nat.min_le_left _ _
  omega

/-- Recover a variable-length advice string of length `≤ L` from its fixed-length (`L + 1`)
sentinel encoding `a ++ [true] ++ replicate (L - a.length) false`. -/
@[expose]
def unpadAdv (w : List Bool) : List Bool :=
  w.take (((List.range w.length).reverse.find? fun i => w.getD i false).getD 0)

theorem unpadAdv_pad (a : List Bool) (L : ℕ) (h : a.length ≤ L) :
    unpadAdv (a ++ true :: List.replicate (L - a.length) false) = a := by
  set w := a ++ true :: List.replicate (L - a.length) false
  have hlen : w.length = L + 1 := by simp [w]; omega
  have hget : ∀ i, i < w.length → w.getD i false =
      if i < a.length then a.getD i false else decide (i = a.length) := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    by_cases hlt : i < a.length
    · simp only [hlt, ↓reduceIte, w, List.getElem_append_left hlt,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [hlt, ↓reduceIte, w, List.getElem_append_right (Nat.le_of_not_lt hlt)]
      by_cases heq : i = a.length
      · subst heq; simp
      · have hpos : 0 < i - a.length := by omega
        obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
        simp only [hm, List.getElem_cons_succ, List.getElem_replicate, heq, decide_false]
  have hfind : ((List.range w.length).reverse.find? fun i => w.getD i false) = some a.length := by
    rw [List.find?_eq_some_iff_getElem]
    have ha_lt : a.length < w.length := by omega
    refine ⟨?_, w.length - 1 - a.length, ?_, ?_, ?_⟩
    · rw [hget a.length ha_lt]; simp
    · simp only [List.length_reverse, List.length_range]; omega
    · simp only [List.getElem_reverse, List.length_range, List.getElem_range]; omega
    · intro j hj
      simp only [List.getElem_reverse, List.length_range, List.getElem_range,
        Bool.not_eq_true']
      have hgt : a.length < w.length - 1 - j := by omega
      have hlt' : w.length - 1 - j < w.length := by omega
      rw [hget _ hlt']
      simp [Nat.not_lt.mpr (le_of_lt hgt), Nat.ne_of_gt hgt]
  simp only [unpadAdv, hfind, Option.getD_some, w, List.take_left']

private theorem computableInPolyTime_unpadAdv :
    ComputableInPolyTime unpadAdv encBits encBits := by
  unfold unpadAdv
  have hidx : ComputableInPolyTime
      (fun w : List Bool => ((List.range w.length).reverse.find? fun i => w.getD i false).getD 0)
      encBits encUnary := by
    have hlist : ComputableInPolyTime (fun w : List Bool => (List.range w.length).reverse)
        encBits (encList encUnary) :=
      ComputableInPolyTime.listReverseWithInput
        (ComputableInPolyTime.range.comp ComputableInPolyTime.length_bits)
    have hget : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.getD q.2 false)
        (encPair encBits encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
    have hfind := ComputableInPolyTime.findWithInput (test := fun w i => w.getD i false) hlist hget
    exact (ComputableInPolyTime.optionGetD encUnary).comp
      (hfind.prod (ComputableInPolyTime.const 0))
  exact ComputableInPolyTime.bitsTakeWithInput (by fun_prop) hidx

/-- The padded diagonalization evaluator `diagEval (x, P)` used to separate `TwoEXP` from
`EXPPoly`. On `(x, 2 ^ (2 ^ x.length))`, the length `n = x.length` encodes `(d_code, k, pad)` via
`Nat.unpair`, where `d_code` encodes a machine description `d` and `k` bounds both the advice
length (`≤ n ^ k`) and the exponential time exponent. When the guard holds, `diagEval` finds the
first `M`-bit truth table (`M = n ^ k + 2`) that disagrees with `(d, a)` on `binaryWord n 0 .. M-1`
for every advice string `a` of length `≤ n ^ k`, and returns its `x`-th bit. -/
@[expose]
noncomputable def diagEval (p : List Bool × ℕ) : Bool :=
  let x := p.1
  let P := p.2
  let n := x.length
  let u := n.unpair
  let dCode := u.1
  let k := u.2.unpair.1
  let dLen := dCode.unpair.1
  let dVal := dCode.unpair.2
  let d := decodeDesc (binaryWord dLen dVal)
  let lAdv := powCapped P n k
  let M := lAdv + 2
  let twoN := powCapped P 2 n
  let twoM := powCapped P 2 M
  let mMax := 2 * lAdv + 1 + n
  let expT := powCapped P mMax k
  let tStep := powCapped P 2 expT
  let guard : Bool :=
    decide (1 ≤ k ∧ lAdv ≤ P ∧ M ≤ twoN ∧ twoN ≤ P ∧
      twoM ≤ P ∧ twoM * (2 * M + 1) ≤ P ∧ expT ≤ P ∧ tStep ≤ P)
  let mEff := if guard then M else 0
  let lEff := if guard then lAdv + 1 else 0
  let tEff := if guard then tStep else 0
  let allTT := enumList mEff
  let allAdv := enumList lEff
  let chosenTT : List Bool :=
    (allTT.find? fun tt =>
      !(allAdv.any fun rawA =>
        let a := unpadAdv rawA
        (List.range mEff).all fun i =>
          tt.getD i false ==
            decide (universal (d, (encPair encBits encBits (a, binaryWord n i)).map eBit, tEff) =
              ([eBit true], true)))).getD []
  let idx := boundedBinaryValue mEff x
  if guard then
    if idx < mEff && binaryWord n idx == x then chosenTT.getD idx false else false
  else false

/-- The diagonal language in `TwoEXP encBits \ EXPPoly`. -/
@[expose]
def diagTwoEXPLang : Set (List Bool) :=
  { x | diagEval (x, 2 ^ (2 ^ x.length)) = true }

private def diagGuard (p : List Bool × ℕ) : Bool :=
  let n := p.1.length
  let k := n.unpair.2.unpair.1
  let lAdv := powCapped p.2 n k
  let M := lAdv + 2
  let twoN := powCapped p.2 2 n
  let twoM := powCapped p.2 2 M
  let mMax := 2 * lAdv + 1 + n
  let expT := powCapped p.2 mMax k
  let tStep := powCapped p.2 2 expT
  decide (1 ≤ k ∧ lAdv ≤ p.2 ∧ M ≤ twoN ∧ twoN ≤ p.2 ∧
    twoM ≤ p.2 ∧ twoM * (2 * M + 1) ≤ p.2 ∧ expT ≤ p.2 ∧ tStep ≤ p.2)

private def diagMEff (p : List Bool × ℕ) : ℕ :=
  if diagGuard p then powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1 + 2 else 0

private def diagLEff (p : List Bool × ℕ) : ℕ :=
  if diagGuard p then powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1 + 1 else 0

private def diagTEff (p : List Bool × ℕ) : ℕ :=
  if diagGuard p then
    powCapped p.2 2
      (powCapped p.2
        (2 * powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1 + 1 + p.1.length)
        p.1.length.unpair.2.unpair.1)
  else 0

private noncomputable def diagSim (p : List Bool × ℕ) (rawA : List Bool) (i : ℕ) : Bool :=
  decide (universal
    (decodeDesc (binaryWord p.1.length.unpair.1.unpair.1 p.1.length.unpair.1.unpair.2),
      (encPair encBits encBits (unpadAdv rawA, binaryWord p.1.length i)).map eBit,
      diagTEff p) = ([eBit true], true))

private theorem diagParams_poly :
    ComputableInPolyTime diagGuard (encPair encBits encUnary) encBool ∧
    ComputableInPolyTime diagMEff (encPair encBits encUnary) encUnary ∧
    ComputableInPolyTime diagLEff (encPair encBits encUnary) encUnary ∧
    ComputableInPolyTime diagTEff (encPair encBits encUnary) encUnary := by
  have hP : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
      (encPair encBits encUnary) encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length)
      (encPair encBits encUnary) encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length.unpair.2.unpair.1)
      (encPair encBits encUnary) encUnary := by fun_prop
  have hlAdv : ComputableInPolyTime
      (fun p : List Bool × ℕ => powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1)
      (encPair encBits encUnary) encUnary :=
    computableInPolyTime_powCapped.comp ((hP.prod hn).prod hk)
  have hM : ComputableInPolyTime
      (fun p : List Bool × ℕ => powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1 + 2)
      (encPair encBits encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hlAdv (ComputableInPolyTime.const 2)
  have htwoN : ComputableInPolyTime
      (fun p : List Bool × ℕ => powCapped p.2 2 p.1.length)
      (encPair encBits encUnary) encUnary :=
    computableInPolyTime_powCapped.comp ((hP.prod (ComputableInPolyTime.const 2)).prod hn)
  have htwoM : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        powCapped p.2 2 (powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1 + 2))
      (encPair encBits encUnary) encUnary :=
    computableInPolyTime_powCapped.comp ((hP.prod (ComputableInPolyTime.const 2)).prod hM)
  have hmMax : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        2 * powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1 + 1 + p.1.length)
      (encPair encBits encUnary) encUnary := by
    have h1 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hlAdv
    have h2 := ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.unary_add' h2 hn
  have hexpT : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        powCapped p.2
          (2 * powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1 + 1 + p.1.length)
          p.1.length.unpair.2.unpair.1)
      (encPair encBits encUnary) encUnary :=
    computableInPolyTime_powCapped.comp ((hP.prod hmMax).prod hk)
  have htStep : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        powCapped p.2 2
          (powCapped p.2
            (2 * powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1 + 1 + p.1.length)
            p.1.length.unpair.2.unpair.1))
      (encPair encBits encUnary) encUnary :=
    computableInPolyTime_powCapped.comp ((hP.prod (ComputableInPolyTime.const 2)).prod hexpT)
  have hguard : ComputableInPolyTime diagGuard (encPair encBits encUnary) encBool := by
    have h2M1 : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          2 * (powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1 + 2) + 1)
        (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hM)
        (ComputableInPolyTime.const 1)
    have hprod := ComputableInPolyTime.unary_mul' htwoM h2M1
    have hc1 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hk
    have hc2 := ComputableInPolyTime.unary_le' hlAdv hP
    have hc3 := ComputableInPolyTime.unary_le' hM htwoN
    have hc4 := ComputableInPolyTime.unary_le' htwoN hP
    have hc5 := ComputableInPolyTime.unary_le' htwoM hP
    have hc6 := ComputableInPolyTime.unary_le' hprod hP
    have hc7 := ComputableInPolyTime.unary_le' hexpT hP
    have hc8 := ComputableInPolyTime.unary_le' htStep hP
    have hall :=
      ComputableInPolyTime.bool_and' hc1
        (ComputableInPolyTime.bool_and' hc2
          (ComputableInPolyTime.bool_and' hc3
            (ComputableInPolyTime.bool_and' hc4
              (ComputableInPolyTime.bool_and' hc5
                (ComputableInPolyTime.bool_and' hc6
                  (ComputableInPolyTime.bool_and' hc7 hc8))))))
    exact hall.of_enc_eq fun p => congrArg encBool (by simp [diagGuard])
  refine ⟨hguard, hguard.ite' hM (ComputableInPolyTime.const 0),
    hguard.ite' (ComputableInPolyTime.unary_add' hlAdv (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 0),
    hguard.ite' htStep (ComputableInPolyTime.const 0)⟩

private theorem diagEnums_poly :
    ComputableInPolyTime (fun p => enumList (diagMEff p))
      (encPair encBits encUnary) (encList encBits) ∧
    ComputableInPolyTime (fun p => enumList (diagLEff p))
      (encPair encBits encUnary) (encList encBits) := by
  obtain ⟨_, hmEff, hlEff, _⟩ := diagParams_poly
  constructor
  · refine ComputableInPolyTime.bitsEnumList hmEff (size := fun len => len + 1) (by fun_prop)
      fun p => ?_
    simp only [diagMEff, length_encPair, encUnary_apply, List.length_replicate]
    split_ifs with hg
    · simp only [diagGuard, decide_eq_true_eq] at hg
      have h2m : 2 ^ (powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1 + 2) ≤ p.2 :=
        (powCapped_le_cap_iff _ _ _).mp hg.2.2.2.2.1
      have h2meq := powCapped_eq_of_le _ _ _ h2m
      rw [h2meq] at hg
      omega
    · omega
  · refine ComputableInPolyTime.bitsEnumList hlEff (size := fun len => len + 1) (by fun_prop)
      fun p => ?_
    simp only [diagLEff, length_encPair, encUnary_apply, List.length_replicate]
    split_ifs with hg
    · simp only [diagGuard, decide_eq_true_eq] at hg
      set L := powCapped p.2 p.1.length p.1.length.unpair.2.unpair.1
      have h2m : 2 ^ (L + 2) ≤ p.2 := (powCapped_le_cap_iff _ _ _).mp hg.2.2.2.2.1
      have h2meq := powCapped_eq_of_le _ _ _ h2m
      rw [h2meq] at hg
      have hle1 : 2 ^ (L + 1) ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle2 : 2 * (L + 1) + 1 ≤ 2 * (L + 2) + 1 := by omega
      have hmul := Nat.mul_le_mul hle1 hle2
      omega
    · omega

private noncomputable def diagInner (q : (((List Bool × ℕ) × List Bool) × List Bool) × ℕ) : Bool :=
  q.1.1.2.getD q.2 false == diagSim q.1.1.1 q.1.2 q.2

private theorem diagInner_poly :
    ComputableInPolyTime diagInner
      (encPair (encPair (encPair (encPair encBits encUnary) encBits) encBits) encUnary)
      encBool := by
  obtain ⟨_, _, _, htEff⟩ := diagParams_poly
  have hn : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length)
      (encPair encBits encUnary) encUnary := by fun_prop
  have hd : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        decodeDesc (binaryWord p.1.length.unpair.1.unpair.1 p.1.length.unpair.1.unpair.2))
      (encPair encBits encUnary) eDesc := by
    have hbw : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          binaryWord p.1.length.unpair.1.unpair.1 p.1.length.unpair.1.unpair.2)
        (encPair encBits encUnary) encBits :=
      binaryWord_polyTime (by fun_prop)
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
    exact computableInPolyTime_decodeDesc.comp hbw
  let eP := encPair encBits encUnary
  let eQ1 := encPair eP encBits
  let eQ2 := encPair eQ1 encBits
  let eQ := encPair eQ2 encUnary
  have hp : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List Bool) × List Bool) × ℕ => q.1.1.1) eQ eP :=
    (ComputableInPolyTime.fst eP encBits).comp
      ((ComputableInPolyTime.fst eQ1 encBits).comp (ComputableInPolyTime.fst eQ2 encUnary))
  have htt : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List Bool) × List Bool) × ℕ => q.1.1.2) eQ encBits :=
    (ComputableInPolyTime.snd eP encBits).comp
      ((ComputableInPolyTime.fst eQ1 encBits).comp (ComputableInPolyTime.fst eQ2 encUnary))
  have hraw : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List Bool) × List Bool) × ℕ => q.1.2) eQ encBits :=
    (ComputableInPolyTime.snd eQ1 encBits).comp (ComputableInPolyTime.fst eQ2 encUnary)
  have hi : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List Bool) × List Bool) × ℕ => q.2) eQ encUnary :=
    ComputableInPolyTime.snd eQ2 encUnary
  have hbit := ComputableInPolyTime.bitsGetDWithInput htt hi false
  have hbw : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List Bool) × List Bool) × ℕ =>
        binaryWord q.1.1.1.1.length q.2) eQ encBits :=
    binaryWord_polyTime (hn.comp hp) (ComputableInPolyTime.unary_to_binary.comp hi)
  have hpair : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List Bool) × List Bool) × ℕ =>
        encPair encBits encBits (unpadAdv q.1.2, binaryWord q.1.1.1.1.length q.2)) eQ encBits := by
    have ha := computableInPolyTime_unpadAdv.comp hraw
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp ha) hbw
  have hsim : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List Bool) × List Bool) × ℕ =>
        universal
          (decodeDesc (binaryWord q.1.1.1.1.length.unpair.1.unpair.1
              q.1.1.1.1.length.unpair.1.unpair.2),
            (encPair encBits encBits
              (unpadAdv q.1.2, binaryWord q.1.1.1.1.length q.2)).map eBit,
            diagTEff q.1.1.1)) eQ eOut :=
    computableInPolyTime_universal.comp
      ((hd.comp hp).prod ((computableInPolyTime_map_eBit.comp hpair).prod (htEff.comp hp)))
  have hacc : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List Bool) × List Bool) × ℕ => diagSim q.1.1.1 q.1.2 q.2)
      eQ encBool :=
    (ComputableInPolyTime.beq hsim (ComputableInPolyTime.const ([eBit true], true))).of_enc_eq
      fun q => congrArg encBool (by simp only [diagSim]; rw [Bool.eq_iff_iff]; simp)
  exact ComputableInPolyTime.beq hbit hacc

private noncomputable def diagAllMatch (q : ((List Bool × ℕ) × List Bool) × List Bool) : Bool :=
  (List.range (diagMEff q.1.1)).all fun i => diagInner (q, i)

private theorem diagAllMatch_poly :
    ComputableInPolyTime diagAllMatch
      (encPair (encPair (encPair encBits encUnary) encBits) encBits) encBool := by
  obtain ⟨_, hmEff, _, _⟩ := diagParams_poly
  let eP := encPair encBits encUnary
  let eQ1 := encPair eP encBits
  have hrange : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List Bool) × List Bool => List.range (diagMEff q.1.1))
      (encPair eQ1 encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (hmEff.comp ((ComputableInPolyTime.fst eP encBits).comp
        (ComputableInPolyTime.fst eQ1 encBits)))
  exact ComputableInPolyTime.allWith (test := diagInner)
    diagInner_poly ComputableInPolyTime.id' hrange

private noncomputable def diagNotAnyAdv (q : (List Bool × ℕ) × List Bool) : Bool :=
  !(enumList (diagLEff q.1)).any fun rawA => diagAllMatch (q, rawA)

private theorem diagNotAnyAdv_poly :
    ComputableInPolyTime diagNotAnyAdv
      (encPair (encPair encBits encUnary) encBits) encBool := by
  obtain ⟨_, hallAdv⟩ := diagEnums_poly
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.anyWith (test := diagAllMatch)
      diagAllMatch_poly ComputableInPolyTime.id'
      (hallAdv.comp (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)))

private noncomputable def diagChosen (p : List Bool × ℕ) : List Bool :=
  ((enumList (diagMEff p)).find? fun tt => diagNotAnyAdv (p, tt)).getD []

private theorem diagChosen_poly :
    ComputableInPolyTime diagChosen (encPair encBits encUnary) encBits := by
  obtain ⟨hallTT, _⟩ := diagEnums_poly
  have hfind : ComputableInPolyTime
      (fun p : List Bool × ℕ => (enumList (diagMEff p)).find? fun tt => diagNotAnyAdv (p, tt))
      (encPair encBits encUnary) (encOption encBits) :=
    ComputableInPolyTime.findWith (test := diagNotAnyAdv)
      diagNotAnyAdv_poly ComputableInPolyTime.id' hallTT
  exact ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const [])

private theorem diagEval_computableInPolyTime :
    ComputableInPolyTime diagEval (encPair encBits encUnary) encBool := by
  obtain ⟨hguard, hmEff, _, _⟩ := diagParams_poly
  have hn : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length)
      (encPair encBits encUnary) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary)
  have hidx : ComputableInPolyTime
      (fun p : List Bool × ℕ => boundedBinaryValue (diagMEff p) p.1)
      (encPair encBits encUnary) encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput hmEff
      (ComputableInPolyTime.fst encBits encUnary)
  have hcond : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        decide (boundedBinaryValue (diagMEff p) p.1 < diagMEff p) &&
          (binaryWord p.1.length (boundedBinaryValue (diagMEff p) p.1) == p.1))
      (encPair encBits encUnary) encBool := by
    have hbw : ComputableInPolyTime
        (fun p : List Bool × ℕ => binaryWord p.1.length (boundedBinaryValue (diagMEff p) p.1))
        (encPair encBits encUnary) encBits :=
      binaryWord_polyTime hn (ComputableInPolyTime.unary_to_binary.comp hidx)
    have hlt : ComputableInPolyTime
        (fun p : List Bool × ℕ => decide (boundedBinaryValue (diagMEff p) p.1 < diagMEff p))
        (encPair encBits encUnary) encBool :=
      ComputableInPolyTime.unary_lt' hidx hmEff
    exact ComputableInPolyTime.bool_and' hlt
      (ComputableInPolyTime.beq hbw (ComputableInPolyTime.fst encBits encUnary))
  have hres := hguard.ite'
    (hcond.ite' (ComputableInPolyTime.bitsGetDWithInput diagChosen_poly hidx false)
      (ComputableInPolyTime.const false))
    (ComputableInPolyTime.const false)
  exact hres.of_enc_eq fun p => congrArg encBool (by
    dsimp only [diagEval, diagChosen, diagGuard, diagMEff, diagLEff, diagTEff, diagSim]
    rfl)

theorem diagTwoEXPLang_mem_TwoEXP : diagTwoEXPLang ∈ TwoEXP encBits :=
  setOf_mem_TwoEXP_of_computableInPolyTime_doublePad
    diagEval_computableInPolyTime ComputableInPolyTime.length_bits

theorem diagTwoEXPLang_notMem_EXPPoly : diagTwoEXPLang ∉ EXPPoly := by
  rintro ⟨advice, cA, dA, hAdvLen, A, hA, hLA⟩
  obtain ⟨kT, c1, c2, _, kM, State, hfin, tm, htm⟩ := mem_EXP_iff.mp hA
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit tm
  let dBits : List Bool := eDesc d
  let dCode : ℕ := Nat.pair dBits.length (binaryValue dBits)
  let k : ℕ := max kT dA + 2
  -- For all sufficiently large `n`, all diagonalization inequalities hold for `(dCode, k)`.
  have hev1 : ∀ᶠ n in atTop, cA * (n + 1) ^ dA ≤ n ^ k := by
    have hk_gt : dA < k := by omega
    filter_upwards [eventually_ge_atTop (max 2 (cA * 2 ^ dA + 1))] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn2 : n + 1 ≤ 2 * n := by omega
    calc cA * (n + 1) ^ dA ≤ cA * (2 * n) ^ dA :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2 dA)
      _ = (cA * 2 ^ dA) * n ^ dA := by rw [Nat.mul_pow]; ring
      _ ≤ n * n ^ dA := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ (dA + 1) := by rw [pow_succ']
      _ ≤ n ^ k := Nat.pow_le_pow_right hn1 (by omega)
  have hev2 : ∀ᶠ n in atTop,
      (2 * n ^ k + 1 + n) ^ k ≤ 2 ^ n ∧
      (n ^ k + 2) + (2 * (n ^ k + 2) + 1) ≤ 2 ^ n ∧
      c1 * 2 ^ ((2 * n ^ k + 1 + n) ^ kT) + c2 ≤ 2 ^ ((2 * n ^ k + 1 + n) ^ k) := by
    have hp1 : ∀ᶠ n in atTop, (2 * n ^ k + 1 + n) ^ k < 2 ^ n :=
      Cslib.PolynomiallyBounded.eventually_lt_two_pow (by fun_prop)
    have hp2 : ∀ᶠ n in atTop, (n ^ k + 2) + (2 * (n ^ k + 2) + 1) < 2 ^ n :=
      Cslib.PolynomiallyBounded.eventually_lt_two_pow (by fun_prop)
    filter_upwards [hp1, hp2, eventually_ge_atTop (c1 + c2 + 4)] with n h1 h2 hn
    refine ⟨h1.le, h2.le, ?_⟩
    set M := 2 * n ^ k + 1 + n
    have hM2 : 2 ≤ M := by omega
    have hM_ge : c1 + c2 + 2 ≤ M := by
      have : n ≤ n ^ k := Nat.le_self_pow (by omega) n
      omega
    have hkT_lt : kT + 1 ≤ k := by omega
    have hpow_le : M ^ kT + (c1 + c2 + 1) ≤ M ^ k := by
      have hstep : M ^ (kT + 1) = M * M ^ kT := pow_succ' M kT
      have hge1 : 1 ≤ M ^ kT := Nat.one_le_pow kT M (by omega)
      have hgeM : M ^ (kT + 1) ≤ M ^ k := Nat.pow_le_pow_right (by omega) hkT_lt
      nlinarith
    calc c1 * 2 ^ (M ^ kT) + c2 ≤ (c1 + c2 + 1) * 2 ^ (M ^ kT) := by
          have := Nat.one_le_two_pow (n := M ^ kT); nlinarith
      _ ≤ 2 ^ (c1 + c2 + 1) * 2 ^ (M ^ kT) :=
          Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (M ^ kT + (c1 + c2 + 1)) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ (M ^ k) := Nat.pow_le_pow_right (by norm_num) hpow_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
  -- Pick `pad = N` so `n = Nat.pair dCode (Nat.pair k N) ≥ N` and decodes to `(dCode, k)`.
  let n : ℕ := Nat.pair dCode (Nat.pair k N)
  have hn_ge : N ≤ n := le_trans (Nat.right_le_pair k N) (Nat.right_le_pair dCode _)
  obtain ⟨hAdv_le, hExp_le, hM_le, hTime_le⟩ := hN n hn_ge
  let P : ℕ := 2 ^ (2 ^ n)
  have h2n_le_P : 2 ^ n ≤ P := Nat.lt_two_pow_self.le
  have hnk_le_2n : n ^ k ≤ 2 ^ n := by omega
  have hnk_le_P : n ^ k ≤ P := hnk_le_2n.trans h2n_le_P
  have hM_le_2n : n ^ k + 2 ≤ 2 ^ n := by omega
  have h2M_le_P : 2 ^ (n ^ k + 2) ≤ P := Nat.pow_le_pow_right (by norm_num) hM_le_2n
  have h2Mprod_le_P : 2 ^ (n ^ k + 2) * (2 * (n ^ k + 2) + 1) ≤ P := by
    calc 2 ^ (n ^ k + 2) * (2 * (n ^ k + 2) + 1)
        ≤ 2 ^ (n ^ k + 2) * 2 ^ (2 * (n ^ k + 2) + 1) :=
          Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ ((n ^ k + 2) + (2 * (n ^ k + 2) + 1)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) hM_le
  have hTstep_le_P : 2 ^ ((2 * n ^ k + 1 + n) ^ k) ≤ P :=
    Nat.pow_le_pow_right (by norm_num) hExp_le
  have hUnpair1 : n.unpair.1 = dCode := by simp [n]
  have hUnpair2 : n.unpair.2.unpair.1 = k := by simp [n]
  have hd_eq : decodeDesc (binaryWord dCode.unpair.1 dCode.unpair.2) = d := by
    simp only [dCode, Nat.unpair_pair]
    have hbw_eq : binaryWord dBits.length (binaryValue dBits) = dBits :=
      binaryValue_injective_of_length_eq
        (length_binaryWord (binaryValue_lt_two_pow dBits))
        (binaryValue_binaryWord dBits.length (binaryValue dBits))
    rw [hbw_eq]
    exact decodeDesc_eDesc d
  -- Every `powCapped` in `diagEval` evaluates to its exact uncapped value at length `n` and `P`.
  have hlAdv_eq : powCapped P n k = n ^ k := powCapped_eq_of_le _ _ _ hnk_le_P
  have htwoN_eq : powCapped P 2 n = 2 ^ n := powCapped_eq_of_le _ _ _ h2n_le_P
  have htwoM_eq : powCapped P 2 (n ^ k + 2) = 2 ^ (n ^ k + 2) :=
    powCapped_eq_of_le _ _ _ h2M_le_P
  have hexpT_eq : powCapped P (2 * n ^ k + 1 + n) k = (2 * n ^ k + 1 + n) ^ k :=
    powCapped_eq_of_le _ _ _ (hExp_le.trans h2n_le_P)
  have htStep_eq : powCapped P 2 ((2 * n ^ k + 1 + n) ^ k) = 2 ^ ((2 * n ^ k + 1 + n) ^ k) :=
    powCapped_eq_of_le _ _ _ hTstep_le_P
  -- Show there exists a truth table in `enumList (n ^ k + 2)` not matched by any `rawA`.
  set M := n ^ k + 2
  set Tstep := 2 ^ ((2 * n ^ k + 1 + n) ^ k)
  let simFn (rawA : List Bool) (i : ℕ) : Bool :=
    decide (universal (d, (encPair encBits encBits (unpadAdv rawA, binaryWord n i)).map eBit,
      Tstep) = ([eBit true], true))
  let obs (rawA : List Bool) : List Bool := (List.range M).map (simFn rawA)
  have hex_tt : ∃ tt ∈ enumList M,
      ∀ rawA ∈ enumList (n ^ k + 1),
        ¬ ((List.range M).all fun i => tt.getD i false == simFn rawA i) := by
    by_contra! hall
    let img : Finset (List Bool) :=
      Finset.univ.image (fun j : Fin (2 ^ M) => binaryWord M j.1)
    have hsub : img ⊆ ((enumList (n ^ k + 1)).map obs).toFinset := by
      intro tt htt
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp htt
      have hlen_tt : (binaryWord M j.1).length = M := length_binaryWord j.2
      have htt' : binaryWord M j.1 ∈ enumList M := mem_enumList.mpr hlen_tt
      obtain ⟨rawA, hrawA, hmatch⟩ := hall (binaryWord M j.1) htt'
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hmatch
      have hobs_eq : obs rawA = binaryWord M j.1 := by
        refine List.ext_getElem (by simp [obs, hlen_tt]) fun i hi1 hi2 => ?_
        simp only [obs, List.getElem_map, List.getElem_range]
        have hm := hmatch i (by simpa [obs] using hi1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at hm
        exact hm.symm
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨rawA, hrawA, hobs_eq⟩)
    have hcard_le := Finset.card_le_card hsub
    have hinj : Function.Injective (fun j : Fin (2 ^ M) => binaryWord M j.1) := by
      intro a b hab
      apply Fin.ext
      have := congrArg binaryValue hab
      simpa only [binaryValue_binaryWord] using this
    have hcard_lhs : img.card = 2 ^ M := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hcard_rhs : ((enumList (n ^ k + 1)).map obs).toFinset.card ≤ 2 ^ (n ^ k + 1) := by
      calc ((enumList (n ^ k + 1)).map obs).toFinset.card
          ≤ ((enumList (n ^ k + 1)).map obs).length := List.toFinset_card_le _
        _ = 2 ^ (n ^ k + 1) := by rw [List.length_map, length_enumList]
    have hlt : 2 ^ (n ^ k + 1) < 2 ^ M := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  -- Therefore `find?` finds a witness `tt₀ ∈ enumList M` disagreeing with every `rawA`.
  have hpred_ex : ∃ tt ∈ enumList M,
      (!(enumList (n ^ k + 1)).any fun rawA =>
        (List.range M).all fun i => tt.getD i false == simFn rawA i) = true := by
    obtain ⟨tt, htt, hdis⟩ := hex_tt
    refine ⟨tt, htt, ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro rawA hrawA
    exact hdis rawA hrawA
  obtain ⟨tt₀, htt₀_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hpred_ex)
  have htt₀_ok := List.find?_some htt₀_find
  simp only [Bool.not_eq_true', List.any_eq_false] at htt₀_ok
  -- Package `advice n` into `rawA₀ ∈ enumList (n ^ k + 1)`.
  have hadv_n_le : (advice n).length ≤ n ^ k := (hAdvLen n).trans hAdv_le
  let rawA₀ : List Bool := advice n ++ true :: List.replicate (n ^ k - (advice n).length) false
  have hrawA₀_mem : rawA₀ ∈ enumList (n ^ k + 1) := by
    rw [mem_enumList]
    simp [rawA₀]; omega
  have hunpad₀ : unpadAdv rawA₀ = advice n := unpadAdv_pad (advice n) (n ^ k) hadv_n_le
  have hdis₀ : ¬ ((List.range M).all fun i => tt₀.getD i false == simFn rawA₀ i) :=
    htt₀_ok rawA₀ hrawA₀_mem
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, not_forall] at hdis₀
  obtain ⟨i, hiM, hneq⟩ := hdis₀
  -- Evaluate both sides on `x = binaryWord n i` (length `n`).
  have hi2n : i < 2 ^ n := lt_of_lt_of_le hiM hM_le_2n
  let x : List Bool := binaryWord n i
  have hx_len : x.length = n := length_binaryWord hi2n
  -- On one hand, `diagEval (x, 2 ^ (2 ^ x.length)) = tt₀.getD i false`.
  have hdiag_x : diagEval (x, 2 ^ (2 ^ x.length)) = tt₀.getD i false := by
    have hbbv : boundedBinaryValue M x = i := by
      rw [boundedBinaryValue_eq, binaryValue_binaryWord, Nat.min_eq_right hiM.le]
    have hguard_true :
        decide (1 ≤ k ∧ n ^ k ≤ P ∧ M ≤ 2 ^ n ∧ 2 ^ n ≤ P ∧
          2 ^ M ≤ P ∧ 2 ^ M * (2 * M + 1) ≤ P ∧
          (2 * n ^ k + 1 + n) ^ k ≤ P ∧ Tstep ≤ P) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨by omega, hnk_le_P, hM_le_2n, h2n_le_P, h2M_le_P, h2Mprod_le_P,
        hExp_le.trans h2n_le_P, hTstep_le_P⟩
    unfold diagEval
    dsimp only
    rw [hx_len, hUnpair1, hUnpair2, hd_eq, hlAdv_eq, htwoN_eq, htwoM_eq, hexpT_eq, htStep_eq]
    rw [hguard_true]
    simp only [↓reduceIte]
    rw [hbbv]
    have hcond_t : (decide (i < M) && (binaryWord n i == x)) = true := by
      simp [x, hiM]
    rw [hcond_t]
    simp only [↓reduceIte]
    exact congrArg (fun o => (o.getD []).getD i false) htt₀_find
  -- On the other hand, `simFn rawA₀ i = true ↔ (advice n, x) ∈ A`.
  have hsim_iff : simFn rawA₀ i = true ↔ (advice n, x) ∈ A := by
    simp only [simFn, hunpad₀, decide_eq_true_eq]
    rw [show universal (d, (encPair encBits encBits (advice n, x)).map eBit, Tstep) =
        ((tm.runFrom (tm.initCfg (encPair encBits encBits (advice n, x))) Tstep).output.map eBit,
          (tm.runFrom (tm.initCfg (encPair encBits encBits (advice n, x))) Tstep).state.isNone) from
      universal_desc eS eBit tm _ Tstep]
    have hpair_len : (encPair encBits encBits (advice n, x)).length ≤ 2 * n ^ k + 1 + n := by
      simp only [length_encPair, encBits_apply, hx_len]
      omega
    have hrun_le :
        c1 * 2 ^ (encPair encBits encBits (advice n, x)).length ^ kT + c2 ≤ Tstep := by
      calc c1 * 2 ^ (encPair encBits encBits (advice n, x)).length ^ kT + c2
          ≤ c1 * 2 ^ (2 * n ^ k + 1 + n) ^ kT + c2 := by
            gcongr
        _ ≤ Tstep := hTime_le
    obtain ⟨hhalt, hout⟩ := (htm (advice n, x)).runFrom_of_le hrun_le
    rw [hout, Option.isNone_iff_eq_none.mpr hhalt, Prod.mk.injEq]
    by_cases hmem : (advice n, x) ∈ A <;> simp [hmem, indicator, eBit]
  -- Contradict `hLA x`.
  have hiff : diagEval (x, 2 ^ (2 ^ x.length)) = true ↔ (advice x.length, x) ∈ A := hLA x
  rw [hdiag_x, hx_len] at hiff
  exact hneq (Bool.eq_iff_iff.mpr (hiff.trans hsim_iff.symm))

/-- **Unconditional separation `TwoEXP ⊈ EXPPoly`**. -/
theorem TwoEXP_not_subset_EXPPoly : ∃ L ∈ TwoEXP encBits, L ∉ EXPPoly :=
  ⟨diagTwoEXPLang, diagTwoEXPLang_mem_TwoEXP, diagTwoEXPLang_notMem_EXPPoly⟩

/-- Complement form: there is a language whose complement is in `TwoEXP encBits` and `L ∉ EXPPoly`.
(Equivalently, `L ∈ TwoEXP encBits \ EXPPoly` since both classes are closed under complement.) -/
theorem TwoEXP_not_subset_EXPPoly_compl : ∃ L ∈ TwoEXP encBits, Lᶜ ∉ EXPPoly :=
  ⟨diagTwoEXPLangᶜ, compl_mem_TwoEXP diagTwoEXPLang_mem_TwoEXP,
    fun h => diagTwoEXPLang_notMem_EXPPoly (by simpa only [compl_compl] using h)⟩

/-! ### General Non-Compilability Transfer Theorem -/

/-- Bit-level assembly of a compiled PDDL task from advice `(encPDDLDomain (f.fδ Δ_n),
encList encNat (f.fo Δ_n))` and the poly-time computable components of the instance. -/
@[expose]
def assembleCompiledPDDLTaskBits {Class : Set EKABDomain} (f : CompilationScheme Class)
    (objs : ℕ → List ℕ) (init : List Bool → State) (goal : ℕ → GroundAtom)
    (p : List Bool × List Bool) : List Bool :=
  let domBits := unframe p.1
  let foBits := dropFrame p.1
  let objsBits := encList encNat (objs p.2.length) ++ foBits
  let initBits := encState (f.fi (objs p.2.length, init p.2))
  let goalBits := encFOFormula (f.fg (objs p.2.length, goal p.2.length))
  frame domBits ++ (frame objsBits ++ (frame initBits ++ goalBits))

theorem assembleCompiledPDDLTaskBits_eq {Class : Set EKABDomain} (f : CompilationScheme Class)
    (Δ : ℕ → EKABDomain) (objs : ℕ → List ℕ) (init : List Bool → State) (goal : ℕ → GroundAtom)
    (w : List Bool) :
    let adv := encPair encPDDLDomain (encList encNat) (f.fδ (Δ w.length), f.fo (Δ w.length))
    assembleCompiledPDDLTaskBits f objs init goal (adv, w) =
      encPDDLTask (f.compile ⟨Δ w.length, objs w.length, init w, goal w.length⟩) := by
  intro adv
  unfold assembleCompiledPDDLTaskBits
  have h1 : unframe adv = encPDDLDomain (f.fδ (Δ w.length)) := by simp [adv]
  have h2 : dropFrame adv = encList encNat (f.fo (Δ w.length)) := by simp [adv]
  dsimp only
  rw [h1, h2, ← encList_append]
  rfl

/-- **EXP Encoding Transfer**: Any `EXP`-decidable language over an arbitrary encoded type `α`
extends to a total `EXP encBits` bit-string language agreeing with `S` on the image of `enc`.
(Proven by clocking the deciding machine via `universal` and unary padding.) -/
theorem EXP_transfer_to_encBits {α : Type} {enc : α ↪ List Bool} {S : Set α}
    (hS : S ∈ EXP enc) :
    ∃ B ∈ EXP encBits, ∀ a : α, enc a ∈ B ↔ a ∈ S := by
  obtain ⟨k, c1, c2, _, kM, State, hfin, tm, htm⟩ := mem_EXP_iff.mp hS
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit tm
  let Ψ : List Bool × ℕ → Bool := fun p =>
    decide (universal (d, p.1.map eBit, p.2) = ([eBit true], true))
  let L : List Bool → ℕ := fun x => c1 + c2 + 1 + x.length ^ k
  have hΨ : ComputableInPolyTime Ψ (encPair encBits encUnary) encBool := by
    have hp1 : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
        (encPair encBits encUnary) encBits := ComputableInPolyTime.fst encBits encUnary
    have hp2 : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
        (encPair encBits encUnary) encUnary := ComputableInPolyTime.snd encBits encUnary
    have hsim : ComputableInPolyTime
        (fun p : List Bool × ℕ => universal (d, p.1.map eBit, p.2))
        (encPair encBits encUnary) eOut :=
      computableInPolyTime_universal.comp
        ((ComputableInPolyTime.const d).prod
          ((computableInPolyTime_map_eBit.comp hp1).prod hp2))
    exact (ComputableInPolyTime.beq hsim (ComputableInPolyTime.const ([eBit true], true))).of_enc_eq
      fun p => congrArg encBool (by simp only [Ψ]; rw [Bool.eq_iff_iff]; simp)
  have hL : ComputableInPolyTime L encBits encUnary := by
    have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
      ComputableInPolyTime.length_bits
    have hpow : ComputableInPolyTime (fun x : List Bool => x.length ^ k) encBits encUnary :=
      (ComputableInPolyTime.unary_pow k).comp hlen
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (c1 + c2 + 1)) hpow
  refine ⟨{ x | Ψ (x, 2 ^ L x) = true },
    setOf_mem_EXP_of_computableInPolyTime_pad hΨ hL, fun a => ?_⟩
  change decide (universal (d, (enc a).map eBit, 2 ^ L (enc a)) = ([eBit true], true)) = true ↔ _
  simp only [decide_eq_true_eq]
  rw [show universal (d, (enc a).map eBit, 2 ^ L (enc a)) =
      ((tm.runFrom (tm.initCfg (enc a)) (2 ^ L (enc a))).output.map eBit,
        (tm.runFrom (tm.initCfg (enc a)) (2 ^ L (enc a))).state.isNone) from
    universal_desc eS eBit tm (enc a) (2 ^ L (enc a))]
  have hrun_le : c1 * 2 ^ (enc a).length ^ k + c2 ≤ 2 ^ L (enc a) := by
    set E := (enc a).length ^ k
    have h1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    calc c1 * 2 ^ E + c2 ≤ (c1 + c2 + 1) * 2 ^ E := by nlinarith
      _ ≤ 2 ^ (c1 + c2 + 1) * 2 ^ E := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (c1 + c2 + 1 + E) := (Nat.pow_add 2 _ _).symm
  obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le hrun_le
  rw [hout, Option.isNone_iff_eq_none.mpr hhalt, Prod.mk.injEq]
  by_cases hmem : a ∈ S <;> simp [hmem, indicator, eBit]

/-- **General Non-Compilability Transfer Lemma** (`no-compilation.tex:58-70`):
Given `EXP` membership of constant-step PDDL planning, if an eKAB domain class `Class` admits a
uniform 1-step reduction from any language `L ∉ EXPPoly` (where `Δ_n` depends only on `n = |w|`
and has polynomial encoding length, while `objs`, `init`, `goal` are polynomial-time computable),
then no polynomial compilation scheme from `Class` to PDDL preserving plan size polynomially can
exist. -/
theorem no_poly_compilation_of_uniform_reduction
    (hPDDL_EXP : ∀ K : ℕ, polyStepPDDLPlan (fun _ => K) ∈ EXP encPDDLTask)
    {Class : Set EKABDomain}
    {L : Set (List Bool)} (hL : L ∉ EXPPoly)
    (Δ : ℕ → EKABDomain) (hΔ_mem : ∀ n, Δ n ∈ Class)
    (hΔ_poly : ∃ cΔ dΔ, ∀ n, (encEKABDomain (Δ n)).length ≤ cΔ * (n + 1) ^ dΔ)
    (objs : ℕ → List ℕ) (hobjs_poly : ComputableInPolyTime (fun w : List Bool => objs w.length)
      encBits (encList encNat))
    (init : List Bool → State) (hinit_poly : ComputableInPolyTime init encBits encState)
    (goal : ℕ → GroundAtom) (hgoal_poly : ComputableInPolyTime (fun w : List Bool => goal w.length)
      encBits encGroundAtom)
    (hwf : ∀ w : List Bool, (EKABTask.mk (Δ w.length) (objs w.length) (init w)
      (goal w.length)).WellFormed)
    (hiff : ∀ w : List Bool,
      w ∈ L ↔ (EKABTask.mk (Δ w.length) (objs w.length) (init w) (goal w.length)).HasPlan)
    (hone : ∀ w : List Bool, w ∈ L →
      ∃ π, (EKABTask.mk (Δ w.length) (objs w.length) (init w) (goal w.length)).IsPlan π ∧
        π.length ≤ 1) :
    ¬ ∃ f : CompilationScheme Class, f.IsPolynomial ∧ f.PreservesPlanSizePoly := by
  rintro ⟨f, ⟨cf, df, hfPoly⟩, ⟨cp, np, kp, hcp, hnp, hfPlan⟩⟩
  obtain ⟨cΔ, dΔ, hΔLen⟩ := hΔ_poly
  let K : ℕ := cp + kp
  -- Advice at length `n`: the compiled domain and extra objects `(f.fδ (Δ n), f.fo (Δ n))`.
  let advice (n : ℕ) : List Bool :=
    encPair encPDDLDomain (encList encNat) (f.fδ (Δ n), f.fo (Δ n))
  have hadv_poly : ∃ c d, ∀ n, (advice n).length ≤ c * (n + 1) ^ d := by
    refine ⟨2 * cf * (cΔ + 1) ^ df + 2, dΔ * df, fun n => ?_⟩
    have h1 : (advice n).length =
        2 * (encPDDLDomain (f.fδ (Δ n))).length + 1 + (encList encNat (f.fo (Δ n))).length :=
      length_encPair _
    have h2 := hfPoly (Δ n) (hΔ_mem n)
    have h3 := hΔLen n
    have h4 : (encEKABDomain (Δ n)).length + 1 ≤ (cΔ + 1) * (n + 1) ^ dΔ := by
      have : 1 ≤ (n + 1) ^ dΔ := Nat.one_le_pow dΔ (n + 1) (Nat.succ_pos n)
      nlinarith
    have h5 : ((encEKABDomain (Δ n)).length + 1) ^ df ≤ (cΔ + 1) ^ df * (n + 1) ^ (dΔ * df) := by
      calc ((encEKABDomain (Δ n)).length + 1) ^ df
          ≤ ((cΔ + 1) * (n + 1) ^ dΔ) ^ df := Nat.pow_le_pow_left h4 df
        _ = (cΔ + 1) ^ df * ((n + 1) ^ dΔ) ^ df := Nat.mul_pow _ _ _
        _ = (cΔ + 1) ^ df * (n + 1) ^ (dΔ * df) := by rw [← Nat.pow_mul]
    have h6 : 1 ≤ (n + 1) ^ (dΔ * df) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  -- Show `assembleCompiledPDDLTaskBits f objs init goal` is poly-time computable.
  have hasm : ComputableInPolyTime (assembleCompiledPDDLTaskBits f objs init goal)
      (encPair encBits encBits) encBits := by
    unfold assembleCompiledPDDLTaskBits
    have hp1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := by fun_prop
    have hp2 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := by fun_prop
    have hdom : ComputableInPolyTime (fun p : List Bool × List Bool => unframe p.1)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.unframe.comp hp1
    have hfo : ComputableInPolyTime (fun p : List Bool × List Bool => dropFrame p.1)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.dropFrame.comp hp1
    have hobjs : ComputableInPolyTime (fun p : List Bool × List Bool => objs p.2.length)
        (encPair encBits encBits) (encList encNat) :=
      hobjs_poly.comp hp2
    have hobjsBits : ComputableInPolyTime
        (fun p : List Bool × List Bool => encList encNat (objs p.2.length))
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.of_eq (f := fun x : List ℕ => encList encNat x)
        (encIn := encList encNat) (encOut := encBits) (fun _ => rfl)).comp hobjs
    have hinit : ComputableInPolyTime (fun p : List Bool × List Bool => init p.2)
        (encPair encBits encBits) encState :=
      hinit_poly.comp hp2
    have hgoal : ComputableInPolyTime (fun p : List Bool × List Bool => goal p.2.length)
        (encPair encBits encBits) encGroundAtom :=
      hgoal_poly.comp hp2
    have hfiBits : ComputableInPolyTime
        (fun p : List Bool × List Bool => encState (f.fi (objs p.2.length, init p.2)))
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.of_eq (f := fun s : State => encState s)
        (encIn := encState) (encOut := encBits) (fun _ => rfl)).comp
        (f.fi_poly.comp (hobjs.prod hinit))
    have hfgBits : ComputableInPolyTime
        (fun p : List Bool × List Bool => encFOFormula (f.fg (objs p.2.length, goal p.2.length)))
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.of_eq (f := fun φ : FOFormula => encFOFormula φ)
        (encIn := encFOFormula) (encOut := encBits) (fun _ => rfl)).comp
        (f.fg_poly.comp (hobjs.prod hgoal))
    have hallObjs : ComputableInPolyTime
        (fun p : List Bool × List Bool => encList encNat (objs p.2.length) ++ dropFrame p.1)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend hobjsBits hfo
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.frame.comp hdom)
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.frame.comp hallObjs)
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.frame.comp hfiBits)
          hfgBits))
  -- Transfer `polyStepPDDLPlan (fun _ => K) ∈ EXP encPDDLTask` to `EXP encBits` and pull back.
  obtain ⟨B, hB_EXP, hB_iff⟩ := EXP_transfer_to_encBits (hPDDL_EXP K)
  let A : Set (List Bool × List Bool) :=
    assembleCompiledPDDLTaskBits f objs init goal ⁻¹' B
  have hA_EXP : A ∈ EXP (encPair encBits encBits) :=
    PolyTimeReducible.mem_EXP
      ⟨assembleCompiledPDDLTaskBits f objs init goal, hasm, fun _ => Iff.rfl⟩ hB_EXP
  -- Derive `L ∈ EXPPoly`, contradicting `hL`.
  obtain ⟨cA, dA, hcA⟩ := hadv_poly
  apply hL
  refine ⟨advice, cA, dA, hcA, A, hA_EXP, fun w => ?_⟩
  let task : EKABTask := ⟨Δ w.length, objs w.length, init w, goal w.length⟩
  have htwf : task.WellFormed := hwf w
  have htmem : task.domain ∈ Class := hΔ_mem w.length
  have hmemA : (advice w.length, w) ∈ A ↔ f.compile task ∈ polyStepPDDLPlan (fun _ => K) := by
    change assembleCompiledPDDLTaskBits f objs init goal (advice w.length, w) ∈ B ↔ _
    rw [assembleCompiledPDDLTaskBits_eq f Δ objs init goal w]
    exact hB_iff (f.compile task)
  rw [hmemA]
  constructor
  · intro hw
    obtain ⟨π, hπ, hlen⟩ := hone w hw
    obtain ⟨π', hπ', hlen'⟩ := hfPlan task htwf htmem π hπ
    refine ⟨f.wf_preserved task htwf htmem, π', hπ', ?_⟩
    have hpow : π.length ^ np ≤ 1 := by
      have : π.length ^ np ≤ 1 ^ np := Nat.pow_le_pow_left hlen np
      simpa using this
    have : cp * π.length ^ np + kp ≤ cp + kp := by
      have := Nat.mul_le_mul_left cp hpow
      omega
    exact hlen'.trans this
  · rintro ⟨-, π', hπ', -⟩
    exact (hiff w).mpr ((f.plan_iff task htwf htmem).mpr ⟨π', hπ'⟩)

theorem polyStepPDDLPlan_def (p : ℕ → ℕ) :
    polyStepPDDLPlan p = (
  { t | t.WellFormed ∧ ∃ π, t.IsPlan π ∧ π.length ≤ p (encPDDLTask t).length }
) := rfl

/-- Bit-level assembly of a compiled full FO-rule PDDL task from advice
`(encPDDLFODomain (f.fδ Δ_n), encList encNat (f.fo Δ_n))` and poly-time instance components. -/
@[expose]
def assembleCompiledPDDLFOTaskBits {Class : Set EKABDomain} (f : CompilationSchemeFO Class)
    (objs : ℕ → List ℕ) (init : List Bool → State) (goal : ℕ → GroundAtom)
    (p : List Bool × List Bool) : List Bool :=
  let objsBits := encList encNat (objs p.2.length) ++ dropFrame p.1
  let initBits := encState (f.fi (objs p.2.length, init p.2))
  let goalBits := encFOFormula (f.fg (objs p.2.length, goal p.2.length))
  frame (unframe p.1) ++ (frame objsBits ++ (frame initBits ++ goalBits))

theorem assembleCompiledPDDLFOTaskBits_eq {Class : Set EKABDomain}
    (f : CompilationSchemeFO Class) (Δ : ℕ → EKABDomain) (objs : ℕ → List ℕ)
    (init : List Bool → State) (goal : ℕ → GroundAtom) (w : List Bool) :
    let adv := encPair encPDDLFODomain (encList encNat) (f.fδ (Δ w.length), f.fo (Δ w.length))
    assembleCompiledPDDLFOTaskBits f objs init goal (adv, w) =
      encPDDLFOTask (f.compile ⟨Δ w.length, objs w.length, init w, goal w.length⟩) := by
  intro adv; unfold assembleCompiledPDDLFOTaskBits
  have h1 : unframe adv = encPDDLFODomain (f.fδ (Δ w.length)) := by simp [adv]
  have h2 : dropFrame adv = encList encNat (f.fo (Δ w.length)) := by simp [adv]
  dsimp only; rw [h1, h2, ← encList_append]; rfl

/-- **General Non-Compilability Transfer Lemma (Full FO-Rule PDDL)** (`preliminaries.tex:190`,
`no-compilation.tex:58-70`): Uniform 1-step reduction version for `CompilationSchemeFO`. -/
theorem no_poly_compilation_of_uniform_reduction_fo
    (hPDDL_EXP : ∀ K : ℕ, polyStepPDDLFOPlan (fun _ => K) ∈ EXP encPDDLFOTask)
    {Class : Set EKABDomain} {L : Set (List Bool)} (hL : L ∉ EXPPoly)
    (Δ : ℕ → EKABDomain) (hΔ_mem : ∀ n, Δ n ∈ Class)
    (hΔ_poly : ∃ cΔ dΔ, ∀ n, (encEKABDomain (Δ n)).length ≤ cΔ * (n + 1) ^ dΔ)
    (objs : ℕ → List ℕ) (hobjs_poly : ComputableInPolyTime (fun w : List Bool => objs w.length)
      encBits (encList encNat))
    (init : List Bool → State) (hinit_poly : ComputableInPolyTime init encBits encState)
    (goal : ℕ → GroundAtom) (hgoal_poly : ComputableInPolyTime (fun w : List Bool => goal w.length)
      encBits encGroundAtom)
    (hwf : ∀ w : List Bool, (EKABTask.mk (Δ w.length) (objs w.length) (init w)
      (goal w.length)).WellFormed)
    (hiff : ∀ w : List Bool,
      w ∈ L ↔ (EKABTask.mk (Δ w.length) (objs w.length) (init w) (goal w.length)).HasPlan)
    (hone : ∀ w : List Bool, w ∈ L →
      ∃ π, (EKABTask.mk (Δ w.length) (objs w.length) (init w) (goal w.length)).IsPlan π ∧
        π.length ≤ 1) :
    ¬ ∃ f : CompilationSchemeFO Class, f.IsPolynomial ∧ f.PreservesPlanSizePoly := by
  rintro ⟨f, ⟨cf, df, hfPoly⟩, ⟨cp, np, kp, hcp, hnp, hfPlan⟩⟩
  obtain ⟨cΔ, dΔ, hΔLen⟩ := hΔ_poly
  let K : ℕ := cp + kp
  let advice (n : ℕ) : List Bool :=
    encPair encPDDLFODomain (encList encNat) (f.fδ (Δ n), f.fo (Δ n))
  have hadv_poly : ∃ c d, ∀ n, (advice n).length ≤ c * (n + 1) ^ d := by
    refine ⟨2 * cf * (cΔ + 1) ^ df + 2, dΔ * df, fun n => ?_⟩
    have h1 : (advice n).length =
        2 * (encPDDLFODomain (f.fδ (Δ n))).length + 1 + (encList encNat (f.fo (Δ n))).length :=
      length_encPair _
    have h2 := hfPoly (Δ n) (hΔ_mem n)
    have h3 := hΔLen n
    have h4 : (encEKABDomain (Δ n)).length + 1 ≤ (cΔ + 1) * (n + 1) ^ dΔ := by
      have : 1 ≤ (n + 1) ^ dΔ := Nat.one_le_pow dΔ (n + 1) (Nat.succ_pos n); nlinarith
    have h5 : ((encEKABDomain (Δ n)).length + 1) ^ df ≤
        (cΔ + 1) ^ df * (n + 1) ^ (dΔ * df) := by
      calc ((encEKABDomain (Δ n)).length + 1) ^ df
          ≤ ((cΔ + 1) * (n + 1) ^ dΔ) ^ df := Nat.pow_le_pow_left h4 df
        _ = (cΔ + 1) ^ df * ((n + 1) ^ dΔ) ^ df := Nat.mul_pow _ _ _
        _ = (cΔ + 1) ^ df * (n + 1) ^ (dΔ * df) := by rw [← Nat.pow_mul]
    have h6 : 1 ≤ (n + 1) ^ (dΔ * df) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  have hasm : ComputableInPolyTime (assembleCompiledPDDLFOTaskBits f objs init goal)
      (encPair encBits encBits) encBits := by
    unfold assembleCompiledPDDLFOTaskBits
    have hp1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := by fun_prop
    have hp2 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := by fun_prop
    have hobjs : ComputableInPolyTime (fun p : List Bool × List Bool => objs p.2.length)
        (encPair encBits encBits) (encList encNat) := hobjs_poly.comp hp2
    have hfiBits : ComputableInPolyTime
        (fun p : List Bool × List Bool => encState (f.fi (objs p.2.length, init p.2)))
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.of_eq (f := encState) (encIn := encState) (encOut := encBits)
        (fun _ => rfl)).comp (f.fi_poly.comp (hobjs.prod (hinit_poly.comp hp2)))
    have hfgBits : ComputableInPolyTime
        (fun p : List Bool × List Bool => encFOFormula (f.fg (objs p.2.length, goal p.2.length)))
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.of_eq (f := encFOFormula) (encIn := encFOFormula) (encOut := encBits)
        (fun _ => rfl)).comp (f.fg_poly.comp (hobjs.prod (hgoal_poly.comp hp2)))
    have hallObjs : ComputableInPolyTime
        (fun p : List Bool × List Bool => encList encNat (objs p.2.length) ++ dropFrame p.1)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.of_eq (f := encList encNat) (encIn := encList encNat)
          (encOut := encBits) (fun _ => rfl)).comp hobjs)
        (ComputableInPolyTime.dropFrame.comp hp1)
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.frame.comp (ComputableInPolyTime.unframe.comp hp1))
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hallObjs)
        (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hfiBits) hfgBits))
  obtain ⟨B, hB_EXP, hB_iff⟩ := EXP_transfer_to_encBits (hPDDL_EXP K)
  let A : Set (List Bool × List Bool) :=
    assembleCompiledPDDLFOTaskBits f objs init goal ⁻¹' B
  have hA_EXP : A ∈ EXP (encPair encBits encBits) :=
    PolyTimeReducible.mem_EXP
      ⟨assembleCompiledPDDLFOTaskBits f objs init goal, hasm, fun _ => Iff.rfl⟩ hB_EXP
  obtain ⟨cA, dA, hcA⟩ := hadv_poly
  apply hL
  refine ⟨advice, cA, dA, hcA, A, hA_EXP, fun w => ?_⟩
  let task : EKABTask := ⟨Δ w.length, objs w.length, init w, goal w.length⟩
  have htwf : task.WellFormed := hwf w
  have htmem : task.domain ∈ Class := hΔ_mem w.length
  have hmemA :
      (advice w.length, w) ∈ A ↔ f.compile task ∈ polyStepPDDLFOPlan (fun _ => K) := by
    change assembleCompiledPDDLFOTaskBits f objs init goal (advice w.length, w) ∈ B ↔ _
    rw [assembleCompiledPDDLFOTaskBits_eq f Δ objs init goal w]
    exact hB_iff (f.compile task)
  rw [hmemA]
  constructor
  · intro hw
    obtain ⟨π, hπ, hlen⟩ := hone w hw
    obtain ⟨π', hπ', hlen'⟩ := hfPlan task htwf htmem π hπ
    refine ⟨f.wf_preserved task htwf htmem, π', hπ', ?_⟩
    have hpow : π.length ^ np ≤ 1 := by
      have : π.length ^ np ≤ 1 ^ np := Nat.pow_le_pow_left hlen np
      simpa using this
    have : cp * π.length ^ np + kp ≤ cp + kp := by
      have := Nat.mul_le_mul_left cp hpow; omega
    exact hlen'.trans this
  · rintro ⟨-, π', hπ', -⟩
    exact (hiff w).mpr ((f.plan_iff task htwf htmem).mpr ⟨π', hπ'⟩)

theorem polyStepPDDLFOPlan_def (p : ℕ → ℕ) :
    polyStepPDDLFOPlan p = (
  { t | t.WellFormed ∧ ∃ π, t.IsPlan π ∧ π.length ≤ p (encPDDLFOTask t).length }
) := rfl

end Papers.arxiv_2203_09361

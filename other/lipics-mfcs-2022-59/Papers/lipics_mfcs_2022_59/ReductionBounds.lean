module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.BlockWidthLowerBound
public import Papers.lipics_mfcs_2022_59.BoxLifting
public import Papers.lipics_mfcs_2022_59.AllOrdersHard
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction Definition `obddHardReduction` and Structural Bounds

This module defines the full reduction `obddHardReduction : CNF ℕ → CNF ℕ` composing:
1. `cleanCNF` (tautological padding ensuring `m ≤ n = amN (cleanCNF φ)`),
2. `encodeAM 3` (Section 3 block-width hardness formula, Theorem 6),
3. `cnfComposeInd K ℓ (4 * q)` (Section 4 `IND` lifting, Definition 7),
4. `allOrdersTransform N` (Section 6 dual-rail + Segerlind transformation, Corollary 23).

We prove exact parameter, variable-range, and encoding-length polynomial bounds in
`n = amN (cleanCNF φ)`.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.BranchingPrograms Cslib.Complexity
open Turing.MultiTapeTM

/-! ### Part 1: Reduction Definitions -/

/-- Append `max φ.length N₀` tautological clauses `(v ∨ ¬v)` to `φ`. Preserves satisfiability,
forces `amN (padCNF N₀ φ) ≥ N₀`, and ensures `length ≤ vars.length`. -/
@[expose] def padCNF (N₀ : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  φ ++ (List.range (max φ.length N₀)).map fun v => [(v, true), (v, false)]

/-- Minimal tautological padding `padCNF 0 φ`, ensuring `(normalizeCNF (cleanCNF φ)).length ≤
amN (cleanCNF φ)` and `(normalizeCNF (cleanCNF φ)).vars.length ≤ amN (cleanCNF φ)`. -/
@[expose] def cleanCNF (φ : CNF ℕ) : CNF ℕ :=
  padCNF 0 φ

/-- Index-gadget bit-width parameter `q` for `K` blocks of size `ℓ`, satisfying `q ≥ 4` and
`64 * (2 * max K ℓ) * K ^ 2 ≤ 2 ^ q`. -/
@[expose] def obddLiftQ (K ℓ : ℕ) : ℕ :=
  max (Nat.clog 2 (64 * (2 * max K ℓ) * K ^ 2)) 4

theorem obddLiftQ_eq (K ℓ : ℕ) :
    obddLiftQ K ℓ = max (Nat.clog 2 (64 * (2 * max K ℓ) * K ^ 2)) 4 := rfl

/-- The main polynomial-time reduction `φ ↦ Ψ(φ)` of Theorem 1:
`allOrdersTransform N (cnfComposeInd K ℓ (4 * q) (encodeAM 3 (cleanCNF φ)))`. -/
@[expose] def obddHardReduction (φ : CNF ℕ) : CNF ℕ :=
  let ψ₀ := cleanCNF φ
  let n := amN ψ₀
  let m := (normalizeCNF ψ₀).length
  let b := amB 3 ψ₀
  let K := amNumBlocks n b
  let ℓ := amBlockSize n m b
  let q := obddLiftQ K ℓ
  let N := indNumVars K ℓ (4 * q)
  allOrdersTransform N (cnfComposeInd K ℓ (4 * q) (encodeAM 3 ψ₀))

/-! ### Part 2: Satisfiability, Padding, and Parameter Bounds -/

theorem satisfiable_padCNF_iff (N₀ : ℕ) (φ : CNF ℕ) :
    (padCNF N₀ φ).Satisfiable ↔ φ.Satisfiable := by
  have heval : ∀ α, (padCNF N₀ φ).eval α = φ.eval α := by
    intro α
    unfold padCNF
    rw [CNF.eval, List.all_append]
    have hpad : (((List.range (max φ.length N₀)).map fun v =>
        [(v, true), (v, false)]).all (Clause.eval α)) = true := by
      rw [List.all_eq_true]
      intro c hc
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 hc
      cases α v <;> simp [Clause.eval, Literal.eval]
    rw [hpad, Bool.and_true]; rfl
  constructor
  · rintro ⟨α, hα⟩; exact ⟨α, by rwa [← heval α]⟩
  · rintro ⟨α, hα⟩; exact ⟨α, by rwa [heval α]⟩

theorem satisfiable_cleanCNF_iff (φ : CNF ℕ) :
    (cleanCNF φ).Satisfiable ↔ φ.Satisfiable :=
  satisfiable_padCNF_iff 0 φ

theorem length_vars_padCNF (N₀ : ℕ) (φ : CNF ℕ) :
    (padCNF N₀ φ).vars.length = φ.vars.length + 2 * max φ.length N₀ := by
  unfold padCNF
  rw [CNF.length_vars, List.map_append, List.sum_append, ← CNF.length_vars]
  have hsum : (((List.range (max φ.length N₀)).map fun v =>
      [(v, true), (v, false)]).map List.length).sum = 2 * max φ.length N₀ := by
    rw [List.map_map]
    simp [Function.comp_def, Nat.mul_comm]
  rw [hsum]

theorem amN_cleanCNF_ge_two (φ : CNF ℕ) : 2 ≤ amN (cleanCNF φ) :=
  le_max_right _ 2

theorem amN_cleanCNF_padCNF_ge (N₀ : ℕ) (φ : CNF ℕ) :
    N₀ ≤ amN (cleanCNF (padCNF N₀ φ)) := by
  rw [amN_eq]; unfold cleanCNF
  have h1 := length_vars_padCNF 0 (padCNF N₀ φ)
  have h2 := length_vars_padCNF N₀ φ
  have hle : max φ.length N₀ ≥ N₀ := le_max_right _ _
  have : N₀ ≤ (padCNF 0 (padCNF N₀ φ)).vars.length := by omega
  exact this.trans (le_max_left _ _)

theorem length_normalizeCNF_cleanCNF_le (φ : CNF ℕ) :
    (normalizeCNF (cleanCNF φ)).length ≤ amN (cleanCNF φ) := by
  rw [normalizeCNF_eq, amN_eq]
  split_ifs with h
  · simp
  · rw [CNF.length_compact]
    have hlen : (cleanCNF φ).length = 2 * φ.length := by
      unfold cleanCNF padCNF; simp; omega
    have hvars : (cleanCNF φ).vars.length = φ.vars.length + 2 * φ.length := by
      unfold cleanCNF; rw [length_vars_padCNF]; simp
    have : (cleanCNF φ).length ≤ (cleanCNF φ).vars.length := by omega
    exact this.trans (le_max_left _ _)

theorem vars_length_normalizeCNF_cleanCNF_le (φ : CNF ℕ) :
    (normalizeCNF (cleanCNF φ)).vars.length ≤ amN (cleanCNF φ) := by
  rw [normalizeCNF_eq, amN_eq]
  split_ifs with h
  · simp [CNF.length_vars]
  · rw [CNF.vars_compact, List.length_map]
    exact le_max_left _ _

theorem obddHardReduction_ne_default (φ : CNF ℕ) : obddHardReduction φ ≠ [[]] := by
  set ψ₀ := cleanCNF φ
  set K := amNumBlocks (amN ψ₀) (amB 3 ψ₀)
  set ℓ := amBlockSize (amN ψ₀) (normalizeCNF ψ₀).length (amB 3 ψ₀)
  set q := obddLiftQ K ℓ
  set N := indNumVars K ℓ (4 * q)
  set p := segerlindPrime (2 * N)
  have hp2 : 2 ≤ p := (segerlindPrime_spec (2 * N)).2.2.two_le
  have hpm1 : 1 ≤ p - 1 := by omega
  have hKpos : 2 ≤ p * (p - 1) := Nat.mul_le_mul hp2 hpm1
  intro h
  change segerlindTransform (2 * N) (dualRail N (cnfComposeInd K ℓ (4 * q) (encodeAM 3 ψ₀))) =
    [[]] at h
  rw [segerlindTransform_eq] at h
  dsimp only at h
  have h1 := congrArg List.head? h
  simp only [List.head?_cons, Option.some.injEq] at h1
  have hlen := congrArg List.length h1
  simp only [List.length_map, List.length_range, List.length_nil] at hlen
  change p * (p - 1) = 0 at hlen
  omega

theorem two_pow_clog_le_two_mul {x : ℕ} (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 x := Nat.clog_pos (by omega) hgt
    have hlt : 2 ^ (Nat.clog 2 x - 1) < x := by
      by_contra hge
      push Not at hge
      have := Nat.clog_le_of_le_pow (b := 2) hge
      omega
    have hpow : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x - 1) := by
      conv_lhs => rw [show Nat.clog 2 x = (Nat.clog 2 x - 1) + 1 by omega]
      rw [pow_succ']
    omega

theorem amBitsL_sq_le {n : ℕ} (hn : 2 ≤ n) : amBitsL (n ^ 2) ≤ n + 2 := by
  rw [amBitsL_eq, amWidthL_eq]
  apply Nat.clog_le_of_le_pow
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    rcases eq_or_lt_of_le hk with rfl | hgt
    · norm_num
    · have : 3 * (k + 1) ^ 2 + 2 ≤ 2 * (3 * k ^ 2 + 2) := by nlinarith
      omega

theorem amBitsQ_le_self {m n : ℕ} (hn : 2 ≤ n) (hmn : m ≤ n) : amBitsQ m ≤ n := by
  rw [amBitsQ_eq]
  apply max_le _ (by omega)
  apply Nat.clog_le_of_le_pow
  exact hmn.trans (Nat.lt_two_pow_self.le)

theorem obddHardReduction_param_bounds (φ : CNF ℕ) :
    let ψ₀ := cleanCNF φ
    let n := amN ψ₀
    let m := (normalizeCNF ψ₀).length
    let b := amB 3 ψ₀
    let K := amNumBlocks n b
    let ℓ := amBlockSize n m b
    let q := obddLiftQ K ℓ
    let N := indNumVars K ℓ (4 * q)
    let p := segerlindPrime (2 * N)
    2 ≤ n ∧ 1 ≤ m ∧ m ≤ n ∧ 1 ≤ K ∧ 1 ≤ ℓ ∧ ℓ ≤ 5 * n + 4 ∧ ℓ ≤ K ∧
    K ≤ 4 * n ^ 3 ∧ b ≤ K ∧ 22 ≤ q ∧ 64 * (2 * max K ℓ) * K ^ 2 ≤ 2 ^ q ∧
    2 ^ (4 * q) ≤ 2 ^ 56 * n ^ 36 ∧ 1 ≤ N ∧ N ≤ 2 ^ 61 * n ^ 40 ∧
    p ≤ 2 ^ 189 * n ^ 120 := by
  intro ψ₀ n m b K ℓ q N p
  have hn : 2 ≤ n := amN_cleanCNF_ge_two φ
  have hm1 : 1 ≤ m := length_normalizeCNF_pos ψ₀
  have hmn : m ≤ n := length_normalizeCNF_cleanCNF_le φ
  have hb_eq : b = n ^ 2 := rfl
  have hbitsL : amBitsL b ≤ n + 2 := by rw [hb_eq]; exact amBitsL_sq_le hn
  have hbitsQ : amBitsQ m ≤ n := amBitsQ_le_self hn hmn
  have hℓ1 : 1 ≤ ℓ := by
    rw [show ℓ = 2 * n + 2 * amBitsL b + amBitsQ m from amBlockSize_eq _ _ _, amBitsQ_eq]; omega
  have hℓ_le : ℓ ≤ 5 * n + 4 := by
    rw [show ℓ = 2 * n + 2 * amBitsL b + amBitsQ m from amBlockSize_eq _ _ _]; omega
  have hK_eq : K = 3 * n ^ 3 + 2 * n + 1 := by
    rw [show K = n * amWidthL b + 1 from amNumBlocks_eq _ _, amWidthL_eq, hb_eq]; ring
  have hK_ge : 29 ≤ K := by nlinarith
  have hK1 : 1 ≤ K := by omega
  have hK_le : K ≤ 4 * n ^ 3 := by nlinarith
  have hℓK : ℓ ≤ K := by nlinarith
  have hbK : b ≤ K := by rw [hb_eq]; nlinarith
  have hmaxK : max K ℓ = K := max_eq_left hℓK
  have harg_eq : 64 * (2 * max K ℓ) * K ^ 2 = 128 * K ^ 3 := by rw [hmaxK]; ring
  have harg_ge : 2 ^ 21 < 128 * K ^ 3 := by
    have : 29 ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left hK_ge 3
    omega
  have hclog_ge : 22 ≤ Nat.clog 2 (64 * (2 * max K ℓ) * K ^ 2) := by
    rw [harg_eq]
    have hlt : 21 < Nat.clog 2 (128 * K ^ 3) := (Nat.lt_clog_iff_pow_lt (by omega)).2 harg_ge
    omega
  have hq22 : 22 ≤ q := hclog_ge.trans (le_max_left _ _)
  have hq_eq : q = Nat.clog 2 (64 * (2 * max K ℓ) * K ^ 2) := max_eq_left (by omega)
  have h2q_ge : 64 * (2 * max K ℓ) * K ^ 2 ≤ 2 ^ q := by
    rw [hq_eq]; exact Nat.le_pow_clog (by omega) _
  have hK3_le : K ^ 3 ≤ 64 * n ^ 9 := by
    calc K ^ 3 ≤ (4 * n ^ 3) ^ 3 := Nat.pow_le_pow_left hK_le 3
      _ = 64 * n ^ 9 := by ring
  have h2q_le : 2 ^ q ≤ 2 ^ 14 * n ^ 9 := by
    rw [hq_eq, harg_eq]
    have h1 := two_pow_clog_le_two_mul (x := 128 * K ^ 3) (by omega)
    calc 2 ^ Nat.clog 2 (128 * K ^ 3) ≤ 2 * (128 * K ^ 3) := h1
      _ = 256 * K ^ 3 := by ring
      _ ≤ 256 * (64 * n ^ 9) := Nat.mul_le_mul_left 256 hK3_le
      _ = 2 ^ 14 * n ^ 9 := by ring
  have h24q_le : 2 ^ (4 * q) ≤ 2 ^ 56 * n ^ 36 := by
    rw [Nat.mul_comm 4 q, pow_mul]
    calc (2 ^ q) ^ 4 ≤ (2 ^ 14 * n ^ 9) ^ 4 := Nat.pow_le_pow_left h2q_le 4
      _ = 2 ^ 56 * n ^ 36 := by ring
  have hN1 : 1 ≤ N := by
    rw [show N = K * (4 * q) + ℓ * (K * 2 ^ (4 * q)) from indNumVars_eq _ _ _]
    have : 1 ≤ K * (4 * q) := Nat.mul_pos (by omega) (by omega)
    omega
  have hq_le_2q : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
  have hℓ7n : ℓ ≤ 7 * n := by omega
  have hN_le : N ≤ 2 ^ 61 * n ^ 40 := by
    rw [show N = K * (4 * q) + ℓ * (K * 2 ^ (4 * q)) from indNumVars_eq _ _ _]
    have hterm1 : K * (4 * q) ≤ 2 ^ 18 * n ^ 12 := by
      calc K * (4 * q) ≤ (4 * n ^ 3) * (4 * (2 ^ 14 * n ^ 9)) :=
            Nat.mul_le_mul hK_le (Nat.mul_le_mul_left 4 (hq_le_2q.trans h2q_le))
        _ = 2 ^ 18 * n ^ 12 := by ring
    have hterm2 : ℓ * (K * 2 ^ (4 * q)) ≤ 28 * 2 ^ 56 * n ^ 40 := by
      calc ℓ * (K * 2 ^ (4 * q))
          ≤ (7 * n) * ((4 * n ^ 3) * (2 ^ 56 * n ^ 36)) :=
            Nat.mul_le_mul hℓ7n (Nat.mul_le_mul hK_le h24q_le)
        _ = 28 * 2 ^ 56 * n ^ 40 := by ring
    have hn12 : n ^ 12 ≤ n ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
    calc K * (4 * q) + ℓ * (K * 2 ^ (4 * q))
        ≤ 2 ^ 18 * n ^ 12 + 28 * 2 ^ 56 * n ^ 40 := Nat.add_le_add hterm1 hterm2
      _ ≤ 2 ^ 18 * n ^ 40 + 28 * 2 ^ 56 * n ^ 40 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hn12) _
      _ = (2 ^ 18 + 28 * 2 ^ 56) * n ^ 40 := by ring
      _ ≤ 2 ^ 61 * n ^ 40 := Nat.mul_le_mul_right _ (by norm_num)
  have hp_le : p ≤ 2 ^ 189 * n ^ 120 := by
    have hps := segerlindPrime_spec (2 * N)
    have hmax : max (2 * N) 1 = 2 * N := max_eq_left (by omega)
    have hp1 : p ≤ 64 * N ^ 3 := by
      have h := hps.2.1
      rw [hmax] at h
      have h2 : 8 * (2 * N) ^ 3 = 64 * N ^ 3 := by ring
      omega
    calc p ≤ 64 * N ^ 3 := hp1
      _ ≤ 64 * (2 ^ 61 * n ^ 40) ^ 3 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hN_le 3)
      _ = 2 ^ 189 * n ^ 120 := by ring
  exact ⟨hn, hm1, hmn, hK1, hℓ1, hℓ_le, hℓK, hK_le, hbK, hq22, h2q_ge, h24q_le, hN1, hN_le, hp_le⟩

/-! ### Part 3: Variable Range and Encoding-Length Polynomial Bounds -/

private theorem vars_segerlindTransform_lt {n : ℕ} {φ : CNF ℕ} :
    ∀ c ∈ segerlindTransform n φ, ∀ l ∈ c, l.1 < segerlindPrime n ^ 2 := by
  intro c hc l hl
  set p := segerlindPrime n
  have hps := segerlindPrime_spec n
  have hp2 : 2 ≤ p := hps.2.2.two_le
  have hp_pos : 0 < p := by omega
  have hsum_eq : p + p * (p - 1) = p ^ 2 := by
    rw [sq, Nat.mul_sub_one]
    have hle : p ≤ p * p := Nat.le_mul_self p
    omega
  rw [segerlindTransform_eq] at hc
  dsimp only at hc
  rcases List.mem_cons.1 hc with rfl | hrest
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
    have htlt : t < p * (p - 1) := List.mem_range.1 ht
    change p + t < p ^ 2; omega
  · obtain ⟨t, ht, hmem1⟩ := List.mem_flatMap.1 hrest
    obtain ⟨c₀, _, hmem2⟩ := List.mem_flatMap.1 hmem1
    obtain ⟨f, _, rfl⟩ := List.mem_map.1 hmem2
    rw [segerlindClause_eq] at hl
    dsimp only at hl
    rcases List.mem_cons.1 hl with rfl | hrestl
    · have htlt : t < p * (p - 1) := List.mem_range.1 ht
      change p + t < p ^ 2; omega
    · rcases List.mem_append.1 hrestl with hpos | hneg
      · obtain ⟨l₀, _, hm1⟩ := List.mem_flatMap.1 hpos
        obtain ⟨r, _, rfl⟩ := List.mem_map.1 hm1
        have hlt : affinePerm p t (l₀.1 * segerlindBlock n p + r) < p :=
          Nat.mod_lt _ hp_pos
        exact lt_of_lt_of_le hlt (by rw [sq]; exact Nat.le_mul_self p)
      · obtain ⟨l₀, _, rfl⟩ := List.mem_map.1 hneg
        have hlt : affinePerm p t (l₀.1 * segerlindBlock n p + f l₀.1) < p :=
          Nat.mod_lt _ hp_pos
        exact lt_of_lt_of_le hlt (by rw [sq]; exact Nat.le_mul_self p)

theorem vars_obddHardReduction_lt (φ : CNF ℕ) :
    ∀ c ∈ obddHardReduction φ, ∀ l ∈ c,
      l.1 < (2 ^ 189 * (amN (cleanCNF φ)) ^ 120) ^ 2 := by
  intro c hc l hl
  have hlt := vars_segerlindTransform_lt c hc l hl
  have hpb := obddHardReduction_param_bounds φ
  have hp := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_left hp 2)

private theorem length_encList_le_aux {α : Type} (enc : α ↪ List Bool) {l : List α} {B : ℕ}
    (hB : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 2) := by
  induction l with
  | nil =>
    simp only [encList_nil, List.length_nil, Nat.zero_mul, le_rfl]
  | cons a rest ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := hB a List.mem_cons_self
    have hrest := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem length_encCNF_le_of_bounds {φ : CNF ℕ} {C_len C_cl V_max : ℕ}
    (hlen : φ.length ≤ C_len) (hcl : ∀ c ∈ φ, c.length ≤ C_cl)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < V_max) (hCcl : 1 ≤ C_cl) :
    (encCNF φ).length ≤ C_len * C_cl * (8 * V_max + 26) := by
  have hcl_enc : ∀ c ∈ φ, (encClause encNat c).length ≤ C_cl * (4 * V_max + 12) := by
    intro c hc
    have hlit : ∀ l ∈ c, (encPair encNat encBool l).length ≤ 2 * V_max + 5 := by
      intro l hl
      have hv := hvars c hc l hl
      have hbits : (encNat l.1).length ≤ V_max := by
        change (Nat.bits l.1).length ≤ V_max
        rw [Nat.size_eq_bits_len l.1]
        exact (Nat.size_le.2 Nat.lt_two_pow_self).trans hv.le
      have hblen : (encBool l.2).length = 1 := rfl
      rw [length_encPair, hblen]
      omega
    have h1 := length_encList_le_aux (encPair encNat encBool) hlit
    have h2 : c.length * (2 * (2 * V_max + 5) + 2) = c.length * (4 * V_max + 12) := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (hcl c hc))
  have htop := length_encList_le_aux (encClause encNat) hcl_enc
  have h3 : φ.length * (2 * (C_cl * (4 * V_max + 12)) + 2) ≤
      C_len * (C_cl * (8 * V_max + 26)) := by
    refine Nat.mul_le_mul hlen ?_
    have h1 : 2 * (C_cl * (4 * V_max + 12)) + 2 = C_cl * (8 * V_max + 24) + 2 := by ring
    have h2 : C_cl * (8 * V_max + 26) = C_cl * (8 * V_max + 24) + 2 * C_cl := by ring
    omega
  rw [Nat.mul_assoc]
  exact htop.trans h3

private theorem map_fst_zipIdx_aux {α : Type*} (l : List α) :
    ∀ k, (l.zipIdx k).map Prod.fst = l := by
  induction l with
  | nil => intro _; rfl
  | cons a rest ih => intro k; simp [List.zipIdx_cons, ih (k + 1)]

private theorem length_amFormula_le {φ : CNF ℕ} {n b : ℕ} (hn : 2 ≤ n)
    (hm : φ.length ≤ n) (hvl : φ.vars.length ≤ n) :
    (amFormula φ n b).length ≤ 16 * n ^ 2 * (amWidthL b) ^ 2 := by
  set m := φ.length
  set L := amWidthL b
  have hL2 : 2 ≤ L := by rw [show L = 3 * b + 2 from amWidthL_eq b]; omega
  have hroot : (amRootClauses n m b).length = 2 * n := by
    rw [amRootClauses_eq]
    simp [List.length_flatMap, List.map_const', Nat.mul_comm]
  have hpowQ : 2 ^ amBitsQ m ≤ 2 * n := by
    rw [amBitsQ_eq]
    by_cases h : Nat.clog 2 m ≤ 1
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega)]
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        simp [hm0] at h
      exact (two_pow_clog_le_two_mul hm1).trans (by omega)
  have hleaf : (amLeafClauses φ n b).length ≤ 3 * n * L := by
    rw [amLeafClauses_eq]
    dsimp only
    rw [List.length_flatMap]
    have hinner : ∀ a ∈ List.range L,
        ((((List.range (2 ^ amBitsQ m)).filter fun q => decide (m ≤ q)).map fun q =>
            bitsNe (varQ n m b (childBlock L (n - 1) a) 0) (amBitsQ m) q) ++
          (φ.zipIdx.flatMap fun ⟨cl, q⟩ =>
            cl.map fun lit =>
              bitsNe (varQ n m b (childBlock L (n - 1) a) 0) (amBitsQ m) q ++
                [(varD n m b (childBlock L (n - 1) a) lit.1 lit.2, true)])).length ≤ 3 * n := by
      intro a _
      rw [List.length_append, List.length_map, List.length_flatMap]
      have hoob : ((List.range (2 ^ amBitsQ m)).filter fun q => decide (m ≤ q)).length ≤ 2 * n :=
        (List.length_filter_le _ _).trans (by rw [List.length_range]; exact hpowQ)
      have hval : (φ.zipIdx.map fun x => (match x with
          | (cl, q) => cl.map fun lit : Literal ℕ =>
              bitsNe (varQ n m b (childBlock L (n - 1) a) 0) (amBitsQ m) q ++
                [(varD n m b (childBlock L (n - 1) a) lit.1 lit.2, true)]).length).sum =
          φ.vars.length := by
        rw [CNF.length_vars]
        have hfn : (fun x : Clause ℕ × ℕ => (match x with
            | (cl, q) => cl.map fun lit : Literal ℕ =>
                bitsNe (varQ n m b (childBlock L (n - 1) a) 0) (amBitsQ m) q ++
                  [(varD n m b (childBlock L (n - 1) a) lit.1 lit.2, true)]).length) =
            List.length ∘ Prod.fst := by
          funext ⟨cl, q⟩; simp
        rw [hfn, ← List.map_map, map_fst_zipIdx_aux]
      rw [hval]; omega
    have hsum := List.sum_le_length_nsmul (l := (List.range L).map fun a =>
      ((((List.range (2 ^ amBitsQ m)).filter fun q => decide (m ≤ q)).map fun q =>
          bitsNe (varQ n m b (childBlock L (n - 1) a) 0) (amBitsQ m) q) ++
        (φ.zipIdx.flatMap fun ⟨cl, q⟩ =>
          cl.map fun lit =>
            bitsNe (varQ n m b (childBlock L (n - 1) a) 0) (amBitsQ m) q ++
              [(varD n m b (childBlock L (n - 1) a) lit.1 lit.2, true)])).length) (3 * n)
      (by intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hinner a ha)
    simp only [List.length_map, List.length_range, smul_eq_mul] at hsum
    exact hsum.trans (by rw [Nat.mul_comm])
  have hpowL : 2 ^ amBitsL b ≤ 2 * L := two_pow_clog_le_two_mul (by omega)
  have hint : (amInternalClauses n m b).length ≤ 8 * n ^ 2 * L ^ 2 := by
    rw [amInternalClauses_eq]
    dsimp only
    rw [List.length_flatMap]
    have hinner_d : ∀ d ∈ List.range n,
        ((levelBlocks L d).flatMap fun t =>
          let base1 := varP1 n m b t 0
          let base2 := varP2 n m b t 0
          (((List.range (2 ^ amBitsL b)).filter fun a => decide (L ≤ a)).map fun a =>
              bitsNe base1 (amBitsL b) a) ++
          (((List.range (2 ^ amBitsL b)).filter fun a => decide (L ≤ a)).map fun a =>
              bitsNe base2 (amBitsL b) a) ++
          ((List.range L).flatMap fun a =>
            (List.range n).flatMap fun v =>
              [false, true].flatMap fun pol =>
                if v = d ∧ pol = true then []
                else [bitsNe base1 (amBitsL b) a ++
                  [(varD n m b (childBlock L d a) v pol, false),
                   (varD n m b t v pol, true)]]) ++
          ((List.range L).flatMap fun a =>
            (List.range n).flatMap fun v =>
              [false, true].flatMap fun pol =>
                if v = d ∧ pol = false then []
                else [bitsNe base2 (amBitsL b) a ++
                  [(varD n m b (childBlock L d a) v pol, false),
                   (varD n m b t v pol, true)]])).length ≤ 8 * n * L ^ 2 := by
      intro d _
      rw [List.length_flatMap]
      have hlb_len : (levelBlocks L d).length ≤ L := by
        cases d <;> simp; omega
      have hper_t : ∀ t ∈ levelBlocks L d,
          (let base1 := varP1 n m b t 0
           let base2 := varP2 n m b t 0
           (((List.range (2 ^ amBitsL b)).filter fun a => decide (L ≤ a)).map fun a =>
              bitsNe base1 (amBitsL b) a) ++
           (((List.range (2 ^ amBitsL b)).filter fun a => decide (L ≤ a)).map fun a =>
              bitsNe base2 (amBitsL b) a) ++
           ((List.range L).flatMap fun a =>
             (List.range n).flatMap fun v =>
               [false, true].flatMap fun pol =>
                 if v = d ∧ pol = true then []
                 else [bitsNe base1 (amBitsL b) a ++
                   [(varD n m b (childBlock L d a) v pol, false),
                    (varD n m b t v pol, true)]]) ++
           ((List.range L).flatMap fun a =>
             (List.range n).flatMap fun v =>
               [false, true].flatMap fun pol =>
                 if v = d ∧ pol = false then []
                 else [bitsNe base2 (amBitsL b) a ++
                   [(varD n m b (childBlock L d a) v pol, false),
                    (varD n m b t v pol, true)]])).length ≤ 8 * n * L := by
        intro t _
        dsimp only
        simp only [List.length_append, List.length_map]
        have ho : ((List.range (2 ^ amBitsL b)).filter fun a => decide (L ≤ a)).length ≤ 2 * L :=
          (List.length_filter_le _ _).trans (by rw [List.length_range]; exact hpowL)
        have hstep_le : ∀ (f : ℕ → ℕ → Bool → CNF ℕ),
            (∀ a v pol, (f a v pol).length ≤ 1) →
            ((List.range L).flatMap fun a =>
              (List.range n).flatMap fun v =>
                [false, true].flatMap fun pol => f a v pol).length ≤ 2 * n * L := by
          intro f hf
          rw [List.length_flatMap]
          have h1 : ∀ a ∈ List.range L,
              ((List.range n).flatMap fun v => [false, true].flatMap fun pol => f a v pol).length
                ≤ 2 * n := by
            intro a _
            rw [List.length_flatMap]
            have h2 := List.sum_le_length_nsmul
              (l := (List.range n).map fun v => ([false, true].flatMap fun pol => f a v pol).length)
              2 (by
                intro x hx
                obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
                have := hf a v false; have := hf a v true; omega)
            simp only [List.length_map, List.length_range, smul_eq_mul] at h2
            omega
          have h3 := List.sum_le_length_nsmul
            (l := (List.range L).map fun a =>
              ((List.range n).flatMap fun v => [false, true].flatMap fun pol => f a v pol).length)
            (2 * n) (by intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h1 a ha)
          simp only [List.length_map, List.length_range, smul_eq_mul] at h3
          exact h3.trans (by rw [Nat.mul_comm])
        have hs1 := hstep_le (fun a v pol => if v = d ∧ pol = true then []
          else [bitsNe (varP1 n m b t 0) (amBitsL b) a ++
            [(varD n m b (childBlock L d a) v pol, false), (varD n m b t v pol, true)]])
          (fun _ _ _ => by split_ifs <;> simp)
        have hs2 := hstep_le (fun a v pol => if v = d ∧ pol = false then []
          else [bitsNe (varP2 n m b t 0) (amBitsL b) a ++
            [(varD n m b (childBlock L d a) v pol, false), (varD n m b t v pol, true)]])
          (fun _ _ _ => by split_ifs <;> simp)
        have h4L : 4 * L ≤ 4 * n * L := by
          calc 4 * L = 4 * 1 * L := by ring
            _ ≤ 4 * n * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 4 (by omega))
        have hsum_all : 2 * L + 2 * L + 2 * n * L + 2 * n * L ≤ 8 * n * L := by
          have : 2 * L + 2 * L = 4 * L := by ring
          have : 4 * n * L + 2 * n * L + 2 * n * L = 8 * n * L := by ring
          omega
        omega
      have hsum_t := List.sum_le_length_nsmul
        (l := (levelBlocks L d).map fun t => _) (8 * n * L)
        (by intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; exact hper_t t ht)
      simp only [List.length_map, smul_eq_mul] at hsum_t
      calc _ ≤ (levelBlocks L d).length * (8 * n * L) := hsum_t
        _ ≤ L * (8 * n * L) := Nat.mul_le_mul_right _ hlb_len
        _ = 8 * n * L ^ 2 := by ring
    have hsum_d := List.sum_le_length_nsmul
      (l := (List.range n).map fun d => _) (8 * n * L ^ 2)
      (by intro x hx; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx; exact hinner_d d hd)
    simp only [List.length_map, List.length_range, smul_eq_mul] at hsum_d
    exact hsum_d.trans (by ring_nf; exact le_rfl)
  rw [amFormula_eq]
  simp only [List.length_append]
  have h1 : 2 * n ≤ 2 * n ^ 2 * L ^ 2 := by
    have hn2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
    have hL1 : 1 ≤ L ^ 2 := by nlinarith
    calc 2 * n ≤ 2 * n ^ 2 := Nat.mul_le_mul_left 2 hn2
      _ = 2 * n ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ 2 * n ^ 2 * L ^ 2 := Nat.mul_le_mul_left _ hL1
  have h2 : 3 * n * L ≤ 3 * n ^ 2 * L ^ 2 := by
    have hn2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
    have hL2' : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_self L
    calc 3 * n * L ≤ 3 * n ^ 2 * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 hn2)
      _ ≤ 3 * n ^ 2 * L ^ 2 := Nat.mul_le_mul_left _ hL2'
  have h13 : 2 * n ^ 2 * L ^ 2 + 3 * n ^ 2 * L ^ 2 + 8 * n ^ 2 * L ^ 2 ≤ 16 * n ^ 2 * L ^ 2 := by
    have : 2 * n ^ 2 * L ^ 2 + 3 * n ^ 2 * L ^ 2 + 8 * n ^ 2 * L ^ 2 = 13 * n ^ 2 * L ^ 2 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact (Nat.add_le_add (Nat.add_le_add hroot.le hleaf) hint).trans
    ((Nat.add_le_add_right (Nat.add_le_add h1 h2) _).trans h13)

private theorem length_mem_liftClauseAux_le (n ℓ d : ℕ) (c : Clause ℕ) :
    ∀ (bs : List ℕ) (a : ℕ → ℕ) (c' : Clause ℕ),
      c' ∈ liftClauseAux n ℓ d c a bs → c'.length ≤ bs.length * d + c.length
  | [], _, c', hc' => by
    simp only [liftClauseAux, List.mem_singleton] at hc'
    subst hc'; simp
  | i :: rest, a, c', hc' => by
    obtain ⟨val, _, hmem⟩ := List.mem_flatMap.1 hc'
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hmem
    have ih := length_mem_liftClauseAux_le n ℓ d c rest (Function.update a i val) cl hcl
    simp only [List.length_append, length_bitsNe, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Abstract polynomial envelope bound for `(encCNF (obddHardReduction φ)).length` with opaque
parameters `U, P`, preventing tactic unfolding of large powers. -/
private theorem length_encCNF_obddHardReduction_of_UP (φ : CNF ℕ) (U P : ℕ)
    (hU100 : 100 ≤ U) (hP100 : 100 ≤ P) (h10UP : 10 * U ≤ P)
    (hnU : amN (cleanCNF φ) ≤ U)
    (h24qU : 2 ^ (4 * obddLiftQ (amNumBlocks (amN (cleanCNF φ)) (amB 3 (cleanCNF φ)))
      (amBlockSize (amN (cleanCNF φ)) (normalizeCNF (cleanCNF φ)).length (amB 3 (cleanCNF φ)))) ≤ U)
    (hNU : indNumVars (amNumBlocks (amN (cleanCNF φ)) (amB 3 (cleanCNF φ)))
      (amBlockSize (amN (cleanCNF φ)) (normalizeCNF (cleanCNF φ)).length (amB 3 (cleanCNF φ)))
      (4 * obddLiftQ (amNumBlocks (amN (cleanCNF φ)) (amB 3 (cleanCNF φ)))
        (amBlockSize (amN (cleanCNF φ)) (normalizeCNF (cleanCNF φ)).length
          (amB 3 (cleanCNF φ)))) ≤ U)
    (hΦ1U : (encodeAM 3 (cleanCNF φ)).length ≤ U)
    (hpP : segerlindPrime (2 * indNumVars (amNumBlocks (amN (cleanCNF φ)) (amB 3 (cleanCNF φ)))
      (amBlockSize (amN (cleanCNF φ)) (normalizeCNF (cleanCNF φ)).length (amB 3 (cleanCNF φ)))
      (4 * obddLiftQ (amNumBlocks (amN (cleanCNF φ)) (amB 3 (cleanCNF φ)))
        (amBlockSize (amN (cleanCNF φ)) (normalizeCNF (cleanCNF φ)).length
          (amB 3 (cleanCNF φ))))) ≤ P) :
    (encCNF (obddHardReduction φ)).length ≤ 54 * U ^ 3 * P ^ 8 := by
  set ψ₀ := cleanCNF φ
  set n := amN ψ₀
  set m := (normalizeCNF ψ₀).length
  set b := amB 3 ψ₀
  set K := amNumBlocks n b
  set ℓ := amBlockSize n m b
  set q := obddLiftQ K ℓ
  set N := indNumVars K ℓ (4 * q)
  set Φ₁ := encodeAM 3 ψ₀
  set Φ₂ := cnfComposeInd K ℓ (4 * q) Φ₁
  set Φ₃ := dualRail N Φ₂
  set p := segerlindPrime (2 * N)
  have hpb := obddHardReduction_param_bounds φ
  rcases hpb with ⟨hn, hm1, hmn, hK1, hℓ1, _, _, _, _, _, _, _, hN1, _, _⟩
  change 2 ≤ n at hn
  change 1 ≤ m at hm1
  change m ≤ n at hmn
  change 1 ≤ N at hN1
  change n ≤ U at hnU
  change 2 ^ (4 * q) ≤ U at h24qU
  change N ≤ U at hNU
  change Φ₁.length ≤ U at hΦ1U
  change p ≤ P at hpP
  have h4qU : 4 * q ≤ U := (Nat.lt_two_pow_self.le).trans h24qU
  have hBP : segerlindBlock (2 * N) p ≤ P := (Nat.div_le_self _ _).trans hpP
  have hKsegP : p * (p - 1) ≤ P ^ 2 := by
    calc p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
      _ ≤ P * P := Nat.mul_le_mul hpP hpP
      _ = P ^ 2 := (sq P).symm
  have hth6 := theorem6_blockWidth_hardness 3 ψ₀
  have hΦ2_len : Φ₂.length ≤ U ^ 3 := by
    rw [show Φ₂ = Φ₁.flatMap (liftClause K ℓ (4 * q)) from cnfComposeInd_eq _ _ _ _]
    rw [List.length_flatMap]
    have hper : ∀ c ∈ Φ₁, (liftClause K ℓ (4 * q) c).length ≤ U ^ 2 := by
      intro c hc
      rw [length_liftClause]
      have hbw : clauseBlockWidth (fun v => v / ℓ) c ≤ 2 := hth6.2.1 c hc
      have hpow1 : (2 ^ (4 * q)) ^ clauseBlockWidth (fun v => v / ℓ) c ≤ (2 ^ (4 * q)) ^ 2 :=
        Nat.pow_le_pow_right (Nat.two_pow_pos _) hbw
      exact hpow1.trans (Nat.pow_le_pow_left h24qU 2)
    have hsum := List.sum_le_length_nsmul (l := Φ₁.map fun c => (liftClause K ℓ (4 * q) c).length)
      (U ^ 2) (by intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact hper c hc)
    simp only [List.length_map, smul_eq_mul] at hsum
    calc _ ≤ Φ₁.length * U ^ 2 := hsum
      _ ≤ U * U ^ 2 := Nat.mul_le_mul_right _ hΦ1U
      _ = U ^ 3 := by ring
  have hΦ2_cl : ∀ c ∈ Φ₂, c.length ≤ 10 * U := by
    intro c hc
    obtain ⟨c₀, hc₀, hmem⟩ := List.mem_flatMap.1 hc
    have hcl0 := hth6.1 c₀ hc₀
    have hbw0 := hth6.2.1 c₀ hc₀
    have hlen_c := length_mem_liftClauseAux_le K ℓ (4 * q) c₀ _ _ c hmem
    have hded_le : (c₀.map fun l => l.1 / ℓ).dedup.length ≤ 2 := by
      have hcard : (c₀.map fun l => l.1 / ℓ).dedup.length =
          (c₀.map fun l => l.1 / ℓ).toFinset.card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]
      rw [hcard]; exact hbw0
    have hbitsL : amBitsL b ≤ n + 2 := amBitsL_sq_le hn
    have hbitsQ : amBitsQ m ≤ n := amBitsQ_le_self hn hmn
    change c₀.length ≤ max (amBitsL b) (amBitsQ m) + 2 at hcl0
    have hc0_U : c₀.length ≤ 2 * U := by omega
    have h1 : (c₀.map fun l => l.1 / ℓ).dedup.length * (4 * q) ≤ 2 * U :=
      (Nat.mul_le_mul_right _ hded_le).trans (Nat.mul_le_mul_left 2 h4qU)
    omega
  have hΦ3_len : Φ₃.length ≤ 2 * U ^ 3 := by
    rw [show Φ₃ = Φ₂.map dualClause ++ dualAxioms N from dualRail_eq _ _, dualAxioms_eq]
    rw [List.length_append, List.length_map, List.length_flatMap]
    have hax : ((List.range N).map fun v =>
        ([[(2 * v, true), (2 * v + 1, true)],
          [(2 * v, false), (2 * v + 1, false)]] : CNF ℕ).length).sum =
        2 * N := by
      simp [List.map_const', Nat.mul_comm]
    rw [hax]
    have h2N : 2 * N ≤ U ^ 3 := by
      have h1 : 2 * N ≤ 2 * U := Nat.mul_le_mul_left 2 hNU
      have h2 : 2 * U ≤ U * U := Nat.mul_le_mul_right U (by omega)
      have h3 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [← sq] at h2
      exact h1.trans (h2.trans h3)
    omega
  have hΦ3_cl : ∀ c ∈ Φ₃, c.length ≤ 10 * U := by
    intro c hc
    rw [show Φ₃ = Φ₂.map dualClause ++ dualAxioms N from dualRail_eq _ _] at hc
    rcases List.mem_append.1 hc with h1 | h2
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h1
      simpa [dualClause_eq] using hΦ2_cl c₀ hc₀
    · rw [dualAxioms_eq] at h2
      obtain ⟨v, _, hcv⟩ := List.mem_flatMap.1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcv
      rcases hcv with rfl | rfl <;> simp <;> omega
  have hres_len : (obddHardReduction φ).length ≤ 3 * U ^ 3 * P ^ 4 := by
    change (segerlindTransform (2 * N) Φ₃).length ≤ 3 * U ^ 3 * P ^ 4
    rw [segerlindTransform_eq]
    dsimp only
    rw [List.length_cons, List.length_flatMap]
    have hper_t : ∀ t ∈ List.range (p * (p - 1)),
        (Φ₃.flatMap fun c => segerlindLiftClause (2 * N) p t c).length ≤ 2 * U ^ 3 * P ^ 2 := by
      intro t _
      rw [List.length_flatMap]
      have hper_c : ∀ c ∈ Φ₃, (segerlindLiftClause (2 * N) p t c).length ≤ P ^ 2 := by
        intro c hc
        rw [segerlindLiftClause_eq]
        rw [List.length_map]
        have hnw : clauseNegWidth c ≤ 2 := dualRail_negWidth_le N Φ₂ c hc
        have hlen_en : ∀ (B : ℕ) (bs : List ℕ), (enumNegMaps B bs).length = B ^ bs.length := by
          intro B bs
          induction bs with
          | nil => simp
          | cons v rest ih =>
            simp only [enumNegMaps_cons, List.length_flatMap, List.length_map, ih, List.length_cons,
              List.map_const', List.sum_replicate, smul_eq_mul, List.length_range, pow_succ,
              Nat.mul_comm]
        rw [hlen_en]
        have hcard : ((c.filter fun l => !l.2).map Prod.fst).dedup.length ≤ 2 := by
          rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]
          have hsub : ((c.filter fun l => !l.2).map Prod.fst).toFinset ⊆
              (c.filter fun l => !l.2).toFinset.image Prod.fst := by
            intro x hx
            rw [List.mem_toFinset, List.mem_map] at hx
            obtain ⟨a, ha, rfl⟩ := hx
            exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 ha)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hnw)
        have hB1 : 1 ≤ segerlindBlock (2 * N) p := by
          rw [segerlindBlock_eq]
          have hps := segerlindPrime_spec (2 * N)
          have hmax : max (2 * N) 1 = 2 * N := max_eq_left (by omega)
          rw [hmax]
          have hp_gt := hps.1; rw [hmax] at hp_gt
          have hle_pow : 2 * N ≤ 4 * (2 * N) ^ 3 :=
            (Nat.le_self_pow (by omega) (2 * N)).trans (Nat.le_mul_of_pos_left _ (by omega))
          exact Nat.div_pos (hle_pow.trans hp_gt.le) (by omega)
        calc (segerlindBlock (2 * N) p) ^ ((c.filter fun l => !l.2).map Prod.fst).dedup.length
            ≤ (segerlindBlock (2 * N) p) ^ 2 := Nat.pow_le_pow_right hB1 hcard
          _ ≤ P ^ 2 := Nat.pow_le_pow_left hBP 2
      have hsum_c := List.sum_le_length_nsmul
        (l := Φ₃.map fun c => (segerlindLiftClause (2 * N) p t c).length) (P ^ 2)
        (by intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact hper_c c hc)
      simp only [List.length_map, smul_eq_mul] at hsum_c
      exact hsum_c.trans (Nat.mul_le_mul_right _ hΦ3_len)
    have hsum_t := List.sum_le_length_nsmul
      (l := (List.range (p * (p - 1))).map fun t =>
        (Φ₃.flatMap fun c => segerlindLiftClause (2 * N) p t c).length) (2 * U ^ 3 * P ^ 2)
      (by intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; exact hper_t t ht)
    simp only [List.length_map, List.length_range, smul_eq_mul] at hsum_t
    have hprod : p * (p - 1) * (2 * U ^ 3 * P ^ 2) ≤ 2 * U ^ 3 * P ^ 4 := by
      calc p * (p - 1) * (2 * U ^ 3 * P ^ 2)
          ≤ P ^ 2 * (2 * U ^ 3 * P ^ 2) := Nat.mul_le_mul_right _ hKsegP
        _ = 2 * U ^ 3 * P ^ 4 := by ring
    have hpos : 1 ≤ U ^ 3 * P ^ 4 :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hstep := Nat.add_le_add_right (hsum_t.trans hprod) 1
    calc _ ≤ 2 * U ^ 3 * P ^ 4 + 1 := hstep
      _ ≤ 2 * U ^ 3 * P ^ 4 + U ^ 3 * P ^ 4 := Nat.add_le_add_left hpos _
      _ = 3 * U ^ 3 * P ^ 4 := by ring
  have hres_cl : ∀ c ∈ obddHardReduction φ, c.length ≤ 2 * P ^ 2 := by
    intro c hc
    change c ∈ segerlindTransform (2 * N) Φ₃ at hc
    rw [segerlindTransform_eq] at hc
    dsimp only at hc
    rcases List.mem_cons.1 hc with hEq | hrest
    · rw [hEq]
      simp only [List.length_map, List.length_range]
      exact hKsegP.trans (Nat.le_mul_of_pos_left _ (by omega))
    · obtain ⟨t, _, h1⟩ := List.mem_flatMap.1 hrest
      obtain ⟨c₀, hc₀, h2⟩ := List.mem_flatMap.1 h1
      obtain ⟨f, _, hEq⟩ := List.mem_map.1 h2
      rw [← hEq, segerlindClause_eq]
      simp only [List.length_cons, List.length_append, List.length_flatMap, List.length_map,
        List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
      have hf1 : (c₀.filter fun l => l.2).length ≤ 10 * U :=
        (List.length_filter_le _ _).trans (hΦ3_cl c₀ hc₀)
      have hf2 : (c₀.filter fun l => !l.2).length ≤ 10 * U :=
        (List.length_filter_le _ _).trans (hΦ3_cl c₀ hc₀)
      have hmul : (c₀.filter fun l => l.2).length * segerlindBlock (2 * N) p ≤ 10 * U * P :=
        Nat.mul_le_mul hf1 hBP
      have hUP : 10 * U * P ≤ P ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right P h10UP
      have hP1 : P + 1 ≤ P ^ 2 := by
        have h2P : 2 * P ≤ P * P := Nat.mul_le_mul_right P (by omega)
        rw [sq]; omega
      change (c₀.filter fun l => l.2).length * segerlindBlock (2 * N) p +
        (c₀.filter fun l => !l.2).length + 1 ≤ 2 * P ^ 2
      omega
  have hres_vars : ∀ c ∈ obddHardReduction φ, ∀ l ∈ c, l.1 < P ^ 2 := fun c hc l hl =>
    lt_of_lt_of_le (vars_segerlindTransform_lt c hc l hl) (Nat.pow_le_pow_left hpP 2)
  have hP2_pos : 1 ≤ 2 * P ^ 2 :=
    (by omega : 1 ≤ 2).trans (Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by omega)))
  have henc := length_encCNF_le_of_bounds hres_len hres_cl hres_vars hP2_pos
  have h26 : 8 * P ^ 2 + 26 ≤ 9 * P ^ 2 := by
    have hP2 : 26 ≤ P ^ 2 :=
      (by omega : 26 ≤ 100).trans (hP100.trans (Nat.le_self_pow (by omega) P))
    have h9 : 8 * P ^ 2 + P ^ 2 = 9 * P ^ 2 := by ring
    omega
  calc (encCNF (obddHardReduction φ)).length
      ≤ 3 * U ^ 3 * P ^ 4 * (2 * P ^ 2) * (8 * P ^ 2 + 26) := henc
    _ ≤ 3 * U ^ 3 * P ^ 4 * (2 * P ^ 2) * (9 * P ^ 2) := Nat.mul_le_mul_left _ h26
    _ = 54 * U ^ 3 * P ^ 8 := by ring

theorem length_encCNF_obddHardReduction_le (φ : CNF ℕ) :
    (encCNF (obddHardReduction φ)).length ≤ 2 ^ 1782 * (amN (cleanCNF φ)) ^ 1080 := by
  set ψ₀ := cleanCNF φ
  set n := amN ψ₀
  have hpb := obddHardReduction_param_bounds φ
  rcases hpb with ⟨hn, _, hmn, _, _, _, _, _, _, _, _, h24q_le, hN1, hN_le, _⟩
  change 2 ≤ n at hn
  change (normalizeCNF ψ₀).length ≤ n at hmn
  have hn_pos : 1 ≤ n := by omega
  have hU100 : 100 ≤ 2 ^ 64 * n ^ 40 :=
    (by norm_num : 100 ≤ 2 ^ 64).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn_pos))
  have hP100 : 100 ≤ 64 * (2 ^ 64 * n ^ 40) ^ 3 :=
    hU100.trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have h10UP : 10 * (2 ^ 64 * n ^ 40) ≤ 64 * (2 ^ 64 * n ^ 40) ^ 3 :=
    Nat.mul_le_mul (by omega) (Nat.le_self_pow (by omega) _)
  have hnU : n ≤ 2 ^ 64 * n ^ 40 :=
    (Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h24qU : 2 ^ (4 * obddLiftQ (amNumBlocks n (amB 3 ψ₀))
      (amBlockSize n (normalizeCNF ψ₀).length (amB 3 ψ₀))) ≤ 2 ^ 64 * n ^ 40 :=
    h24q_le.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right hn_pos (by omega)))
  have hNU : indNumVars (amNumBlocks n (amB 3 ψ₀))
      (amBlockSize n (normalizeCNF ψ₀).length (amB 3 ψ₀))
      (4 * obddLiftQ (amNumBlocks n (amB 3 ψ₀))
        (amBlockSize n (normalizeCNF ψ₀).length (amB 3 ψ₀))) ≤ 2 ^ 64 * n ^ 40 :=
    hN_le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hΦ1U : (encodeAM 3 ψ₀).length ≤ 2 ^ 64 * n ^ 40 := by
    have h1 := length_amFormula_le (φ := normalizeCNF ψ₀) (b := amB 3 ψ₀) hn hmn
      (vars_length_normalizeCNF_cleanCNF_le φ)
    have hL_le : amWidthL (amB 3 ψ₀) ≤ 4 * n ^ 2 := by
      have hb : amB 3 ψ₀ = n ^ 2 := rfl
      rw [amWidthL_eq, hb]; nlinarith
    have h2 : 16 * n ^ 2 * (amWidthL (amB 3 ψ₀)) ^ 2 ≤ 256 * n ^ 6 := by
      calc 16 * n ^ 2 * (amWidthL (amB 3 ψ₀)) ^ 2
          ≤ 16 * n ^ 2 * (4 * n ^ 2) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_le 2)
        _ = 256 * n ^ 6 := by ring
    exact h1.trans (h2.trans (Nat.mul_le_mul (by norm_num)
      (Nat.pow_le_pow_right hn_pos (by omega))))
  have hpP : segerlindPrime (2 * indNumVars (amNumBlocks n (amB 3 ψ₀))
      (amBlockSize n (normalizeCNF ψ₀).length (amB 3 ψ₀))
      (4 * obddLiftQ (amNumBlocks n (amB 3 ψ₀))
        (amBlockSize n (normalizeCNF ψ₀).length (amB 3 ψ₀)))) ≤ 64 * (2 ^ 64 * n ^ 40) ^ 3 := by
    set N := indNumVars (amNumBlocks n (amB 3 ψ₀))
      (amBlockSize n (normalizeCNF ψ₀).length (amB 3 ψ₀))
      (4 * obddLiftQ (amNumBlocks n (amB 3 ψ₀))
        (amBlockSize n (normalizeCNF ψ₀).length (amB 3 ψ₀)))
    change 1 ≤ N at hN1
    have hps := segerlindPrime_spec (2 * N)
    have hmax : max (2 * N) 1 = 2 * N := max_eq_left (by omega)
    have hp1 : segerlindPrime (2 * N) ≤ 64 * N ^ 3 := by
      have h := hps.2.1; rw [hmax] at h
      have h2 : 8 * (2 * N) ^ 3 = 64 * N ^ 3 := by ring
      omega
    exact hp1.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hNU 3))
  have hmain := length_encCNF_obddHardReduction_of_UP φ (2 ^ 64 * n ^ 40)
    (64 * (2 ^ 64 * n ^ 40) ^ 3) hU100 hP100 h10UP hnU h24qU hNU hΦ1U hpP
  have heq : 2 ^ 54 * (2 ^ 64 * n ^ 40) ^ 27 = 2 ^ 1782 * n ^ 1080 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
  calc (encCNF (obddHardReduction φ)).length
      ≤ 54 * (2 ^ 64 * n ^ 40) ^ 3 * (64 * (2 ^ 64 * n ^ 40) ^ 3) ^ 8 := hmain
    _ = 54 * 2 ^ 48 * (2 ^ 64 * n ^ 40) ^ 27 := by ring
    _ ≤ 2 ^ 54 * (2 ^ 64 * n ^ 40) ^ 27 := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ 1782 * n ^ 1080 := heq

end Papers.lipics_mfcs_2022_59

end

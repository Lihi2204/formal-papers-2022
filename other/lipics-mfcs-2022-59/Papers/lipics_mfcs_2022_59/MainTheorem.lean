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

public import Papers.lipics_mfcs_2022_59.ReductionBounds
public import Papers.lipics_mfcs_2022_59.ReductionPolyTime
public import Papers.lipics_mfcs_2022_59.OBDDProofSystem
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Main Results: Theorem 1 and Corollary 24

This module assembles the full pipeline of *Automating OBDD proofs is NP-hard* into:

* **Theorem 1** (`theorem1_hard_obdd_gap`): a polynomial-time computable reduction
  `obddHardReduction : CNF ℕ → CNF ℕ` such that, letting `n = amN (cleanCNF φ) ≥ 2`:
  - if `φ` is satisfiable, then `obddHardReduction φ` has a polynomial-size resolution refutation
    (size `≤ 2 ^ 940 * n ^ 594`) and therefore a polynomial-size `obddProofSystem` refutation
    (bit-length `≤ 2 ^ 2728 * n ^ 1674`),
  - if `φ` is unsatisfiable, then every `OBDD(∧, weakening)` refutation of `obddHardReduction φ`
    under **any** variable ordering `σ : ℕ → ℕ` has size at least `2 ^ (n / 10)` (and every
    `obddProofSystem` proof word `π` has length at least `2 ^ (n / 10)`).
* **Corollary 24** (`corollary24_automating_obdd_np_hard`): if `OBDD(∧, weakening)` is automatable
  (`obddProofSystem.Automatable`), then `SAT ∈ P encCNF`, `ThreeSAT ∈ P encCNF`, and `P = NP` for
  every encoding `enc : α ↪ List Bool`.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL
open Cslib.BranchingPrograms
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: Satisfiable Upper Bound (Theorem 1(2)) -/

private theorem one_le_two_pow_mul_pow {a b n : ℕ} (hn : 0 < n) : 1 ≤ 2 ^ a * n ^ b :=
  Nat.succ_le_of_lt (Nat.mul_pos (Nat.two_pow_pos a) (Nat.pow_pos hn))

private theorem two_le_two_pow_mul_pow {a b n : ℕ} (ha : a ≠ 0) (hn : 0 < n) :
    2 ≤ 2 ^ a * n ^ b :=
  (Nat.le_self_pow ha 2).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn))

private theorem le_two_pow_mul_pow_of_le {x a₁ a₂ b₁ b₂ n : ℕ}
    (hx : x ≤ 2 ^ a₁ * n ^ b₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hn : 0 < n) :
    x ≤ 2 ^ a₂ * n ^ b₂ :=
  hx.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hn hb))

private theorem bound_obddProof_of_res_abstract {E M s A B : ℕ}
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hM1 : 2 ≤ M)
    (hE : E ≤ A) (hM4 : 180 * (2 * M) ^ 4 ≤ A) (h24s : 24 * s + 132 ≤ A)
    (h4M2 : 4 * M * (2 * M) + 16 ≤ A) (h2s1 : 2 * s + 1 ≤ B) :
    2 * E + 4 * M * (M + 2) +
      (2 * s + 1) * (180 * (M + 2) ^ 4 + 2 * E + 24 * s + 132) + 16 ≤
      8 * A * B := by
  have hM2 : M + 2 ≤ 2 * M := by omega
  have hM4' : 180 * (M + 2) ^ 4 ≤ A :=
    (Nat.mul_le_mul_left 180 (Nat.pow_le_pow_left hM2 4)).trans hM4
  have h4M2' : 4 * M * (M + 2) + 16 ≤ A :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * M) hM2) 16).trans h4M2
  have hinner : 180 * (M + 2) ^ 4 + 2 * E + 24 * s + 132 ≤ 4 * A := by omega
  have hprod : (2 * s + 1) * (180 * (M + 2) ^ 4 + 2 * E + 24 * s + 132) ≤ 4 * A * B := by
    calc (2 * s + 1) * (180 * (M + 2) ^ 4 + 2 * E + 24 * s + 132)
        ≤ B * (4 * A) := Nat.mul_le_mul h2s1 hinner
      _ = 4 * A * B := by ring
  have hfront : 2 * E + 4 * M * (M + 2) + 16 ≤ 3 * A := by omega
  have h3AB : 3 * A ≤ 3 * A * B := Nat.le_mul_of_pos_right _ hB1
  have h78 : 3 * A * B + 4 * A * B ≤ 8 * A * B := by
    have : 1 ≤ A * B := Nat.mul_pos hA1 hB1
    nlinarith
  omega

/-- **Theorem 1 (Resolution upper bound)**: if `φ` is satisfiable, then `obddHardReduction φ`
admits a resolution refutation of size at most `2 ^ 940 * (amN (cleanCNF φ)) ^ 594`. -/
theorem theorem1_sat_resolution {φ : CNF ℕ} (hsat : φ.Satisfiable) :
    RefutableInSize (obddHardReduction φ) (2 ^ 940 * (amN (cleanCNF φ)) ^ 594) := by
  set ψ₀ := cleanCNF φ
  set n := amN ψ₀
  set m := (normalizeCNF ψ₀).length
  set b := amB 3 ψ₀
  set L := amWidthL b
  set K := amNumBlocks n b
  set ℓ := amBlockSize n m b
  set q := obddLiftQ K ℓ
  set N := indNumVars K ℓ (4 * q)
  set Φ₁ := encodeAM 3 ψ₀
  set Φ₂ := cnfComposeInd K ℓ (4 * q) Φ₁
  have hpb := obddHardReduction_param_bounds φ
  rcases hpb with ⟨hn, hm1, hmn, _, hℓ1, _, _, _, _, _, _, h24q_le, hN1, hN_le, _⟩
  change 2 ≤ n at hn
  change 1 ≤ m at hm1
  change m ≤ n at hmn
  change 1 ≤ ℓ at hℓ1
  change 2 ^ (4 * q) ≤ 2 ^ 56 * n ^ 36 at h24q_le
  change 1 ≤ N at hN1
  change N ≤ 2 ^ 61 * n ^ 40 at hN_le
  have hsat₀ : ψ₀.Satisfiable := (satisfiable_cleanCNF_iff φ).2 hsat
  have hth6 := theorem6_blockWidth_hardness 3 ψ₀
  have hbw1 := hth6.2.2.2.1 hsat₀
  obtain ⟨ls₂, hp₂, hnil₂, hlen₂⟩ := theorem8_composeInd_resolution hbw1
  have hL_le : L ≤ 4 * n ^ 2 := by
    have hb_eq : b = n ^ 2 := rfl
    rw [show L = 3 * b + 2 from amWidthL_eq b, hb_eq]; nlinarith
  have hs1_le : 4 * L * m + (n * L + 1) * (2 * L * (n + 2) + 4 * L) + 2 * n + 1 ≤
      150 * n ^ 6 := by
    have h1 : 4 * L * m ≤ 16 * n ^ 3 := by
      calc 4 * L * m ≤ 4 * (4 * n ^ 2) * n :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hL_le) hmn
        _ = 16 * n ^ 3 := by ring
    have h1' : 16 * n ^ 3 ≤ 16 * n ^ 6 :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (by omega))
    have h2a : n * L + 1 ≤ 5 * n ^ 3 := by
      have h : n * L ≤ 4 * n ^ 3 := by
        calc n * L ≤ n * (4 * n ^ 2) := Nat.mul_le_mul_left n hL_le
          _ = 4 * n ^ 3 := by ring
      have h1n : 1 ≤ n ^ 3 := Nat.pow_pos (by omega)
      omega
    have h2b : 2 * L * (n + 2) + 4 * L ≤ 24 * n ^ 3 := by
      have hn4 : n + 4 ≤ 3 * n := by omega
      calc 2 * L * (n + 2) + 4 * L = 2 * L * (n + 4) := by ring
        _ ≤ 2 * (4 * n ^ 2) * (3 * n) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL_le) hn4
        _ = 24 * n ^ 3 := by ring
    have h2 : (n * L + 1) * (2 * L * (n + 2) + 4 * L) ≤ 120 * n ^ 6 := by
      calc (n * L + 1) * (2 * L * (n + 2) + 4 * L)
          ≤ (5 * n ^ 3) * (24 * n ^ 3) := Nat.mul_le_mul h2a h2b
        _ = 120 * n ^ 6 := by ring
    have h3 : 2 * n + 1 ≤ 14 * n ^ 6 := by
      have hn6 : n ≤ n ^ 6 := Nat.le_self_pow (by omega) n
      have h1n : 1 ≤ n ^ 6 := Nat.pow_pos (by omega)
      omega
    omega
  have hs2_le : ls₂.length ≤ 2 ^ 177 * n ^ 114 := by
    have hpow3 : (2 ^ (4 * q)) ^ 3 ≤ 2 ^ 168 * n ^ 108 := by
      calc (2 ^ (4 * q)) ^ 3 ≤ (2 ^ 56 * n ^ 36) ^ 3 := Nat.pow_le_pow_left h24q_le 3
        _ = 2 ^ 168 * n ^ 108 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
    have h450 : 3 * (2 ^ 168 * n ^ 108) * (150 * n ^ 6) ≤ 2 ^ 177 * n ^ 114 := by
      have hmul : 3 * (2 ^ 168 * n ^ 108) * (150 * n ^ 6) =
          450 * 2 ^ 168 * (n ^ 108 * n ^ 6) := by ring
      rw [hmul, ← pow_add]
      have h2_9 : 450 ≤ 2 ^ 9 := by norm_num
      calc 450 * 2 ^ 168 * n ^ 114
          ≤ 2 ^ 9 * 2 ^ 168 * n ^ 114 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2_9)
        _ = 2 ^ 177 * n ^ 114 := by rw [← pow_add]
    exact hlen₂.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 3 hpow3) hs1_le).trans h450)
  have hvars_Φ₂ : ∀ c ∈ Φ₂, ∀ l ∈ c, l.1 < N :=
    vars_cnfComposeInd_lt (by omega : 0 < ℓ) hth6.2.2.1
  have hres₂ : RefutableInSize Φ₂ (2 ^ 177 * n ^ 114) := ⟨ls₂, hp₂, hnil₂, hs2_le⟩
  have hcor := corollary23_resolution hN1 hvars_Φ₂ hres₂
  obtain ⟨ls₃, hp₃, hnil₃, hlen₃⟩ := hcor
  refine ⟨ls₃, hp₃, hnil₃, hlen₃.trans ?_⟩
  have hN12 : N ^ 12 ≤ 2 ^ 732 * n ^ 480 := by
    calc N ^ 12 ≤ (2 ^ 61 * n ^ 40) ^ 12 := Nat.pow_le_pow_left hN_le 12
      _ = 2 ^ 732 * n ^ 480 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hs2_plus : 2 ^ 177 * n ^ 114 + 1 ≤ 2 ^ 178 * n ^ 114 := by
    have hpos : 1 ≤ 2 ^ 177 * n ^ 114 := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by omega))
    have h2 : 2 ^ 177 * n ^ 114 + 2 ^ 177 * n ^ 114 = 2 ^ 178 * n ^ 114 := by
      have : 2 ^ 178 = 2 ^ 177 + 2 ^ 177 := by rw [pow_succ, Nat.mul_two]
      rw [this, Nat.add_mul]
    omega
  have hrearr : ∀ a b c d e : ℕ, a * (b * d) * (c * e) = (a * b * c) * (d * e) :=
    fun _ _ _ _ _ => by ring
  calc 2 ^ 30 * N ^ 12 * (2 ^ 177 * n ^ 114 + 1)
      ≤ 2 ^ 30 * (2 ^ 732 * n ^ 480) * (2 ^ 178 * n ^ 114) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hN12) hs2_plus
    _ = (2 ^ 30 * 2 ^ 732 * 2 ^ 178) * (n ^ 480 * n ^ 114) := hrearr _ _ _ _ _
    _ = 2 ^ 940 * n ^ 594 := by rw [← pow_add, ← pow_add, ← pow_add]

/-- **Theorem 1 (`obddProofSystem` upper bound)**: if `φ` is satisfiable, then
`obddHardReduction φ` has an `obddProofSystem` proof word `π` of length at most
`2 ^ 2728 * (amN (cleanCNF φ)) ^ 1674`. -/
theorem theorem1_sat_obddProofSystem {φ : CNF ℕ} (hsat : φ.Satisfiable) :
    ∃ π : List Bool, obddProofSystem π = obddHardReduction φ ∧
      π.length ≤ 2 ^ 2728 * (amN (cleanCNF φ)) ^ 1674 := by
  set n := amN (cleanCNF φ)
  have hn : 2 ≤ n := amN_cleanCNF_ge_two φ
  have hres := theorem1_sat_resolution hsat
  have hvars := vars_obddHardReduction_lt φ
  have henc := length_encCNF_obddHardReduction_le φ
  set M := (2 ^ 189 * n ^ 120) ^ 2
  set s := 2 ^ 940 * n ^ 594
  obtain ⟨π, hπ, hlen⟩ := obddProofSystem_of_resolution hvars hres
  refine ⟨π, hπ, hlen.trans ?_⟩
  have hM_eq : M = 2 ^ 378 * n ^ 240 := by
    unfold M; rw [mul_pow, ← pow_mul, ← pow_mul]
  have h2M_eq : 2 * M = 2 ^ 379 * n ^ 240 := by
    rw [hM_eq, ← mul_assoc, ← pow_succ']
  have hpow_le : ∀ {a b c d : ℕ}, a ≤ b → c ≤ d → 2 ^ a * n ^ c ≤ 2 ^ b * n ^ d :=
    fun hab hcd => Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hab)
      (Nat.pow_le_pow_right (by omega) hcd)
  set A := 2 ^ 1782 * n ^ 1080
  set B := 2 ^ 942 * n ^ 594
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  have hA1 : 1 ≤ A := one_le_two_pow_mul_pow hn0
  have hB1 : 1 ≤ B := one_le_two_pow_mul_pow hn0
  have hM1 : 2 ≤ M := by
    rw [hM_eq]
    exact two_le_two_pow_mul_pow (by decide) hn0
  have hM4 : 180 * (2 * M) ^ 4 ≤ A := by
    rw [h2M_eq, mul_pow, ← pow_mul, ← pow_mul,
      show 379 * 4 = 1516 by decide, show 240 * 4 = 960 by decide]
    have h1 : 180 * (2 ^ 1516 * n ^ 960) ≤ 2 ^ 8 * (2 ^ 1516 * n ^ 960) :=
      Nat.mul_le_mul_right _ (by decide)
    have h2 : 2 ^ 8 * (2 ^ 1516 * n ^ 960) = 2 ^ 1524 * n ^ 960 := by
      rw [← mul_assoc, ← pow_add, show 8 + 1516 = 1524 by decide]
    exact h1.trans (h2.le.trans (hpow_le (by decide) (by decide)))
  have h24s : 24 * s + 132 ≤ A := by
    have hs1 : 1 ≤ s := one_le_two_pow_mul_pow hn0
    have h1 : 24 * s + 132 ≤ 2 ^ 8 * s := by omega
    have h2 : 2 ^ 8 * (2 ^ 940 * n ^ 594) = 2 ^ 948 * n ^ 594 := by
      rw [← mul_assoc, ← pow_add, show 8 + 940 = 948 by decide]
    exact h1.trans (h2.le.trans (hpow_le (by decide) (by decide)))
  have h4M2 : 4 * M * (2 * M) + 16 ≤ A := by
    have h1 : 4 * M * (2 * M) + 16 ≤ 2 ^ 4 * M ^ 2 := by
      have hM2 : 1 ≤ M ^ 2 := Nat.pow_pos (by omega)
      nlinarith
    have h2 : 2 ^ 4 * M ^ 2 = 2 ^ 760 * n ^ 480 := by
      rw [hM_eq, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
        show 378 * 2 = 756 by decide, show 240 * 2 = 480 by decide, show 4 + 756 = 760 by decide]
    exact h1.trans (h2.le.trans (hpow_le (by decide) (by decide)))
  have h2s1 : 2 * s + 1 ≤ B := by
    have hs1 : 1 ≤ s := one_le_two_pow_mul_pow hn0
    have h1 : 2 * s + 1 ≤ 2 ^ 2 * s := by omega
    have h2 : 2 ^ 2 * (2 ^ 940 * n ^ 594) = 2 ^ 942 * n ^ 594 := by
      rw [← mul_assoc, ← pow_add, show 2 + 940 = 942 by decide]
    exact h1.trans h2.le
  have hab := bound_obddProof_of_res_abstract hA1 hB1 hM1 henc hM4 h24s h4M2 h2s1
  have h8AB : 8 * A * B = 2 ^ 2727 * n ^ 1674 := by
    unfold A B
    have h8 : (8 : ℕ) = 2 ^ 3 := by decide
    have hrearr : ∀ a b c d e : ℕ, a * (b * d) * (c * e) = (a * b * c) * (d * e) :=
      fun _ _ _ _ _ => by ring
    rw [h8, hrearr, ← pow_add, ← pow_add, ← pow_add,
      show 3 + 1782 + 942 = 2727 by decide, show 1080 + 594 = 1674 by decide]
  exact hab.trans (h8AB.le.trans (hpow_le (by decide) le_rfl))

/-! ### Part 2: Unsatisfiable Exponential Lower Bound (Theorem 1(3)) -/

private theorem isOBDD_of_mem_isOBDDProof {V : Type*} {rank : V → ℕ} {φ : CNF V}
    {ds : List (BranchingProgram V Bool)} (h : IsOBDDProof rank φ ds)
    {D : BranchingProgram V Bool} (hD : D ∈ ds) : IsOBDD rank D := by
  induction h with
  | nil => cases hD
  | axiomClause _ hord _ _ ih =>
    rcases List.mem_cons.1 hD with rfl | hmem
    · exact hord
    · exact ih hmem
  | conj _ hord _ _ _ ih =>
    rcases List.mem_cons.1 hD with rfl | hmem
    · exact hord
    · exact ih hmem
  | weaken _ hord _ _ ih =>
    rcases List.mem_cons.1 hD with rfl | hmem
    · exact hord
    · exact ih hmem

/-- **Theorem 1 (All-orders OBDD exponential lower bound)**: if `φ` is unsatisfiable, then every
`OBDD(∧, weakening)` refutation of `obddHardReduction φ` under **any** injective variable ordering
`σ : ℕ → ℕ` has size at least `2 ^ (amN (cleanCNF φ) / 10)`. -/
theorem theorem1_unsat_obdd_lower_bound {φ : CNF ℕ} (hunsat : ¬ φ.Satisfiable)
    {σ : ℕ → ℕ} (hσ : Function.Injective σ)
    {ds : List (BranchingProgram ℕ Bool)}
    (href : IsOBDDRefutation σ (obddHardReduction φ) ds) :
    2 ^ (amN (cleanCNF φ) / 10) ≤ obddProofSize ds := by
  set ψ₀ := cleanCNF φ
  set n := amN ψ₀
  by_cases hn10 : n < 10
  · have hdiv : n / 10 = 0 := Nat.div_eq_of_lt hn10
    rw [hdiv, pow_zero]
    obtain ⟨Dbot, hDbot_mem, _⟩ := href.2
    have hDpos : 1 ≤ Dbot.size := by have := Dbot.start.isLt; omega
    exact hDpos.trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.2 ⟨Dbot, hDbot_mem, rfl⟩))
  · push Not at hn10
    set m := (normalizeCNF ψ₀).length
    set b := amB 3 ψ₀
    set K := amNumBlocks n b
    set ℓ := amBlockSize n m b
    set q := obddLiftQ K ℓ
    set N := indNumVars K ℓ (4 * q)
    set Φ₁ := encodeAM 3 ψ₀
    set Φ₂ := cnfComposeInd K ℓ (4 * q) Φ₁
    have hpb := obddHardReduction_param_bounds φ
    rcases hpb with ⟨hn, _, _, hK1, hℓ1, hℓ_le, _, _, hbK, hq22, h2q_ge, _, hN1, _, _⟩
    change 2 ≤ n at hn
    change 1 ≤ K at hK1
    change 1 ≤ ℓ at hℓ1
    change ℓ ≤ 5 * n + 4 at hℓ_le
    change b ≤ K at hbK
    change 22 ≤ q at hq22
    change 64 * (2 * max K ℓ) * K ^ 2 ≤ 2 ^ q at h2q_ge
    change 1 ≤ N at hN1
    have hunsat₀ : ¬ ψ₀.Satisfiable := fun h => hunsat ((satisfiable_cleanCNF_iff φ).1 h)
    have hth6 := theorem6_blockWidth_hardness 3 ψ₀
    have hhard : ¬ RefutableInBlockWidth (fun v => v / ℓ) Φ₁ b := hth6.2.2.2.2 hunsat₀
    have hvars_Φ₁ : ∀ c ∈ Φ₁, ∀ l ∈ c, l.1 < K * ℓ := hth6.2.2.1
    have hvars_Φ₂ : ∀ c ∈ Φ₂, ∀ l ∈ c, l.1 < N :=
      vars_cnfComposeInd_lt (by omega : 0 < ℓ) hvars_Φ₁
    obtain ⟨ds₁, href₁, hsz₁⟩ :=
      corollary23_obdd hN1 hvars_Φ₂ Function.injective_id (fun _ _ _ _ h => hσ h) href
    -- Key exponent comparison: `(n / 10) * (6 * ℓ + 11) + 1 ≤ q * (b / 3)`.
    have hexp : (n / 10) * (6 * ℓ + 11) + 1 ≤ q * (b / 3) := by
      have h6ℓ : 6 * ℓ + 11 ≤ 34 * n := by omega
      have hb_eq : b = n ^ 2 := rfl
      have h10 : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
      have h3 : n ^ 2 ≤ 3 * (n ^ 2 / 3) + 2 := by omega
      have hL : (n / 10) * (6 * ℓ + 11) ≤ (n / 10) * (34 * n) :=
        Nat.mul_le_mul_left _ h6ℓ
      have hR : 22 * (n ^ 2 / 3) ≤ q * (b / 3) := by
        rw [hb_eq]; exact Nat.mul_le_mul_right _ hq22
      nlinarith
    -- Every OBDD refutation of `Φ₂` must have size `≥ 2`; otherwise duplicating `Dbot` contradicts
    -- `obdd_lifting_fixed_order`.
    have hS2 : 2 ≤ obddProofSize ds₁ := by
      by_contra hlt
      push Not at hlt
      obtain ⟨Dbot, hDbot_mem, hDbot_eval⟩ := href₁.2
      have hDpos : 1 ≤ Dbot.size := by have := Dbot.start.isLt; omega
      have hDle : Dbot.size ≤ obddProofSize ds₁ :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map.2 ⟨Dbot, hDbot_mem, rfl⟩)
      have hds1_eq : obddProofSize ds₁ = 1 := by omega
      have hDbot_eq : Dbot.size = 1 := by omega
      have hord_bot : IsOBDD id Dbot := isOBDD_of_mem_isOBDDProof href₁.1 hDbot_mem
      have href₂ : IsOBDDRefutation id Φ₂ (Dbot :: ds₁) :=
        ⟨href₁.1.weaken hord_bot hDbot_mem (fun _ h => h),
          ⟨Dbot, List.mem_cons_self, hDbot_eval⟩⟩
      have hsz₂ : obddProofSize (Dbot :: ds₁) = 2 := by
        rw [obddProofSize_cons]
        omega
      have hlift := obdd_lifting_fixed_order hK1 hℓ1 (by omega : 4 ≤ q) h2q_ge hbK
        hvars_Φ₁ hhard href₂ (by omega)
      rw [hsz₂] at hlift
      have h2eq : 2 * 2 ^ (6 * ℓ + 11) = 2 ^ (6 * ℓ + 12) := by
        rw [← pow_succ']
      rw [h2eq] at hlift
      have hndiv : 1 ≤ n / 10 := by omega
      have hle_exp : 6 * ℓ + 12 ≤ q * (b / 3) := by
        have : 1 * (6 * ℓ + 11) + 1 ≤ (n / 10) * (6 * ℓ + 11) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hndiv) 1
        omega
      have hpow_ge : 2 ^ (6 * ℓ + 12) ≤ 2 ^ (q * (b / 3)) :=
        Nat.pow_le_pow_right (by omega) hle_exp
      omega
    have hlift := obdd_lifting_fixed_order hK1 hℓ1 (by omega : 4 ≤ q) h2q_ge hbK
      hvars_Φ₁ hhard href₁ hS2
    have hpow_chain :
        2 * (2 ^ (n / 10)) ^ (6 * ℓ + 11) < 2 * obddProofSize ds₁ ^ (6 * ℓ + 11) := by
      have h1 : 2 * (2 ^ (n / 10)) ^ (6 * ℓ + 11) = 2 ^ ((n / 10) * (6 * ℓ + 11) + 1) := by
        rw [← pow_mul, ← pow_succ']
      rw [h1]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hexp) hlift
    have hpow_lt : (2 ^ (n / 10)) ^ (6 * ℓ + 11) < obddProofSize ds₁ ^ (6 * ℓ + 11) := by omega
    have hbase_lt : 2 ^ (n / 10) < obddProofSize ds₁ := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (Nat.pow_le_pow_left hge (6 * ℓ + 11)) hpow_lt
    exact (le_of_lt hbase_lt).trans hsz₁

/-- **Theorem 1 (`obddProofSystem` exponential lower bound)**: if `φ` is unsatisfiable, then every
`obddProofSystem` proof word `π` of `obddHardReduction φ` has bit-length at least
`2 ^ (amN (cleanCNF φ) / 10)`. -/
theorem theorem1_unsat_obddProofSystem_lower_bound {φ : CNF ℕ} (hunsat : ¬ φ.Satisfiable)
    {π : List Bool} (hπ : obddProofSystem π = obddHardReduction φ) :
    2 ^ (amN (cleanCNF φ) / 10) ≤ π.length := by
  obtain ⟨σ, ds, hσ, href, hsz⟩ :=
    obddProofSystem_sound_to_isOBDDRefutation (obddHardReduction_ne_default φ) hπ
  exact (theorem1_unsat_obdd_lower_bound hunsat hσ href).trans hsz

/-- **Theorem 1** (Itsykson, MFCS 2022): There exists a polynomial-time computable function
`f : CNF ℕ → CNF ℕ` (`obddHardReduction`) such that, for every `φ : CNF ℕ` with parameter
`n = amN (cleanCNF φ) ≥ 2`:
1. `f` is polynomial-time computable (`ComputableInPolyTime f encCNF encCNF`).
2. If `φ` is satisfiable, then `f φ` has a resolution refutation of size at most
   `2 ^ 940 * n ^ 594` and an `obddProofSystem` proof of bit-length at most `2 ^ 2728 * n ^ 1674`.
3. If `φ` is unsatisfiable, then every `OBDD(∧, weakening)` refutation of `f φ` under any
   injective variable ordering has size at least `2 ^ (n / 10)` (and every `obddProofSystem` proof
   word has length at least `2 ^ (n / 10)`). -/
theorem theorem1_hard_obdd_gap :
    ∃ f : CNF ℕ → CNF ℕ,
      ComputableInPolyTime f encCNF encCNF ∧
      (∀ φ : CNF ℕ, φ.Satisfiable →
        RefutableInSize (f φ) (2 ^ 940 * (amN (cleanCNF φ)) ^ 594) ∧
        ∃ π : List Bool, obddProofSystem π = f φ ∧
          π.length ≤ 2 ^ 2728 * (amN (cleanCNF φ)) ^ 1674) ∧
      (∀ φ : CNF ℕ, ¬ φ.Satisfiable →
        (∀ (σ : ℕ → ℕ) (ds : List (BranchingProgram ℕ Bool)),
          Function.Injective σ → IsOBDDRefutation σ (f φ) ds →
          2 ^ (amN (cleanCNF φ) / 10) ≤ obddProofSize ds) ∧
        (∀ π : List Bool, obddProofSystem π = f φ →
          2 ^ (amN (cleanCNF φ) / 10) ≤ π.length)) :=
  ⟨obddHardReduction, computableInPolyTime_obddHardReduction,
    fun _ hsat => ⟨theorem1_sat_resolution hsat, theorem1_sat_obddProofSystem hsat⟩,
    fun _ hunsat => ⟨fun _ _ hσ href => theorem1_unsat_obdd_lower_bound hunsat hσ href,
      fun _ hπ => theorem1_unsat_obddProofSystem_lower_bound hunsat hπ⟩⟩

/-! ### Part 3: Automating OBDD Proofs Is NP-Hard (Corollary 24) -/

private theorem exists_mul_pow_lt_two_pow_div_ten (C D : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → C * n ^ D < 2 ^ (n / 10) := by
  let s := 10 * (2 * D + 1)
  let M := max (2 * s) (C + 1)
  refine ⟨s * M, fun n hn => ?_⟩
  let m := n / s
  have hs_pos : 0 < s := by positivity
  have hm_ge : M ≤ m := Nat.le_div_iff_mul_le hs_pos |>.2 (by rw [Nat.mul_comm]; exact hn)
  have h2s_le : 2 * s ≤ m := (le_max_left _ _).trans hm_ge
  have hC1_le : C + 1 ≤ m := (le_max_right _ _).trans hm_ge
  have hm_lt_pow : m < 2 ^ m := Nat.lt_two_pow_self
  have hn_lt : n < (2 ^ m) ^ 2 := by
    have hrem : n < s * (m + 1) := by
      have hdm : s * m + n % s = n := Nat.div_add_mod n s
      have hmod : n % s < s := Nat.mod_lt n hs_pos
      have hsm1 : s * (m + 1) = s * m + s := by ring
      omega
    have hm1 : m + 1 ≤ 2 * m := by omega
    have h1 : s * (m + 1) ≤ (2 * s) * m := by
      calc s * (m + 1) ≤ s * (2 * m) := Nat.mul_le_mul_left s hm1
        _ = (2 * s) * m := by ring
    have h2 : (2 * s) * m ≤ m * m := Nat.mul_le_mul_right m h2s_le
    have h3 : m * m ≤ (2 ^ m) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hm_lt_pow.le hm_lt_pow.le
    exact lt_of_lt_of_le hrem (h1.trans (h2.trans h3))
  have hC_lt : C < 2 ^ m := lt_of_lt_of_le (by omega : C < m) hm_lt_pow.le
  have hnD : n ^ D ≤ (2 ^ m) ^ (2 * D) := by
    calc n ^ D ≤ ((2 ^ m) ^ 2) ^ D := Nat.pow_le_pow_left hn_lt.le D
      _ = (2 ^ m) ^ (2 * D) := by rw [← pow_mul]
  have hprod : C * n ^ D < 2 ^ ((2 * D + 1) * m) := by
    have h1 : C * n ^ D < 2 ^ m * (2 ^ m) ^ (2 * D) := by
      have hpos : 0 < (2 ^ m) ^ (2 * D) := Nat.pow_pos (Nat.two_pow_pos m)
      calc C * n ^ D ≤ C * (2 ^ m) ^ (2 * D) := Nat.mul_le_mul_left C hnD
        _ < 2 ^ m * (2 ^ m) ^ (2 * D) := Nat.mul_lt_mul_of_pos_right hC_lt hpos
    have h2 : 2 ^ m * (2 ^ m) ^ (2 * D) = 2 ^ ((2 * D + 1) * m) := by
      rw [← pow_succ', ← pow_mul, Nat.mul_comm]
    rwa [h2] at h1
  have hexp_le : (2 * D + 1) * m ≤ n / 10 := by
    have hsm : s * m ≤ n := Nat.mul_div_le n s
    have hmul : 10 * ((2 * D + 1) * m) ≤ n := by
      calc 10 * ((2 * D + 1) * m) = s * m := by ring
        _ ≤ n := hsm
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact hmul)
  exact lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by omega) hexp_le)

private theorem poly_eval_le_const_mul_pow (p : Polynomial ℕ) {X : ℕ} (hX : 1 ≤ X) :
    p.eval X ≤
      ((Finset.range (p.natDegree + 1)).sum (fun i => p.coeff i) + 1) * X ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * X ^ i ≤
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * X ^ p.natDegree := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX hi')
  rw [← Finset.sum_mul] at hsum
  exact hsum.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- **Corollary 24** (Itsykson, MFCS 2022): If the `OBDD(∧, weakening)` proof system is automatable
(`ProofSystem.Automatable obddProofSystem`), then `SAT ∈ P encCNF`, `ThreeSAT ∈ P encCNF`, and
`P enc = NP enc` for every encoding `enc : α ↪ List Bool`. -/
theorem corollary24_automating_obdd_np_hard (hauto : ProofSystem.Automatable obddProofSystem) :
    SAT ∈ P encCNF ∧ ThreeSAT ∈ P encCNF ∧
    ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc := by
  obtain ⟨d, p, hdp⟩ := hauto
  set C_p := (Finset.range (p.natDegree + 1)).sum (fun i => p.coeff i) + 1
  set D_p := p.natDegree
  set C_T := C_p * (2 ^ 2729) ^ D_p
  set D_T := 1674 * D_p
  obtain ⟨N₀, hN₀⟩ := exists_mul_pow_lt_two_pow_div_ten C_T D_T
  let fPad : CNF ℕ → CNF ℕ := fun φ => padCNF N₀ φ
  let fRed : CNF ℕ → CNF ℕ := fun φ => obddHardReduction (fPad φ)
  let fN : CNF ℕ → ℕ := fun φ => amN (cleanCNF (fPad φ))
  let fBudget : CNF ℕ → ℕ := fun φ => C_T * (fN φ) ^ D_T
  let decSAT : CNF ℕ → Bool := fun φ =>
    match Universal.runWord d (encCNF (fRed φ)) (fBudget φ) with
    | none => false
    | some π => obddProofSystem π == fRed φ
  have hSAT_mem_P : SAT ∈ P encCNF := by
    refine mem_P.2 ⟨decSAT, ?_, ?_⟩
    · -- Polynomial-time computability of `decSAT`
      have hpad : ComputableInPolyTime fPad encCNF encCNF := computableInPolyTime_padCNF N₀
      have hred : ComputableInPolyTime fRed encCNF encCNF :=
        hpad.trans computableInPolyTime_obddHardReduction
      have hclean : ComputableInPolyTime (fun φ => cleanCNF (fPad φ)) encCNF encCNF :=
        hpad.trans (computableInPolyTime_padCNF 0)
      have hvarsLen : ComputableInPolyTime (fun φ => (cleanCNF (fPad φ)).vars.length)
          encCNF encUnary := CNF.computableInPolyTime_vars_length hclean
      have hfN : ComputableInPolyTime fN encCNF encUnary := by
        have hle := unary_le' hvarsLen (const 2)
        have hite := ite_decide hle (const 2) hvarsLen
        have heq : (fun φ => if (cleanCNF (fPad φ)).vars.length ≤ 2 then 2
            else (cleanCNF (fPad φ)).vars.length) = fN := by
          funext φ
          dsimp only [fN]
          rw [amN_eq]
          by_cases h : (cleanCNF (fPad φ)).vars.length ≤ 2
          · simp [h]
          · simp [max_eq_left (Nat.le_of_not_le h), h]
        rwa [← heq]
      have hbudget : ComputableInPolyTime fBudget encCNF encUnary :=
        unary_mul' (const C_T) (hfN.trans (unary_pow D_T))
      have hencWord : ComputableInPolyTime (fun φ => encCNF (fRed φ)) encCNF encBits :=
        hred.trans (ComputableInPolyTime.of_eq fun _ => rfl)
      have hrun : ComputableInPolyTime
          (fun φ => Universal.runWord d (encCNF (fRed φ)) (fBudget φ))
          encCNF (encOption encBits) :=
        Universal.computableInPolyTime_runWord (const d) hencWord hbudget
      have hcheck : ComputableInPolyTime
          (fun q : CNF ℕ × List Bool => obddProofSystem q.2 == fRed q.1)
          (encPair encCNF encBits) encBool :=
        ComputableInPolyTime.beq
          ((snd encCNF encBits).trans obddProofSystem.computable)
          ((fst encCNF encBits).trans hred)
      have hdec := hrun.optionElimWithInput
        (body := fun (φ : CNF ℕ) (π : List Bool) => obddProofSystem π == fRed φ)
        (const false) hcheck
      have heq : (fun φ => (Universal.runWord d (encCNF (fRed φ)) (fBudget φ)).elim
          false (fun π => obddProofSystem π == fRed φ)) = decSAT := by
        funext φ
        dsimp only [decSAT]
        cases Universal.runWord d (encCNF (fRed φ)) (fBudget φ) <;> rfl
      rwa [← heq]
    · -- Correctness: `φ ∈ SAT ↔ decSAT φ = true`
      intro φ
      have hN_ge : N₀ ≤ fN φ := amN_cleanCNF_padCNF_ge N₀ φ
      have hn2 : 2 ≤ fN φ := amN_cleanCNF_ge_two (fPad φ)
      constructor
      · intro hsat
        have hsat_pad : (fPad φ).Satisfiable := (satisfiable_padCNF_iff N₀ φ).2 hsat
        obtain ⟨π₀, hπ₀_eq, hπ₀_len⟩ := theorem1_sat_obddProofSystem hsat_pad
        have hsum_le : (encCNF (obddHardReduction (fPad φ))).length + π₀.length ≤
            2 ^ 2729 * (amN (cleanCNF (fPad φ))) ^ 1674 := by
          have hm0 : 0 < amN (cleanCNF (fPad φ)) := Nat.lt_of_lt_of_le (by decide) hn2
          have h1 : (encCNF (obddHardReduction (fPad φ))).length ≤
              2 ^ 2728 * (amN (cleanCNF (fPad φ))) ^ 1674 :=
            le_two_pow_mul_pow_of_le (length_encCNF_obddHardReduction_le (fPad φ))
              (by decide) (by decide) hm0
          have h2 : ∀ a x : ℕ, 2 ^ a * x + 2 ^ a * x = 2 ^ (a + 1) * x := fun a x => by
            rw [pow_succ, Nat.mul_two, Nat.add_mul]
          have h2' := h2 2728 ((amN (cleanCNF (fPad φ))) ^ 1674)
          rw [show 2728 + 1 = 2729 by decide] at h2'
          exact (Nat.add_le_add h1 hπ₀_len).trans h2'.le
        have hX_pos : 1 ≤ 2 ^ 2729 * (amN (cleanCNF (fPad φ))) ^ 1674 :=
          one_le_two_pow_mul_pow (Nat.lt_of_lt_of_le (by decide) hn2)
        have ht_le : p.eval ((encCNF (fRed φ)).length + π₀.length) ≤ fBudget φ := by
          have hmono : p.eval ((encCNF (obddHardReduction (fPad φ))).length + π₀.length) ≤
              p.eval (2 ^ 2729 * (amN (cleanCNF (fPad φ))) ^ 1674) := by
            rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
            exact Finset.sum_le_sum fun i _ =>
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_le i)
          have hpoly := poly_eval_le_const_mul_pow p hX_pos
          have heq_pow : C_p * (2 ^ 2729 * (amN (cleanCNF (fPad φ))) ^ 1674) ^ D_p =
              C_T * (amN (cleanCNF (fPad φ))) ^ D_T := by
            unfold C_T D_T
            rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_mul]
          exact hmono.trans (hpoly.trans heq_pow.le)
        obtain ⟨π, hrun_eq, hπ_eq⟩ := hdp (fRed φ) π₀ hπ₀_eq
        have hrun_bud : Universal.runWord d (encCNF (fRed φ)) (fBudget φ) = some π :=
          Universal.runWord_mono ht_le hrun_eq
        dsimp only [decSAT]
        rw [hrun_bud]
        exact beq_iff_eq.2 hπ_eq
      · intro hdec
        cases hrun : Universal.runWord d (encCNF (fRed φ)) (fBudget φ) with
        | none =>
          have hdec' : (match Universal.runWord d (encCNF (fRed φ)) (fBudget φ) with
              | none => false | some π => obddProofSystem π == fRed φ) = true := hdec
          rw [hrun] at hdec'; cases hdec'
        | some π =>
          have hdec' : (match Universal.runWord d (encCNF (fRed φ)) (fBudget φ) with
              | none => false | some π => obddProofSystem π == fRed φ) = true := hdec
          rw [hrun] at hdec'
          have hπ_eq : obddProofSystem π = fRed φ := beq_iff_eq.1 hdec'
          have hπ_len : π.length ≤ fBudget φ := Universal.length_le_of_runWord_eq_some hrun
          by_contra hunsat
          have hunsat_pad : ¬ (fPad φ).Satisfiable :=
            fun h => hunsat ((satisfiable_padCNF_iff N₀ φ).1 h)
          have hlb : 2 ^ (fN φ / 10) ≤ π.length :=
            theorem1_unsat_obddProofSystem_lower_bound hunsat_pad hπ_eq
          have hstrict : fBudget φ < 2 ^ (fN φ / 10) := hN₀ (fN φ) hN_ge
          omega
  have hPNP : ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc :=
    fun enc => CookLevin.SAT_npComplete.P_eq_NP_of_mem_P hSAT_mem_P enc
  have h3SAT_mem_P : ThreeSAT ∈ P encCNF :=
    hPNP encCNF ▸ ThreeSAT_npComplete.1
  exact ⟨hSAT_mem_P, h3SAT_mem_P, fun enc => hPNP enc⟩

end Papers.lipics_mfcs_2022_59

end

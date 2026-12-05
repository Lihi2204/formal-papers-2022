module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronen Shaltiel and Emanuele Viola, "On
   Hardness Assumptions Needed for "Extreme High-End" PRGs and Fast Derandomization",
   lipics-itcs-2022-116, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.116. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Crypto.Primitives.PRG.Deterministic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Tactic

/-!
# Core Definitions and Basic Propositions

This module formalizes the foundational definitions and basic propositions of Shaltiel and Viola
(ITCS 2022):

* **Definition 1**: Pseudorandom generators (`IsEpsPRGFor`, `IsEpsPRG`, `IsDefaultPRG`), together
  with equivalence to `Cslib.Crypto.PRG.Generator.advantage`.
* **Proposition 2**: Standard deterministic simulation of randomized algorithms via PRGs
  (`prgMajorityDecider`, `proposition2_derandomization_correct`,
  `proposition2_derandomization_time`).
* **Definition 3**: Extreme high-end PRGs (`IsExtremeHighEndPRG`).
* **Definition 6**: PRG breaking and `ρ`-hard-function breaking (`EpsPRGBreaks`, `agreementProb`,
  `RhoHardFnBreaks`, `HardFnBreaks`, `IsRhoHardFnFor`).
* **Definition 7**: Black-box proofs for PRGs, PEGs, and hardness amplification
  (`BlackBoxHardFnToPRGProof`, `BlackBoxHardFnToHardFnProof`, `BlackBoxHardFnToPEGProof`,
  `MakesAtMostQueries`), using `Cslib.DecisionTree` for adaptive oracle procedures.
* **Proposition 8**: Query-to-hardness-loss tradeoff for oracle-circuit reductions
  (`proposition8_oracle_circuit_hardness_loss`), using `Cslib.Circuits.Boolean.inlineOracle`.
* **Definition 10**: Fixing cost `Fix_j(Con)` (`imageSet`, `imageIndicator`, `fixProb`,
  `CanFixWithCost`, `fixCost`).
* **Definition 13**: Pseudo-entropy generators (`IsPEGFor`, `PEGBreaks`).
-/

public section

namespace Papers.lipics_itcs_2022_116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Filter

/-! ### Finite-Domain Cardinality and Uniform-Fraction Helpers -/

/-- Cardinality of `BitString n` is `2 ^ n`. -/
theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Cardinality of `BooleanFunction ℓ` is `2 ^ (2 ^ ℓ)`. -/
theorem card_booleanFunction (ℓ : ℕ) : Fintype.card (BooleanFunction ℓ) = 2 ^ (2 ^ ℓ) := by
  rw [Fintype.card_fun, Fintype.card_bool, card_bitString]

/-- Fraction of elements in a finite type `α` satisfying a predicate `P`. -/
@[expose] noncomputable def uniformFrac {α : Type*} [Fintype α] (P : α → Prop) : ℝ :=
  let _ : DecidablePred P := Classical.decPred P
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)

/-- Characterization of `uniformFrac P` for any decidable instance on `P`. -/
theorem uniformFrac_eq {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    uniformFrac P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold uniformFrac
  dsimp only
  congr 1
  congr 1
  congr 1
  ext x
  simp

/-- Monotonicity of `uniformFrac`. -/
theorem uniformFrac_mono {α : Type*} [Fintype α] {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : uniformFrac P ≤ uniformFrac Q := by
  classical
  rw [uniformFrac_eq, uniformFrac_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x (Finset.mem_filter.mp hx).2⟩

/-! ### Definition 1: Pseudorandom Generators -/

/-- Acceptance probability of a Boolean function `D` on uniform `m`-bit strings. -/
@[expose] noncomputable def uniformAcceptProb {m : ℕ} (D : BooleanFunction m) : ℝ :=
  ((Finset.univ.filter (fun z : BitString m => D z = true)).card : ℝ) / (2 : ℝ) ^ m

/-- Characterization of `uniformAcceptProb`. -/
theorem uniformAcceptProb_eq {m : ℕ} (D : BooleanFunction m) :
    uniformAcceptProb D =
      ((Finset.univ.filter (fun z : BitString m => D z = true)).card : ℝ) / (2 : ℝ) ^ m := rfl

/-- Acceptance probability of `D ∘ G` on uniform `r`-bit seeds. -/
@[expose] noncomputable def prgAcceptProb {r m : ℕ} (G : BitString r → BitString m)
    (D : BooleanFunction m) : ℝ :=
  ((Finset.univ.filter (fun y : BitString r => D (G y) = true)).card : ℝ) / (2 : ℝ) ^ r

/-- Characterization of `prgAcceptProb`. -/
theorem prgAcceptProb_eq {r m : ℕ} (G : BitString r → BitString m) (D : BooleanFunction m) :
    prgAcceptProb G D =
      ((Finset.univ.filter (fun y : BitString r => D (G y) = true)).card : ℝ) / (2 : ℝ) ^ r := rfl

/-- **Definition 1 (PRGs for a single test).** `G : {0,1}^r → {0,1}^m` is an `ε`-PRG for
`D : {0,1}^m → {0,1}` if `|Pr[D(G(U_r)) = 1] - Pr[D(U_m) = 1]| ≤ ε`. -/
@[expose] def IsEpsPRGFor {r m : ℕ} (G : BitString r → BitString m) (D : BooleanFunction m)
    (ε : ℝ) : Prop :=
  |prgAcceptProb G D - uniformAcceptProb D| ≤ ε

/-- Characterization of `IsEpsPRGFor`. -/
theorem isEpsPRGFor_iff {r m : ℕ} (G : BitString r → BitString m) (D : BooleanFunction m)
    (ε : ℝ) :
    IsEpsPRGFor G D ε ↔ |prgAcceptProb G D - uniformAcceptProb D| ≤ ε := Iff.rfl

/-- **Definition 1 (PRGs for a class of tests).** `G` is an `ε`-PRG for a class `𝒟` if it is an
`ε`-PRG for every `D ∈ 𝒟`. -/
@[expose] def IsEpsPRG {r m : ℕ} (G : BitString r → BitString m) (𝒟 : Set (BooleanFunction m))
    (ε : ℝ) : Prop :=
  ∀ D ∈ 𝒟, IsEpsPRGFor G D ε

/-- The class of `m`-bit Boolean functions computable by De Morgan circuits of size at most `s`. -/
@[expose] def CircuitClass (m s : ℕ) : Set (BooleanFunction m) :=
  { D | complexity interpretation (single D) ≤ s }

/-- **Definition 1 (Default PRG).** Default parameters `ε = 1/10` and circuits of size `m`. -/
@[expose] def IsDefaultPRG {r m : ℕ} (G : BitString r → BitString m) : Prop :=
  IsEpsPRG G (CircuitClass m m) (1 / 10)

/-- Equivalence between `IsEpsPRGFor` and `Cslib.Crypto.PRG.Generator.advantage`. -/
theorem isEpsPRGFor_iff_advantage_le {r m : ℕ} (G : BitString r → BitString m)
    (D : BooleanFunction m) (ε : ℝ) :
    IsEpsPRGFor G D ε ↔
      (Cslib.Crypto.PRG.Generator.mk G).advantage (fun y => PMF.pure (D y)) ≤ ε := by
  rw [Cslib.Crypto.PRG.Generator.advantage_pure_eq]
  rfl

/-! ### Proposition 2: Standard Derandomization via PRGs -/

/-- Deterministic majority simulation of a test `D` over all `2 ^ r` outputs of `G`. -/
@[expose] def prgMajorityDecider {r m : ℕ} (G : BitString r → BitString m)
    (D : BooleanFunction m) : Bool :=
  decide (2 ^ r < 2 * (Finset.univ.filter (fun y : BitString r => D (G y) = true)).card)

/-- **Proposition 2 (Correctness of PRG derandomization).** If `G` is an `ε`-PRG for `D` with
`ε < 1/6`, then taking majority over all `2 ^ r` outputs of `G` accepts whenever
`Pr[D(U_m) = 1] ≥ 2/3` and rejects whenever `Pr[D(U_m) = 1] ≤ 1/3`. -/
theorem proposition2_derandomization_correct {r m : ℕ} {G : BitString r → BitString m}
    {D : BooleanFunction m} {ε : ℝ} (hPRG : IsEpsPRGFor G D ε) (hε : ε < 1 / 6) :
    ((2 : ℝ) / 3 ≤ uniformAcceptProb D → prgMajorityDecider G D = true) ∧
      (uniformAcceptProb D ≤ 1 / 3 → prgMajorityDecider G D = false) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have habs := abs_le.mp hPRG
  constructor
  · intro hyes
    have hgt : (1 : ℝ) / 2 < prgAcceptProb G D := by linarith
    unfold prgAcceptProb at hgt
    rw [div_lt_div_iff₀ (by norm_num) hpow_pos] at hgt
    have hnat : 2 ^ r < 2 * (Finset.univ.filter (fun y : BitString r => D (G y) = true)).card := by
      have : ((2 ^ r : ℕ) : ℝ) <
          ((2 * (Finset.univ.filter (fun y : BitString r => D (G y) = true)).card : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    simp [prgMajorityDecider, hnat]
  · intro hno
    have hlt : prgAcceptProb G D < 1 / 2 := by linarith
    unfold prgAcceptProb at hlt
    rw [div_lt_div_iff₀ hpow_pos (by norm_num)] at hlt
    have hnat : ¬ 2 ^ r <
        2 * (Finset.univ.filter (fun y : BitString r => D (G y) = true)).card := by
      have : ((2 * (Finset.univ.filter (fun y : BitString r => D (G y) = true)).card : ℕ) : ℝ) <
          ((2 ^ r : ℕ) : ℝ) := by
        push_cast
        linarith
      have h' : 2 * (Finset.univ.filter (fun y : BitString r => D (G y) = true)).card < 2 ^ r := by
        exact_mod_cast this
      omega
    simp [prgMajorityDecider, hnat]

/-- **Proposition 2 (Simulation time upper bound).** Computing all `2 ^ r` outputs of `G` in time
`timeAllG ≤ 2 ^ r * timeG` and running an algorithm of time `m` on each output takes total time
`timeAllG + 2 ^ r * m ≤ 2 ^ r * (timeG + m)`. -/
theorem proposition2_derandomization_time {r m timeAllG timeG : ℕ}
    (hall : timeAllG ≤ 2 ^ r * timeG) :
    timeAllG + 2 ^ r * m ≤ 2 ^ r * (timeG + m) := by
  calc timeAllG + 2 ^ r * m ≤ 2 ^ r * timeG + 2 ^ r * m := Nat.add_le_add_right hall _
    _ = 2 ^ r * (timeG + m) := by rw [Nat.mul_add]

/-! ### Definition 3: Extreme High-End PRGs -/

/-- **Definition 3 (Extreme high-end PRGs).** A family `G_m : {0,1}^{r(m)} → {0,1}^m` is an
extreme high-end PRG if eventually it is a default PRG with seed length
`r(m) = (1 + o(1)) log₂ m` and total evaluation time `Time_all(G_m) ≤ m^{2 + o(1)}`. -/
@[expose] def IsExtremeHighEndPRG (r : ℕ → ℕ) (G : ∀ m, BitString (r m) → BitString m)
    (timeAll : ℕ → ℕ) : Prop :=
  (∀ᶠ m in atTop, IsDefaultPRG (G m)) ∧
  (∀ γ : ℝ, 0 < γ → ∀ᶠ m in atTop, (r m : ℝ) ≤ (1 + γ) * Real.logb 2 m) ∧
  (∀ γ : ℝ, 0 < γ → ∀ᶠ m in atTop, (timeAll m : ℝ) ≤ (m : ℝ) ^ (2 + γ))

/-! ### Definition 6 & Definition 13: Breaking PRGs, Hard Functions, and PEGs -/

/-- **Definition 6 (PRG breaking).** `D` `ε`-PRG-breaks `G` if `G` is not an `ε`-PRG for `D`. -/
@[expose] def EpsPRGBreaks {r m : ℕ} (G : BitString r → BitString m) (D : BooleanFunction m)
    (ε : ℝ) : Prop :=
  ¬ IsEpsPRGFor G D ε

/-- Characterization of `EpsPRGBreaks`. -/
theorem epsPRGBreaks_iff {r m : ℕ} (G : BitString r → BitString m) (D : BooleanFunction m)
    (ε : ℝ) :
    EpsPRGBreaks G D ε ↔ ε < |prgAcceptProb G D - uniformAcceptProb D| := by
  unfold EpsPRGBreaks IsEpsPRGFor
  exact not_le

/-- Agreement probability `Pr_{x ← U_ℓ}[C(x) = f(x)]`. -/
@[expose] noncomputable def agreementProb {ℓ : ℕ} (C f : BooleanFunction ℓ) : ℝ :=
  ((Finset.univ.filter (fun x : BitString ℓ => C x = f x)).card : ℝ) / (2 : ℝ) ^ ℓ

/-- Characterization of `agreementProb`. -/
theorem agreementProb_eq {ℓ : ℕ} (C f : BooleanFunction ℓ) :
    agreementProb C f =
      ((Finset.univ.filter (fun x : BitString ℓ => C x = f x)).card : ℝ) / (2 : ℝ) ^ ℓ := rfl

/-- **Definition 6 (`ρ`-hard-function breaking).** `C` `ρ`-hard-function-breaks `f` if
`Pr_{x ← U_ℓ}[C(x) = f(x)] ≥ ρ`. -/
@[expose] def RhoHardFnBreaks {ℓ : ℕ} (C f : BooleanFunction ℓ) (ρ : ℝ) : Prop :=
  ρ ≤ agreementProb C f

/-- Characterization of `RhoHardFnBreaks`. -/
theorem rhoHardFnBreaks_iff {ℓ : ℕ} (C f : BooleanFunction ℓ) (ρ : ℝ) :
    RhoHardFnBreaks C f ρ ↔ ρ ≤ agreementProb C f := Iff.rfl

/-- **Definition 6 (Worst-case hard-function breaking).** `C` hard-function-breaks `f` if `C`
`1`-hard-function-breaks `f`. -/
@[expose] def HardFnBreaks {ℓ : ℕ} (C f : BooleanFunction ℓ) : Prop :=
  RhoHardFnBreaks C f 1

/-- **Definition 6 (`ρ`-hard function).** `f` is a `ρ`-hard-function for `C` if `C` does not
`ρ`-hard-function-break `f`. -/
@[expose] def IsRhoHardFnFor {ℓ : ℕ} (f C : BooleanFunction ℓ) (ρ : ℝ) : Prop :=
  ¬ RhoHardFnBreaks C f ρ

/-- `C` `1`-hard-function-breaks `f` if and only if `C = f`. -/
theorem hardFnBreaks_iff_eq {ℓ : ℕ} (C f : BooleanFunction ℓ) :
    HardFnBreaks C f ↔ C = f := by
  unfold HardFnBreaks RhoHardFnBreaks agreementProb
  have hcard_univ : (Finset.univ : Finset (BitString ℓ)).card = 2 ^ ℓ := by
    rw [Finset.card_univ, card_bitString]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  rw [one_le_div hpos]
  constructor
  · intro h
    have hnat : 2 ^ ℓ ≤ (Finset.univ.filter (fun x : BitString ℓ => C x = f x)).card := by
      exact_mod_cast h
    have hle : (Finset.univ.filter (fun x : BitString ℓ => C x = f x)).card ≤
        (Finset.univ : Finset (BitString ℓ)).card :=
      Finset.card_filter_le _ _
    have heq : Finset.univ.filter (fun x : BitString ℓ => C x = f x) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    funext x
    have hx : x ∈ Finset.univ.filter (fun x : BitString ℓ => C x = f x) := by
      rw [heq]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  · rintro rfl
    have heq : (Finset.univ.filter (fun x : BitString ℓ => C x = C x)).card = 2 ^ ℓ := by
      rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ, card_bitString]
    rw [heq]
    norm_cast

/-- **Definition 13 (PEGs).** `G : {0,1}^r → {0,1}^m` is a `(k, ε)`-PEG for `D : {0,1}^m → {0,1}`
if `Pr[D(U_m) = 1] ≤ 2^{k - m}` implies `Pr[D(G(U_r)) = 1] - Pr[D(U_m) = 1] ≤ ε`. -/
@[expose] def IsPEGFor {r m : ℕ} (G : BitString r → BitString m) (D : BooleanFunction m)
    (k : ℕ) (ε : ℝ) : Prop :=
  uniformAcceptProb D ≤ (2 : ℝ) ^ ((k : ℤ) - m) →
    prgAcceptProb G D - uniformAcceptProb D ≤ ε

/-- **Definition 13 (PEG breaking).** `D` `(k, ε)`-PEG-breaks `G` if `G` is not a `(k, ε)`-PEG
for `D`. -/
@[expose] def PEGBreaks {r m : ℕ} (G : BitString r → BitString m) (D : BooleanFunction m)
    (k : ℕ) (ε : ℝ) : Prop :=
  ¬ IsPEGFor G D k ε

/-! ### Definition 7: Black-Box Proofs -/

/-- **Definition 7 (Black-box `ρ`-hard-function `⇒` `ε`-PRG proof).** A pair `(Con, Red)` where
for every `f` and every `D` that `ε`-PRG-breaks `Con f`, there is advice `α ∈ {0,1}^a` such that
`x ↦ (Red x α).eval D` `ρ`-hard-function-breaks `f`. -/
@[expose] def BlackBoxHardFnToPRGProof {ℓ r m a : ℕ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m))
    (Red : BitString ℓ → BitString a → DecisionTree (BitString m) Bool)
    (ρ ε : ℝ) : Prop :=
  ∀ (f : BooleanFunction ℓ) (D : BooleanFunction m),
    EpsPRGBreaks (Con f) D ε →
      ∃ α : BitString a, RhoHardFnBreaks (fun x => (Red x α).eval D) f ρ

/-- **Definition 7 (Black-box `ρ`-hard-function `⇒` `ρ'`-hard-function proof).** A pair
`(Con, Red)` where for every `f` and every `D` that `ρ'`-hard-function-breaks `Con f`, there is
advice `α ∈ {0,1}^a` such that `x ↦ (Red x α).eval D` `ρ`-hard-function-breaks `f`. -/
@[expose] def BlackBoxHardFnToHardFnProof {ℓ ℓ' a : ℕ}
    (Con : BooleanFunction ℓ → BooleanFunction ℓ')
    (Red : BitString ℓ → BitString a → DecisionTree (BitString ℓ') Bool)
    (ρ ρ' : ℝ) : Prop :=
  ∀ (f : BooleanFunction ℓ) (D : BooleanFunction ℓ'),
    RhoHardFnBreaks D (Con f) ρ' →
      ∃ α : BitString a, RhoHardFnBreaks (fun x => (Red x α).eval D) f ρ

/-- **Definition 7 / Footnote 10 (Black-box `ρ`-hard-function `⇒` `(k, ε)`-PEG proof).** Obtained
from Definition 7 by replacing PRG-breaking with `(k, ε)`-PEG-breaking. -/
@[expose] def BlackBoxHardFnToPEGProof {ℓ r m a : ℕ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m))
    (Red : BitString ℓ → BitString a → DecisionTree (BitString m) Bool)
    (ρ : ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ (f : BooleanFunction ℓ) (D : BooleanFunction m),
    PEGBreaks (Con f) D k ε →
      ∃ α : BitString a, RhoHardFnBreaks (fun x => (Red x α).eval D) f ρ

/-- **Definition 7 (Query bound).** An oracle reduction `Red` makes at most `q` queries if every
decision tree `Red x α` has depth at most `q`. -/
@[expose] def MakesAtMostQueries {ℓ a : ℕ} {ι : Type*}
    (Red : BitString ℓ → BitString a → DecisionTree ι Bool) (q : ℕ) : Prop :=
  ∀ (x : BitString ℓ) (α : BitString a), (Red x α).depth ≤ q

/-! ### Proposition 8: Query Count and Hardness Loss in Oracle-Circuit Reductions -/

/-- Weight counting non-oracle (De Morgan) gates in an oracle circuit. -/
@[expose] def baseGateWeight : OracleOp → ℕ
  | .base _ => 1
  | .query _ => 0

/-- **Proposition 8 (Hardness loss from oracle queries).** If an oracle circuit `C` makes at most
`q` oracle queries, has at most `a` non-oracle gates, and computes `f` using an oracle `A` whose
slices of every queried arity are computed by De Morgan circuits of size at most `m`, then `f` has
De Morgan circuit complexity at most `q * m + a`. Consequently, if `f` requires circuits of size
exceeding `s`, then `s < q * m + a`. -/
theorem proposition8_oracle_circuit_hardness_loss {ℓ q a m s : ℕ}
    {f : BooleanFunction ℓ} {A : Language Bool}
    (C : Circuit oracleSignature ℓ 1)
    (hcomp : C.Computes (oracleInterpretation A) (single f))
    (hq : C.program.cost OracleOp.queryWeight ≤ q)
    (ha : C.program.cost baseGateWeight ≤ a)
    (D : ∀ k, Circuit signature k 1)
    (hD_comp : ∀ k, (D k).Computes interpretation (single (A.slice k)))
    (hD_size : ∀ k, (D k).size ≤ m)
    (hf_hard : s < complexity interpretation (single f)) :
    s < q * m + a := by
  have hinline_comp : (inlineOracle C D).Computes interpretation (single f) := by
    intro x
    rw [eval_inlineOracle C hD_comp]
    exact hcomp x
  have hinline_size : (inlineOracle C D).size ≤ q * m + a := by
    rw [size_inlineOracle, Program.cost_eq_sum]
    have hq_sum : ∑ k : Fin C.size, OracleOp.queryWeight (C.program.lines k).op ≤ q := by
      rwa [← Program.cost_eq_sum]
    have ha_sum : ∑ k : Fin C.size, baseGateWeight (C.program.lines k).op ≤ a := by
      rwa [← Program.cost_eq_sum]
    have hpt : ∀ k : Fin C.size,
        oracleSize D (C.program.lines k).op ≤
          OracleOp.queryWeight (C.program.lines k).op * m +
            baseGateWeight (C.program.lines k).op := by
      intro k
      cases h : (C.program.lines k).op with
      | base op => simp [oracleSize, baseGateWeight]
      | query r =>
        simp only [oracleSize, OracleOp.queryWeight_query, one_mul, baseGateWeight, add_zero]
        exact hD_size r
    calc ∑ k : Fin C.size, oracleSize D (C.program.lines k).op
        ≤ ∑ k : Fin C.size,
            (OracleOp.queryWeight (C.program.lines k).op * m +
              baseGateWeight (C.program.lines k).op) :=
          Finset.sum_le_sum fun k _ => hpt k
      _ = (∑ k : Fin C.size, OracleOp.queryWeight (C.program.lines k).op) * m +
            ∑ k : Fin C.size, baseGateWeight (C.program.lines k).op := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ q * m + a :=
          Nat.add_le_add (Nat.mul_le_mul_right m hq_sum) ha_sum
  have hle : complexity interpretation (single f) ≤ (inlineOracle C D).size :=
    complexity_le_of_computes (inlineOracle C D) hinline_comp
  omega

/-! ### Definition 10: Fixing Cost `Fix_j(Con)` -/

/-- The image of `G : {0,1}^r → {0,1}^m` as a finite subset of `{0,1}^m`. -/
@[expose] def imageSet {r m : ℕ} (G : BitString r → BitString m) : Finset (BitString m) :=
  Finset.univ.image G

/-- The distinguisher `D_G : {0,1}^m → {0,1}` accepting precisely the outputs of `G`. -/
@[expose] def imageIndicator {r m : ℕ} (G : BitString r → BitString m) : BooleanFunction m :=
  fun z => decide (z ∈ imageSet G)

/-- Characterization of `imageIndicator`. -/
theorem imageIndicator_apply {r m : ℕ} (G : BitString r → BitString m) (z : BitString m) :
    imageIndicator G z = decide (z ∈ imageSet G) := rfl

/-- Probability over uniformly random `F ∈ ℱ_{ℓ,1}` that `Z ⊆ Im(Con_F)`. -/
@[expose] noncomputable def fixProb {ℓ r m : ℕ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m))
    (Z : Finset (BitString m)) : ℝ :=
  ((Finset.univ.filter (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F))).card : ℝ) /
    (2 : ℝ) ^ (2 ^ ℓ)

/-- Characterization of `fixProb`. -/
theorem fixProb_eq {ℓ r m : ℕ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m))
    (Z : Finset (BitString m)) :
    fixProb Con Z =
      ((Finset.univ.filter (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F))).card : ℝ) /
        (2 : ℝ) ^ (2 ^ ℓ) := rfl

/-- Predicate asserting that `j` distinct outputs of `Con_F` can be fixed with probability at
least `2 ^ (-h)`. -/
@[expose] def CanFixWithCost {ℓ r m : ℕ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m))
    (j : ℕ) (h : ℝ) : Prop :=
  ∃ Z : Finset (BitString m), Z.card = j ∧ (2 : ℝ) ^ (-h) ≤ fixProb Con Z

/-- **Definition 10 (`Fix_j(Con)`).** The infimal cost `h` (in `EReal`, equal to `⊤` when no `j`
distinct outputs can simultaneously lie in `Im(Con_F)`) such that `CanFixWithCost Con j h`. -/
@[expose] noncomputable def fixCost {ℓ r m : ℕ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m)) (j : ℕ) : EReal :=
  sInf { e : EReal | ∃ h : ℝ, e = (h : EReal) ∧ CanFixWithCost Con j h }

/-- Characterization of `fixCost`. -/
theorem fixCost_eq {ℓ r m : ℕ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m)) (j : ℕ) :
    fixCost Con j = sInf { e : EReal | ∃ h : ℝ, e = (h : EReal) ∧ CanFixWithCost Con j h } := rfl

/-- An explicit witness `CanFixWithCost Con j h` yields `fixCost Con j ≤ h`. -/
theorem fixCost_le_of_canFixWithCost {ℓ r m : ℕ}
    {Con : BooleanFunction ℓ → (BitString r → BitString m)} {j : ℕ} {h : ℝ}
    (hw : CanFixWithCost Con j h) :
    fixCost Con j ≤ (h : EReal) :=
  sInf_le ⟨h, rfl, hw⟩

/-- `imageIndicator G` accepts every output of `G`. -/
theorem prgAcceptProb_imageIndicator {r m : ℕ} (G : BitString r → BitString m) :
    prgAcceptProb G (imageIndicator G) = 1 := by
  unfold prgAcceptProb imageIndicator imageSet
  have hfilt : Finset.univ.filter (fun y : BitString r => decide (G y ∈ Finset.univ.image G) = true)
      = Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, iff_true]
    exact Finset.mem_image_of_mem G (Finset.mem_univ y)
  rw [hfilt]
  have hcard : (Finset.univ : Finset (BitString r)).card = 2 ^ r := by
    rw [Finset.card_univ, card_bitString]
  rw [hcard]
  have hpos : (2 : ℝ) ^ r ≠ 0 := by positivity
  simp [hpos]

/-- `imageIndicator G` accepts at most `2 ^ (r - m)` fraction of uniform `m`-bit strings. -/
theorem uniformAcceptProb_imageIndicator_le {r m : ℕ} (G : BitString r → BitString m) :
    uniformAcceptProb (imageIndicator G) ≤ (2 : ℝ) ^ ((r : ℤ) - m) := by
  unfold uniformAcceptProb imageIndicator imageSet
  have hfilt : Finset.univ.filter
      (fun z : BitString m => decide (z ∈ Finset.univ.image G) = true) = Finset.univ.image G := by
    ext z
    simp
  rw [hfilt]
  have hcard : (Finset.univ.image G).card ≤ 2 ^ r := by
    calc (Finset.univ.image G).card ≤ (Finset.univ : Finset (BitString r)).card :=
          Finset.card_image_le
      _ = 2 ^ r := by rw [Finset.card_univ, card_bitString]
  have hreal : ((Finset.univ.image G).card : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  calc ((Finset.univ.image G).card : ℝ) / (2 : ℝ) ^ m
      ≤ (2 : ℝ) ^ r / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hreal hpos.le
    _ = (2 : ℝ) ^ ((r : ℤ) - m) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]

/-- If `ε < 1 - 2 ^ (r - m)`, then `imageIndicator G` `ε`-PRG-breaks `G`. -/
theorem imageIndicator_prgBreaks {r m : ℕ} (G : BitString r → BitString m) {ε : ℝ}
    (hε : ε < 1 - (2 : ℝ) ^ ((r : ℤ) - m)) :
    EpsPRGBreaks G (imageIndicator G) ε := by
  intro hPRG
  unfold IsEpsPRGFor at hPRG
  rw [prgAcceptProb_imageIndicator] at hPRG
  have hle := uniformAcceptProb_imageIndicator_le G
  have hsub : 1 - (2 : ℝ) ^ ((r : ℤ) - m) ≤ 1 - uniformAcceptProb (imageIndicator G) := by
    linarith
  have habs : 1 - uniformAcceptProb (imageIndicator G) ≤
      |1 - uniformAcceptProb (imageIndicator G)| := le_abs_self _
  linarith

/-- If `r ≤ k` and `ε < 1 - 2 ^ (r - m)`, then `imageIndicator G` `(k, ε)`-PEG-breaks `G`. -/
theorem imageIndicator_pegBreaks {r m k : ℕ} (G : BitString r → BitString m) {ε : ℝ}
    (hrk : r ≤ k) (hε : ε < 1 - (2 : ℝ) ^ ((r : ℤ) - m)) :
    PEGBreaks G (imageIndicator G) k ε := by
  intro hPEG
  have hdens : uniformAcceptProb (imageIndicator G) ≤ (2 : ℝ) ^ ((k : ℤ) - m) := by
    refine (uniformAcceptProb_imageIndicator_le G).trans ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hbound := hPEG hdens
  rw [prgAcceptProb_imageIndicator] at hbound
  have hle := uniformAcceptProb_imageIndicator_le G
  linarith

end Papers.lipics_itcs_2022_116

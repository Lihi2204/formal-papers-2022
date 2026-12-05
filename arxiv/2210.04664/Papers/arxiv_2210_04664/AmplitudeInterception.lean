module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxiang Guo, "Depth-First Grover Search
   Algorithm on Hybrid Quantum-Classical Computer", arXiv:2210.04664,
   https://arxiv.org/abs/2210.04664. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Amplitude Interception for Multi-Solution Grover Search

This module formalizes Section 3.1 ("Amplitude Interception", Equation (1) and Figure 3,
`main.tex:130-154`) of Haoxiang Guo, *Depth-First Grover Search Algorithm on Hybrid
Quantum-Classical Computer* (`arXiv:2210.04664`), directly on the `Cslib.Quantum` query model
(`CslibFrontier.Computability.QueryComplexity.Quantum.{Search,Composition,Grover,UnknownSearch}`).

## Main definitions

* `Papers.arxiv_2210_04664.setIndicator`: Boolean membership indicator of a found-solution
  set `S`.
* `Papers.arxiv_2210_04664.interceptionGate`: the unitary gate `U_I` from Equation (1)
  (`|x⟩|y⟩ ↦ |x⟩|y ⊕ 1⟩` for `x ∈ S`, `|x⟩|y⟩` for `x ∉ S`).
* `Papers.arxiv_2210_04664.bitOracle`: the standard bit oracle `U_f : |x⟩|y⟩ ↦ |x⟩|y ⊕ f(x)⟩`.
* `Papers.arxiv_2210_04664.ketMinusAncilla`: the ancilla phase-kickback state `|x⟩|−⟩`.
* `Papers.arxiv_2210_04664.residualOracle`: the undiscovered-solution predicate
  `f_S(x) = f(x) ∧ (x ∉ S)`.
* `Papers.arxiv_2210_04664.runInterceptedGrover`: the Figure 3 Grover loop `U_s U_f U_I`.

## Main results

* `Papers.arxiv_2210_04664.interceptionGate_ket`: Equation (1) on computational basis states.
* `Papers.arxiv_2210_04664.interceptionGate_phaseKickback`: `U_I` flips the phase of `x ∈ S` on
  `|x⟩|−⟩` (`main.tex:140`).
* `Papers.arxiv_2210_04664.bitOracle_interceptionGate_phaseKickback`: when `S ⊆ f⁻¹(1)`,
  `U_f ∘ U_I` flips the phase of and only of undiscovered solutions `x ∈ f⁻¹(1) \ S`
  (`main.tex:152`).
* `Papers.arxiv_2210_04664.runInterceptedGrover_eq_run_grover`: equivalence of Figure 3 with
  standard Grover search (`Cslib.Quantum.grover`) on `residualOracle f S`.
* `Papers.arxiv_2210_04664.runInterceptedGrover_amplitudes` and
  `Papers.arxiv_2210_04664.interceptedGrover_found_eq_nonSolution_amplitude`: exact Grover
  amplitudes showing found solutions in `S` behave identically to non-solutions.
* `Papers.arxiv_2210_04664.interceptedGrover_undiscovered_prob` and
  `Papers.arxiv_2210_04664.interceptedGrover_allFound_stationary`: exact undiscovered-solution
  measurement probability and stationarity once all solutions are found.
* `Papers.arxiv_2210_04664.interceptedRandomGrover_search`: unknown-multiplicity search with
  amplitude interception finds an undiscovered solution with probability `≥ 1/4` in `⌊√N⌋` queries.
-/

public section

namespace Papers.arxiv_2210_04664

open Cslib.Quantum Finset

section InterceptionGate

variable {N : ℕ} {W : Type*} [Fintype W]

/-- Characteristic Boolean predicate of the set `S` of already-found solutions. -/
def setIndicator (S : Finset (Fin N)) : Fin N → Bool :=
  fun x ↦ decide (x ∈ S)

/-- The **amplitude interception gate** `U_I` of Equation (1) (`main.tex:133-139`): flips the
ancilla bit `y` iff `x ∈ S`, leaving `|x⟩|y⟩` unchanged when `x ∉ S`. -/
noncomputable def interceptionGate (S : Finset (Fin N)) : State N W ≃ₗᵢ[ℂ] State N W :=
  permute (bitFlip (setIndicator S))

/-- The standard bit oracle `U_f : |x, y, w⟩ ↦ |x, y ⊕ f(x), w⟩`. -/
noncomputable def bitOracle (f : Fin N → Bool) : State N W ≃ₗᵢ[ℂ] State N W :=
  permute (bitFlip f)

/-- **Equation (1) (`main.tex:133-139`)**: action of `U_I` on computational basis states
`|x⟩|y⟩` (with arbitrary workspace `w`). -/
theorem interceptionGate_ket [DecidableEq W] (S : Finset (Fin N)) (x : Fin N) (y : Bool) (w : W) :
    interceptionGate S (ket (x, y, w)) =
      if x ∈ S then ket (x, !y, w) else ket (x, y, w) := by
  rw [interceptionGate, permute_ket, bitFlip_apply, setIndicator]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

/-- `U_I` is involutive (`U_I² = I`). -/
theorem interceptionGate_involutive (S : Finset (Fin N)) (ψ : State N W) :
    interceptionGate S (interceptionGate S ψ) = ψ := by
  ext ⟨x, y, w⟩
  simp [interceptionGate]

/-- Sequential composition `U_f ∘ U_I` acts as the bit oracle for the XOR predicate
`fun x ↦ xor (f x) (decide (x ∈ S))`. -/
theorem bitOracle_comp_interceptionGate (f : Fin N → Bool) (S : Finset (Fin N)) (ψ : State N W) :
    bitOracle f (interceptionGate S ψ) =
      bitOracle (fun x ↦ xor (f x) (decide (x ∈ S))) ψ := by
  ext ⟨x, y, w⟩
  simp only [bitOracle, interceptionGate, permute_apply, bitFlip_symm, bitFlip_apply, setIndicator]
  cases y <;> cases f x <;> cases decide (x ∈ S) <;> rfl

/-- `U_f` and `U_I` commute. -/
theorem bitOracle_interceptionGate_comm (f : Fin N → Bool) (S : Finset (Fin N)) (ψ : State N W) :
    bitOracle f (interceptionGate S ψ) = interceptionGate S (bitOracle f ψ) := by
  ext ⟨x, y, w⟩
  simp only [bitOracle, interceptionGate, permute_apply, bitFlip_symm, bitFlip_apply, setIndicator]
  cases y <;> cases f x <;> cases decide (x ∈ S) <;> rfl

private lemma hadCtrl_involutive (ψ : State N W) : hadCtrl (hadCtrl ψ) = ψ := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  ext ⟨i, b, w⟩
  simp only [hadCtrl_apply]
  cases b
  · simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
    linear_combination (2 * ψ.ofLp (i, false, w)) * h2
  · simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
    linear_combination (2 * ψ.ofLp (i, true, w)) * h2

/-- The computational index `|x⟩` paired with ancilla `|−⟩ = (|0⟩ − |1⟩) / √2` for phase kickback
(`main.tex:140`). -/
noncomputable def ketMinusAncilla [DecidableEq W] (x : Fin N) (w : W) : State N W :=
  hadCtrl (ket (x, true, w))

/-- Exact amplitudes of `|x⟩|−⟩`: `+1/√2` on `|x, 0, w⟩`, `-1/√2` on `|x, 1, w⟩`, and `0`
elsewhere. -/
theorem ketMinusAncilla_apply [DecidableEq W] (x i : Fin N) (b : Bool) (w u : W) :
    (ketMinusAncilla x w).ofLp (i, b, u) =
      if i = x ∧ u = w then
        (if b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [ketMinusAncilla, hadCtrl_apply]
  simp only [ket_apply, Prod.mk.injEq, Bool.false_eq_true, false_and, and_false, ite_false,
    zero_add, true_and]
  split_ifs <;> ring

/-- `|x⟩|−⟩` is a unit vector. -/
theorem norm_ketMinusAncilla [DecidableEq W] (x : Fin N) (w : W) :
    ‖ketMinusAncilla x w‖ = 1 := by
  rw [ketMinusAncilla, hadCtrl.norm_map, norm_ket]

/-- The **residual solution oracle** `f_S(x) = f(x) ∧ (x ∉ S)` marking precisely the undiscovered
solutions. -/
def residualOracle (f : Fin N → Bool) (S : Finset (Fin N)) : Fin N → Bool :=
  fun x ↦ f x && !decide (x ∈ S)

omit [Fintype W] in
/-- Evaluation of `residualOracle f S` at index `x`. -/
theorem residualOracle_apply (f : Fin N → Bool) (S : Finset (Fin N)) (x : Fin N) :
    residualOracle f S x = (f x && !decide (x ∈ S)) := by
  unfold residualOracle
  rfl

/-- When `S ⊆ f⁻¹(1)`, `xor (f x) (decide (x ∈ S))` equals `residualOracle f S x`. -/
theorem xor_eq_residualOracle {f : Fin N → Bool} {S : Finset (Fin N)}
    (hS : ∀ x ∈ S, f x = true) (x : Fin N) :
    xor (f x) (decide (x ∈ S)) = residualOracle f S x := by
  by_cases hx : x ∈ S
  · simp [residualOracle, hx, hS x hx]
  · simp [residualOracle, hx]

/-- **Phase kickback of `U_I` (`main.tex:140`)**: on `|x⟩|−⟩`, applying `U_I` flips the phase iff
`x ∈ S`. -/
theorem interceptionGate_phaseKickback [DecidableEq W] (S : Finset (Fin N)) (x : Fin N) (w : W) :
    interceptionGate S (ketMinusAncilla x w) =
      (if x ∈ S then (-1 : ℂ) else 1) • ketMinusAncilla x w := by
  rw [interceptionGate, ketMinusAncilla, ← hadCtrl_phaseOracle_hadCtrl_eq_permute,
    hadCtrl_involutive]
  have hphase :
      phaseOracle (setIndicator S) (ket (x, true, w)) =
        (if x ∈ S then (-1 : ℂ) else 1) • ket (x, true, w) := by
    ext ⟨i, b, u⟩
    simp only [phaseOracle_apply, ket_apply, PiLp.smul_apply, smul_eq_mul, setIndicator,
      Prod.mk.injEq]
    by_cases h : i = x ∧ b = true ∧ u = w
    · rcases h with ⟨rfl, rfl, rfl⟩
      simp
    · simp [h]
  rw [hphase, map_smul]

/-- **Combined oracle phase kickback (Figure 3, `main.tex:141-152`)**: when `S` consists of
already-found solutions (`∀ x ∈ S, f x = true`), the composition `U_f ∘ U_I` flips the phase of
`|x⟩|−⟩` **if and only if** `x` is an undiscovered solution (`f x = true ∧ x ∉ S`). -/
theorem bitOracle_interceptionGate_phaseKickback [DecidableEq W] {f : Fin N → Bool}
    {S : Finset (Fin N)} (hS : ∀ x ∈ S, f x = true) (x : Fin N) (w : W) :
    bitOracle f (interceptionGate S (ketMinusAncilla x w)) =
      (if residualOracle f S x then (-1 : ℂ) else 1) • ketMinusAncilla x w := by
  rw [bitOracle_comp_interceptionGate, bitOracle, ketMinusAncilla,
    ← hadCtrl_phaseOracle_hadCtrl_eq_permute, hadCtrl_involutive]
  have hphase :
      phaseOracle (fun y ↦ xor (f y) (decide (y ∈ S))) (ket (x, true, w)) =
        (if residualOracle f S x then (-1 : ℂ) else 1) • ket (x, true, w) := by
    ext ⟨i, b, u⟩
    simp only [phaseOracle_apply, ket_apply, PiLp.smul_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases h : i = x ∧ b = true ∧ u = w
    · rcases h with ⟨rfl, rfl, rfl⟩
      simp [xor_eq_residualOracle hS]
    · simp [h]
  rw [hphase, map_smul]

/-- **Sharpness of `S ⊆ f⁻¹(1)`**: if a non-solution `x` (`f x = false`) is erroneously placed in
`S`, then `U_f ∘ U_I` flips its phase on `|x⟩|−⟩`. -/
theorem bitOracle_interceptionGate_sharp_nonSolution [DecidableEq W] {f : Fin N → Bool}
    {S : Finset (Fin N)} {x : Fin N} (hxS : x ∈ S) (hfx : f x = false) (w : W) :
    bitOracle f (interceptionGate S (ketMinusAncilla x w)) = (-1 : ℂ) • ketMinusAncilla x w := by
  rw [bitOracle_comp_interceptionGate, bitOracle, ketMinusAncilla,
    ← hadCtrl_phaseOracle_hadCtrl_eq_permute, hadCtrl_involutive]
  have hphase :
      phaseOracle (fun y ↦ xor (f y) (decide (y ∈ S))) (ket (x, true, w)) =
        (-1 : ℂ) • ket (x, true, w) := by
    ext ⟨i, b, u⟩
    simp only [phaseOracle_apply, ket_apply, PiLp.smul_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases h : i = x ∧ b = true ∧ u = w
    · rcases h with ⟨rfl, rfl, rfl⟩
      simp [hfx, hxS]
    · simp [h]
  rw [hphase, map_smul]

omit [Fintype W] in
/-- In the phase-oracle query model, applying the phase interception `phaseOracle (setIndicator S)`
before `phaseOracle f` equals `phaseOracle (residualOracle f S)` whenever `S ⊆ f⁻¹(1)`. -/
theorem phaseOracle_comp_interception {f : Fin N → Bool} {S : Finset (Fin N)}
    (hS : ∀ x ∈ S, f x = true) (ψ : State N W) :
    phaseOracle f (phaseOracle (setIndicator S) ψ) = phaseOracle (residualOracle f S) ψ := by
  ext ⟨x, b, w⟩
  simp only [phaseOracle_apply, setIndicator, residualOracle]
  cases b
  · simp
  · by_cases hx : x ∈ S
    · simp [hx, hS x hx]
    · simp [hx]

end InterceptionGate

/-! ### Figure 3: Amplitude-Interception Grover Loop and Residual Amplitude Dynamics -/

section InterceptedGrover

variable {N : ℕ}

/-- The **amplitude-interception Grover iteration** of Figure 3 (`main.tex:141-153`): starts from
the uniform superposition `uniform N` (`H|0⟩` with phase-kickback control bit `1`) and repeatedly
applies `U_I`, `U_f`, and the Grover diffuser `U_s = diffusion N`. -/
noncomputable def runInterceptedGrover (N : ℕ) (f : Fin N → Bool) (S : Finset (Fin N)) :
    ℕ → State N Unit
  | 0 => uniform N
  | k + 1 =>
    diffusion N (phaseOracle f (phaseOracle (setIndicator S) (runInterceptedGrover N f S k)))

/-- **Equivalence with residual Grover search**: when `S ⊆ f⁻¹(1)`, `k` rounds of the Figure 3
amplitude-interception Grover circuit equal `k` rounds of `Cslib.Quantum.grover` with oracle
`residualOracle f S`. -/
theorem runInterceptedGrover_eq_run_grover {f : Fin N → Bool} {S : Finset (Fin N)}
    (hS : ∀ x ∈ S, f x = true) (k : ℕ) :
    runInterceptedGrover N f S k = run (grover N) (uniform N) (residualOracle f S) k := by
  induction k with
  | zero =>
    simp [runInterceptedGrover, run, grover]
  | succ k ih =>
    simp only [runInterceptedGrover, run, grover, LinearIsometryEquiv.coe_toLinearIsometry, ih,
      phaseOracle_comp_interception hS]

/-- Exact number of undiscovered solutions equals `BitString.weight (residualOracle f S)`. -/
theorem weight_residualOracle_eq_card_sdiff (f : Fin N → Bool) (S : Finset (Fin N)) :
    Cslib.BitString.weight (residualOracle f S) =
      ((univ.filter fun x : Fin N ↦ f x = true) \ S).card := by
  unfold Cslib.BitString.weight
  congr 1
  ext x
  simp [residualOracle]

/-- **Exact amplitudes of amplitude-interception Grover search** (`main.tex:152`): after `k`
iterations on `S ⊆ f⁻¹(1)`, every undiscovered solution has amplitude
`sin((2k + 1) θ) / √t` and every already-found solution or non-solution has amplitude
`cos((2k + 1) θ) / √(N - t)`, where `t = |f⁻¹(1) \ S|` and `sin² θ = t / N`. -/
theorem runInterceptedGrover_amplitudes (hN : 0 < N) {f : Fin N → Bool} {S : Finset (Fin N)}
    (hS : ∀ x ∈ S, f x = true) (k : ℕ) (p : Fin N × Bool × Unit) :
    (runInterceptedGrover N f S k).ofLp p =
      if groverControl p then
        ((if residualOracle f S p.1 then
            Real.sin ((2 * k + 1) * searchAngle N (Cslib.BitString.weight (residualOracle f S))) /
              Real.sqrt (Cslib.BitString.weight (residualOracle f S))
          else
            Real.cos ((2 * k + 1) * searchAngle N (Cslib.BitString.weight (residualOracle f S))) /
              Real.sqrt (N - Cslib.BitString.weight (residualOracle f S)) : ℝ) : ℂ)
      else 0 := by
  rw [runInterceptedGrover_eq_run_grover hS]
  exact run_grover_of_weight hN (residualOracle f S) k p

/-- **Found solutions act identically to non-solutions (`main.tex:152`)**: for any found solution
`x ∈ S` and any non-solution `y` (`f y = false`), their amplitudes after `k` intercepted Grover
iterations are equal. -/
theorem interceptedGrover_found_eq_nonSolution_amplitude (hN : 0 < N) {f : Fin N → Bool}
    {S : Finset (Fin N)} (hS : ∀ x ∈ S, f x = true) {x y : Fin N} (hx : x ∈ S)
    (hy : f y = false) (k : ℕ) (b : Bool) :
    (runInterceptedGrover N f S k).ofLp (x, b, ()) =
      (runInterceptedGrover N f S k).ofLp (y, b, ()) := by
  rw [runInterceptedGrover_amplitudes hN hS, runInterceptedGrover_amplitudes hN hS]
  simp [residualOracle, hx, hy]

/-- **Undiscovered-solution measurement probability**: after `k` intercepted Grover iterations, the
probability of measuring an undiscovered solution is `sin²((2k + 1) θ)` with
`sin² θ = |f⁻¹(1) \ S| / N`. -/
theorem interceptedGrover_undiscovered_prob (hN : 0 < N) {f : Fin N → Bool} {S : Finset (Fin N)}
    (hS : ∀ x ∈ S, f x = true) (k : ℕ) :
    ∑ x with residualOracle f S x = true, regProb (runInterceptedGrover N f S k) x =
      Real.sin ((2 * k + 1) * searchAngle N (Cslib.BitString.weight (residualOracle f S))) ^ 2 := by
  rw [runInterceptedGrover_eq_run_grover hS]
  exact sum_regProb_run_grover hN (residualOracle f S) k

/-- **Stationarity after exhaustion (`main.tex:153`)**: once all solutions have been found
(`∀ x, f x = true → x ∈ S`), intercepted Grover leaves `uniform N` invariant for every `k` and
measures an undiscovered solution with probability `0`. -/
theorem interceptedGrover_allFound_stationary (hN : 0 < N) {f : Fin N → Bool} {S : Finset (Fin N)}
    (hS : ∀ x ∈ S, f x = true) (hall : ∀ x, f x = true → x ∈ S) (k : ℕ) :
    runInterceptedGrover N f S k = uniform N ∧
      ∑ x with residualOracle f S x = true, regProb (runInterceptedGrover N f S k) x = 0 := by
  have hres : residualOracle f S = fun _ ↦ false := by
    funext x
    cases hfx : f x
    · simp [residualOracle, hfx]
    · simp [residualOracle, hfx, hall x hfx]
  have hwt : Cslib.BitString.weight (residualOracle f S) = 0 := by
    simp [Cslib.BitString.weight, hres]
  constructor
  · ext ⟨i, b, u⟩
    rw [runInterceptedGrover_amplitudes hN hS, hwt, hres, searchAngle_zero]
    cases b
    · simp [uniform, groverControl]
    · simp [uniform, groverControl, Real.cos_zero, one_div]
  · rw [interceptedGrover_undiscovered_prob hN hS, hwt, searchAngle_zero]
    simp

/-- **Unknown-count search with amplitude interception (`main.tex:153`)**: using BBHT randomized
iteration counts (`Cslib.Quantum.randomGrover`) with the intercepted oracle `residualOracle f S`,
if at least one undiscovered solution remains, `⌊√N⌋ ≤ √N` queries find an undiscovered solution
with probability at least `1/4`. -/
theorem interceptedRandomGrover_search (hN : 0 < N) {f : Fin N → Bool} {S : Finset (Fin N)}
    (hun : ∃ x : Fin N, f x = true ∧ x ∉ S) :
    (Nat.sqrt N : ℝ) ≤ Real.sqrt N ∧
      1 / 4 ≤ ∑ x with residualOracle f S x = true,
        regProb (run (randomGrover N (Nat.sqrt N + 1))
          (randomGroverInit N (Nat.sqrt N + 1)) (residualOracle f S) (Nat.sqrt N)) x := by
  have hrand := randomGrover_search hN
  refine ⟨hrand.2.1, hrand.2.2 (residualOracle f S) ?_⟩
  rcases hun with ⟨x, hfx, hxS⟩
  exact ⟨x, by simp [residualOracle, hfx, hxS]⟩

/-- Concrete non-vacuity witness on `N = 8` with solutions `{1, 3, 6}` and found set `S = {1}`:
`U_f ∘ U_I` flips the phase of undiscovered `3` and leaves found `1` and non-solution `0` unflipped,
with 2 undiscovered solutions remaining (`θ = arcsin(1/2) = π/6`, so `k = 1` succeeds with
probability `1`). -/
theorem nonvacuity_amplitudeInterception :
    ∃ (f : Fin 8 → Bool) (S : Finset (Fin 8)),
      (∀ x ∈ S, f x = true) ∧
      Cslib.BitString.weight (residualOracle f S) = 2 ∧
      bitOracle f (interceptionGate S (ketMinusAncilla (3 : Fin 8) ())) =
        (-1 : ℂ) • ketMinusAncilla (3 : Fin 8) () ∧
      bitOracle f (interceptionGate S (ketMinusAncilla (1 : Fin 8) ())) =
        (1 : ℂ) • ketMinusAncilla (1 : Fin 8) () ∧
      ∑ x with residualOracle f S x = true,
        regProb (runInterceptedGrover 8 f S 1) x = 1 := by
  let f : Fin 8 → Bool := fun x ↦ x == 1 || x == 3 || x == 6
  let S : Finset (Fin 8) := {1}
  have hS : ∀ x ∈ S, f x = true := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    rfl
  have hwt : Cslib.BitString.weight (residualOracle f S) = 2 := by
    decide
  refine ⟨f, S, hS, hwt, ?_, ?_, ?_⟩
  · simpa [f, S, residualOracle] using
      bitOracle_interceptionGate_phaseKickback (W := Unit) hS (3 : Fin 8) ()
  · simpa [f, S, residualOracle] using
      bitOracle_interceptionGate_phaseKickback (W := Unit) hS (1 : Fin 8) ()
  · rw [interceptedGrover_undiscovered_prob (by decide) hS 1, hwt]
    have hangle : searchAngle 8 2 = Real.pi / 6 := by
      unfold searchAngle
      have hdiv : ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = (1 / 2) ^ 2 := by norm_num
      rw [hdiv, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sin_pi_div_six]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [hangle]
    have hmul : (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by ring
    rw [hmul, Real.sin_pi_div_two]
    norm_num

end InterceptedGrover

end Papers.arxiv_2210_04664

/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Further Collapses in TFNP",
   lipics-ccc-2022-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.PPADS
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Canonical Circuit Sink-of-Line (`SoL`)

This module defines the circuit-presented **Sink-of-Line** problem (`SinkOfLine`, Section 1 of
Göös et al., CCC 2022) and proves that it is `PPADS`-complete under polynomial-time search
reductions, mirroring `Cslib.Complexity.EndOfLine`.

## Main definitions

* `Papers.«lipics-ccc-2022-33».SinkOfLine`: circuit-presented Sink-of-Line (`SoL`).

## Main results

* `Papers.«lipics-ccc-2022-33».isTotalSearch_SinkOfLine`
* `Papers.«lipics-ccc-2022-33».SinkOfLine_mem_PPADS`
* `Papers.«lipics-ccc-2022-33».SinkOfLine_searchComplete`
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime

/-- Canonical circuit-presented **Sink-of-Line** problem (`SoL`, Section 1): given `(n, cP, cS)`,
find an `n`-bit sink vertex of the directed graph presented by `evalCircuitCode n cP` and
`evalCircuitCode n cS`. -/
abbrev SinkOfLine : (ℕ × CircuitCode × CircuitCode) → List Bool → Prop :=
  sinkOfLineRel Prod.fst (fun p => evalCircuitCode p.1.1 p.1.2.1 p.2)
    (fun p => evalCircuitCode p.1.1 p.1.2.2 p.2)

/-- `SinkOfLine` is a total search problem. -/
theorem isTotalSearch_SinkOfLine : IsTotalSearch SinkOfLine :=
  isTotalSearch_sinkOfLineRel fun _ _ _ => length_evalCircuitCode _ _ _

/-- `SinkOfLine` lies in `PPADS`. -/
theorem SinkOfLine_mem_PPADS : SinkOfLine ∈ PPADS encEndOfLine :=
  sinkOfLineRel_mem_PPADS (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ _ _ => length_evalCircuitCode _ _ _) (fun _ _ _ => length_evalCircuitCode _ _ _)

private theorem sinkOfLineRel_searchReducible_SinkOfLine {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {P S : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encPair enc encBits) encBits)
    (hS : ComputableInPolyTime S (encPair enc encBits) encBits)
    (hP_len : PreservesWidth n P) (hS_len : PreservesWidth n S) :
    SearchReducible enc encEndOfLine (sinkOfLineRel n P S) SinkOfLine := by
  obtain ⟨cP, hcP, hPs⟩ := exists_uniformCircuitCodes hn hn hP hP_len
  obtain ⟨cS, hcS, hSs⟩ := exists_uniformCircuitCodes hn hn hS hS_len
  have hPs' : ∀ a u, u.length = n a → evalCircuitCode (n a) (cP a) u = P (a, u) := fun a u hu => by
    rw [evalCircuitCode, hPs a u hu, padBits_of_length_eq (hP_len a u hu)]
  have hSs' : ∀ a u, u.length = n a → evalCircuitCode (n a) (cS a) u = S (a, u) := fun a u hu => by
    rw [evalCircuitCode, hSs a u hu, padBits_of_length_eq (hS_len a u hu)]
  apply SearchReducible.of_isTotalSearch isTotalSearch_SinkOfLine
    (hn.prod (hcP.prod hcS)) (snd enc encBits)
  intro a u hw
  let P' (p : α × List Bool) := evalCircuitCode (n p.1) (cP p.1) p.2
  let S' (p : α × List Bool) := evalCircuitCode (n p.1) (cS p.1) p.2
  change sinkOfLineRel n P' S' a u at hw
  obtain ⟨hu, hout, hsrc⟩ := hw
  have hin : hasIn n P' S' a u = hasIn n P S a u := by
    simp only [hasIn, P', S', hPs' a u hu, hSs' a _ (hP_len a u hu)]
  have hout_eq : hasOut n P' S' a u = hasOut n P S a u := by
    simp only [hasOut, P', S', hSs' a u hu, hPs' a _ (hS_len a u hu)]
  exact ⟨hu, hout_eq ▸ hout, by simpa only [hin] using hsrc⟩

/-- `SinkOfLine` (`SoL`) is `PPADS`-complete under polynomial-time search reductions. -/
theorem SinkOfLine_searchComplete : SearchComplete @PPADS encEndOfLine SinkOfLine := by
  refine ⟨SinkOfLine_mem_PPADS, fun _ enc R hR => ?_⟩
  obtain ⟨-, n, P, S, hn, hP, hS, hP_len, hS_len, hred⟩ := mem_PPADS.mp hR
  exact hred.trans (sinkOfLineRel_searchReducible_SinkOfLine hn hP hS hP_len hS_len)

end Papers.lipics_ccc_2022_33

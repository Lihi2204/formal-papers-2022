module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ezra and Ron D. Rothblum, "Small
   Circuits Imply Efficient Arthur-Merlin Protocols", lipics-itcs-2022-67, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.67. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_67.Models
public import Papers.lipics_itcs_2022_67.DNFPruning
public import Papers.lipics_itcs_2022_67.InnerProductHIP
public import Papers.lipics_itcs_2022_67.Communication
public import Papers.lipics_itcs_2022_67.Streaming
public import Papers.lipics_itcs_2022_67.Triangle

import Mathlib.Tactic.NormNum

/-!
# Small Circuits Imply Efficient Arthur–Merlin Protocols (`lipics-itcs-2022-67`)

This package formalizes Michael Ezra $\square$'s ITCS 2022 paper *Small Circuits Imply Efficient
Arthur-Merlin Protocols* (DOI: `10.4230/LIPIcs.ITCS.2022.67`, CC BY 4.0), proving that small
`DNF ∘ T` circuits approximating the inner product function `IP₂` on more than a `5 / 6 + ε`
fraction of inputs yield efficient Arthur–Merlin protocols in holographic interactive proofs,
communication complexity, and data streaming:

- **`Papers.lipics_itcs_2022_67.Models`**: Definition 4 (`langIP`), `DNF ∘ T` circuits
  (`DNFCompLinear`), `AM[2]-HIP`, `AM[2]-CC`, `AM[k]-DS`, Newman randomness reduction, linear-code
  `AM[2]-HIP` compilers to `AM[2]-DS` and `AM[2]-CC`, and Babai–Moran round collapse for `AM[6]-DS`.
- **`Papers.lipics_itcs_2022_67.DNFPruning`**: Linear-algebraic width pruning for `DNF ∘ T`
  circuits (`exists_narrow_dnf_comp_linear`) and spectral-norm size lower bound for `IP₂`
  (`le_size_add_one_of_approximatesIP2`).
- **`Papers.lipics_itcs_2022_67.InnerProductHIP`**: Lemma 5 (`lemma5_am2hip_langIP`) and
  Corollary 6 (`corollary6_am2ds_langIP`, `corollary6_am2cc_langIP`).
- **`Papers.lipics_itcs_2022_67.Communication`**: Theorem 7 (`theorem7_am2cc_sparse_poly`) and
  Corollary 8 (`corollary8_am2cc_ac0_parity_exact`, `corollary8_am2cc_ac0_parity`) via randomized
  Razborov–Smolensky polynomials for `AC⁰(⊕)`.
- **`Papers.lipics_itcs_2022_67.Streaming`**: Theorem 9 (`theorem9_am2d_ds_low_degree_poly`) for
  degree-`d` polynomials over `GF(2)` via multi-round linear-combination collapsing.
- **`Papers.lipics_itcs_2022_67.Triangle`**: Definition 10 (`IsValidEdgeStream`,
  `triangleParity`, `langTriangleParity`) and Theorem 11 (`theorem11_am2_ds_triangle_parity`) for
  `⊕Triangle` on arbitrary-order edge streams.
-/

public section

namespace Papers.lipics_itcs_2022_67

open Cslib Cslib.BitString Cslib.Logic.PL Finset

/-! ### Joint Non-Vacuity Witness on Intended-Domain Objects -/

/-- An explicit size-`1` `DNF ∘ Linear` circuit on `1 + 1` input bits using the identity linear map
and the single 2-literal term `x₀ ∧ y₀`, which computes `IP₂` on `1`-bit vectors **exactly**. -/
def ip1ExactCircuit : DNFCompLinear (1 + 1) 2 where
  linear := LinearMap.id
  dnf := [[(0, true), (1, true)]]

/-- `ip1ExactCircuit` agrees with `IP₂` on every input `z : BitString (1 + 1)`. -/
theorem ip1ExactCircuit_eval_eq_ip2 (z : BitString (1 + 1)) :
    ip1ExactCircuit.eval z = ip2 (fstBits z) (sndBits z) := by
  have hfst : fstBits z 0 = z 0 := by
    change z (Fin.castAdd 1 0) = z 0; rfl
  have hsnd : sndBits z 0 = z 1 := by
    change z (Fin.natAdd 1 0) = z 1; rfl
  rw [DNFCompLinear.eval_eq, ip2_eq]
  simp only [ip1ExactCircuit, evalLinearCode_id, DNF.eval, Term.eval, Literal.eval,
    List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.or_false,
    beq_true, dotProduct, Fin.sum_univ_one, hfst, hsnd]
  cases z 0 <;> cases z 1 <;> rfl

/-- `ip1ExactCircuit` satisfies the `ApproximatesIP2 (5 / 6 + 1 / 6)` hypothesis with `ε = 1 / 6`.
-/
theorem ip1ExactCircuit_approximatesIP2 :
    ip1ExactCircuit.ApproximatesIP2 (5 / 6 + (1 / 6 : ℝ)) := by
  rw [DNFCompLinear.approximatesIP2_iff]
  have hfilt : (univ.filter fun z : BitString (1 + 1) ↦
      ip1ExactCircuit.eval z = ip2 (fstBits z) (sndBits z)) = univ := by
    ext z
    simp [ip1ExactCircuit_eval_eq_ip2 z]
  rw [hfilt, Finset.card_univ]
  norm_num

/-- Joint non-vacuity witness showing that a single concrete `DNF ∘ T` circuit (`ip1ExactCircuit`)
simultaneously inhabits the hypotheses of Lemma 5, Corollary 6, Theorem 7, Theorem 9, and
Theorem 11 (`n = 2`, `M = 1 = Nat.choose 2 2`), yielding genuine protocols in every model. -/
theorem joint_nonvacuity_witness :
    let C := ip1ExactCircuit
    let ε : ℝ := 1 / 6
    let P_sparse : SparsePoly 1 1 :=
      { coeff := fun _ ↦ true, leftVars := fun _ ↦ {0}, rightVars := fun _ ↦ {0} }
    let P_deg1 : BitString 1 → ZMod 2 := monomial (ZMod 2) ({0} : Finset (Fin 1))
    (0 < ε) ∧
    C.ApproximatesIP2 (5 / 6 + ε) ∧
    (P_deg1 ∈ lowDegree (ZMod 2) (Fin 1) 1) ∧
    (Nat.choose 2 2 ≤ 1) ∧
    (∃ H : AM2HIP Bool 2,
      H.Decides (fun p : BitString 1 × BitString 1 ↦
        evalLinearCode C.linear (Fin.append p.1 p.2)) (langIP 1)) ∧
    (∃ Q : AM2CC (BitString 1) (BitString 1),
      Q.Decides {p | P_sparse.eval p.1 p.2 = true}) ∧
    (∃ Q : AMDS (Fin 1 × Bool),
      Q.IsAMk 2 ∧ Q.DecidesBits {x : BitString 1 | bitEquiv (P_deg1 x) = true}) ∧
    (∃ Q : AMDS (EdgePair 2),
      Q.IsAMk 2 ∧ Q.DecidesOn (validEdgeStreams 2) (langTriangleParity 2 false)) := by
  intro C ε P_sparse P_deg1
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have happrox : C.ApproximatesIP2 (5 / 6 + ε) := ip1ExactCircuit_approximatesIP2
  have hdeg1 : P_deg1 ∈ lowDegree (ZMod 2) (Fin 1) 1 :=
    Submodule.subset_span ⟨{0}, by simp, rfl⟩
  have hM : Nat.choose 2 2 ≤ 1 := by decide
  obtain ⟨H, _, _, _, hH⟩ := lemma5_am2hip_langIP C hε happrox
  obtain ⟨Q_cc, _, _, hQ_cc⟩ := theorem7_am2cc_sparse_poly C hε happrox P_sparse true
  obtain ⟨Q_ds, hQ_ds_am, _, _, _, hQ_ds⟩ :=
    theorem9_am2d_ds_low_degree_poly C hε happrox hdeg1 true
  obtain ⟨Q_tri, hQ_tri_am, _, _, _, hQ_tri⟩ :=
    theorem11_am2_ds_triangle_parity hM C hε happrox false
  exact ⟨hε, happrox, hdeg1, hM, ⟨H, hH⟩, ⟨Q_cc, hQ_cc⟩, ⟨Q_ds, hQ_ds_am, hQ_ds⟩,
    ⟨Q_tri, hQ_tri_am, hQ_tri⟩⟩

end Papers.lipics_itcs_2022_67

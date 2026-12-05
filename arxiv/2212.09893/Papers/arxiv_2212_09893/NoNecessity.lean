module

/- Source paper attribution (adapted work):
   Adapted from: Alejandro Illanes, Verónica Martínez-de-la-Vega,
   Jorge M. Martínez-Montejano, Daria Michalik, "Diagonals separating the square of a continuum",
   arXiv:2212.09893 (v1), https://arxiv.org/abs/2212.09893.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import PaperLib.Dynamics.SymbolicDynamics.ChaconCantor
public import PaperLib.Topology.Connected.Decomposability
public import Papers.arxiv_2212_09893.ColocalConnectedness
public import Papers.arxiv_2212_09893.NoSufficiency

import Mathlib.Topology.Metrizable.Uniformity

/-!
# No Necessity for Decomposability in Diagonal Separation

This module instantiates Section 3 of Alejandro Illanes, Verónica Martínez-de-la-Vega,
Jorge M. Martínez-Montejano, and Daria Michalik, *Diagonals separating the square of a continuum*
(`arXiv:2212.09893v1`), on the Cantor-set realization `Dynamics.chaconCantorHomeomorph` of the
Chacón homeomorphism (`PaperLib.Dynamics.SymbolicDynamics.ChaconCantor`), proving the
non-necessity theorem and completing the negative answer to Question `\ref{dos}` of Katsuura and
Lewis:

1. **Concrete indecomposable continuum `ChaconSuspension`**:
   `Papers.arxiv_2212_09893.ChaconSuspension := CantorSuspension Dynamics.chaconCantorHomeomorph`
   is a compact, connected, Hausdorff, metrizable, nontrivial space
   (`Papers.arxiv_2212_09893.chaconSuspension_metrizable`,
   `Papers.arxiv_2212_09893.chaconSuspension_compact`,
   `Papers.arxiv_2212_09893.chaconSuspension_t2`,
   `Papers.arxiv_2212_09893.chaconSuspension_nontrivial`,
   `Papers.arxiv_2212_09893.chaconSuspension_connected`). Applying
   `Papers.arxiv_2212_09893.section3_theorem_of_forwardOrbit` to
   `Dynamics.forall_dense_forwardOrbit_chaconCantorHomeomorph` and
   `Dynamics.exists_dense_forwardOrbit_prod_chaconCantorHomeomorph` yields indecomposability
   (`Papers.arxiv_2212_09893.isIndecomposable_chaconSuspension`), colocal connectedness of the
   diagonal (`Papers.arxiv_2212_09893.isColocallyConnectedIn_diagonal_chaconSuspension`),
   continuumwise connectedness of the complement of the diagonal
   (`Papers.arxiv_2212_09893.isContinuumwiseConnected_compl_diagonal_chaconSuspension`), and
   failure to be a topological arc or decomposable
   (`Papers.arxiv_2212_09893.not_isTopologicalArc_chaconSuspension`,
   `Papers.arxiv_2212_09893.not_isDecomposable_chaconSuspension`).
2. **Refutation of necessity and full negative answer to the Katsuura–Lewis question**:
   equipping `ChaconSuspension` with a compatible metric via
   `TopologicalSpace.metrizableSpaceMetric` proves
   `Papers.arxiv_2212_09893.no_necessity_question_dos`. Combining this with
   `Papers.arxiv_2212_09893.no_sufficiency_question_dos` shows that neither implication holds
   (`Papers.arxiv_2212_09893.question_dos_neither_implication`,
   `Papers.arxiv_2212_09893.not_question_dos_sufficiency`,
   `Papers.arxiv_2212_09893.not_question_dos_necessity`,
   `Papers.arxiv_2212_09893.not_question_dos_iff`).

## Main declarations

- `Papers.arxiv_2212_09893.ChaconSuspension`,
  `Papers.arxiv_2212_09893.chaconSuspension_metrizable`,
  `Papers.arxiv_2212_09893.chaconSuspension_compact`,
  `Papers.arxiv_2212_09893.chaconSuspension_t2`,
  `Papers.arxiv_2212_09893.chaconSuspension_nontrivial`,
  `Papers.arxiv_2212_09893.chaconSuspension_connected`.
- `Papers.arxiv_2212_09893.isIndecomposable_chaconSuspension`,
  `Papers.arxiv_2212_09893.isColocallyConnectedIn_diagonal_chaconSuspension`,
  `Papers.arxiv_2212_09893.isContinuumwiseConnected_compl_diagonal_chaconSuspension`,
  `Papers.arxiv_2212_09893.not_isTopologicalArc_chaconSuspension`,
  `Papers.arxiv_2212_09893.not_isDecomposable_chaconSuspension`.
- `Papers.arxiv_2212_09893.no_necessity_question_dos`,
  `Papers.arxiv_2212_09893.question_dos_neither_implication`,
  `Papers.arxiv_2212_09893.not_question_dos_sufficiency`,
  `Papers.arxiv_2212_09893.not_question_dos_necessity`,
  `Papers.arxiv_2212_09893.not_question_dos_iff`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2212.09893v1`):
  - Abstract, Section 1 (, lines 97, 155–160), and Section 2 (lines 190–194):
    `Papers.arxiv_2212_09893.question_dos_neither_implication`,
    `Papers.arxiv_2212_09893.not_question_dos_sufficiency`,
    `Papers.arxiv_2212_09893.not_question_dos_necessity`,
    `Papers.arxiv_2212_09893.not_question_dos_iff`.
  - Section 3 (`No Necessity`, lines 211–239):
    `Papers.arxiv_2212_09893.ChaconSuspension`,
    `Papers.arxiv_2212_09893.chaconSuspension_metrizable`,
    `Papers.arxiv_2212_09893.chaconSuspension_compact`,
    `Papers.arxiv_2212_09893.chaconSuspension_t2`,
    `Papers.arxiv_2212_09893.chaconSuspension_nontrivial`,
    `Papers.arxiv_2212_09893.chaconSuspension_connected`,
    `Papers.arxiv_2212_09893.isIndecomposable_chaconSuspension`,
    `Papers.arxiv_2212_09893.isColocallyConnectedIn_diagonal_chaconSuspension`,
    `Papers.arxiv_2212_09893.isContinuumwiseConnected_compl_diagonal_chaconSuspension`,
    `Papers.arxiv_2212_09893.not_isTopologicalArc_chaconSuspension`,
    `Papers.arxiv_2212_09893.not_isDecomposable_chaconSuspension`,
    `Papers.arxiv_2212_09893.no_necessity_question_dos`.

## Formalization Notes

None for Section 3 and  (compiled text).
-/

public section

namespace Papers.arxiv_2212_09893

open TopologicalSpace

section ChaconSuspensionSpace

/-- The suspension continuum `(cantorSet × [0, 1]) / ((p, 1) ~ (f p, 0))` associated with the
Chacón–Cantor homeomorphism `Dynamics.chaconCantorHomeomorph : cantorSet ≃ₜ cantorSet`. -/
abbrev ChaconSuspension : Type :=
  CantorSuspension Dynamics.chaconCantorHomeomorph

/-- `ChaconSuspension` is metrizable. -/
theorem chaconSuspension_metrizable : MetrizableSpace ChaconSuspension := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact metrizableSpace_cantorSuspension Dynamics.chaconCantorHomeomorph

/-- `ChaconSuspension` is compact. -/
theorem chaconSuspension_compact : CompactSpace ChaconSuspension := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact instCompactSpaceCantorSuspension Dynamics.chaconCantorHomeomorph

/-- `ChaconSuspension` is Hausdorff (`T2Space`). -/
theorem chaconSuspension_t2 : T2Space ChaconSuspension := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact instT2SpaceCantorSuspension Dynamics.chaconCantorHomeomorph

/-- `ChaconSuspension` is nontrivial. -/
theorem chaconSuspension_nontrivial : Nontrivial ChaconSuspension := by
  have : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
  exact instNontrivialCantorSuspension Dynamics.chaconCantorHomeomorph

/-- `ChaconSuspension` is connected. -/
theorem chaconSuspension_connected : ConnectedSpace ChaconSuspension := by
  have : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
  exact connectedSpace_cantorSuspension Dynamics.chaconCantorHomeomorph
    ⟨⟨0, zero_mem_cantorSet⟩,
      (_root_.Homeomorph.isMinimalHomeo_iff Dynamics.chaconCantorHomeomorph).mp
        Dynamics.isMinimalHomeo_chaconCantorHomeomorph _⟩

/-- `ChaconSuspension` is an indecomposable continuum. -/
theorem isIndecomposable_chaconSuspension : IsIndecomposable ChaconSuspension :=
  (section3_theorem_of_forwardOrbit
    Dynamics.forall_dense_forwardOrbit_chaconCantorHomeomorph
    Dynamics.exists_dense_forwardOrbit_prod_chaconCantorHomeomorph).1

/-- The diagonal `Set.diagonal ChaconSuspension` is colocally connected in the square
`ChaconSuspension × ChaconSuspension`. -/
theorem isColocallyConnectedIn_diagonal_chaconSuspension :
    IsColocallyConnectedIn (Set.diagonal ChaconSuspension) :=
  (section3_theorem_of_forwardOrbit
    Dynamics.forall_dense_forwardOrbit_chaconCantorHomeomorph
    Dynamics.exists_dense_forwardOrbit_prod_chaconCantorHomeomorph).2

/-- The complement `(Set.diagonal ChaconSuspension)ᶜ` of the diagonal in
`ChaconSuspension × ChaconSuspension` is continuumwise connected. -/
theorem isContinuumwiseConnected_compl_diagonal_chaconSuspension :
    IsContinuumwiseConnected (Set.diagonal ChaconSuspension)ᶜ := by
  have : CompactSpace ChaconSuspension := chaconSuspension_compact
  have : T2Space ChaconSuspension := chaconSuspension_t2
  exact isColocallyConnectedIn_diagonal_chaconSuspension.isContinuumwiseConnected_compl

/-- `ChaconSuspension` is not a topological arc. -/
theorem not_isTopologicalArc_chaconSuspension : ¬ IsTopologicalArc ChaconSuspension :=
  isIndecomposable_chaconSuspension.not_isTopologicalArc

/-- `ChaconSuspension` is not decomposable. -/
theorem not_isDecomposable_chaconSuspension : ¬ IsDecomposable ChaconSuspension :=
  isIndecomposable_chaconSuspension.not_isDecomposable

end ChaconSuspensionSpace

section QuestionDosRefutation

/-- **No Necessity**: there exists an indecomposable non-arc compact connected nontrivial metric
space `X` such that `(Set.diagonal X)ᶜ` is continuumwise connected, witnessed by
`ChaconSuspension`. -/
theorem no_necessity_question_dos :
    ∃ (X : Type) (_ : MetricSpace X),
      CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
        ¬ IsTopologicalArc X ∧ IsIndecomposable X ∧
        IsContinuumwiseConnected (Set.diagonal X)ᶜ := by
  have : MetrizableSpace ChaconSuspension := chaconSuspension_metrizable
  let m : MetricSpace ChaconSuspension := metrizableSpaceMetric ChaconSuspension
  have hm_top : m.toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceCantorSuspension Dynamics.chaconCantorHomeomorph := rfl
  refine ⟨ChaconSuspension, m, ?_⟩
  exact ⟨hm_top ▸ chaconSuspension_compact, hm_top ▸ chaconSuspension_connected,
    chaconSuspension_nontrivial, hm_top ▸ not_isTopologicalArc_chaconSuspension,
    hm_top ▸ isIndecomposable_chaconSuspension,
    hm_top ▸ isContinuumwiseConnected_compl_diagonal_chaconSuspension⟩

/-- Neither implication in the Katsuura–Lewis question holds: there exist both a decomposable
non-arc metric continuum whose square minus the diagonal fails to be continuumwise connected, and
an indecomposable non-arc metric continuum whose square minus the diagonal is continuumwise
connected. -/
theorem question_dos_neither_implication :
    (∃ (X : Type) (_ : MetricSpace X),
      CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
        ¬ IsTopologicalArc X ∧ IsDecomposable X ∧
        ¬ IsContinuumwiseConnected (Set.diagonal X)ᶜ) ∧
    (∃ (X : Type) (_ : MetricSpace X),
      CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
        ¬ IsTopologicalArc X ∧ ¬ IsDecomposable X ∧
        IsContinuumwiseConnected (Set.diagonal X)ᶜ) := by
  refine ⟨no_sufficiency_question_dos, ?_⟩
  obtain ⟨X, m, hcomp, hconn, hnt, harc, hind, hcw⟩ := no_necessity_question_dos
  exact ⟨X, m, hcomp, hconn, hnt, harc, hind.not_isDecomposable, hcw⟩

/-- Sufficiency fails in the Katsuura–Lewis question: not every decomposable non-arc metric
continuum has continuumwise connected complement of the diagonal in its square. -/
theorem not_question_dos_sufficiency :
    ¬ (∀ (X : Type) [MetricSpace X],
      CompactSpace X → ConnectedSpace X → Nontrivial X →
        ¬ IsTopologicalArc X → IsDecomposable X →
        IsContinuumwiseConnected (Set.diagonal X)ᶜ) := by
  intro h
  obtain ⟨X, _, hcomp, hconn, hnt, harc, hdec, hncw⟩ := no_sufficiency_question_dos
  exact hncw (h X hcomp hconn hnt harc hdec)

/-- Necessity fails in the Katsuura–Lewis question: not every non-arc metric continuum with
continuumwise connected complement of the diagonal in its square is decomposable. -/
theorem not_question_dos_necessity :
    ¬ (∀ (X : Type) [MetricSpace X],
      CompactSpace X → ConnectedSpace X → Nontrivial X →
        ¬ IsTopologicalArc X → IsContinuumwiseConnected (Set.diagonal X)ᶜ →
        IsDecomposable X) := by
  intro h
  obtain ⟨X, _, hcomp, hconn, hnt, harc, hind, hcw⟩ := no_necessity_question_dos
  exact hind.not_isDecomposable (h X hcomp hconn hnt harc hcw)

/-- Negative answer to the Katsuura–Lewis question: for non-arc metric continua `X`, continuumwise
connectedness of `(Set.diagonal X)ᶜ` is not equivalent to decomposability of `X`. -/
theorem not_question_dos_iff :
    ¬ (∀ (X : Type) [MetricSpace X],
      CompactSpace X → ConnectedSpace X → Nontrivial X →
        ¬ IsTopologicalArc X →
        (IsContinuumwiseConnected (Set.diagonal X)ᶜ ↔ IsDecomposable X)) := by
  intro h
  exact not_question_dos_necessity fun X _ hcomp hconn hnt harc hcw ↦
    (h X hcomp hconn hnt harc).mp hcw

end QuestionDosRefutation

end Papers.arxiv_2212_09893

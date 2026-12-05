module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Natasha Morrison, Jonathan
   A. Noel, "Common pairs of graphs", arXiv:2208.02045, https://arxiv.org/abs/2208.02045, DOI:
   https://doi.org/10.1017/s0963548325000094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02045.Defs
public import Papers.arxiv_2208_02045.FlagAlgebras
public import Papers.arxiv_2208_02045.FlagClasses
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.PosDef

import all Papers.arxiv_2208_02045.FlagAlgebras
import all Papers.arxiv_2208_02045.FlagClasses

/-!
# The `(1/2, 1/2)` Flag Algebra Certificate for `(C₄, C₅)`

This module formalizes the `(1/2, 1/2)` half of Theorem `th:Flag` (`common1.tex:827, 1236-1283`)
of Natalie Behague, Natasha Morrison, and Jonathan A. Noel, *Common Pairs of Graphs*
(`arXiv:2208.02045`), proving that `(C₄, C₅)` is `(1/2, 1/2)`-common via the four verbatim
printed `8 × 8` positive semidefinite matrices `M₁, M₂, M₃, M₄` scaled by `1 / 8640`. All results
are verified under standard Lean axioms without `sorry` or `native_decide`.

## Main declarations

- `halfScaledMatrix`, `halfMatrix`, `halfMatrix_def`, `halfMatrix_apply`: the four verbatim
  integer matrices `S₁, …, S₄` (`common1.tex:1238-1273`) and their real scalings
  `Mᵢ = (8640 : ℝ)⁻¹ • Sᵢ`.
- `halfScaledMatrix_isSymm`, `halfMatrix_isSymm`, `halfMatrix_posSemidef`: symmetry and positive
  semidefiniteness of `halfMatrix i` for all `i : Fin 4`, certified via exact integer rank-1 SOS
  decompositions and `posSemidef_of_nat_sos_entry`.
- `halfScaledMatrix_class_int_eq`, `halfMatrix_flagInequalityAt_eq`,
  `halfMatrix_flagInequalityAt`: exact equality (and inequality) on all `34` canonical `5`-vertex
  graph classes and hence on every `SimpleGraph (Fin 5)`.
- `isCommonPair_cycleGraph_four_five_half`: `(C₄, C₅)` is `(1/2, 1/2)`-common.
- `injHomDensity_cycleGraph_four_top`, `injHomDensity_cycleGraph_five_top_compl`,
  `flagCoeff_top`, `halfCert_eval_top`: explicit verification example for `J = K₅`.
- `k3DisjointK2Graph`, `injHomDensity_cycleGraph_four_k3DisjointK2`,
  `injHomDensity_cycleGraph_five_k3DisjointK2_compl`, `flagCoeff_k3DisjointK2`,
  `halfCert_eval_k3DisjointK2`: explicit verification example for `J = K₃ ⊔ K₂`.

## Source correspondence

- `common1.tex:1238-1273` -> `halfScaledMatrix`, `halfMatrix`, `halfMatrix_posSemidef`.
- `common1.tex:827, 1236-1274` (, `(1/2, 1/2)` part) ->
  `halfScaledMatrix_class_int_eq`, `halfMatrix_flagInequalityAt_eq`,
  `isCommonPair_cycleGraph_four_five_half`.
- `common1.tex:1274-1276` (`J = K₅` verification example) ->
  `injHomDensity_cycleGraph_four_top`, `injHomDensity_cycleGraph_five_top_compl`,
  `flagCoeff_top`, `halfCert_eval_top`.
- `common1.tex:1276-1283` (`J = K₃ ⊔ K₂` verification example) ->
  `k3DisjointK2Graph`, `injHomDensity_cycleGraph_four_k3DisjointK2`,
  `injHomDensity_cycleGraph_five_k3DisjointK2_compl`, `flagCoeff_k3DisjointK2`,
  `halfCert_eval_k3DisjointK2`.

## Formalization Notes

In `common1.tex:1280` (the `J = K₃ ⊔ K₂` verification example), the prose writes
`c(F_{i,a}, F_{i,b}, K₅) = 0` in place of `c(F_{i,a}, F_{i,b}, J) = 0`; `flagCoeff_k3DisjointK2`
formalizes the accurate statement for `J = K₃ ⊔ K₂` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2208_02045

open Finset SimpleGraph TauCeti.DenseGraphLimits

section HalfMatrices

/-- The four `8 × 8` integer matrices `S₁, …, S₄` (indexed by `0, 1, 2, 3 : Fin 4`) for the
`(1/2, 1/2)` flag algebra certificate of `(C₄, C₅)`, before scaling by `1 / 8640`. -/
def halfScaledMatrix : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => !![
    25704, 6806, 6806, 6806, -8112, -8112, -8112, -21786;
    6806, 10512, -1080, -1080, 481, 481, -9334, -6786;
    6806, -1080, 10512, -1080, 481, -9334, 481, -6786;
    6806, -1080, -1080, 10512, -9334, 481, 481, -6786;
    -8112, 481, 481, -9334, 11304, -720, -720, 6620;
    -8112, 481, -9334, 481, -720, 11304, -720, 6620;
    -8112, -9334, 481, 481, -720, -720, 11304, 6620;
    -21786, -6786, -6786, -6786, 6620, 6620, 6620, 22284]
  | 1 => !![
    52260, 4029, 4029, 31650, -33264, -7632, -7632, -43440;
    4029, 19224, -5400, -864, 864, -5469, -6120, -6264;
    4029, -5400, 19224, -864, 864, -6120, -5469, -6264;
    31650, -864, -864, 35976, -35484, -111, -111, -30192;
    -33264, 864, 864, -35484, 37140, 216, 216, 29448;
    -7632, -5469, -6120, -111, 216, 14586, -1230, 5760;
    -7632, -6120, -5469, -111, 216, -1230, 14586, 5760;
    -43440, -6264, -6264, -30192, 29448, 5760, 5760, 45192]
  | 2 => !![
    40104, 7458, 11880, 11880, -10095, -10095, -17496, -33636;
    7458, 33852, -3888, -3888, 978, 978, -15768, -19722;
    11880, -3888, 16560, 3390, -3660, -12075, -2463, -9744;
    11880, -3888, 3390, 16560, -12075, -3660, -2463, -9744;
    -10095, 978, -3660, -12075, 15366, -144, 105, 9525;
    -10095, 978, -12075, -3660, -144, 15366, 105, 9525;
    -17496, -15768, -2463, -2463, 105, 105, 24372, 13608;
    -33636, -19722, -9744, -9744, 9525, 9525, 13608, 40188]
  | 3 => !![
    15552, 4912, 4912, 4912, -5166, -5166, -5166, -14790;
    4912, 10504, -1728, -1728, 824, 824, -8640, -4968;
    4912, -1728, 10504, -1728, 824, -8640, 824, -4968;
    4912, -1728, -1728, 10504, -8640, 824, 824, -4968;
    -5166, 824, 824, -8640, 10760, -1694, -1694, 4786;
    -5166, 824, -8640, 824, -1694, 10760, -1694, 4786;
    -5166, -8640, 824, 824, -1694, -1694, 10760, 4786;
    -14790, -4968, -4968, -4968, 4786, 4786, 4786, 15336]

/-- The four real `8 × 8` flag certificate matrices `Mᵢ = (8640 : ℝ)⁻¹ • Sᵢ` for `(1/2, 1/2)`. -/
noncomputable def halfMatrix (i : Fin 4) : Matrix (Fin 8) (Fin 8) ℝ :=
  (8640 : ℝ)⁻¹ • (halfScaledMatrix i).map ((↑) : ℤ → ℝ)

/-- Definitional formula for `halfMatrix`. -/
theorem halfMatrix_def (i : Fin 4) :
    halfMatrix i = (8640 : ℝ)⁻¹ • (halfScaledMatrix i).map ((↑) : ℤ → ℝ) := by rfl

/-- Entrywise evaluation of `halfMatrix`. -/
@[simp]
theorem halfMatrix_apply (i : Fin 4) (a b : Fin 8) :
    halfMatrix i a b = (8640 : ℝ)⁻¹ * (halfScaledMatrix i a b : ℝ) := by
  simp [halfMatrix_def]

/-- Each integer matrix `halfScaledMatrix i` is symmetric. -/
theorem halfScaledMatrix_isSymm (i : Fin 4) : (halfScaledMatrix i).IsSymm := by
  fin_cases i <;> decide

/-- Each real certificate matrix `halfMatrix i` is symmetric. -/
theorem halfMatrix_isSymm (i : Fin 4) : (halfMatrix i).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, halfMatrix_apply]
  have h := congrFun (congrFun (halfScaledMatrix_isSymm i) a) b
  change halfScaledMatrix i b a = halfScaledMatrix i a b at h
  rw [h]

end HalfMatrices

section PositiveSemidefiniteness

private def halfSosScale : Fin 4 → ℕ
  | 0 => 38407379472
  | 1 => 819148907177904019627008
  | 2 => 95788586455440006844925723941000
  | 3 => 431145891

private def halfSosTerms : Fin 4 → List (ℕ × (Fin 8 → ℤ))
  | 0 => [
    (5976872, ![12852, 3403, 3403, 3403, -4056, -4056, -4056, -10893]),
    (2944, ![0, -86047, -86047, -86047, 97449, 97449, 97449, -34206]),
    (15913892350104, ![0, 1, 1, 1, 0, 0, 0, -3]),
    (1656633, ![0, 11592, -11592, 0, 0, 9815, -9815, 0]),
    (71314709221239, ![0, 0, 0, 0, 0, 1, -1, 0]),
    (552211, ![0, 11592, 11592, -23184, 19630, -9815, -9815, 0]),
    (23771569740413, ![0, 0, 0, 0, -2, 1, 1, 0])]
  | 1 => [
    (266650034888640631389, ![2686, 4608, 4608, -576, 576, -3863, -3863, -4176]),
    (802894049514140409, ![171486, 0, 0, 191296, -188672, -4455, -4455, -165200]),
    (3093163705098, ![-54753426, 0, 0, 0, -1453472, -968447, -968447, 58143792]),
    (1335168, ![-39947004258, 0, 0, 0, 36177353276, 1884825491, 1884825491, 0]),
    (1467540149379225193990851168, ![2, 0, 0, 0, 0, -1, -1, 0]),
    (149698265200640354464, ![0, 8208, -8208, 0, 0, 217, -217, 0]),
    (6470780416352832033559023968, ![0, 0, 0, 0, 0, 1, -1, 0])]
  | 2 => [
    (21606448072655640641712569310,
      ![7920, -2592, 6650, 6650, -5245, -5245, -1642, -6496]),
    (75108450907830641504893,
      ![5753400, 2679622, 0, 0, -160705, -160705, -3228048, -4883564]),
    (1392569533750073,
      ![0, -31785286426, 0, 0, 2934995515, 2934995515, -2778206016, 28693501412]),
    (348493250,
      ![0, 57476074181334, 0, 0, -1887320794199, -1887320794199, -53701432592936, 0]),
    (119476050192022830230560114690020250, ![0, 0, 0, 0, 1, 1, -2, 0]),
    (84069770027380857071344385373750, ![0, 0, 51, -51, 94, -94, 0, 0]),
    (412102369967854835831269145794361250, ![0, 0, 1, -1, 0, 0, 0, 0])]
  | 3 => [
    (77979, ![-7749, -3496, -3496, -3496, 3686, 3686, 3686, 7179]),
    (21128, ![149, 1683, 1683, 1683, 0, 0, 0, -5198]),
    (2022306743125, ![1, 0, 0, 0, 0, 0, 0, -1]),
    (1127916, ![0, 1529, -1529, 0, 0, 1183, -1183, 0]),
    (1106239428333, ![0, 0, 0, 0, 0, 1, -1, 0]),
    (375972, ![0, 1529, 1529, -3058, 2366, -1183, -1183, 0]),
    (368746476111, ![0, 0, 0, 0, -2, 1, 1, 0])]

private theorem halfSos_eq_0 :
    ∀ a b : Fin 8, (halfSosScale 0 : ℤ) * halfScaledMatrix 0 a b =
      sosEntrySum (halfSosTerms 0) a b := by
  decide

private theorem halfSos_eq_1 :
    ∀ a b : Fin 8, (halfSosScale 1 : ℤ) * halfScaledMatrix 1 a b =
      sosEntrySum (halfSosTerms 1) a b := by
  decide

private theorem halfSos_eq_2 :
    ∀ a b : Fin 8, (halfSosScale 2 : ℤ) * halfScaledMatrix 2 a b =
      sosEntrySum (halfSosTerms 2) a b := by
  decide

private theorem halfSos_eq_3 :
    ∀ a b : Fin 8, (halfSosScale 3 : ℤ) * halfScaledMatrix 3 a b =
      sosEntrySum (halfSosTerms 3) a b := by
  decide

/-- All four `(1/2, 1/2)` flag certificate matrices `halfMatrix i` are positive semidefinite. -/
theorem halfMatrix_posSemidef (i : Fin 4) : (halfMatrix i).PosSemidef := by
  rw [halfMatrix_def]
  fin_cases i
  · exact posSemidef_of_nat_sos_entry 8640 (halfSosScale 0) (by decide)
      (halfScaledMatrix 0) (halfSosTerms 0) halfSos_eq_0
  · exact posSemidef_of_nat_sos_entry 8640 (halfSosScale 1) (by decide)
      (halfScaledMatrix 1) (halfSosTerms 1) halfSos_eq_1
  · exact posSemidef_of_nat_sos_entry 8640 (halfSosScale 2) (by decide)
      (halfScaledMatrix 2) (halfSosTerms 2) halfSos_eq_2
  · exact posSemidef_of_nat_sos_entry 8640 (halfSosScale 3) (by decide)
      (halfScaledMatrix 3) (halfSosTerms 3) halfSos_eq_3

end PositiveSemidefiniteness

section ClassVerification

/-- Exact integer identity satisfied by `halfScaledMatrix` on all `34` isomorphism classes of
`5`-vertex graphs at `(p₁, p₂) = (1/2, 1/2)` and denominator `D₀ = 8640`. -/
theorem halfScaledMatrix_class_int_eq (s : Fin 34) :
    (18662400 : ℤ) =
      1382400 * (c4InjCount s : ℤ) + 2211840 * (c5ComplInjCount s : ℤ) -
        80 * flagQuadSum halfScaledMatrix s * (autVal s : ℤ) := by
  revert s
  decide

/-- The `(1/2, 1/2)` flag algebra inequality holds with exact equality `9 / 40` on all `34`
canonical `5`-vertex graph representatives. -/
theorem halfMatrix_flagInequalityAt_eq (s : Fin 34) :
    injHomDensity (SimpleGraph.cycleGraph 4) (repGraph s) /
        (((SimpleGraph.cycleGraph 4).edgeFinset.card : ℝ) *
          (1 / 2 : ℝ) ^ ((SimpleGraph.cycleGraph 4).edgeFinset.card - 1)) +
      injHomDensity (SimpleGraph.cycleGraph 5) (repGraph s)ᶜ /
        (((SimpleGraph.cycleGraph 5).edgeFinset.card : ℝ) *
          (1 / 2 : ℝ) ^ ((SimpleGraph.cycleGraph 5).edgeFinset.card - 1)) -
      ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8,
        halfMatrix i a b * flagCoeff i a b (repGraph s) = 9 / 40 := by
  have hc4 : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by decide
  have hc5 : (SimpleGraph.cycleGraph 5).edgeFinset.card = 5 := by decide
  rw [hc4, hc5, injHomDensity_cycleGraph_four_repGraph,
    injHomDensity_cycleGraph_five_repGraph_compl]
  simp only [Nat.cast_ofNat]
  have hq :
      (∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8,
          halfMatrix i a b * flagCoeff i a b (repGraph s)) =
        ((flagQuadSum halfScaledMatrix s : ℤ) : ℝ) * (autVal s : ℝ) / (120 * (8640 : ℝ)) := by
    simpa [halfMatrix_def] using flagQuad_repGraph_eq 8640 halfScaledMatrix s
  rw [hq]
  have hint :
      ((18662400 : ℤ) : ℝ) =
        ((1382400 * (c4InjCount s : ℤ) + 2211840 * (c5ComplInjCount s : ℤ) -
          80 * flagQuadSum halfScaledMatrix s * (autVal s : ℤ) : ℤ) : ℝ) :=
    congrArg ((↑) : ℤ → ℝ) (halfScaledMatrix_class_int_eq s)
  push_cast at hint
  norm_num
  linarith

/-- The `(1/2, 1/2)` flag certificate inequality holds for every `5`-vertex simple graph `J`. -/
theorem halfMatrix_flagInequalityAt (J : SimpleGraph (Fin 5)) :
    flagInequalityAt (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5)
      halfMatrix (1 / 2) (1 / 2) J := by
  rcases exists_repGraph_iso J with ⟨s, ⟨ψ⟩⟩
  refine (flagInequalityAt_congr (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5)
    halfMatrix (1 / 2) (1 / 2) ψ).mpr ?_
  rw [flagInequalityAt_def, halfMatrix_flagInequalityAt_eq s]
  have hc4 : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by decide
  have hc5 : (SimpleGraph.cycleGraph 5).edgeFinset.card = 5 := by decide
  rw [hc4, hc5]
  norm_num

/-- The pair `(C₄, C₅)` is `(1/2, 1/2)`-common. -/
theorem isCommonPair_cycleGraph_four_five_half :
    IsCommonPair (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5) (1 / 2) (1 / 2) := by
  have hnum : (1 / 2 : ℚ).num = 1 := by norm_num
  have hden : (1 / 2 : ℚ).den = 2 := by norm_num
  have h := isCommonPair_cycleGraph_four_five_of_scaledInt (1 / 2 : ℚ) (1 / 2 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) 8640 (by decide) halfScaledMatrix
    (fun i ↦ by simpa [halfMatrix_def] using halfMatrix_posSemidef i)
    (fun s ↦ by
      rw [hnum, hden]
      have heq := halfScaledMatrix_class_int_eq s
      norm_num
      linarith)
  simpa using h

end ClassVerification

section VerificationExamples

private theorem repGraph_last_eq_top : repGraph (33 : Fin 34) = (⊤ : SimpleGraph (Fin 5)) := by
  ext u v
  simp only [repGraph_adj, SimpleGraph.top_adj]
  revert u v
  decide

/-- For `K₅`, the injective homomorphism density of `C₄` equals `1`. -/
theorem injHomDensity_cycleGraph_four_top :
    injHomDensity (SimpleGraph.cycleGraph 4) (⊤ : SimpleGraph (Fin 5)) = 1 := by
  rw [← repGraph_last_eq_top, injHomDensity_cycleGraph_four_repGraph]
  change ((120 : ℕ) : ℝ) / 120 = 1
  norm_num

/-- For the complement of `K₅`, the injective homomorphism density of `C₅` equals `0`. -/
theorem injHomDensity_cycleGraph_five_top_compl :
    injHomDensity (SimpleGraph.cycleGraph 5) (⊤ : SimpleGraph (Fin 5))ᶜ = 0 := by
  rw [← repGraph_last_eq_top, injHomDensity_cycleGraph_five_repGraph_compl]
  change ((0 : ℕ) : ℝ) / 120 = 0
  norm_num

private theorem gluedClsIdx_last_iff (i : Fin 4) (a b : Fin 8) :
    (gluedClsIdx i a b false = (33 : Fin 34) ∨ gluedClsIdx i a b true = (33 : Fin 34)) ↔
      (i = 3 ∧ a = 7 ∧ b = 7) := by
  revert i a b
  decide

/-- For `J = K₅`, `flagCoeff i a b K₅ = 1` if `(i, a, b) = (3, 7, 7)` (corresponding to
`F_{4,8}, F_{4,8}` in `1`-based indexing) and `0` otherwise. -/
theorem flagCoeff_top (i : Fin 4) (a b : Fin 8) :
    flagCoeff i a b (⊤ : SimpleGraph (Fin 5)) =
      if i = 3 ∧ a = 7 ∧ b = 7 then (1 : ℝ) else 0 := by
  rw [← repGraph_last_eq_top, flagCoeff_repGraph]
  simp only [gluedClsIdx_last_iff]
  split_ifs
  · change ((120 : ℕ) : ℝ) / 120 = 1
    norm_num
  · norm_num

/-- Exact evaluation of the `(1/2, 1/2)` flag certificate expression at `J = K₅`, equaling
`9 / 40 = (1/2)/4 + (1/2)/5`. -/
theorem halfCert_eval_top :
    injHomDensity (SimpleGraph.cycleGraph 4) (⊤ : SimpleGraph (Fin 5)) /
        (((SimpleGraph.cycleGraph 4).edgeFinset.card : ℝ) *
          (1 / 2 : ℝ) ^ ((SimpleGraph.cycleGraph 4).edgeFinset.card - 1)) +
      injHomDensity (SimpleGraph.cycleGraph 5) (⊤ : SimpleGraph (Fin 5))ᶜ /
        (((SimpleGraph.cycleGraph 5).edgeFinset.card : ℝ) *
          (1 / 2 : ℝ) ^ ((SimpleGraph.cycleGraph 5).edgeFinset.card - 1)) -
      ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8,
        halfMatrix i a b * flagCoeff i a b (⊤ : SimpleGraph (Fin 5)) = 9 / 40 := by
  rw [← repGraph_last_eq_top]
  exact halfMatrix_flagInequalityAt_eq 33

/-- The `5`-vertex graph `K₃ ⊔ K₂` consisting of a triangle on `{0, 1, 2}` and a disjoint edge
on `{3, 4}`. -/
def k3DisjointK2Graph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)
    (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `k3DisjointK2Graph`. -/
@[simp]
theorem k3DisjointK2Graph_adj (u v : Fin 5) :
    k3DisjointK2Graph.Adj u v ↔
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)) := Iff.rfl

instance instDecidableRelK3DisjointK2GraphAdj : DecidableRel k3DisjointK2Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))))

private def k3DisjointK2IsoRep13 : k3DisjointK2Graph ≃g repGraph (13 : Fin 34) where
  toEquiv := Equiv.swap (0 : Fin 5) 3
  map_rel_iff' := by
    intro u v
    simp only [repGraph_adj, k3DisjointK2Graph_adj]
    revert u v
    decide

/-- For `K₃ ⊔ K₂`, the injective homomorphism density of `C₄` equals `0`. -/
theorem injHomDensity_cycleGraph_four_k3DisjointK2 :
    injHomDensity (SimpleGraph.cycleGraph 4) k3DisjointK2Graph = 0 := by
  rw [injHomDensity_congr_right _ k3DisjointK2IsoRep13,
    injHomDensity_cycleGraph_four_repGraph]
  change ((0 : ℕ) : ℝ) / 120 = 0
  norm_num

/-- For the complement of `K₃ ⊔ K₂`, the injective homomorphism density of `C₅` equals `0`. -/
theorem injHomDensity_cycleGraph_five_k3DisjointK2_compl :
    injHomDensity (SimpleGraph.cycleGraph 5) k3DisjointK2Graphᶜ = 0 := by
  rw [injHomDensity_congr_right _ (isoCompl k3DisjointK2IsoRep13),
    injHomDensity_cycleGraph_five_repGraph_compl]
  change ((0 : ℕ) : ℝ) / 120 = 0
  norm_num

private theorem gluedClsIdx_13_iff (i : Fin 4) (a b : Fin 8) :
    (gluedClsIdx i a b false = (13 : Fin 34) ∨ gluedClsIdx i a b true = (13 : Fin 34)) ↔
      ((i = 1 ∧ a = 3 ∧ b = 3) ∨ (i = 1 ∧ a = 3 ∧ b = 4) ∨
        (i = 1 ∧ a = 4 ∧ b = 3) ∨ (i = 3 ∧ a = 0 ∧ b = 0)) := by
  revert i a b
  decide

/-- For `J = K₃ ⊔ K₂`, `flagCoeff i a b J = 12 / 120` on the four triples
`(1, 3, 3), (1, 3, 4), (1, 4, 3), (3, 0, 0)` (corresponding to `(F_{2,4}, F_{2,4})`,
`(F_{2,4}, F_{2,5})`, `(F_{2,5}, F_{2,4})`, `(F_{4,1}, F_{4,1})` in `1`-based indexing) and `0`
otherwise. -/
theorem flagCoeff_k3DisjointK2 (i : Fin 4) (a b : Fin 8) :
    flagCoeff i a b k3DisjointK2Graph =
      if (i = 1 ∧ a = 3 ∧ b = 3) ∨ (i = 1 ∧ a = 3 ∧ b = 4) ∨
          (i = 1 ∧ a = 4 ∧ b = 3) ∨ (i = 3 ∧ a = 0 ∧ b = 0)
      then (12 : ℝ) / 120 else 0 := by
  rw [flagCoeff_congr i a b k3DisjointK2IsoRep13, flagCoeff_repGraph]
  simp only [gluedClsIdx_13_iff]
  split_ifs
  · change ((12 : ℕ) : ℝ) / 120 = (12 : ℝ) / 120
    norm_num
  · norm_num

/-- Exact evaluation of the `(1/2, 1/2)` flag certificate expression at `J = K₃ ⊔ K₂`, equaling
`9 / 40 = (1/2)/4 + (1/2)/5`. -/
theorem halfCert_eval_k3DisjointK2 :
    injHomDensity (SimpleGraph.cycleGraph 4) k3DisjointK2Graph /
        (((SimpleGraph.cycleGraph 4).edgeFinset.card : ℝ) *
          (1 / 2 : ℝ) ^ ((SimpleGraph.cycleGraph 4).edgeFinset.card - 1)) +
      injHomDensity (SimpleGraph.cycleGraph 5) k3DisjointK2Graphᶜ /
        (((SimpleGraph.cycleGraph 5).edgeFinset.card : ℝ) *
          (1 / 2 : ℝ) ^ ((SimpleGraph.cycleGraph 5).edgeFinset.card - 1)) -
      ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8,
        halfMatrix i a b * flagCoeff i a b k3DisjointK2Graph = 9 / 40 := by
  have h1 : injHomDensity (SimpleGraph.cycleGraph 4) k3DisjointK2Graph =
      injHomDensity (SimpleGraph.cycleGraph 4) (repGraph 13) :=
    injHomDensity_congr_right _ k3DisjointK2IsoRep13
  have h2 : injHomDensity (SimpleGraph.cycleGraph 5) k3DisjointK2Graphᶜ =
      injHomDensity (SimpleGraph.cycleGraph 5) (repGraph 13)ᶜ :=
    injHomDensity_congr_right _ (isoCompl k3DisjointK2IsoRep13)
  have hc : (∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8,
        halfMatrix i a b * flagCoeff i a b k3DisjointK2Graph) =
      ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8,
        halfMatrix i a b * flagCoeff i a b (repGraph 13) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    rw [flagCoeff_congr i a b k3DisjointK2IsoRep13]
  rw [h1, h2, hc]
  exact halfMatrix_flagInequalityAt_eq 13

end VerificationExamples

end Papers.arxiv_2208_02045

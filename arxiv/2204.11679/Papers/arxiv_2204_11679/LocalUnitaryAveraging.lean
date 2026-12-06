module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Pappalardi, Laura Foini, Jorge
   Kurchan, "Eigenstate Thermalization Hypothesis and Free Probability", arXiv:2204.11679 (v2),
   https://arxiv.org/abs/2204.11679, DOI: https://doi.org/10.1103/PhysRevLett.129.170603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11679.ThermalCorrelators
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Local Unitary Rotational Invariance and Haar Averaging (Fig. 1)

This module lifts the Fig. 1 diagonal-phase cancellation in `ThermalCorrelators` to full
Haar-measure averaging over the unitary group `Matrix.unitaryGroup ι ℂ` and over any energy-shell
block-diagonal unitary subgroup `blockUnitaryGroup block`, from Pappalardi, Foini, and Kurchan
(*Eigenstate Thermalization Hypothesis and Free Probability*, `arXiv:2204.11679v2`, Fig. 1 and
"General ETH"):

1. **Block-Diagonal Local Unitary Group & Energy-Shell Projectors**: `blockUnitaryGroup block` is
   the closed subgroup of unitary matrices preserving the energy-shell partition `block : ι → B`,
   modeling local rotations involving nearby energy levels.
2. **Closed Energy-Shell Loop Invariance**: Any closed trace
   $\mathrm{Tr}(A^U P_{b_0} \cdots A^U P_{b_{q-1}})$ with $A^U = U A U^\dagger$ is strictly
   invariant for every local block-diagonal unitary
   $U \in \mathrm{blockUnitaryGroup}(\mathrm{block})$.
3. **General Haar Unitary Cancellation**: Under the normalized Haar probability measure on
   `blockUnitaryGroup block` (and on the full unitary group `Matrix.unitaryGroup ι ℂ`), any
   matrix-element product $\prod_{r=0}^{q-1} (U A U^\dagger)_{a_r b_r}$ with an unbalanced index
   multiplicity $|\{r : a_r = v\}| \ne |\{r : b_r = v\}|$ has expectation `0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11679

open MeasureTheory
open scoped BigOperators Finset

section LocalUnitaryAveraging

/-- The diagonal unitary phase matrix `phaseDiagonal θ` packaged as an element of
`Matrix.unitaryGroup ι ℂ`. -/
noncomputable def phaseDiagonalUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨phaseDiagonal θ, Matrix.mem_unitaryGroup_iff.mpr (phaseDiagonal_mul_star θ)⟩

theorem phaseDiagonalUnitary_def {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (phaseDiagonalUnitary (ι := ι)) = fun θ =>
      ⟨phaseDiagonal θ, Matrix.mem_unitaryGroup_iff.mpr (phaseDiagonal_mul_star θ)⟩ := by
  rfl

@[simp]
theorem coe_phaseDiagonalUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) :
    (phaseDiagonalUnitary θ : Matrix ι ι ℂ) = phaseDiagonal θ := by
  rfl

/-- Energy-shell block-diagonal unitary subgroup: unitary matrices $U \in U(\iota)$ with
$U_{ij} = 0$ whenever `block i ≠ block j`, formalizing local rotations within nearby energy
shells (Fig. 1). -/
def blockUnitaryGroup {ι B : Type*} [Fintype ι] [DecidableEq ι] (block : ι → B) :
    ClosedSubgroup (Matrix.unitaryGroup ι ℂ) where
  carrier := {U : Matrix.unitaryGroup ι ℂ |
    ∀ i j : ι, block i ≠ block j → (U : Matrix ι ι ℂ) i j = 0}
  one_mem' := by
    intro i j hij
    simp only [Matrix.UnitaryGroup.one_val, Matrix.one_apply]
    exact ite_eq_right fun h => absurd (congrArg block h) hij
  mul_mem' := by
    intro U V hU hV i j hij
    simp only [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hbk : block i = block k
    · have hkj : block k ≠ block j := hbk ▸ hij
      rw [hV k j hkj, mul_zero]
    · rw [hU i k hbk, zero_mul]
  inv_mem' := by
    intro U hU i j hij
    simp only [Matrix.UnitaryGroup.inv_val, Matrix.star_apply]
    rw [hU j i (Ne.symm hij), star_zero]
  isClosed' := by
    have hset : {U : Matrix.unitaryGroup ι ℂ |
        ∀ i j : ι, block i ≠ block j → (U : Matrix ι ι ℂ) i j = 0} =
        ⋂ p : {p : ι × ι // block p.1 ≠ block p.2},
          {U : Matrix.unitaryGroup ι ℂ | (U : Matrix ι ι ℂ) p.1.1 p.1.2 = 0} := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall]
    rw [hset]
    refine isClosed_iInter fun p => isClosed_eq ?_ continuous_const
    exact (continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp continuous_subtype_val)

@[simp]
theorem mem_blockUnitaryGroup_iff {ι B : Type*} [Fintype ι] [DecidableEq ι] (block : ι → B)
    (U : Matrix.unitaryGroup ι ℂ) :
    U ∈ blockUnitaryGroup block ↔ ∀ i j : ι, block i ≠ block j → (U : Matrix ι ι ℂ) i j = 0 :=
  Iff.rfl

theorem phaseDiagonalUnitary_mem_blockUnitaryGroup {ι B : Type*} [Fintype ι] [DecidableEq ι]
    (block : ι → B) (θ : ι → ℝ) :
    phaseDiagonalUnitary θ ∈ blockUnitaryGroup block := by
  intro i j hij
  simp only [coe_phaseDiagonalUnitary, phaseDiagonal_apply]
  exact ite_eq_right fun h => absurd (congrArg block h) hij

/-- Orthogonal projector onto energy shell `b` for a partition `block : ι → B`. -/
noncomputable def blockProjector {ι B : Type*} [DecidableEq ι] [DecidableEq B]
    (block : ι → B) (b : B) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if block i = b then 1 else 0

@[simp]
theorem blockProjector_apply {ι B : Type*} [DecidableEq ι] [DecidableEq B]
    (block : ι → B) (b : B) (i j : ι) :
    blockProjector block b i j = if i = j then (if block i = b then 1 else 0) else 0 := by
  simp [blockProjector, Matrix.diagonal_apply]

/-- Every local block-diagonal unitary commutes with every energy-shell projector. -/
theorem blockUnitary_comm_blockProjector {ι B : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq B]
    (block : ι → B) {U : Matrix.unitaryGroup ι ℂ} (hU : U ∈ blockUnitaryGroup block) (b : B) :
    (U : Matrix ι ι ℂ) * blockProjector block b = blockProjector block b * (U : Matrix ι ι ℂ) := by
  ext i j
  rw [blockProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hbij : block i = block j
  · simp [hbij]
  · simp [hU i j hbij]

private lemma list_ofFn_conj_mul_blockProjector {ι B : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq B] (block : ι → B) {U : Matrix.unitaryGroup ι ℂ}
    (hU : U ∈ blockUnitaryGroup block) (A : Matrix ι ι ℂ) :
    ∀ L : List B,
      (L.map fun b => ((U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ)) *
        blockProjector block b).prod =
        (U : Matrix ι ι ℂ) * (L.map fun b => A * blockProjector block b).prod *
          star (U : Matrix ι ι ℂ)
  | [] => by
      simp only [List.map_nil, List.prod_nil, Matrix.mul_one]
      exact (Matrix.mem_unitaryGroup_iff.mp U.2).symm
  | b :: bs => by
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        list_ofFn_conj_mul_blockProjector block hU A bs]
      have hcomm := blockUnitary_comm_blockProjector block hU b
      have hstar : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      calc ((U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ)) * blockProjector block b *
            ((U : Matrix ι ι ℂ) * (bs.map fun b => A * blockProjector block b).prod *
              star (U : Matrix ι ι ℂ))
          = (U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ) *
              (blockProjector block b * (U : Matrix ι ι ℂ)) *
              (bs.map fun b => A * blockProjector block b).prod *
              star (U : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix ι ι ℂ) * A * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *
              blockProjector block b *
              (bs.map fun b => A * blockProjector block b).prod *
              star (U : Matrix ι ι ℂ) := by
            rw [← hcomm]; simp only [Matrix.mul_assoc]
        _ = (U : Matrix ι ι ℂ) * (A * blockProjector block b *
              (bs.map fun b => A * blockProjector block b).prod) *
              star (U : Matrix ι ι ℂ) := by
            rw [hstar, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Closed energy-shell loop invariance (Fig. 1b)**: for any local block-diagonal unitary
$U \in \mathrm{blockUnitaryGroup}(\mathrm{block})$ and any sequence of energy shells
$b_0, \dots, b_{q-1}$, the closed-loop trace
$\mathrm{Tr}((U A U^\dagger) P_{b_0} \cdots (U A U^\dagger) P_{b_{q-1}})$ equals
$\mathrm{Tr}(A P_{b_0} \cdots A P_{b_{q-1}})$. -/
theorem trace_prod_blockUnitaryGroup_conj_blockProjector_eq {ι B : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq B] {q : ℕ} (block : ι → B)
    (U : blockUnitaryGroup block) (A : Matrix ι ι ℂ) (b : Fin q → B) :
    (List.ofFn fun r : Fin q =>
      (((U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * A *
        star ((U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) *
        blockProjector block (b r)).prod.trace =
      (List.ofFn fun r : Fin q => A * blockProjector block (b r)).prod.trace := by
  have hmap :
      (List.ofFn fun r : Fin q =>
        (((U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * A *
          star ((U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) *
          blockProjector block (b r)) =
        (List.ofFn b).map fun b' =>
          (((U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * A *
            star ((U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) *
            blockProjector block b' := by
    rw [List.map_ofFn]; rfl
  have hmap0 :
      (List.ofFn fun r : Fin q => A * blockProjector block (b r)) =
        (List.ofFn b).map fun b' => A * blockProjector block b' := by
    rw [List.map_ofFn]; rfl
  rw [hmap, hmap0, list_ofFn_conj_mul_blockProjector block U.2 A (List.ofFn b),
    Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp U.1.2, Matrix.one_mul]

private lemma continuous_unitary_conj_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (A : Matrix ι ι ℂ) (a b : Fin q → ι) :
    Continuous fun U : Matrix.unitaryGroup ι ℂ =>
      ∏ r : Fin q,
        ((U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ)) (a r) (b r) := by
  refine continuous_finsetProd Finset.univ fun r _ => ?_
  have hU : Continuous fun U : Matrix.unitaryGroup ι ℂ => (U : Matrix ι ι ℂ) :=
    continuous_subtype_val
  have hconj : Continuous fun U : Matrix.unitaryGroup ι ℂ =>
      (U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ) :=
    ((hU.mul continuous_const).mul hU.star)
  exact (continuous_apply (b r)).comp ((continuous_apply (a r)).comp hconj)

private lemma continuous_phaseDiagonal_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι) :
    Continuous fun x : ℝ => phaseDiagonalUnitary (Function.update (0 : ι → ℝ) v x) := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j => ?_)
  have hcoe : (fun x : ℝ => ((phaseDiagonalUnitary (Function.update (0 : ι → ℝ) v x) :
      Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) i j) =
      fun x => phaseDiagonal (Function.update (0 : ι → ℝ) v x) i j :=
    funext fun x => by rw [coe_phaseDiagonalUnitary]
  change Continuous fun x : ℝ =>
    ((phaseDiagonalUnitary (Function.update (0 : ι → ℝ) v x) :
      Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) i j
  rw [hcoe]
  simp only [phaseDiagonal_apply]
  split_ifs with hij
  · subst hij
    by_cases hiv : i = v
    · subst hiv
      simp only [Function.update_self]
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    · simp only [Function.update_of_ne hiv, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero]
      exact continuous_const
  · exact continuous_const

private lemma integral_compact_group_unitary_conj_eq_zero_of_unbalanced
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    (φ : G →* Matrix.unitaryGroup ι ℂ) (hφ_cont : Continuous φ)
    (v : ι) (D : ℝ → G) (hD_cont : Continuous D)
    (hD_val : ∀ x : ℝ, φ (D x) = phaseDiagonalUnitary (Function.update (0 : ι → ℝ) v x))
    (A : Matrix ι ι ℂ) (a b : Fin q → ι)
    (hunbal : #{r : Fin q | a r = v} ≠ #{r : Fin q | b r = v}) :
    let : MeasurableSpace G := borel G
    have : BorelSpace G := ⟨rfl⟩
    let μG : Measure G := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
    (∫ g : G,
      ∏ r : Fin q,
        ((φ g : Matrix ι ι ℂ) * A * star (φ g : Matrix ι ι ℂ)) (a r) (b r) ∂μG) = 0 := by
  intro _instMS _instBS μG
  have : μG.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hμ_univ : μG Set.univ = 1 := by
    simpa [μG] using (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G)))
  have : IsFiniteMeasure μG := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  let F : G → ℂ := fun g =>
    ∏ r : Fin q, ((φ g : Matrix ι ι ℂ) * A * star (φ g : Matrix ι ι ℂ)) (a r) (b r)
  have hF_cont : Continuous F := (continuous_unitary_conj_prod A a b).comp hφ_cont
  have hshift : ∀ x : ℝ, (∫ g : G, F (D x * g) ∂μG) = ∫ g : G, F g ∂μG :=
    fun x => MeasureTheory.integral_mul_left_eq_self (μ := μG) F (D x)
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hconst_int :
      (∫ x in (0 : ℝ)..(2 * Real.pi), (∫ g : G, F g ∂μG)) =
        ((2 * Real.pi : ℝ) : ℂ) * (∫ g : G, F g ∂μG) := by
    simp [intervalIntegral.integral_const]
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure ν :=
    ⟨by
      simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top⟩
  have hG_cont : Continuous (fun p : ℝ × G => F (D p.1 * p.2)) :=
    hF_cont.comp ((hD_cont.comp continuous_fst).mul continuous_snd)
  have hG_int : Integrable (fun p : ℝ × G => F (D p.1 * p.2)) (ν.prod μG) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
    refine Integrable.of_bound hG_cont.aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall fun p => hC (D p.1 * p.2) (Set.mem_univ _)
  have hswap :
      (∫ x in (0 : ℝ)..(2 * Real.pi), (∫ g : G, F (D x * g) ∂μG)) =
        ∫ g : G, (∫ x in (0 : ℝ)..(2 * Real.pi), F (D x * g)) ∂μG := by
    have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [intervalIntegral.integral_of_le hle]
    simp_rw [intervalIntegral.integral_of_le hle]
    exact MeasureTheory.integral_integral_swap hG_int
  have hinner_zero : ∀ g : G, (∫ x in (0 : ℝ)..(2 * Real.pi), F (D x * g)) = 0 := by
    intro g
    let Ag : Matrix ι ι ℂ := (φ g : Matrix ι ι ℂ) * A * star (φ g : Matrix ι ι ℂ)
    have hfn : ∀ x : ℝ, F (D x * g) =
        ∏ r : Fin q,
          (phaseDiagonal (Function.update (0 : ι → ℝ) v x) * Ag *
            star (phaseDiagonal (Function.update (0 : ι → ℝ) v x))) (a r) (b r) := by
      intro x
      refine Finset.prod_congr rfl fun r _ => ?_
      have hmul :
          ((φ (D x * g) : Matrix ι ι ℂ) * A * star (φ (D x * g) : Matrix ι ι ℂ)) =
            phaseDiagonal (Function.update (0 : ι → ℝ) v x) * Ag *
              star (phaseDiagonal (Function.update (0 : ι → ℝ) v x)) := by
        rw [map_mul, hD_val x, Matrix.UnitaryGroup.mul_val, coe_phaseDiagonalUnitary, star_mul]
        simp only [Ag, Matrix.mul_assoc]
      rw [hmul]
    simp_rw [hfn]
    exact integral_prod_phaseDiagonal_conj_eq_zero_of_unbalanced 0 Ag a b v hunbal
  have hprod_zero : ((2 * Real.pi : ℝ) : ℂ) * (∫ g : G, F g ∂μG) = 0 := by
    calc ((2 * Real.pi : ℝ) : ℂ) * (∫ g : G, F g ∂μG)
        = ∫ x in (0 : ℝ)..(2 * Real.pi), (∫ g : G, F g ∂μG) := hconst_int.symm
      _ = ∫ x in (0 : ℝ)..(2 * Real.pi), (∫ g : G, F (D x * g) ∂μG) := by
          refine intervalIntegral.integral_congr fun x _ => (hshift x).symm
      _ = ∫ g : G, (∫ x in (0 : ℝ)..(2 * Real.pi), F (D x * g)) ∂μG := hswap
      _ = ∫ g : G, (0 : ℂ) ∂μG := by simp_rw [hinner_zero]
      _ = 0 := integral_zero G ℂ
  exact (mul_eq_zero.mp hprod_zero).resolve_left h2pi_ne

/-- **General closed-subgroup unitary averaging cancellation (Fig. 1a)**: for any closed subgroup
$H \le U(\iota)$ containing all local diagonal phase rotations along `v`, averaging an unbalanced
product $\prod_{r=0}^{q-1} (U A U^\dagger)_{a_r b_r}$ against the normalized Haar probability
measure on $H$ yields `0`. -/
theorem integral_closedSubgroup_unitary_conj_eq_zero_of_unbalanced
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (H : ClosedSubgroup (Matrix.unitaryGroup ι ℂ)) (v : ι)
    (hdiag : ∀ x : ℝ, phaseDiagonalUnitary (Function.update (0 : ι → ℝ) v x) ∈ H)
    (A : Matrix ι ι ℂ) (a b : Fin q → ι)
    (hunbal : #{r : Fin q | a r = v} ≠ #{r : Fin q | b r = v}) :
    let : MeasurableSpace H := borel H
    have : BorelSpace H := ⟨rfl⟩
    have : IsTopologicalGroup H :=
      Topology.IsInducing.subtypeVal.isTopologicalGroup H.toSubgroup.subtype
    let μH : Measure H := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)
    (∫ U : H,
      ∏ r : Fin q,
        (((U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * A *
          star ((U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) (a r) (b r) ∂μH) = 0 := by
  intro _instMS _instBS _instTG μH
  let D : ℝ → H := fun x => ⟨phaseDiagonalUnitary (Function.update (0 : ι → ℝ) v x), hdiag x⟩
  have hD_cont : Continuous D :=
    continuous_induced_rng.mpr (continuous_phaseDiagonal_single v)
  let φH : H →* Matrix.unitaryGroup ι ℂ :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact integral_compact_group_unitary_conj_eq_zero_of_unbalanced
    φH continuous_subtype_val v D hD_cont (fun _ => rfl) A a b hunbal

/-- **Block-diagonal Haar unitary cancellation (Fig. 1a)**: under the normalized Haar probability
measure on `blockUnitaryGroup block`, any matrix-element product with an unbalanced index `v`
averages to `0`. -/
theorem integral_blockUnitaryGroup_conj_eq_zero_of_unbalanced
    {ι B : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (block : ι → B)
    (A : Matrix ι ι ℂ) (a b : Fin q → ι) (v : ι)
    (hunbal : #{r : Fin q | a r = v} ≠ #{r : Fin q | b r = v}) :
    let H := blockUnitaryGroup block
    let : MeasurableSpace H := borel H
    have : BorelSpace H := ⟨rfl⟩
    have : IsTopologicalGroup H :=
      Topology.IsInducing.subtypeVal.isTopologicalGroup H.toSubgroup.subtype
    let μH : Measure H := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)
    (∫ U : H,
      ∏ r : Fin q,
        (((U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * A *
          star ((U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) (a r) (b r) ∂μH) = 0 :=
  integral_closedSubgroup_unitary_conj_eq_zero_of_unbalanced (blockUnitaryGroup block) v
    (fun _ => phaseDiagonalUnitary_mem_blockUnitaryGroup block _) A a b hunbal

/-- **Full Haar unitary group cancellation (Fig. 1a)**: under the normalized Haar probability
measure on `Matrix.unitaryGroup ι ℂ`, any matrix-element product with an unbalanced index `v`
averages to `0`. -/
theorem integral_haar_unitaryGroup_conj_eq_zero_of_unbalanced
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (A : Matrix ι ι ℂ) (a b : Fin q → ι) (v : ι)
    (hunbal : #{r : Fin q | a r = v} ≠ #{r : Fin q | b r = v}) :
    let : MeasurableSpace (Matrix.unitaryGroup ι ℂ) := borel (Matrix.unitaryGroup ι ℂ)
    have : BorelSpace (Matrix.unitaryGroup ι ℂ) := ⟨rfl⟩
    let μU : Measure (Matrix.unitaryGroup ι ℂ) :=
      Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup ι ℂ))
    (∫ U : Matrix.unitaryGroup ι ℂ,
      ∏ r : Fin q, ((U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ)) (a r) (b r) ∂μU) = 0 := by
  exact integral_compact_group_unitary_conj_eq_zero_of_unbalanced
    (MonoidHom.id (Matrix.unitaryGroup ι ℂ)) continuous_id v
    (fun x => phaseDiagonalUnitary (Function.update (0 : ι → ℝ) v x))
    (continuous_phaseDiagonal_single v) (fun _ => rfl) A a b hunbal

end LocalUnitaryAveraging

end Papers.arxiv_2204_11679

end

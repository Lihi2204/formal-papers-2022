module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lu, Xianchang Meng, "Asymptotic
   estimate on the distance energy of lattices", arXiv:2211.12682,
   https://arxiv.org/abs/2211.12682, DOI: https://doi.org/10.55016/ojs/cdm.v20i2.76744. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2211_12682/README.md.
-/

public import PaperLib.Geometry.Euclidean.DistanceSet.Energy
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Shell
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content

import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Arithmetic Planar Lattices, Kühnlein's Criterion, and Non-Arithmetic Bounds

This module formalizes Section 5 (Eq. (5.1), upper-triangular and hexagonal lattices, Lemma 5.1,
and Corollary 5.2) of Zhipeng Lu and Xianchang Meng, *Asymptotic estimate on the distance energy of
lattices* (`arXiv:2211.12682v1`), proved under standard Lean axioms:

* `pointwiseDistanceEnergy`: the pointwise $k$-th distance energy
  $E_{L, k}(N) = \sum_{t \le N} r_L(t)^k$ of a discrete `ℤ`-submodule `L` in a proper normed group,
  together with `pointwiseDistanceEnergy_zero`, `pointwiseDistanceEnergy_one`,
  `pointwiseDistanceEnergy_eq_ncard_tuples`, and `pointwiseDistanceEnergy_comap`.
* `planarUpperTriLattice`, `hexagonalLattice`: covolume-$1$ upper-triangular planar lattices
  $\mathbb{Z}(a, 0) \oplus \mathbb{Z}(b, 1 / a)$ (`0 < a`) and the covolume-$1$ hexagonal lattice
  $\Sigma$.
* `IsArithmeticPlanarLattice`, `isArithmeticPlanarLattice_iff_forall_basis`,
  `isArithmeticPlanarLattice_iff_exists_primitive`,
  `isArithmeticPlanarLattice_iff_similar_imagQuadSubmodule`, and
  `kuhnlein_isArithmeticPlanarLattice_iff`: arithmetic planar lattices and Kühnlein's
  equidistant-triple characterization.
* `representationNumber_le_four_of_not_isArithmetic`,
  `distinctDistances_ge_of_not_isArithmetic`,
  `pointwiseDistanceEnergy_two_isBigO_of_not_isArithmetic`,
  `pairwise_distanceEnergy_le_of_not_isArithmetic`, and
  `exists_covolume_one_not_isArithmetic_pairwise_energy_not_isBigO_sq`: non-arithmetic shell
  multiplicity $\le 4$, linear distinct-distance lower bound, pointwise $O_L(N)$ and pairwise
  $4 |P|^3$ second-energy bounds, and a covolume-$1$ non-arithmetic grid-patch counterexample
  satisfying $E_2(P_m) \ge \frac{9}{16} |P_m|^3 \ne O(|P_m|^2)$.

## Main declarations

* `Papers.arxiv_2211_12682.pointwiseDistanceEnergy`
* `Papers.arxiv_2211_12682.planarUpperTriLattice`,
  `Papers.arxiv_2211_12682.hexagonalLattice`
* `Papers.arxiv_2211_12682.IsArithmeticPlanarLattice`,
  `Papers.arxiv_2211_12682.kuhnlein_isArithmeticPlanarLattice_iff`
* `Papers.arxiv_2211_12682.representationNumber_le_four_of_not_isArithmetic`,
  `Papers.arxiv_2211_12682.distinctDistances_ge_of_not_isArithmetic`,
  `Papers.arxiv_2211_12682.pointwiseDistanceEnergy_two_isBigO_of_not_isArithmetic`,
  `Papers.arxiv_2211_12682.pairwise_distanceEnergy_le_of_not_isArithmetic`,
  `Papers.arxiv_2211_12682.exists_covolume_one_not_isArithmetic_pairwise_energy_not_isBigO_sq`

## Source correspondence

* `main.tex` (`arXiv:2211.12682v1`), Section 5 (lines 385–405):
  Eq. (5.1), Section 5.1 upper-triangular and hexagonal lattices, Lemma 5.1, and Corollary 5.2.

## Formalization Notes

* Corollary 5.2 (`\label{cor-arithmetic}`, `arXiv:2211.12682v1`, lines 399–401): each norm shell in
  a non-arithmetic planar lattice has size $\le 4$, giving $|\mathrm{dist}(P)| \ge (|P| - 1) / 4$
  and pointwise $E_{L, 2}(N) = O_L(N)$ (hence $O_L(N^2)$), whereas $m \times m$ grid patches $P_m$
  in the covolume-$1$ non-arithmetic lattice
  $L_0 = \mathbb{Z}(2^{-1/8}, 0) \oplus \mathbb{Z}(2^{-1/8}, 2^{1/8})$ satisfy pairwise
  $E_2(P_m) \ge \frac{9}{16} |P_m|^3 \ne O(|P_m|^2)$ (while $E_2(P) \le 4 |P|^3$ always holds).
-/

public section

open Asymptotics Filter Finset Matrix MeasureTheory Metric Module Submodule
open scoped MatrixGroups Real RealInnerProductSpace Topology

namespace Papers.arxiv_2211_12682

/-! ### 1. Pointwise Distance Energy of a Discrete Lattice -/

section PointwiseEnergy

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The pointwise $k$-th distance energy
$E_{L, k}(N) = \sum_{t \in \mathrm{representedNormsLE}(L, N)} r_L(t)^k$ of a discrete
`ℤ`-submodule `L` in a proper normed group `E`. -/
noncomputable def pointwiseDistanceEnergy (L : Submodule ℤ E) [ProperSpace E]
    [DiscreteTopology L] (k : ℕ) (N : ℝ) : ℕ :=
  ∑ t ∈ (ZLattice.finite_representedNormsLE L N).toFinset,
    ZLattice.representationNumber L t ^ k

/-- Defining formula for `pointwiseDistanceEnergy`. -/
theorem pointwiseDistanceEnergy_def (L : Submodule ℤ E) [ProperSpace E] [DiscreteTopology L]
    (k : ℕ) (N : ℝ) :
    pointwiseDistanceEnergy L k N =
      ∑ t ∈ (ZLattice.finite_representedNormsLE L N).toFinset,
        ZLattice.representationNumber L t ^ k := by
  rfl

/-- At `k = 0`, `pointwiseDistanceEnergy L 0 N` counts the squared norms `t ≤ N` represented by
`L`. -/
@[simp]
theorem pointwiseDistanceEnergy_zero (L : Submodule ℤ E) [ProperSpace E] [DiscreteTopology L]
    (N : ℝ) :
    pointwiseDistanceEnergy L 0 N = (ZLattice.representedNormsLE L N).ncard := by
  rw [pointwiseDistanceEnergy_def]
  simp [Set.ncard_eq_toFinset_card _ (ZLattice.finite_representedNormsLE L N)]

/-- For `N < 0`, `pointwiseDistanceEnergy L k N` vanishes. -/
theorem pointwiseDistanceEnergy_eq_zero_of_neg (L : Submodule ℤ E) [ProperSpace E]
    [DiscreteTopology L] (k : ℕ) {N : ℝ} (hN : N < 0) :
    pointwiseDistanceEnergy L k N = 0 := by
  have hempty : (ZLattice.finite_representedNormsLE L N).toFinset = ∅ := by
    ext t
    simp only [Set.Finite.mem_toFinset, ZLattice.mem_representedNormsLE, notMem_empty, iff_false,
      not_and]
    intro ht ⟨v, hv⟩
    linarith [(ZLattice.mem_shell.mp hv).2 ▸ sq_nonneg ‖v‖]
  rw [pointwiseDistanceEnergy_def, hempty, sum_empty]

private theorem finite_norm_sq_le (L : Submodule ℤ E) [ProperSpace E] [DiscreteTopology L]
    (N : ℝ) : {v : E | v ∈ L ∧ ‖v‖ ^ 2 ≤ N}.Finite :=
  (L.toAddSubgroup.finite_inter (isBounded_closedBall (x := (0 : E)) (r := √N))).subset
    fun v ⟨hvL, hvN⟩ ↦ ⟨by simpa using Real.abs_le_sqrt hvN, hvL⟩

private theorem card_filter_norm_sq_eq_representationNumber (L : Submodule ℤ E) [ProperSpace E]
    [DiscreteTopology L] {N t : ℝ} (ht : t ∈ (ZLattice.finite_representedNormsLE L N).toFinset) :
    ((finite_norm_sq_le L N).toFinset.filter fun v ↦ ‖v‖ ^ 2 = t).card =
      ZLattice.representationNumber L t := by
  have htN : t ≤ N := ((ZLattice.mem_representedNormsLE).mp
    ((Set.Finite.mem_toFinset _).mp ht)).1
  have hcoe : (((finite_norm_sq_le L N).toFinset.filter fun v ↦ ‖v‖ ^ 2 = t : Finset E) : Set E) =
      ZLattice.shell L t := by
    ext v
    simp only [coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, ZLattice.mem_shell]
    exact ⟨fun ⟨⟨hvL, _⟩, hvt⟩ ↦ ⟨hvL, hvt⟩, fun ⟨hvL, hvt⟩ ↦ ⟨⟨hvL, hvt.trans_le htN⟩, hvt⟩⟩
  rw [ZLattice.representationNumber_def, ← hcoe, Set.ncard_coe_finset]

/-- For `1 ≤ k`, `pointwiseDistanceEnergy L k N` counts the `k`-tuples of vectors in `L` of
common squared norm at most `N`. -/
theorem pointwiseDistanceEnergy_eq_ncard_tuples (L : Submodule ℤ E) [ProperSpace E]
    [DiscreteTopology L] {k : ℕ} (hk : 1 ≤ k) (N : ℝ) :
    pointwiseDistanceEnergy L k N =
      {p : Fin k → E | (∀ i, p i ∈ L ∧ ‖p i‖ ^ 2 ≤ N) ∧
        ∀ i j, ‖p i‖ ^ 2 = ‖p j‖ ^ 2}.ncard := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩
  let U := (finite_norm_sq_le L N).toFinset
  let V := (ZLattice.finite_representedNormsLE L N).toFinset
  let S : Finset (Fin k → E) :=
    (Fintype.piFinset fun _ : Fin k ↦ U).filter fun p ↦ ∀ i j, ‖p i‖ ^ 2 = ‖p j‖ ^ 2
  have hcoe : (S : Set (Fin k → E)) =
      {p : Fin k → E | (∀ i, p i ∈ L ∧ ‖p i‖ ^ 2 ≤ N) ∧ ∀ i j, ‖p i‖ ^ 2 = ‖p j‖ ^ 2} := by
    ext p; simp [S, U, Fintype.mem_piFinset]
  rw [← hcoe, Set.ncard_coe_finset]
  have hpart : S = V.biUnion fun t ↦ S.filter fun p ↦ ‖p i₀‖ ^ 2 = t := by
    ext p; simp only [mem_biUnion, mem_filter]
    refine ⟨fun hp ↦ ⟨‖p i₀‖ ^ 2, ?_, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
    obtain ⟨hvL, hvN⟩ := (Set.Finite.mem_toFinset _).mp
      ((Fintype.mem_piFinset.mp (mem_filter.mp hp).1) i₀)
    exact (Set.Finite.mem_toFinset _).mpr (ZLattice.norm_sq_mem_representedNormsLE hvL hvN)
  have hdisj : (V : Set ℝ).PairwiseDisjoint fun t ↦ S.filter fun p ↦ ‖p i₀‖ ^ 2 = t :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
      hne ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
  rw [hpart, card_biUnion hdisj, pointwiseDistanceEnergy_def]
  refine sum_congr rfl fun t ht ↦ ?_
  have hfiber : (S.filter fun p ↦ ‖p i₀‖ ^ 2 = t) =
      Fintype.piFinset fun _ : Fin k ↦ U.filter fun v ↦ ‖v‖ ^ 2 = t := by
    ext p; simp only [S, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun ⟨⟨hpU, hconst⟩, h0⟩ i ↦ ⟨hpU i, (hconst i i₀).trans h0⟩,
      fun hp ↦ ⟨⟨fun i ↦ (hp i).1, fun i j ↦ (hp i).2.trans (hp j).2.symm⟩, (hp i₀).2⟩⟩
  rw [hfiber, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    card_filter_norm_sq_eq_representationNumber L ht]

/-- At `k = 1`, `pointwiseDistanceEnergy L 1 N` counts the lattice points of squared norm at most
`N`. -/
theorem pointwiseDistanceEnergy_one (L : Submodule ℤ E) [ProperSpace E] [DiscreteTopology L]
    (N : ℝ) :
    pointwiseDistanceEnergy L 1 N = {v : E | v ∈ L ∧ ‖v‖ ^ 2 ≤ N}.ncard := by
  rw [pointwiseDistanceEnergy_eq_ncard_tuples L le_rfl N]
  refine Set.ncard_congr (fun p _ ↦ p 0) (fun p hp ↦ hp.1 0) (fun p₁ p₂ _ _ h ↦ ?_)
    fun v hv ↦ ⟨fun _ ↦ v, ⟨fun _ ↦ hv, fun _ _ ↦ rfl⟩, rfl⟩
  ext i; fin_cases i; exact h

/-- For `0 ≤ N`, `pointwiseDistanceEnergy L 1 N` equals the number of points of `L` in the closed
ball of radius `√N` about `0`. -/
theorem pointwiseDistanceEnergy_one_eq_ncard_closedBall (L : Submodule ℤ E) [ProperSpace E]
    [DiscreteTopology L] {N : ℝ} (hN : 0 ≤ N) :
    pointwiseDistanceEnergy L 1 N = (closedBall (0 : E) √N ∩ (L : Set E)).ncard := by
  rw [pointwiseDistanceEnergy_one]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall, dist_zero_right,
    SetLike.mem_coe]
  rw [Real.le_sqrt (norm_nonneg v) hN, and_comm]

/-- Pulling a lattice back along a linear isometry equivalence preserves `representedNormsLE`. -/
theorem representedNormsLE_comap [NormedSpace ℝ E] [NormedSpace ℝ F] (L : Submodule ℤ E)
    (e : F ≃ₗᵢ[ℝ] E) (N : ℝ) :
    ZLattice.representedNormsLE (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) N =
      ZLattice.representedNormsLE L N := by
  ext t; simp only [ZLattice.mem_representedNormsLE, ZLattice.shell_comap]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩, fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa using hw⟩⟩

/-- `pointwiseDistanceEnergy` is invariant under linear isometry equivalences. -/
@[simp]
theorem pointwiseDistanceEnergy_comap [NormedSpace ℝ E] [NormedSpace ℝ F] [ProperSpace E]
    [ProperSpace F] (L : Submodule ℤ E) [DiscreteTopology L] (e : F ≃ₗᵢ[ℝ] E) (k : ℕ) (N : ℝ) :
    pointwiseDistanceEnergy (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) k N =
      pointwiseDistanceEnergy L k N := by
  rw [pointwiseDistanceEnergy_def, pointwiseDistanceEnergy_def]
  have hset : (ZLattice.finite_representedNormsLE
      (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) N).toFinset =
      (ZLattice.finite_representedNormsLE L N).toFinset := by
    ext t; simp [representedNormsLE_comap]
  rw [hset]
  exact sum_congr rfl fun t _ ↦ by rw [ZLattice.representationNumber_comap]

end PointwiseEnergy

/-! ### 2. Covolume-1 Upper-Triangular Planar Lattices and the Hexagonal Lattice -/

/-- The upper-triangular planar `ℤ`-submodule $\mathbb{Z}(a, 0) \oplus \mathbb{Z}(b, 1 / a)$ in
`EuclideanSpace ℝ (Fin 2)`. When `0 < a`, this is a full lattice of covolume `1`. -/
noncomputable def planarUpperTriLattice (a b : ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ {!₂[a, 0], !₂[b, 1 / a]}

/-- Defining formula for `planarUpperTriLattice`. -/
theorem planarUpperTriLattice_def (a b : ℝ) :
    planarUpperTriLattice a b = Submodule.span ℤ {!₂[a, 0], !₂[b, 1 / a]} := by
  rfl

private theorem linearIndependent_planarUpperTri {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    LinearIndependent ℝ (![!₂[a, 0], !₂[b, 1 / a]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) +
      c 1 • (!₂[b, 1 / a] : EuclideanSpace ℝ (Fin 2)) = 0 := by simpa [Fin.sum_univ_two] using hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add] at h1
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right (one_div_ne_zero ha)
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    Matrix.cons_val_zero, hc1, zero_mul, add_zero] at h0
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right ha
  intro i; fin_cases i <;> assumption

/-- The `ℝ`-basis `![!₂[a, 0], !₂[b, 1 / a]]` of `EuclideanSpace ℝ (Fin 2)` for `0 < a`. -/
noncomputable def planarUpperTriRealBasis {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_planarUpperTri ha.ne' b) (by simp)

@[simp]
theorem planarUpperTriRealBasis_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    planarUpperTriRealBasis ha b 0 = !₂[a, 0] := by simp [planarUpperTriRealBasis]

@[simp]
theorem planarUpperTriRealBasis_one {a : ℝ} (ha : 0 < a) (b : ℝ) :
    planarUpperTriRealBasis ha b 1 = !₂[b, 1 / a] := by simp [planarUpperTriRealBasis, one_div]

private theorem span_range_planarUpperTriRealBasis {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Submodule.span ℤ (Set.range (planarUpperTriRealBasis ha b)) = planarUpperTriLattice a b := by
  rw [planarUpperTriLattice_def]; congr 1; ext v
  simp only [Set.mem_range, Fin.exists_fin_two, planarUpperTriRealBasis_zero,
    planarUpperTriRealBasis_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- For `0 < a`, `planarUpperTriLattice a b` carries the discrete topology. -/
theorem discreteTopology_planarUpperTriLattice {a : ℝ} (ha : 0 < a) (b : ℝ) :
    DiscreteTopology (planarUpperTriLattice a b) := by
  rw [← span_range_planarUpperTriRealBasis ha b]; infer_instance

/-- For `0 < a`, `planarUpperTriLattice a b` is a full `ℤ`-lattice in `ℝ²`. -/
theorem isZLattice_planarUpperTriLattice {a : ℝ} (ha : 0 < a) (b : ℝ) :
    let _ := discreteTopology_planarUpperTriLattice ha b
    IsZLattice ℝ (planarUpperTriLattice a b) := by
  let _ := discreteTopology_planarUpperTriLattice ha b
  refine ⟨?_⟩
  rw [← span_range_planarUpperTriRealBasis ha b]
  exact IsZLattice.span_top (K := ℝ)
    (L := Submodule.span ℤ (Set.range (planarUpperTriRealBasis ha b)))

/-- Explicit `ℤ`-basis `(!₂[a, 0], !₂[b, 1 / a])` of `planarUpperTriLattice a b` for `0 < a`. -/
noncomputable def planarUpperTriBasis {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Basis (Fin 2) ℤ (planarUpperTriLattice a b) :=
  ((planarUpperTriRealBasis ha b).restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ (span_range_planarUpperTriRealBasis ha b))

@[simp]
theorem coe_planarUpperTriBasis_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ((planarUpperTriBasis ha b 0 : planarUpperTriLattice a b) : EuclideanSpace ℝ (Fin 2)) =
      !₂[a, 0] := by simp [planarUpperTriBasis]

@[simp]
theorem coe_planarUpperTriBasis_one {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ((planarUpperTriBasis ha b 1 : planarUpperTriLattice a b) : EuclideanSpace ℝ (Fin 2)) =
      !₂[b, 1 / a] := by simp [planarUpperTriBasis]

/-- Squared Euclidean norm of `x • b 0 + y • b 1` in `planarUpperTriLattice a b`. -/
theorem norm_sq_planarUpperTriBasis {a : ℝ} (ha : 0 < a) (b : ℝ) (x y : ℤ) :
    ‖(x • (planarUpperTriBasis ha b 0 : EuclideanSpace ℝ (Fin 2)) +
        y • (planarUpperTriBasis ha b 1 : EuclideanSpace ℝ (Fin 2)))‖ ^ 2 =
      (a * (x : ℝ) + b * (y : ℝ)) ^ 2 + (y : ℝ) ^ 2 / a ^ 2 := by
  rw [coe_planarUpperTriBasis_zero, coe_planarUpperTriBasis_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [ha.ne']; ring

/-- For `0 < a`, `planarUpperTriLattice a b` has covolume `1`. -/
theorem covolume_planarUpperTriLattice {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ZLattice.covolume (planarUpperTriLattice a b) = 1 := by
  let _ := discreteTopology_planarUpperTriLattice ha b
  let _ := isZLattice_planarUpperTriLattice ha b
  have hsq : ZLattice.covolume (planarUpperTriLattice a b) ^ 2 = 1 := by
    rw [← span_range_planarUpperTriRealBasis ha b, ZLattice.covolume_span_sq_eq_det_gram,
      Matrix.det_fin_two]
    simp only [Matrix.gram_apply, planarUpperTriRealBasis_zero, planarUpperTriRealBasis_one,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [ha.ne']; ring
  nlinarith [ZLattice.covolume_pos (planarUpperTriLattice a b) volume]

/-- The covolume-`1` planar hexagonal lattice $\Sigma$, generated by
$(\sqrt{2 / \sqrt{3}}, 0)$ and $(\frac{1}{2}\sqrt{2 / \sqrt{3}}, \sqrt{\sqrt{3} / 2})$. -/
noncomputable def hexagonalLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  planarUpperTriLattice (Real.sqrt (2 / Real.sqrt 3)) (Real.sqrt (2 / Real.sqrt 3) / 2)

/-- Defining formula for `hexagonalLattice`. -/
theorem hexagonalLattice_def :
    hexagonalLattice =
      planarUpperTriLattice (Real.sqrt (2 / Real.sqrt 3)) (Real.sqrt (2 / Real.sqrt 3) / 2) := by
  rfl

private theorem hexagonalScale_pos : 0 < Real.sqrt (2 / Real.sqrt 3) := by positivity

/-- `hexagonalLattice` carries the discrete subspace topology inherited from `ℝ²`. -/
scoped instance instDiscreteTopologyHexagonalLattice : DiscreteTopology hexagonalLattice :=
  discreteTopology_planarUpperTriLattice hexagonalScale_pos _

/-- `hexagonalLattice` is a full-rank `ℤ`-lattice in `ℝ²`. -/
scoped instance instIsZLatticeHexagonalLattice : IsZLattice ℝ hexagonalLattice :=
  isZLattice_planarUpperTriLattice hexagonalScale_pos _

/-- Canonical `ℤ`-basis of `hexagonalLattice`. -/
noncomputable def hexagonalLatticeBasis : Basis (Fin 2) ℤ hexagonalLattice :=
  planarUpperTriBasis hexagonalScale_pos (Real.sqrt (2 / Real.sqrt 3) / 2)

/-- `hexagonalLattice` has covolume `1`. -/
@[simp]
theorem covolume_hexagonalLattice : ZLattice.covolume hexagonalLattice = 1 :=
  covolume_planarUpperTriLattice hexagonalScale_pos _

/-- Squared-norm quadratic form of `hexagonalLattice` in `hexagonalLatticeBasis`. -/
theorem norm_sq_hexagonalLatticeBasis (x y : ℤ) :
    ‖(x • (hexagonalLatticeBasis 0 : EuclideanSpace ℝ (Fin 2)) +
        y • (hexagonalLatticeBasis 1 : EuclideanSpace ℝ (Fin 2)))‖ ^ 2 =
      (2 / Real.sqrt 3) * ((x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2) := by
  have hbase :
      ‖(x • (hexagonalLatticeBasis 0 : EuclideanSpace ℝ (Fin 2)) +
          y • (hexagonalLatticeBasis 1 : EuclideanSpace ℝ (Fin 2)))‖ ^ 2 =
        (Real.sqrt (2 / Real.sqrt 3) * (x : ℝ) + Real.sqrt (2 / Real.sqrt 3) / 2 * (y : ℝ)) ^ 2 +
          (y : ℝ) ^ 2 / Real.sqrt (2 / Real.sqrt 3) ^ 2 :=
    norm_sq_planarUpperTriBasis hexagonalScale_pos (Real.sqrt (2 / Real.sqrt 3) / 2) x y
  rw [hbase]
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_sq : Real.sqrt (2 / Real.sqrt 3) ^ 2 = 2 / Real.sqrt 3 := Real.sq_sqrt (by positivity)
  set s := Real.sqrt (2 / Real.sqrt 3)
  rw [show (s * (x : ℝ) + s / 2 * (y : ℝ)) ^ 2 + (y : ℝ) ^ 2 / s ^ 2 =
      s ^ 2 * ((x : ℝ) + (y : ℝ) / 2) ^ 2 + (y : ℝ) ^ 2 / s ^ 2 by ring, ha_sq]
  field_simp [hs3_pos.ne']
  linear_combination (y : ℝ) ^ 2 * hs3_sq

/-! ### 3. Arithmetic Planar Lattices and Kühnlein's Criterion -/

/-- A submodule `L ⊆ ℝ²` is an **arithmetic planar lattice** if it is a full discrete `ℤ`-lattice
admitting a `ℤ`-basis in which squared Euclidean norms equal a positive multiple `c` of a
positive-definite integral binary quadratic form (`0 < f.a`, `f.discrim < 0`). -/
def IsArithmeticPlanarLattice (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (b : Basis (Fin 2) ℤ L) (c : ℝ)
    (f : TauCeti.BinaryQuadraticForm ℤ),
    0 < c ∧ 0 < f.a ∧ f.discrim < 0 ∧
      ∀ x y : ℤ,
        ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          c * (f.eval x y : ℝ)

/-- Defining formula for `IsArithmeticPlanarLattice`. -/
theorem isArithmeticPlanarLattice_def (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
    IsArithmeticPlanarLattice L =
      ∃ (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (b : Basis (Fin 2) ℤ L) (c : ℝ)
        (f : TauCeti.BinaryQuadraticForm ℤ),
        0 < c ∧ 0 < f.a ∧ f.discrim < 0 ∧
          ∀ x y : ℤ,
            ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
              c * (f.eval x y : ℝ) := by
  rfl

private noncomputable def choosePlanarBasis (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    [DiscreteTopology L] [IsZLattice ℝ L] : Basis (Fin 2) ℤ L :=
  (Module.Free.chooseBasis ℤ L).reindex <|
    Fintype.equivOfCardEq <| by
      rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace,
        Fintype.card_fin]

private theorem norm_sq_real_linear_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} {c : ℝ} {f : TauCeti.BinaryQuadraticForm ℤ}
    (hZ : ∀ x y : ℤ, ‖x • u + y • v‖ ^ 2 = c * (f.eval x y : ℝ)) (x y : ℝ) :
    ‖x • u + y • v‖ ^ 2 = c * ((f.a : ℝ) * x ^ 2 + (f.b : ℝ) * x * y + (f.c : ℝ) * y ^ 2) := by
  have h10 := hZ 1 0; have h01 := hZ 0 1; have h11 := hZ 1 1
  simp only [one_smul, zero_smul, add_zero, zero_add, TauCeti.BinaryQuadraticForm.eval_def]
    at h10 h01 h11
  push_cast at h10 h01 h11
  have hinner : 2 * ⟪u, v⟫ = c * (f.b : ℝ) := by linarith [norm_add_sq_real u v]
  calc ‖x • u + y • v‖ ^ 2
      = ‖x • u‖ ^ 2 + 2 * ⟪x • u, y • v⟫ + ‖y • v‖ ^ 2 := norm_add_sq_real _ _
    _ = x ^ 2 * ‖u‖ ^ 2 + x * y * (2 * ⟪u, v⟫) + y ^ 2 * ‖v‖ ^ 2 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_left,
            inner_smul_right, RCLike.conj_to_real]
          ring_nf; rw [sq_abs, sq_abs]; ring
    _ = c * ((f.a : ℝ) * x ^ 2 + (f.b : ℝ) * x * y + (f.c : ℝ) * y ^ 2) := by
          rw [h10, hinner, h01]; ring

/-- Any form representing squared norms of a `ℤ`-basis of a full planar lattice with positive scale
`c` satisfies `covolume L ^ 2 = c ^ 2 * (-f.discrim) / 4`, `0 < f.a`, and `f.discrim < 0`. -/
theorem covolume_sq_and_posDef_of_basis_norm_sq
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℤ L) {c : ℝ} (hc : 0 < c) {f : TauCeti.BinaryQuadraticForm ℤ}
    (hnorm : ∀ x y : ℤ,
      ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        c * (f.eval x y : ℝ)) :
    ZLattice.covolume L ^ 2 = c ^ 2 * (-f.discrim : ℝ) / 4 ∧ 0 < f.a ∧ f.discrim < 0 := by
  set u : EuclideanSpace ℝ (Fin 2) := (b 0 : EuclideanSpace ℝ (Fin 2))
  set v : EuclideanSpace ℝ (Fin 2) := (b 1 : EuclideanSpace ℝ (Fin 2))
  have h10 := hnorm 1 0; have h01 := hnorm 0 1; have h11 := hnorm 1 1
  simp only [one_smul, zero_smul, add_zero, zero_add, TauCeti.BinaryQuadraticForm.eval_def]
    at h10 h01 h11
  push_cast at h10 h01 h11
  have hu0 : ⟪u, u⟫ = c * (f.a : ℝ) := by linarith [real_inner_self_eq_norm_sq u]
  have hv0 : ⟪v, v⟫ = c * (f.c : ℝ) := by linarith [real_inner_self_eq_norm_sq v]
  have huv : ⟪u, v⟫ = c * (f.b : ℝ) / 2 := by linarith [norm_add_sq_real u v]
  have hvu : ⟪v, u⟫ = c * (f.b : ℝ) / 2 := (real_inner_comm u v).trans huv
  have hcov : ZLattice.covolume L ^ 2 = c ^ 2 * (-f.discrim : ℝ) / 4 := by
    rw [ZLattice.covolume_sq_eq_det_gram L b, Matrix.det_fin_two]
    simp only [Matrix.gram_apply]
    change ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪v, u⟫ = _
    rw [hu0, hv0, huv, hvu, TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
    push_cast; ring
  have ha : 0 < f.a := by
    have hu_ne : u ≠ 0 := Submodule.coe_eq_zero.not.mpr (b.ne_zero 0)
    have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    exact_mod_cast (by nlinarith : (0 : ℝ) < f.a)
  have hD : f.discrim < 0 := by
    have hpos : 0 < ZLattice.covolume L ^ 2 := sq_pos_of_pos (ZLattice.covolume_pos L volume)
    have : 0 < -f.discrim := by
      exact_mod_cast (by nlinarith [sq_pos_of_pos hc] : (0 : ℝ) < -f.discrim)
    omega
  exact ⟨hcov, ha, hD⟩

private def pullbackForm (f : TauCeti.BinaryQuadraticForm ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    TauCeti.BinaryQuadraticForm ℤ where
  a := f.eval (M 0 0) (M 1 0)
  b := 2 * f.a * M 0 0 * M 0 1 + f.b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) +
    2 * f.c * M 1 0 * M 1 1
  c := f.eval (M 0 1) (M 1 1)

private theorem eval_pullbackForm (f : TauCeti.BinaryQuadraticForm ℤ)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℤ) :
    (pullbackForm f M).eval x y = f.eval (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) := by
  simp only [pullbackForm, TauCeti.BinaryQuadraticForm.eval_def]; ring

/-- Basis-invariance of `IsArithmeticPlanarLattice`: a full planar lattice is arithmetic if and
only if **every** `ℤ`-basis `b'` of `L` realizes its squared norm as a positive multiple of a
positive-definite integral binary quadratic form. -/
theorem isArithmeticPlanarLattice_iff_forall_basis
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsArithmeticPlanarLattice L ↔
      ∀ b' : Basis (Fin 2) ℤ L,
        ∃ (c : ℝ) (f : TauCeti.BinaryQuadraticForm ℤ),
          0 < c ∧ 0 < f.a ∧ f.discrim < 0 ∧
            ∀ x y : ℤ,
              ‖x • (b' 0 : EuclideanSpace ℝ (Fin 2)) +
                  y • (b' 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = c * (f.eval x y : ℝ) := by
  refine ⟨fun ⟨_, _, b, c, f, hc, _, _, hnorm⟩ b' ↦ ?_, fun hall ↦ ?_⟩
  · set M := b.toMatrix b'
    have hrel (j : Fin 2) : b' j = M 0 j • b 0 + M 1 j • b 1 := by
      conv_lhs => rw [← b.sum_repr (b' j), Fin.sum_univ_two]
      rfl
    have hgnorm (x y : ℤ) :
        ‖x • (b' 0 : EuclideanSpace ℝ (Fin 2)) + y • (b' 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          c * ((pullbackForm f M).eval x y : ℝ) := by
      have hvec : x • b' 0 + y • b' 1 =
          (M 0 0 * x + M 0 1 * y) • b 0 + (M 1 0 * x + M 1 1 * y) • b 1 := by
        rw [hrel 0, hrel 1]; module
      have hcoe := congrArg (Subtype.val : L → EuclideanSpace ℝ (Fin 2)) hvec
      simp only [Submodule.coe_add, Submodule.coe_smul] at hcoe
      rw [hcoe, hnorm, eval_pullbackForm]
    obtain ⟨_, hga, hgd⟩ := covolume_sq_and_posDef_of_basis_norm_sq b' hc hgnorm
    exact ⟨c, pullbackForm f M, hc, hga, hgd, hgnorm⟩
  · obtain ⟨c, f, hc, ha, hD, hnorm⟩ := hall (choosePlanarBasis L)
    exact ⟨inferInstance, inferInstance, choosePlanarBasis L, c, f, hc, ha, hD, hnorm⟩

/-- Equivalence of `IsArithmeticPlanarLattice` with existence of a **primitive** positive-definite
integral binary quadratic form representing the squared norms of `L`. -/
theorem isArithmeticPlanarLattice_iff_exists_primitive
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
    IsArithmeticPlanarLattice L ↔
      ∃ (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (b : Basis (Fin 2) ℤ L) (c : ℝ)
        (f : TauCeti.BinaryQuadraticForm ℤ),
        0 < c ∧ 0 < f.a ∧ f.discrim < 0 ∧ f.IsPrimitive ∧
          ∀ x y : ℤ,
            ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
              c * (f.eval x y : ℝ) := by
  refine ⟨fun ⟨hd, hz, b, c, f, hc, ha, _, hnorm⟩ ↦ ⟨hd, hz, ?_⟩,
    fun ⟨hd, hz, b, c, f, hc, ha, hD, _, hnorm⟩ ↦ ⟨hd, hz, b, c, f, hc, ha, hD, hnorm⟩⟩
  let _ := hd; let _ := hz
  have hf0 : f ≠ 0 := by rintro rfl; simp at ha
  have hc_pos : 0 < f.content := (f.content_pos_iff).mpr hf0
  have hpnorm (x y : ℤ) :
      ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (c * (f.content : ℝ)) * (f.primPart.eval x y : ℝ) := by
    rw [hnorm x y]
    have hev : f.eval x y = (f.content : ℤ) * f.primPart.eval x y := by
      conv_lhs => rw [← f.content_smul_primPart, TauCeti.BinaryQuadraticForm.eval_nsmul,
        nsmul_eq_mul]
    rw [hev]; push_cast; ring
  have hc' : 0 < c * (f.content : ℝ) := by positivity
  obtain ⟨_, hpa, hpD⟩ := covolume_sq_and_posDef_of_basis_norm_sq b hc' hpnorm
  exact ⟨b, c * (f.content : ℝ), f.primPart, hc', hpa, hpD, f.isPrimitive_primPart hf0, hpnorm⟩

/-- The imaginary quadratic subfield $\mathbb{Q}(\sqrt{D}) = \mathbb{Q}(i\sqrt{-D}) \subseteq
\mathbb{C}$ associated to an integer `D`. -/
noncomputable def imagQuadSubfield (D : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {(Complex.I * Real.sqrt (-D : ℝ) : ℂ)}

/-- Explicit coordinate description of `imagQuadSubfield D` for `D < 0`. -/
theorem mem_imagQuadSubfield_iff {D : ℤ} (hD : D < 0) {z : ℂ} :
    z ∈ imagQuadSubfield D ↔
      ∃ p q : ℚ, z = (p : ℂ) + (q : ℂ) * (Complex.I * Real.sqrt (-D : ℝ)) := by
  have hD_nn : (0 : ℝ) ≤ -D := by exact_mod_cast (by omega : 0 ≤ -D)
  set δ : ℂ := Complex.I * Real.sqrt (-D : ℝ)
  have hδ_sq : δ ^ 2 = (D : ℂ) := by
    rw [show δ = Complex.I * Real.sqrt (-D : ℝ) from rfl, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt hD_nn]
    push_cast; ring
  let K : IntermediateField ℚ ℂ :=
    { carrier := {w : ℂ | ∃ p q : ℚ, w = (p : ℂ) + (q : ℂ) * δ}
      add_mem' := fun ⟨p₁, q₁, h₁⟩ ⟨p₂, q₂, h₂⟩ ↦
        ⟨p₁ + p₂, q₁ + q₂, by subst h₁ h₂; push_cast; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      mul_mem' := fun ⟨p₁, q₁, h₁⟩ ⟨p₂, q₂, h₂⟩ ↦ ⟨p₁ * p₂ + D * q₁ * q₂, p₁ * q₂ + q₁ * p₂,
        by subst h₁ h₂; push_cast; linear_combination (q₁ : ℂ) * (q₂ : ℂ) * hδ_sq⟩
      one_mem' := ⟨1, 0, by simp⟩
      algebraMap_mem' := fun r ↦ ⟨r, 0, by simp⟩
      inv_mem' := by
        rintro w ⟨p, q, rfl⟩
        by_cases hpq : p = 0 ∧ q = 0
        · rcases hpq with ⟨rfl, rfl⟩; exact ⟨0, 0, by simp⟩
        · have hD_pos : (0 : ℚ) < -D := by exact_mod_cast neg_pos.mpr hD
          have hn_pos : (0 : ℚ) < p ^ 2 - D * q ^ 2 := by
            rcases ne_or_eq p 0 with hp0 | rfl
            · nlinarith [sq_pos_of_ne_zero hp0, sq_nonneg q]
            · nlinarith [sq_pos_of_ne_zero (fun h ↦ hpq ⟨rfl, h⟩)]
          set n : ℚ := p ^ 2 - D * q ^ 2
          refine ⟨p / n, -q / n, ?_⟩
          have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
          have hnum : ((p : ℂ) + (q : ℂ) * δ) * ((p : ℂ) - (q : ℂ) * δ) = (n : ℂ) := by
            dsimp [n]; push_cast; linear_combination -(q : ℂ) ^ 2 * hδ_sq
          exact inv_eq_of_mul_eq_one_right
            (by push_cast; field_simp [hnC]; linear_combination hnum) }
  have hK_eq : imagQuadSubfield D = K := le_antisymm
    ((IntermediateField.adjoin_le_iff).mpr (by rintro _ rfl; exact ⟨0, 1, by simp [δ]⟩))
    fun w ⟨p, q, hw⟩ ↦ hw ▸ add_mem ((imagQuadSubfield D).algebraMap_mem p)
      (mul_mem ((imagQuadSubfield D).algebraMap_mem q)
        (IntermediateField.mem_adjoin_simple_self ℚ δ))
  change z ∈ (imagQuadSubfield D : Set ℂ) ↔ _; rw [hK_eq]; rfl

/-- `IsArithmeticPlanarLattice L` holds if and only if `L` is Euclidean-similar to a full
`ℤ`-lattice contained in $\mathbb{Q}(\sqrt{D}) \subseteq \mathbb{C}$ for some negative squarefree
`D : ℤ`. -/
theorem isArithmeticPlanarLattice_iff_similar_imagQuadSubmodule
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
    IsArithmeticPlanarLattice L ↔
      ∃ (D : ℤ) (M : Submodule ℤ ℂ) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
        (s : ℝ) (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ),
        D < 0 ∧ Squarefree D ∧ 0 < s ∧
          (M : Set ℂ) ⊆ (imagQuadSubfield D : Set ℂ) ∧
          L.map ((s • e.toLinearEquiv.toLinearMap).restrictScalars ℤ) = M := by
  constructor
  · rintro ⟨hdisc, hzl, b, c, f, hc, ha, hD, hnorm⟩
    let _ := hdisc; let _ := hzl
    obtain ⟨k, m, hk_pos, _, hmk, hsqf⟩ :=
      Nat.sq_mul_squarefree_of_pos (by omega : 0 < (-f.discrim).natAbs)
    set D : ℤ := -(k : ℤ)
    have hD_neg : D < 0 := by dsimp [D]; omega
    have hD_nn : (0 : ℝ) ≤ -D := by exact_mod_cast (by omega : 0 ≤ -D)
    have hD_sqf : Squarefree D := fun d hd ↦
      (Int.squarefree_natCast.mpr hsqf) d (hd.trans ⟨-1, by simp [D]⟩)
    have hdisc_eq : f.discrim = (m : ℤ) ^ 2 * D := by
      have h1 : (-f.discrim : ℤ) = ((-f.discrim).natAbs : ℤ) :=
        (Int.natAbs_of_nonneg (by omega)).symm
      have h2 : ((-f.discrim).natAbs : ℤ) = (m : ℤ) ^ 2 * (k : ℤ) := by exact_mod_cast hmk.symm
      dsimp [D]; linarith
    set δ : ℂ := Complex.I * Real.sqrt (-D : ℝ)
    let z₀ : ℂ := (2 * f.a : ℤ); let z₁ : ℂ := (f.b : ℤ) + (m : ℤ) * δ
    have hz_norm (x y : ℝ) : ‖x • z₀ + y • z₁‖ ^ 2 =
        4 * (f.a : ℝ) * ((f.a : ℝ) * x ^ 2 + (f.b : ℝ) * x * y + (f.c : ℝ) * y ^ 2) := by
      rw [show x • z₀ + y • z₁ = ((2 * (f.a : ℝ) * x + (f.b : ℝ) * y : ℝ) : ℂ) +
          (((m : ℝ) * Real.sqrt (-D : ℝ) * y : ℝ) : ℂ) * Complex.I by
        simp only [z₀, z₁, δ, Complex.real_smul]; push_cast; ring,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      have hsqD : Real.sqrt (-D : ℝ) ^ 2 = (-D : ℝ) := Real.sq_sqrt hD_nn
      have hdiscR : (f.b : ℝ) ^ 2 - 4 * (f.a : ℝ) * (f.c : ℝ) = (m : ℝ) ^ 2 * (D : ℝ) := by
        simpa [_root_.discrim] using congrArg (Int.cast : ℤ → ℝ)
          ((TauCeti.BinaryQuadraticForm.discrim_def f).symm.trans hdisc_eq)
      rw [show ((m : ℝ) * Real.sqrt (-D : ℝ) * y) ^ 2 =
          (m : ℝ) ^ 2 * (Real.sqrt (-D : ℝ) ^ 2) * y ^ 2 by ring, hsqD]
      linear_combination y ^ 2 * hdiscR
    let B := b.ofZLatticeBasis ℝ L
    have hB0 : B 0 = (b 0 : EuclideanSpace ℝ (Fin 2)) := b.ofZLatticeBasis_apply ℝ L 0
    have hB1 : B 1 = (b 1 : EuclideanSpace ℝ (Fin 2)) := b.ofZLatticeBasis_apply ℝ L 1
    set s : ℝ := Real.sqrt (4 * (f.a : ℝ) / c)
    have haR : (0 : ℝ) < f.a := by exact_mod_cast ha
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs_sq : s ^ 2 = 4 * (f.a : ℝ) / c := Real.sq_sqrt (by positivity)
    let ψ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ := B.constr ℝ ![s⁻¹ • z₀, s⁻¹ • z₁]
    have hψ_norm (v : EuclideanSpace ℝ (Fin 2)) : ‖ψ v‖ = ‖v‖ := by
      have hv : v = B.repr v 0 • B 0 + B.repr v 1 • B 1 := by
        conv_lhs => rw [← B.sum_repr v, Fin.sum_univ_two]
      have hψv : ψ v = s⁻¹ • (B.repr v 0 • z₀ + B.repr v 1 • z₁) := by
        conv_lhs => rw [hv]
        simp only [ψ, map_add, map_smul, Basis.constr_basis, Matrix.cons_val_zero,
          Matrix.cons_val_one, Complex.real_smul]; ring
      have hv_norm : ‖v‖ ^ 2 = c * ((f.a : ℝ) * B.repr v 0 ^ 2 +
          (f.b : ℝ) * B.repr v 0 * B.repr v 1 + (f.c : ℝ) * B.repr v 1 ^ 2) := by
        conv_lhs => rw [hv, hB0, hB1]
        exact norm_sq_real_linear_comb hnorm (B.repr v 0) (B.repr v 1)
      have hsq : ‖ψ v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [hψv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow,
          hz_norm, hv_norm, hs_sq]; field_simp [hc.ne', haR.ne']
      nlinarith [norm_nonneg (ψ v), norm_nonneg v]
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; exact norm_eq_zero.mp (by rw [← hψ_norm v, hv, norm_zero])
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
      { LinearEquiv.ofBijective ψ ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [Complex.finrank_real_complex])).mp hψ_inj⟩ with norm_map' := hψ_norm }
    let cle :=
      (e.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ ℂ s hs_pos.ne')).toContinuousLinearEquiv
    let M : Submodule ℤ ℂ := L.map ((s • e.toLinearEquiv.toLinearMap).restrictScalars ℤ)
    have hM_comap : M = ZLattice.comap ℝ L cle.symm.toLinearMap := by
      ext w; simp only [M, Submodule.mem_map, ZLattice.mem_comap, LinearMap.restrictScalars_apply]
      exact ⟨fun ⟨v, hv, hvw⟩ ↦ by have : cle v = w := hvw; simpa [← this] using hv,
        fun hw ↦ ⟨cle.symm w, hw, cle.apply_symm_apply w⟩⟩
    have hM_disc : DiscreteTopology M := by rw [hM_comap]; infer_instance
    have hM_zl : IsZLattice ℝ M := by
      refine ⟨?_⟩; rw [hM_comap]
      exact IsZLattice.span_top (K := ℝ) (L := ZLattice.comap ℝ L cle.symm.toLinearMap)
    have hz0_mem : z₀ ∈ imagQuadSubfield D :=
      (mem_imagQuadSubfield_iff hD_neg).mpr ⟨(2 * f.a : ℤ), 0, by simp [z₀]⟩
    have hz1_mem : z₁ ∈ imagQuadSubfield D :=
      (mem_imagQuadSubfield_iff hD_neg).mpr ⟨f.b, m, by simp [z₁, δ]⟩
    have hM_sub : (M : Set ℂ) ⊆ (imagQuadSubfield D : Set ℂ) := by
      rintro _ ⟨v, hvL, rfl⟩
      have hv_eq : v = b.repr ⟨v, hvL⟩ 0 • (b 0 : EuclideanSpace ℝ (Fin 2)) +
          b.repr ⟨v, hvL⟩ 1 • (b 1 : EuclideanSpace ℝ (Fin 2)) := by
        conv_lhs => rw [← Subtype.coe_mk v hvL, ← b.sum_repr ⟨v, hvL⟩, Fin.sum_univ_two]; simp
      have he0 : s • e (b 0 : EuclideanSpace ℝ (Fin 2)) = z₀ := by
        change s • ψ (b 0 : EuclideanSpace ℝ (Fin 2)) = z₀
        rw [← hB0]; simp only [ψ, Basis.constr_basis, Matrix.cons_val_zero]
        exact smul_inv_smul₀ hs_pos.ne' z₀
      have he1 : s • e (b 1 : EuclideanSpace ℝ (Fin 2)) = z₁ := by
        change s • ψ (b 1 : EuclideanSpace ℝ (Fin 2)) = z₁
        rw [← hB1]; simp only [ψ, Basis.constr_basis, Matrix.cons_val_one]
        exact smul_inv_smul₀ hs_pos.ne' z₁
      change s • e v ∈ (imagQuadSubfield D : Set ℂ)
      rw [hv_eq, map_add, map_zsmul, map_zsmul, smul_add, smul_comm s, smul_comm s, he0, he1]
      exact add_mem (zsmul_mem hz0_mem _) (zsmul_mem hz1_mem _)
    exact ⟨D, M, hM_disc, hM_zl, s, e, hD_neg, hD_sqf, hs_pos, hM_sub, rfl⟩
  · rintro ⟨D, M, hM_disc, hM_zl, s, e, hD_neg, _, hs_pos, hM_sub, hmap⟩
    let _ := hM_disc; let _ := hM_zl
    have hD_nn : (0 : ℝ) ≤ -D := by exact_mod_cast (by omega : 0 ≤ -D)
    let cle :=
      (e.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ ℂ s hs_pos.ne')).toContinuousLinearEquiv
    have hL_comap : L = ZLattice.comap ℝ M cle.toLinearMap := by
      ext v; rw [ZLattice.mem_comap, ← hmap, Submodule.mem_map]
      exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, heq⟩ ↦ cle.injective (heq : cle w = cle v) ▸ hw⟩
    have hL_disc : DiscreteTopology L := by rw [hL_comap]; infer_instance
    have hL_zl : IsZLattice ℝ L := by
      refine ⟨?_⟩; rw [hL_comap]
      exact IsZLattice.span_top (K := ℝ) (L := ZLattice.comap ℝ M cle.toLinearMap)
    let b := choosePlanarBasis L
    obtain ⟨p₀, q₀, hw0_eq⟩ := (mem_imagQuadSubfield_iff hD_neg).mp
      (hM_sub (hmap ▸ Submodule.mem_map_of_mem (b 0).2))
    obtain ⟨p₁, q₁, hw1_eq⟩ := (mem_imagQuadSubfield_iff hD_neg).mp
      (hM_sub (hmap ▸ Submodule.mem_map_of_mem (b 1).2))
    have hw0_eq' : s • e (b 0 : EuclideanSpace ℝ (Fin 2)) =
        (p₀ : ℂ) + (q₀ : ℂ) * (Complex.I * Real.sqrt (-D : ℝ)) := hw0_eq
    have hw1_eq' : s • e (b 1 : EuclideanSpace ℝ (Fin 2)) =
        (p₁ : ℂ) + (q₁ : ℂ) * (Complex.I * Real.sqrt (-D : ℝ)) := hw1_eq
    let N : ℕ := p₀.den * q₀.den * p₁.den * q₁.den
    have hN_pos : 0 < N := mul_pos (mul_pos (mul_pos p₀.pos q₀.pos) p₁.pos) q₁.pos
    let u₀ : ℤ := p₀.num * (q₀.den * p₁.den * q₁.den : ℕ)
    let v₀ : ℤ := q₀.num * (p₀.den * p₁.den * q₁.den : ℕ)
    let u₁ : ℤ := p₁.num * (p₀.den * q₀.den * q₁.den : ℕ)
    let v₁ : ℤ := q₁.num * (p₀.den * q₀.den * p₁.den : ℕ)
    have hp0C : (N : ℂ) * (p₀ : ℂ) = u₀ := by
      exact_mod_cast (show (N : ℚ) * p₀ = u₀ by
        dsimp [N, u₀]; push_cast
        linear_combination (q₀.den * p₁.den * q₁.den : ℚ) * p₀.mul_den_eq_num)
    have hq0C : (N : ℂ) * (q₀ : ℂ) = v₀ := by
      exact_mod_cast (show (N : ℚ) * q₀ = v₀ by
        dsimp [N, v₀]; push_cast
        linear_combination (p₀.den * p₁.den * q₁.den : ℚ) * q₀.mul_den_eq_num)
    have hp1C : (N : ℂ) * (p₁ : ℂ) = u₁ := by
      exact_mod_cast (show (N : ℚ) * p₁ = u₁ by
        dsimp [N, u₁]; push_cast
        linear_combination (p₀.den * q₀.den * q₁.den : ℚ) * p₁.mul_den_eq_num)
    have hq1C : (N : ℂ) * (q₁ : ℂ) = v₁ := by
      exact_mod_cast (show (N : ℚ) * q₁ = v₁ by
        dsimp [N, v₁]; push_cast
        linear_combination (p₀.den * q₀.den * p₁.den : ℚ) * q₁.mul_den_eq_num)
    let f : TauCeti.BinaryQuadraticForm ℤ :=
      ⟨u₀ ^ 2 - D * v₀ ^ 2, 2 * (u₀ * u₁ - D * v₀ * v₁), u₁ ^ 2 - D * v₁ ^ 2⟩
    let c : ℝ := 1 / (s ^ 2 * (N : ℝ) ^ 2)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hnorm (x y : ℤ) :
        ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          c * (f.eval x y : ℝ) := by
      set vec := x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))
      have hcle_xy : (N : ℂ) * (s • e vec) = (((u₀ * x + u₁ * y : ℤ) : ℝ) : ℂ) +
          (((v₀ * x + v₁ * y : ℤ) : ℝ) * Real.sqrt (-D : ℝ) : ℝ) * Complex.I := by
        rw [show s • e vec = x • (s • e (b 0 : EuclideanSpace ℝ (Fin 2))) +
            y • (s • e (b 1 : EuclideanSpace ℝ (Fin 2))) by
          simp only [vec, map_add, map_zsmul, smul_add, Complex.real_smul, zsmul_eq_mul]; ring,
          hw0_eq', hw1_eq']
        simp only [zsmul_eq_mul]; push_cast
        linear_combination (x : ℂ) * hp0C + (y : ℂ) * hp1C +
          ((x : ℂ) * hq0C + (y : ℂ) * hq1C) * (Complex.I * Real.sqrt (-D : ℝ))
      have hsq_lhs : ‖(N : ℂ) * (s • e vec)‖ ^ 2 = (N : ℝ) ^ 2 * s ^ 2 * ‖vec‖ ^ 2 := by
        rw [norm_mul, Complex.norm_natCast, norm_smul, Real.norm_of_nonneg hs_pos.le, e.norm_map]
        ring
      rw [hcle_xy, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I] at hsq_lhs
      have hsq_rhs : ((u₀ * x + u₁ * y : ℤ) : ℝ) ^ 2 +
          (((v₀ * x + v₁ * y : ℤ) : ℝ) * Real.sqrt (-D : ℝ)) ^ 2 = (f.eval x y : ℝ) := by
        simp only [f, TauCeti.BinaryQuadraticForm.eval_def]; push_cast
        linear_combination ((v₀ : ℝ) * (x : ℝ) + (v₁ : ℝ) * (y : ℝ)) ^ 2 * Real.sq_sqrt hD_nn
      rw [hsq_rhs] at hsq_lhs
      have hNs : s ^ 2 * (N : ℝ) ^ 2 ≠ 0 := by positivity
      dsimp [c]; field_simp [hNs]; linarith
    obtain ⟨_, ha_pos, hdisc_neg⟩ := covolume_sq_and_posDef_of_basis_norm_sq b hc_pos hnorm
    exact ⟨hL_disc, hL_zl, b, c, f, hc_pos, ha_pos, hdisc_neg, hnorm⟩

private theorem linearIndependent_pair_iff_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : Basis (Fin 2) ℝ E) (x₁ y₁ x₂ y₂ : ℤ) :
    LinearIndependent ℝ ![x₁ • B 0 + y₁ • B 1, x₂ • B 0 + y₂ • B 1] ↔
      x₁ * y₂ - x₂ * y₁ ≠ 0 := by
  constructor
  · intro hli h0
    have h0R : (x₁ : ℝ) * (y₂ : ℝ) - (x₂ : ℝ) * (y₁ : ℝ) = 0 := by exact_mod_cast h0
    have hli' : LinearIndependent ℝ ![(x₁ : ℝ) • B 0 + (y₁ : ℝ) • B 1,
        (x₂ : ℝ) • B 0 + (y₂ : ℝ) • B 1] := by simpa only [Int.cast_smul_eq_zsmul] using hli
    have hrel : (y₂ : ℝ) • ((x₁ : ℝ) • B 0 + (y₁ : ℝ) • B 1) +
        (-(y₁ : ℝ)) • ((x₂ : ℝ) • B 0 + (y₂ : ℝ) • B 1) = 0 := by
      rw [show (y₂ : ℝ) • ((x₁ : ℝ) • B 0 + (y₁ : ℝ) • B 1) +
          (-(y₁ : ℝ)) • ((x₂ : ℝ) • B 0 + (y₂ : ℝ) • B 1) =
        ((y₂ : ℝ) * (x₁ : ℝ) - (y₁ : ℝ) * (x₂ : ℝ)) • B 0 +
          ((y₂ : ℝ) * (y₁ : ℝ) - (y₁ : ℝ) * (y₂ : ℝ)) • B 1 by module,
        show (y₂ : ℝ) * (x₁ : ℝ) - (y₁ : ℝ) * (x₂ : ℝ) = 0 by linarith,
        show (y₂ : ℝ) * (y₁ : ℝ) - (y₁ : ℝ) * (y₂ : ℝ) = 0 by ring,
        zero_smul, zero_smul, add_zero]
    have hc := Fintype.linearIndependent_iff.mp hli' ![(y₂ : ℝ), -(y₁ : ℝ)]
      (by simpa [Fin.sum_univ_two] using hrel)
    have hy2 : y₂ = 0 := by exact_mod_cast (by simpa using hc 0 : (y₂ : ℝ) = 0)
    have hy1 : y₁ = 0 := by exact_mod_cast neg_eq_zero.mp (by simpa using hc 1 : -(y₁ : ℝ) = 0)
    have hc' := Fintype.linearIndependent_iff.mp hli' ![(x₂ : ℝ), -(x₁ : ℝ)]
      (by simp [Fin.sum_univ_two, hy1, hy2]; module)
    have hx1 : x₁ = 0 := by exact_mod_cast neg_eq_zero.mp (by simpa using hc' 1 : -(x₁ : ℝ) = 0)
    exact hli'.ne_zero 0 (by simp [hx1, hy1])
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hB := Fintype.linearIndependent_iff.mp B.linearIndependent
      ![c 0 * (x₁ : ℝ) + c 1 * (x₂ : ℝ), c 0 * (y₁ : ℝ) + c 1 * (y₂ : ℝ)] <| by
        have hc' : c 0 • ((x₁ : ℝ) • B 0 + (y₁ : ℝ) • B 1) +
            c 1 • ((x₂ : ℝ) • B 0 + (y₂ : ℝ) • B 1) = 0 := by
          simpa [Fin.sum_univ_two, Int.cast_smul_eq_zsmul] using hc
        simpa [Fin.sum_univ_two] using (show (c 0 * (x₁ : ℝ) + c 1 * (x₂ : ℝ)) • B 0 +
          (c 0 * (y₁ : ℝ) + c 1 * (y₂ : ℝ)) • B 1 = _ by module).trans hc'
    have heq0 : c 0 * (x₁ : ℝ) + c 1 * (x₂ : ℝ) = 0 := by simpa using hB 0
    have heq1 : c 0 * (y₁ : ℝ) + c 1 * (y₂ : ℝ) = 0 := by simpa using hB 1
    have hdetR : (x₁ : ℝ) * (y₂ : ℝ) - (x₂ : ℝ) * (y₁ : ℝ) ≠ 0 := by exact_mod_cast hdet
    have hc0 : c 0 = 0 :=
      (mul_eq_zero.mp (show c 0 * ((x₁ : ℝ) * (y₂ : ℝ) - (x₂ : ℝ) * (y₁ : ℝ)) = 0 by
        linear_combination (y₂ : ℝ) * heq0 - (x₂ : ℝ) * heq1)).resolve_right hdetR
    have hc1 : c 1 = 0 :=
      (mul_eq_zero.mp (show c 1 * ((x₁ : ℝ) * (y₂ : ℝ) - (x₂ : ℝ) * (y₁ : ℝ)) = 0 by
        linear_combination -(y₁ : ℝ) * heq0 + (x₁ : ℝ) * heq1)).resolve_right hdetR
    intro i; fin_cases i <;> assumption

/-- **Kühnlein's Criterion**: a full discrete planar lattice `L ⊆ ℝ²` is arithmetic if and only if
`L` contains three pairwise `ℝ`-linearly independent vectors of equal Euclidean length. Proved
under standard Lean axioms. -/
theorem kuhnlein_isArithmeticPlanarLattice_iff
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsArithmeticPlanarLattice L ↔
      ∃ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2),
        v₁ ∈ L ∧ v₂ ∈ L ∧ v₃ ∈ L ∧
          ‖v₁‖ = ‖v₂‖ ∧ ‖v₂‖ = ‖v₃‖ ∧
          LinearIndependent ℝ ![v₁, v₂] ∧
          LinearIndependent ℝ ![v₁, v₃] ∧
          LinearIndependent ℝ ![v₂, v₃] := by
  constructor
  · rintro ⟨_, _, b, c, f, hc, ha, hD, hnorm⟩
    let B := b.ofZLatticeBasis ℝ L
    have hB0 : B 0 = (b 0 : EuclideanSpace ℝ (Fin 2)) := b.ofZLatticeBasis_apply ℝ L 0
    have hB1 : B 1 = (b 1 : EuclideanSpace ℝ (Fin 2)) := b.ofZLatticeBasis_apply ℝ L 1
    set K : ℤ := -f.discrim
    have hK_pos : 0 < K := by dsimp [K]; omega
    set q : ℤ := K + 1
    let x₁ : ℤ := q ^ 2 - K - 2 * f.b * q; let y₁ : ℤ := 4 * f.a * q
    let x₂ : ℤ := q ^ 2 + K; let y₂ : ℤ := 0
    let x₃ : ℤ := q ^ 2 - K + 2 * f.b * q; let y₃ : ℤ := -4 * f.a * q
    let v₁ := x₁ • B 0 + y₁ • B 1; let v₂ := x₂ • B 0 + y₂ • B 1; let v₃ := x₃ • B 0 + y₃ • B 1
    have hvL (x y : ℤ) : x • B 0 + y • B 1 ∈ L := by
      rw [hB0, hB1]; exact add_mem (zsmul_mem (b 0).2 _) (zsmul_mem (b 1).2 _)
    have heval (s : ℤ) (hs : s ^ 2 = 1) :
        f.eval (q ^ 2 - K + s * (2 * f.b * q)) (-s * (4 * f.a * q)) = f.a * (q ^ 2 + K) ^ 2 := by
      refine mul_left_cancel₀ (by omega : 4 * f.a ≠ 0) ?_
      calc 4 * f.a * f.eval (q ^ 2 - K + s * (2 * f.b * q)) (-s * (4 * f.a * q))
          = (2 * f.a * (q ^ 2 - K)) ^ 2 + s ^ 2 * (K * (4 * f.a * q) ^ 2) := by
              dsimp [K]
              rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.discrim_def,
                _root_.discrim]; ring
        _ = 4 * f.a * (f.a * (q ^ 2 + K) ^ 2) := by rw [hs]; ring
    have hev1 : f.eval x₁ y₁ = f.a * (q ^ 2 + K) ^ 2 := by
      simpa [x₁, y₁, sub_eq_add_neg] using heval (-1) (by norm_num)
    have hev2 : f.eval x₂ y₂ = f.a * (q ^ 2 + K) ^ 2 := by
      dsimp [x₂, y₂]; rw [TauCeti.BinaryQuadraticForm.eval_def]; ring
    have hev3 : f.eval x₃ y₃ = f.a * (q ^ 2 + K) ^ 2 := by
      simpa [x₃, y₃] using heval 1 (by norm_num)
    have hn12 : ‖v₁‖ = ‖v₂‖ := by
      have : ‖v₁‖ ^ 2 = ‖v₂‖ ^ 2 := by dsimp [v₁, v₂]; rw [hB0, hB1, hnorm, hnorm, hev1, hev2]
      nlinarith [norm_nonneg v₁, norm_nonneg v₂]
    have hn23 : ‖v₂‖ = ‖v₃‖ := by
      have : ‖v₂‖ ^ 2 = ‖v₃‖ ^ 2 := by dsimp [v₂, v₃]; rw [hB0, hB1, hnorm, hnorm, hev2, hev3]
      nlinarith [norm_nonneg v₂, norm_nonneg v₃]
    have hq_pos : 0 < q := by dsimp [q]; omega
    have hqK_pos : 0 < q ^ 2 - K := by dsimp [q]; nlinarith
    have hqKp_pos : 0 < q ^ 2 + K := by nlinarith
    exact ⟨v₁, v₂, v₃, hvL _ _, hvL _ _, hvL _ _, hn12, hn23,
      (linearIndependent_pair_iff_det_ne_zero B _ _ _ _).mpr <| by
        rw [show x₁ * y₂ - x₂ * y₁ = -4 * f.a * q * (q ^ 2 + K) by dsimp [x₁, y₁, x₂, y₂]; ring]
        nlinarith [mul_pos (mul_pos ha hq_pos) hqKp_pos],
      (linearIndependent_pair_iff_det_ne_zero B _ _ _ _).mpr <| by
        rw [show x₁ * y₃ - x₃ * y₁ = -8 * f.a * q * (q ^ 2 - K) by dsimp [x₁, y₁, x₃, y₃]; ring]
        nlinarith [mul_pos (mul_pos ha hq_pos) hqK_pos],
      (linearIndependent_pair_iff_det_ne_zero B _ _ _ _).mpr <| by
        rw [show x₂ * y₃ - x₃ * y₂ = -4 * f.a * q * (q ^ 2 + K) by dsimp [x₂, y₂, x₃, y₃]; ring]
        nlinarith [mul_pos (mul_pos ha hq_pos) hqKp_pos]⟩
  · rintro ⟨v₁, v₂, v₃, hv1L, hv2L, hv3L, hn12, hn23, hli12, hli13, hli23⟩
    let b := choosePlanarBasis L; let B := b.ofZLatticeBasis ℝ L
    have hB0 : B 0 = (b 0 : EuclideanSpace ℝ (Fin 2)) := b.ofZLatticeBasis_apply ℝ L 0
    have hB1 : B 1 = (b 1 : EuclideanSpace ℝ (Fin 2)) := b.ofZLatticeBasis_apply ℝ L 1
    have hrepr (v : EuclideanSpace ℝ (Fin 2)) (hv : v ∈ L) :
        v = b.repr ⟨v, hv⟩ 0 • B 0 + b.repr ⟨v, hv⟩ 1 • B 1 := by
      conv_lhs => rw [← Subtype.coe_mk v hv, ← b.sum_repr ⟨v, hv⟩, Fin.sum_univ_two]
      simp [hB0, hB1]
    let x₁ := b.repr ⟨v₁, hv1L⟩ 0; let y₁ := b.repr ⟨v₁, hv1L⟩ 1
    let x₂ := b.repr ⟨v₂, hv2L⟩ 0; let y₂ := b.repr ⟨v₂, hv2L⟩ 1
    let x₃ := b.repr ⟨v₃, hv3L⟩ 0; let y₃ := b.repr ⟨v₃, hv3L⟩ 1
    have hv1_eq := hrepr v₁ hv1L; have hv2_eq := hrepr v₂ hv2L; have hv3_eq := hrepr v₃ hv3L
    have hd12 := (linearIndependent_pair_iff_det_ne_zero B x₁ y₁ x₂ y₂).mp (hv1_eq ▸ hv2_eq ▸ hli12)
    have hd13 := (linearIndependent_pair_iff_det_ne_zero B x₁ y₁ x₃ y₃).mp (hv1_eq ▸ hv3_eq ▸ hli13)
    have hd23 := (linearIndependent_pair_iff_det_ne_zero B x₂ y₂ x₃ y₃).mp (hv2_eq ▸ hv3_eq ▸ hli23)
    let M : Matrix (Fin 3) (Fin 3) ℤ :=
      !![x₁ ^ 2, x₁ * y₁, y₁ ^ 2; x₂ ^ 2, x₂ * y₂, y₂ ^ 2; x₃ ^ 2, x₃ * y₃, y₃ ^ 2]
    have hM_det : M.det = (x₁ * y₂ - x₂ * y₁) * (x₁ * y₃ - x₃ * y₁) * (x₂ * y₃ - x₃ * y₂) := by
      simp [M, Matrix.det_fin_three]; ring
    have hM_det_ne : M.det ≠ 0 := hM_det ▸ mul_ne_zero (mul_ne_zero hd12 hd13) hd23
    set R : ℝ := ‖v₁‖ ^ 2
    have hR_pos : 0 < R := sq_pos_of_pos (norm_pos_iff.mpr (hli12.ne_zero 0))
    let α : ℝ := ‖B 0‖ ^ 2; let β : ℝ := 2 * ⟪B 0, B 1⟫; let γ : ℝ := ‖B 1‖ ^ 2
    have hquad (x y : ℤ) :
        ‖x • B 0 + y • B 1‖ ^ 2 = α * (x : ℝ) ^ 2 + β * (x : ℝ) * (y : ℝ) + γ * (y : ℝ) ^ 2 := by
      rw [show ‖x • B 0 + y • B 1‖ ^ 2 = ‖(x : ℝ) • B 0 + (y : ℝ) • B 1‖ ^ 2 by
        simp only [Int.cast_smul_eq_zsmul], norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      dsimp [α, β, γ]; ring_nf; rw [sq_abs, sq_abs]; ring
    have heq1 : α * (x₁ : ℝ) ^ 2 + β * (x₁ : ℝ) * (y₁ : ℝ) + γ * (y₁ : ℝ) ^ 2 = R := by
      rw [← hquad x₁ y₁, ← hv1_eq]
    have heq2 : α * (x₂ : ℝ) ^ 2 + β * (x₂ : ℝ) * (y₂ : ℝ) + γ * (y₂ : ℝ) ^ 2 = R := by
      rw [← hquad x₂ y₂, ← hv2_eq]; dsimp [R]; rw [hn12]
    have heq3 : α * (x₃ : ℝ) ^ 2 + β * (x₃ : ℝ) * (y₃ : ℝ) + γ * (y₃ : ℝ) ^ 2 = R := by
      rw [← hquad x₃ y₃, ← hv3_eq]; dsimp [R]; rw [hn12, hn23]
    let v_coeff : Fin 3 → ℝ := ![α, β, γ]
    have hMv (j : Fin 3) : ∑ k : Fin 3, (M j k : ℝ) * v_coeff k = R := by
      fin_cases j <;> simp [M, v_coeff, Fin.sum_univ_three] <;> linarith
    let w : Fin 3 → ℤ := M.adjugate *ᵥ ![1, 1, 1]
    have hsolve (i : Fin 3) : (M.det : ℝ) * v_coeff i = R * (w i : ℝ) := by
      have hadj : ∀ k : Fin 3, ∑ j : Fin 3, (M.adjugate i j : ℝ) * (M j k : ℝ) =
          if i = k then (M.det : ℝ) else 0 := fun k ↦ by
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using
          congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ ↦ (A i k : ℝ)) (Matrix.adjugate_mul M)
      calc (M.det : ℝ) * v_coeff i
          = ∑ k : Fin 3, (∑ j : Fin 3, (M.adjugate i j : ℝ) * (M j k : ℝ)) * v_coeff k := by
              simp_rw [hadj]; simp
        _ = ∑ j : Fin 3, (M.adjugate i j : ℝ) * (∑ k : Fin 3, (M j k : ℝ) * v_coeff k) := by
              simp_rw [sum_mul, mul_sum, mul_assoc]; exact sum_comm
        _ = R * (w i : ℝ) := by
              simp_rw [hMv]; simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_add]; ring
    let sgn : ℤ := if 0 < M.det then 1 else -1
    have hsgn_det : sgn * M.det = |M.det| := by
      dsimp [sgn]; split_ifs with hp
      · rw [one_mul, abs_of_pos hp]
      · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hM_det_ne)]
    have habs_pos : (0 : ℝ) < (|M.det| : ℤ) := by exact_mod_cast abs_pos.mpr hM_det_ne
    let c : ℝ := R / ((|M.det| : ℤ) : ℝ)
    have hc_pos : 0 < c := div_pos hR_pos habs_pos
    let f : TauCeti.BinaryQuadraticForm ℤ := ⟨sgn * w 0, sgn * w 1, sgn * w 2⟩
    have hcoeff (i : Fin 3) : v_coeff i = c * ((sgn * w i : ℤ) : ℝ) := by
      have hsgnR : (sgn : ℝ) * (M.det : ℝ) = ((|M.det| : ℤ) : ℝ) := by exact_mod_cast hsgn_det
      have hdet_abs : ((|M.det| : ℤ) : ℝ) * v_coeff i = R * ((sgn * w i : ℤ) : ℝ) := by
        rw [← hsgnR, Int.cast_mul]; linear_combination (sgn : ℝ) * hsolve i
      dsimp [c]; field_simp [habs_pos.ne']; linarith
    have hnorm (x y : ℤ) :
        ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          c * (f.eval x y : ℝ) := by
      rw [← hB0, ← hB1, hquad, show α = v_coeff 0 from rfl, show β = v_coeff 1 from rfl,
        show γ = v_coeff 2 from rfl, hcoeff 0, hcoeff 1, hcoeff 2,
        TauCeti.BinaryQuadraticForm.eval_def]
      simp only [f]; push_cast; ring
    obtain ⟨_, ha_pos, hdisc_neg⟩ := covolume_sq_and_posDef_of_basis_norm_sq b hc_pos hnorm
    exact ⟨inferInstance, inferInstance, b, c, f, hc_pos, ha_pos, hdisc_neg, hnorm⟩

/-! ### 4. Non-Arithmetic Multiplicity Bounds and Pairwise Counterexample -/

private theorem linearIndependent_of_norm_eq_of_ne_pm
    {u w : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hn : ‖u‖ = ‖w‖)
    (hne : w ≠ u) (hneg : w ≠ -u) :
    LinearIndependent ℝ ![u, w] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • u + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
  by_cases hc1 : c 1 = 0
  · rw [hc1, zero_smul, add_zero] at hsum
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hu
    intro i; fin_cases i <;> assumption
  · exfalso
    have hw_eq : w = (-(c 0 / c 1)) • u := smul_right_injective _ hc1 <| by
      dsimp only; rw [smul_smul, mul_neg, mul_div_cancel₀ _ hc1, neg_smul]
      exact eq_neg_of_add_eq_zero_right hsum
    set r : ℝ := -(c 0 / c 1)
    have hr_abs : |r| = 1 := by
      have h1 : ‖w‖ = |r| * ‖u‖ := by rw [hw_eq, norm_smul, Real.norm_eq_abs]
      nlinarith [norm_pos_iff.mpr hu]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hr_abs with hr1 | hrm1
    · rw [hr1, one_smul] at hw_eq; exact hne hw_eq
    · rw [hrm1, neg_one_smul] at hw_eq; exact hneg hw_eq

/-- Every norm shell of a non-arithmetic full planar lattice has cardinality at most `4`. -/
theorem representationNumber_le_four_of_not_isArithmetic
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ¬ IsArithmeticPlanarLattice L) (t : ℝ) :
    ZLattice.representationNumber L t ≤ 4 := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [ZLattice.representationNumber_eq_zero_of_neg L ht_neg]; decide
  · rw [ZLattice.representationNumber_zero L]; decide
  · by_contra! hgt
    have hfin := ZLattice.finite_shell L t
    have hScard : 5 ≤ #hfin.toFinset := by
      rw [ZLattice.representationNumber_def, Set.ncard_eq_toFinset_card _ hfin] at hgt; omega
    obtain ⟨v₁, hv₁⟩ := card_pos.mp (by omega : 0 < #hfin.toFinset)
    have hS₁_card : 3 ≤ #(hfin.toFinset \ {v₁, -v₁}) := by
      have h1 := le_card_sdiff ({v₁, -v₁} : Finset _) hfin.toFinset
      have h2 : #({v₁, -v₁} : Finset (EuclideanSpace ℝ (Fin 2))) ≤ 2 := card_le_two
      omega
    obtain ⟨v₂, hv₂⟩ := card_pos.mp (by omega : 0 < #(hfin.toFinset \ {v₁, -v₁}))
    have hS₂_card : 1 ≤ #((hfin.toFinset \ {v₁, -v₁}) \ {v₂, -v₂}) := by
      have h1 := le_card_sdiff ({v₂, -v₂} : Finset _) (hfin.toFinset \ {v₁, -v₁})
      have h2 : #({v₂, -v₂} : Finset (EuclideanSpace ℝ (Fin 2))) ≤ 2 := card_le_two
      omega
    obtain ⟨v₃, hv₃⟩ := card_pos.mp (by omega : 0 < #((hfin.toFinset \ {v₁, -v₁}) \ {v₂, -v₂}))
    obtain ⟨hv1L, hv1n⟩ := ZLattice.mem_shell.mp ((Set.Finite.mem_toFinset hfin).mp hv₁)
    obtain ⟨hv2_S, hv2_not1⟩ := mem_sdiff.mp hv₂
    obtain ⟨hv2L, hv2n⟩ := ZLattice.mem_shell.mp ((Set.Finite.mem_toFinset hfin).mp hv2_S)
    obtain ⟨hv3_S1, hv3_not2⟩ := mem_sdiff.mp hv₃
    obtain ⟨hv3_S, hv3_not1⟩ := mem_sdiff.mp hv3_S1
    obtain ⟨hv3L, hv3n⟩ := ZLattice.mem_shell.mp ((Set.Finite.mem_toFinset hfin).mp hv3_S)
    have hn1 : ‖v₁‖ = √t := by rw [← hv1n, Real.sqrt_sq (norm_nonneg v₁)]
    have hn2 : ‖v₂‖ = √t := by rw [← hv2n, Real.sqrt_sq (norm_nonneg v₂)]
    have hn3 : ‖v₃‖ = √t := by rw [← hv3n, Real.sqrt_sq (norm_nonneg v₃)]
    have hv1_ne0 : v₁ ≠ 0 := by rintro rfl; simp at hv1n; linarith
    have hv2_ne0 : v₂ ≠ 0 := by rintro rfl; simp at hv2n; linarith
    simp only [mem_insert, mem_singleton, not_or] at hv2_not1 hv3_not1 hv3_not2
    exact hL ((kuhnlein_isArithmeticPlanarLattice_iff L).mpr ⟨v₁, v₂, v₃, hv1L, hv2L, hv3L,
      hn1.trans hn2.symm, hn2.trans hn3.symm,
      linearIndependent_of_norm_eq_of_ne_pm hv1_ne0 (hn1.trans hn2.symm) hv2_not1.1 hv2_not1.2,
      linearIndependent_of_norm_eq_of_ne_pm hv1_ne0 (hn1.trans hn3.symm) hv3_not1.1 hv3_not1.2,
      linearIndependent_of_norm_eq_of_ne_pm hv2_ne0 (hn2.trans hn3.symm) hv3_not2.1 hv3_not2.2⟩)

private theorem distPairCount_le_four_mul_card_of_not_isArithmetic
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ¬ IsArithmeticPlanarLattice L) {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ L) (r : ℝ) :
    P.distPairCount r ≤ 4 * P.card := by
  classical
  rw [Finset.distPairCount_eq_card_filter_offDiag]
  have hsub : (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r) ⊆
      P.biUnion fun p ↦ (P.filter fun q ↦ dist p q = r).image fun q ↦ (p, q) := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨hpq_off, hd⟩ := mem_filter.mp hpq
    obtain ⟨hp, hq, _⟩ := mem_offDiag.mp hpq_off
    exact mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hd⟩, rfl⟩⟩
  have hfiber (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ P) :
      ((P.filter fun q ↦ dist p q = r).image fun q ↦ (p, q)).card ≤ 4 := by
    refine card_image_le.trans
      ((card_le_card_of_injOn (t := (ZLattice.finite_shell L (r ^ 2)).toFinset)
        (fun q ↦ q - p) ?_ fun _ _ _ _ h ↦ sub_left_injective h).trans ?_)
    · intro q hq
      obtain ⟨hqP, hd⟩ := mem_filter.mp (mem_coe.mp hq)
      exact mem_coe.mpr ((Set.Finite.mem_toFinset (ZLattice.finite_shell L (r ^ 2))).mpr
        (ZLattice.mem_shell.mpr ⟨sub_mem (hP hqP) (hP hp), by rw [← dist_eq_norm, dist_comm, hd]⟩))
    · rw [← Set.ncard_eq_toFinset_card _ (ZLattice.finite_shell L (r ^ 2)),
        ← ZLattice.representationNumber_def]
      exact representationNumber_le_four_of_not_isArithmetic hL (r ^ 2)
  calc (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r).card
      ≤ ∑ p ∈ P, ((P.filter fun q ↦ dist p q = r).image fun q ↦ (p, q)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ P, 4 := sum_le_sum hfiber
    _ = 4 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Every finite subset `P` (`2 ≤ P.card`) of a non-arithmetic full planar lattice determines at
least `(P.card - 1) / 4` distinct pairwise distances. -/
theorem distinctDistances_ge_of_not_isArithmetic
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ¬ IsArithmeticPlanarLattice L) {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ L) (hcard : 2 ≤ P.card) :
    ((P.card : ℝ) - 1) / 4 ≤ (P.distinctDistances.card : ℝ) := by
  have hsum : P.card * (P.card - 1) ≤ 4 * P.card * P.distinctDistances.card := by
    calc P.card * (P.card - 1)
        = ∑ r ∈ P.distinctDistances, P.distPairCount r :=
            (Finset.sum_distinctDistances_distPairCount P).symm
      _ ≤ ∑ _r ∈ P.distinctDistances, 4 * P.card :=
            sum_le_sum fun r _ ↦ distPairCount_le_four_mul_card_of_not_isArithmetic hL hP r
      _ = 4 * P.card * P.distinctDistances.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hreal : (P.card : ℝ) * ((P.card : ℝ) - 1) ≤
      4 * (P.card : ℝ) * (P.distinctDistances.card : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]; exact_mod_cast hsum
  have hpos : (0 : ℝ) < P.card := by positivity
  nlinarith

/-- For a non-arithmetic full planar lattice `L`, the pointwise second distance energy satisfies
`E_{L, 2}(N) = O_L(N)` as `N → ∞`. -/
theorem pointwiseDistanceEnergy_two_isBigO_of_not_isArithmetic
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ¬ IsArithmeticPlanarLattice L) :
    (fun N : ℝ ↦ (pointwiseDistanceEnergy L 2 N : ℝ)) =O[Filter.atTop] (fun N : ℝ ↦ N) := by
  have h1_le (N : ℝ) : pointwiseDistanceEnergy L 2 N ≤ 4 * pointwiseDistanceEnergy L 1 N := by
    rw [pointwiseDistanceEnergy_def, pointwiseDistanceEnergy_def, mul_sum]
    refine sum_le_sum fun t _ ↦ ?_
    nlinarith [representationNumber_le_four_of_not_isArithmetic hL t,
      pow_one (ZLattice.representationNumber L t)]
  have hO1 : (fun N : ℝ ↦ (pointwiseDistanceEnergy L 1 N : ℝ)) =O[Filter.atTop]
      (fun N : ℝ ↦ N) := by
    refine ((ZLattice.ncard_closedBall_inter_isBigO L).comp_tendsto
      Real.tendsto_sqrt_atTop).congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
      simp [pointwiseDistanceEnergy_one_eq_ncard_closedBall L hN]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
      simp [finrank_euclideanSpace, Fintype.card_fin, Real.sq_sqrt hN]
  refine (Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩).trans hO1
  filter_upwards with N; simp only [Real.norm_natCast]; exact_mod_cast h1_le N

/-- Corollary in `O(N^2)` form for a non-arithmetic full planar lattice:
`E_{L, 2}(N) = O_L(N^2)`. -/
theorem pointwiseDistanceEnergy_two_isBigO_sq_of_not_isArithmetic
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ¬ IsArithmeticPlanarLattice L) :
    (fun N : ℝ ↦ (pointwiseDistanceEnergy L 2 N : ℝ)) =O[Filter.atTop]
      (fun N : ℝ ↦ N ^ 2) := by
  refine (pointwiseDistanceEnergy_two_isBigO_of_not_isArithmetic hL).trans
    (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  nlinarith

/-- Every finite subset `P` of a non-arithmetic full planar lattice has pairwise second distance
energy at most `4 * P.card ^ 3`. -/
theorem pairwise_distanceEnergy_le_of_not_isArithmetic
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ¬ IsArithmeticPlanarLattice L) {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ L) :
    P.distanceEnergy 2 ≤ 4 * P.card ^ 3 := by
  calc P.distanceEnergy 2
      = ∑ r ∈ P.distinctDistances, P.distPairCount r * P.distPairCount r := by
          simp [Finset.distanceEnergy_def, sq]
    _ ≤ ∑ r ∈ P.distinctDistances, (4 * P.card) * P.distPairCount r :=
          sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _
            (distPairCount_le_four_mul_card_of_not_isArithmetic hL hP r)
    _ = 4 * P.card * (P.card * (P.card - 1)) := by
          rw [← mul_sum, Finset.sum_distinctDistances_distPairCount]
    _ ≤ 4 * P.card * (P.card * P.card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = 4 * P.card ^ 3 := by ring

/-- Canonical covolume-`1` non-arithmetic planar lattice
$\mathbb{Z}(2^{-1/8}, 0) \oplus \mathbb{Z}(2^{-1/8}, 2^{1/8})$. -/
noncomputable def nonArithCovolumeOneLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  planarUpperTriLattice ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ((2 : ℝ) ^ (-(1 / 8 : ℝ)))

private theorem two_rpow_neg_eighth_pos : 0 < (2 : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity

/-- `nonArithCovolumeOneLattice` carries the discrete subspace topology inherited from `ℝ²`. -/
scoped instance instDiscreteTopologyNonArithLattice : DiscreteTopology nonArithCovolumeOneLattice :=
  discreteTopology_planarUpperTriLattice two_rpow_neg_eighth_pos _

/-- `nonArithCovolumeOneLattice` is a full-rank `ℤ`-lattice in `ℝ²`. -/
scoped instance instIsZLatticeNonArithLattice : IsZLattice ℝ nonArithCovolumeOneLattice :=
  isZLattice_planarUpperTriLattice two_rpow_neg_eighth_pos _

/-- `nonArithCovolumeOneLattice` has covolume `1`. -/
@[simp]
theorem covolume_nonArithCovolumeOneLattice :
    ZLattice.covolume nonArithCovolumeOneLattice = 1 :=
  covolume_planarUpperTriLattice two_rpow_neg_eighth_pos _

/-- `nonArithCovolumeOneLattice` is not an arithmetic planar lattice, since `√2` is irrational. -/
theorem not_isArithmeticPlanarLattice_nonArithCovolumeOneLattice :
    ¬ IsArithmeticPlanarLattice nonArithCovolumeOneLattice := by
  intro hArith
  let a₀ : ℝ := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  have ha₀ : 0 < a₀ := two_rpow_neg_eighth_pos
  obtain ⟨c, f, hc, ha, _, hnorm⟩ :=
    (isArithmeticPlanarLattice_iff_forall_basis nonArithCovolumeOneLattice).mp hArith
      (planarUpperTriBasis ha₀ a₀)
  have h10 : a₀ ^ 2 = c * (f.a : ℝ) := by
    simpa [TauCeti.BinaryQuadraticForm.eval_one_zero] using
      (norm_sq_planarUpperTriBasis ha₀ a₀ 1 0).symm.trans (hnorm 1 0)
  have hm11 : 1 / a₀ ^ 2 = c * (f.eval (-1) 1 : ℝ) := by
    simpa [show a₀ * (-1 : ℝ) + a₀ * 1 = 0 by ring] using
      (norm_sq_planarUpperTriBasis ha₀ a₀ (-1) 1).symm.trans (hnorm (-1) 1)
  have ha0_pow4 : a₀ ^ 4 = (Real.sqrt 2)⁻¹ := by
    dsimp [a₀]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(1 / 8 : ℝ) * (4 : ℕ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]
  have hsqrt2 : (1 / a₀ ^ 2) / a₀ ^ 2 = Real.sqrt 2 := by
    rw [div_div, show a₀ ^ 2 * a₀ ^ 2 = a₀ ^ 4 by ring, ha0_pow4, one_div, inv_inv]
  have hrat : Real.sqrt 2 = (((f.eval (-1) 1 : ℚ) / (f.a : ℚ) : ℚ) : ℝ) := by
    rw [← hsqrt2, hm11, h10, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    have haR : (f.a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp [hc.ne', haR]
  exact irrational_sqrt_two ⟨(f.eval (-1) 1 : ℚ) / (f.a : ℚ), hrat.symm⟩

/-- **Covolume-`1` Non-Arithmetic Pairwise Energy Counterexample**: there exist a covolume-`1`
non-arithmetic planar lattice `L₀` and `m × m` grid patches `P_m ⊆ L₀` of cardinality `m ^ 2`
such that `9 / 16 * |P_m|^3 ≤ E_2(P_m)` for all `m ≥ 2`, refuting `E_2(P_m) = O(|P_m|^2)`. -/
theorem exists_covolume_one_not_isArithmetic_pairwise_energy_not_isBigO_sq :
    ∃ (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) (_ : DiscreteTopology L₀)
      (_ : IsZLattice ℝ L₀) (P : ℕ → Finset (EuclideanSpace ℝ (Fin 2))),
      ZLattice.covolume L₀ = 1 ∧
      ¬ IsArithmeticPlanarLattice L₀ ∧
      (∀ m : ℕ, (P m : Set (EuclideanSpace ℝ (Fin 2))) ⊆ L₀) ∧
      (∀ m : ℕ, (P m).card = m ^ 2) ∧
      (∀ m : ℕ, 2 ≤ m →
        (9 / 16 : ℝ) * ((P m).card : ℝ) ^ 3 ≤ ((P m).distanceEnergy 2 : ℝ)) ∧
      ¬ ((fun m : ℕ ↦ ((P m).distanceEnergy 2 : ℝ)) =O[Filter.atTop]
          (fun m : ℕ ↦ ((P m).card : ℝ) ^ 2)) := by
  classical
  let a₀ : ℝ := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  have ha₀ : 0 < a₀ := two_rpow_neg_eighth_pos
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[a₀, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / a₀]
  have he0_mem : e₀ ∈ nonArithCovolumeOneLattice := Submodule.subset_span (Set.mem_insert _ _)
  have he1_mem : e₁ ∈ nonArithCovolumeOneLattice :=
    (show (!₂[a₀, 1 / a₀] : EuclideanSpace ℝ (Fin 2)) - e₀ = e₁ by
      ext i; fin_cases i <;> simp [e₀, e₁]) ▸
      sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) he0_mem
  let gridPt : ℕ × ℕ → EuclideanSpace ℝ (Fin 2) := fun ij ↦ (ij.1 : ℝ) • e₀ + (ij.2 : ℝ) • e₁
  have hgrid_inj : Function.Injective gridPt := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [gridPt, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add] at h0 h1
    exact Prod.ext (Nat.cast_injective (mul_right_cancel₀ ha₀.ne' h0))
      (Nat.cast_injective (mul_right_cancel₀ (one_div_ne_zero ha₀.ne') h1))
  let P : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun m ↦ (Finset.range m ×ˢ Finset.range m).map ⟨gridPt, hgrid_inj⟩
  have hP_sub (m : ℕ) : (P m : Set (EuclideanSpace ℝ (Fin 2))) ⊆ nonArithCovolumeOneLattice := by
    intro v hv; obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp (mem_coe.mp hv)
    change (i : ℝ) • e₀ + (j : ℝ) • e₁ ∈ nonArithCovolumeOneLattice
    rw [Nat.cast_smul_eq_nsmul ℝ i e₀, Nat.cast_smul_eq_nsmul ℝ j e₁]
    exact add_mem (nsmul_mem he0_mem i) (nsmul_mem he1_mem j)
  have hP_card (m : ℕ) : (P m).card = m ^ 2 := by simp [P, sq]
  have hP_dd (m : ℕ) : (P m).distinctDistances.card ≤ m ^ 2 := by
    have hsub : (P m).distinctDistances ⊆ (Finset.range m ×ˢ Finset.range m).image
        fun uv : ℕ × ℕ ↦ Real.sqrt (a₀ ^ 2 * (uv.1 : ℝ) ^ 2 + (uv.2 : ℝ) ^ 2 / a₀ ^ 2) := by
      intro r hr
      obtain ⟨p, hp, q, hq, _, rfl⟩ := Finset.mem_distinctDistances_iff.mp hr
      obtain ⟨⟨i₁, j₁⟩, hij₁, rfl⟩ := mem_map.mp hp
      obtain ⟨⟨i₂, j₂⟩, hij₂, rfl⟩ := mem_map.mp hq
      obtain ⟨hi₁, hj₁⟩ := mem_product.mp hij₁; obtain ⟨hi₂, hj₂⟩ := mem_product.mp hij₂
      rw [mem_range] at hi₁ hj₁ hi₂ hj₂
      let dx : ℕ := if i₁ ≤ i₂ then i₂ - i₁ else i₁ - i₂
      let dy : ℕ := if j₁ ≤ j₂ then j₂ - j₁ else j₁ - j₂
      have hdx_sq : (dx : ℝ) ^ 2 = ((i₁ : ℝ) - (i₂ : ℝ)) ^ 2 := by
        dsimp [dx]; split_ifs with hle <;> [rw [Nat.cast_sub hle]; rw [Nat.cast_sub (by omega)]]
        ring
      have hdy_sq : (dy : ℝ) ^ 2 = ((j₁ : ℝ) - (j₂ : ℝ)) ^ 2 := by
        dsimp [dy]; split_ifs with hle <;> [rw [Nat.cast_sub hle]; rw [Nat.cast_sub (by omega)]]
        ring
      refine mem_image.mpr ⟨(dx, dy), mem_product.mpr
        ⟨mem_range.mpr (by dsimp [dx]; split_ifs <;> omega),
          mem_range.mpr (by dsimp [dy]; split_ifs <;> omega)⟩, ?_⟩
      change Real.sqrt (a₀ ^ 2 * (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 / a₀ ^ 2) =
        dist (gridPt (i₁, j₁)) (gridPt (i₂, j₂))
      have hdist_sq : dist (gridPt (i₁, j₁)) (gridPt (i₂, j₂)) ^ 2 =
          a₀ ^ 2 * (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 / a₀ ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hdx_sq, hdy_sq]
        simp only [gridPt, e₀, e₁, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [← hdist_sq, Real.sqrt_sq dist_nonneg]
    exact (card_le_card hsub).trans (card_image_le.trans (by simp [sq]))
  have hP_energy (m : ℕ) (hm : 2 ≤ m) :
      (9 / 16 : ℝ) * ((P m).card : ℝ) ^ 3 ≤ ((P m).distanceEnergy 2 : ℝ) := by
    have hcard4 : 4 ≤ (P m).card := by rw [hP_card]; nlinarith
    have hE_pos : (0 : ℝ) < ((P m).distanceEnergy 2 : ℝ) := by
      exact_mod_cast Finset.distanceEnergy_pos_of_two_le_card (k := 2) (by omega : 2 ≤ (P m).card)
    have hcs := (div_le_iff₀ hE_pos).mp (Finset.sq_sub_card_div_distanceEnergy_two_le (P m))
    have hdd_le : ((P m).distinctDistances.card : ℝ) ≤ ((P m).card : ℝ) := by
      rw [hP_card]; exact_mod_cast hP_dd m
    have hcardR : (4 : ℝ) ≤ ((P m).card : ℝ) := by exact_mod_cast hcard4
    set C : ℝ := ((P m).card : ℝ)
    have hquartic : (9 / 16 : ℝ) * C ^ 4 ≤ (C ^ 2 - C) ^ 2 := by
      have : (3 / 4 : ℝ) * C ^ 2 ≤ C ^ 2 - C := by nlinarith
      nlinarith [sq_nonneg C]
    have hmul : (9 / 16 : ℝ) * C ^ 4 ≤ C * ((P m).distanceEnergy 2 : ℝ) :=
      hquartic.trans (hcs.trans (mul_le_mul_of_nonneg_right hdd_le hE_pos.le))
    nlinarith
  have hnot_bigO : ¬ ((fun m : ℕ ↦ ((P m).distanceEnergy 2 : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ ((P m).card : ℝ) ^ 2)) := by
    intro hO
    obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp hO
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hK
    let m : ℕ := max (max m₀ 2) (⌈16 * |K| / 9⌉₊ + 1)
    have hm_m0 : m₀ ≤ m := (le_max_left m₀ 2).trans (le_max_left _ _)
    have hm_2 : 2 ≤ m := (le_max_right m₀ 2).trans (le_max_left _ _)
    have hm_K : 16 * |K| / 9 < (m : ℝ) := by
      have h1 : 16 * |K| / 9 ≤ (⌈16 * |K| / 9⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈16 * |K| / 9⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_max_right (max m₀ 2) (⌈16 * |K| / 9⌉₊ + 1)
      push_cast at h2; linarith
    have hlow := hP_energy m hm_2
    have hup := hm₀ m hm_m0
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hup
    set C : ℝ := ((P m).card : ℝ)
    have hC_ge : (m : ℝ) ≤ C := by
      dsimp [C]; rw [hP_card]; exact_mod_cast (by nlinarith : m ≤ m ^ 2)
    have hC_pos : 0 < C := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_2
      linarith
    have h1 : (9 / 16 : ℝ) * C ^ 3 ≤ |K| * C ^ 2 :=
      hlow.trans (hup.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg C)))
    have hle_K : (9 / 16 : ℝ) * C ≤ |K| := by nlinarith [sq_pos_of_pos hC_pos]
    linarith
  exact ⟨nonArithCovolumeOneLattice, inferInstance, inferInstance, P,
    covolume_nonArithCovolumeOneLattice,
    not_isArithmeticPlanarLattice_nonArithCovolumeOneLattice,
    hP_sub, hP_card, hP_energy, hnot_bigO⟩

end Papers.arxiv_2211_12682

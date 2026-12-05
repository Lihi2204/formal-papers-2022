module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Connor, "A Ptolemaic Partitioning
   Mechanism", arXiv:2208.09324, https://arxiv.org/abs/2208.09324, DOI:
   https://doi.org/10.1007/978-3-031-17849-8_12. Original paper copyright (c) 2022 Richard Connor,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Snowflaking
public import TauCeti.Topology.MetricSpace.CATZero

import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric Space Subclasses for Ptolemaic and Four-Point Partitioning

This module formalizes the metric-space subclasses and hierarchy from Richard Connor's
*A Ptolemaic Partitioning Mechanism* (`arXiv:2208.09324`, Sections 1.2–1.3):

* **Ptolemaic spaces** (`IsPtolemaic`, `main.tex` L164) and the Ptolemaic filtering lower bound
  (`IsPtolemaic.ptolemaic_lower_bound`, `main.tex` L165, L193, L206).
* **Supermetric / four-point spaces** (`IsSupermetric`, `main.tex` L171): every four points embed
  isometrically into `EuclideanSpace ℝ (Fin 3)`.
* **Hierarchy of metric spaces**:
  - Every real inner product space, and any metric space isometrically embeddable into one, is
    supermetric (`isSupermetric_of_innerProductSpace`,
    `isSupermetric_of_isometry_innerProductSpace`).
  - Every supermetric space is Ptolemaic (`IsSupermetric.isPtolemaic`, `main.tex` L173),
    reusing `EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist`.
  - The converse fails (`exists_isPtolemaic_not_isSupermetric`, `main.tex` L173): the four-point
    star metric space `Tripod4` is Ptolemaic but not supermetric.
  - Every Hadamard space (`Cslib.CompleteCAT0Space`) and every CAT(0) geodesic space
    (`TauCeti.IsCATZeroSpace`) is Ptolemaic (`isPtolemaic_of_completeCAT0Space`,
    `isPtolemaic_of_isCATZeroSpace`, `main.tex` L153).
  - For every pseudometric space `U`, the square-root metric `Metric.Snowflaking U (1 / 2) ...`
    is both supermetric and Ptolemaic (`isSupermetric_snowflaking_half`,
    `isPtolemaic_snowflaking_half`, `main.tex` L156).
-/

public section

namespace Papers.arxiv_2208_09324

/-! ### 1. Ptolemaic and Supermetric (Four-Point) Definitions -/

/-- A pseudometric space satisfies the **Ptolemaic inequality** (`main.tex` Section 1.3, L164) if
for any four points `u₀, u₁, u₂, u₃`,
`dist u₀ u₂ * dist u₁ u₃ ≤ dist u₀ u₁ * dist u₂ u₃ + dist u₁ u₂ * dist u₃ u₀`. -/
def IsPtolemaic (U : Type*) [PseudoMetricSpace U] : Prop :=
  ∀ u₀ u₁ u₂ u₃ : U,
    dist u₀ u₂ * dist u₁ u₃ ≤ dist u₀ u₁ * dist u₂ u₃ + dist u₁ u₂ * dist u₃ u₀

/-- A pseudometric space is a **supermetric space** (satisfies the **four-point property**,
`main.tex` Section 1.3, L171) if any four points `u : Fin 4 → U` admit an isometric configuration
`v : Fin 4 → EuclideanSpace ℝ (Fin 3)` preserving all pairwise distances. -/
def IsSupermetric (U : Type*) [PseudoMetricSpace U] : Prop :=
  ∀ u : Fin 4 → U, ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3),
    ∀ i j : Fin 4, dist (u i) (u j) = dist (v i) (v j)

/-- Unfolding characterization of `IsPtolemaic`. -/
theorem isPtolemaic_iff {U : Type*} [PseudoMetricSpace U] :
    IsPtolemaic U ↔
      ∀ u₀ u₁ u₂ u₃ : U,
        dist u₀ u₂ * dist u₁ u₃ ≤ dist u₀ u₁ * dist u₂ u₃ + dist u₁ u₂ * dist u₃ u₀ :=
  Iff.rfl

/-- Unfolding characterization of `IsSupermetric`. -/
theorem isSupermetric_iff {U : Type*} [PseudoMetricSpace U] :
    IsSupermetric U ↔
      ∀ u : Fin 4 → U, ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3),
        ∀ i j : Fin 4, dist (u i) (u j) = dist (v i) (v j) :=
  Iff.rfl

/-- Direct projection of the Ptolemaic inequality for a Ptolemaic space. -/
theorem IsPtolemaic.ptolemy_ineq {U : Type*} [PseudoMetricSpace U] (hU : IsPtolemaic U)
    (u₀ u₁ u₂ u₃ : U) :
    dist u₀ u₂ * dist u₁ u₃ ≤ dist u₀ u₁ * dist u₂ u₃ + dist u₁ u₂ * dist u₃ u₀ :=
  hU u₀ u₁ u₂ u₃

/-- **Ptolemaic lower bound for filtering** (`main.tex` Sections 1.3–1.4, L165, L193, L206):
in a Ptolemaic space, for any pivots `p₀, p₁` with `0 < dist p₀ p₁` and any `q, s`,
`|dist q p₀ * dist s p₁ - dist q p₁ * dist s p₀| / dist p₀ p₁ ≤ dist q s`. -/
theorem IsPtolemaic.ptolemaic_lower_bound {U : Type*} [PseudoMetricSpace U] (hU : IsPtolemaic U)
    {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) (q s : U) :
    |dist q p₀ * dist s p₁ - dist q p₁ * dist s p₀| / dist p₀ p₁ ≤ dist q s := by
  rw [div_le_iff₀ hK, abs_le]
  have h1 := hU q p₁ p₀ s
  have h2 := hU q p₀ p₁ s
  rw [dist_comm p₁ p₀, dist_comm s q, dist_comm p₁ s, dist_comm p₀ s] at h1
  rw [dist_comm s q, dist_comm p₀ s, dist_comm p₁ s] at h2
  constructor <;> nlinarith

/-- One-sided Ptolemaic lower bound `(A * D - B * C) / K ≤ dist q s` (`main.tex` L193, L206). -/
theorem IsPtolemaic.ptolemaic_lower_bound_sub {U : Type*} [PseudoMetricSpace U]
    (hU : IsPtolemaic U) {p₀ p₁ : U} (hK : 0 < dist p₀ p₁) (q s : U) :
    (dist q p₀ * dist s p₁ - dist q p₁ * dist s p₀) / dist p₀ p₁ ≤ dist q s :=
  le_trans (div_le_div_of_nonneg_right (le_abs_self _) hK.le) (hU.ptolemaic_lower_bound hK q s)

/-- Pullback of `IsPtolemaic` along an isometry. -/
theorem IsPtolemaic.of_isometry {U V : Type*} [PseudoMetricSpace U] [PseudoMetricSpace V]
    {f : U → V} (hf : Isometry f) (hV : IsPtolemaic V) : IsPtolemaic U := by
  intro u₀ u₁ u₂ u₃
  simpa only [hf.dist_eq] using hV (f u₀) (f u₁) (f u₂) (f u₃)

/-- Pullback of `IsSupermetric` along an isometry. -/
theorem IsSupermetric.of_isometry {U V : Type*} [PseudoMetricSpace U] [PseudoMetricSpace V]
    {f : U → V} (hf : Isometry f) (hV : IsSupermetric V) : IsSupermetric U := by
  intro u
  obtain ⟨v, hv⟩ := hV (fun i ↦ f (u i))
  refine ⟨v, fun i j ↦ ?_⟩
  rw [← hf.dist_eq, hv i j]

/-! ### 2. Inner Product Spaces, Supermetric Spaces, and Ptolemaic Spaces -/

/-- Every real inner product space is Ptolemaic (via
`EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist`). -/
theorem isPtolemaic_of_innerProductSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsPtolemaic E := by
  intro u₀ u₁ u₂ u₃
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist u₀ u₁ u₂ u₃
  rw [dist_comm u₃ u₀]
  exact h

/-- **Supermetric implies Ptolemaic** (`main.tex` Section 1.3, L173):
any space satisfying the four-point property satisfies the Ptolemaic inequality. -/
theorem IsSupermetric.isPtolemaic {U : Type*} [PseudoMetricSpace U] (hU : IsSupermetric U) :
    IsPtolemaic U := by
  intro u₀ u₁ u₂ u₃
  obtain ⟨v, hv⟩ := hU ![u₀, u₁, u₂, u₃]
  have h02 := hv 0 2
  have h13 := hv 1 3
  have h01 := hv 0 1
  have h23 := hv 2 3
  have h12 := hv 1 2
  have h30 := hv 3 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h02 h13 h01 h23 h12 h30
  rw [h02, h13, h01, h23, h12, h30]
  exact isPtolemaic_of_innerProductSpace (EuclideanSpace ℝ (Fin 3)) (v 0) (v 1) (v 2) (v 3)

/-- Any real inner product space is a **supermetric space** (`main.tex` Sections 1.2–1.3, L151,
L171): any four points span an affine subspace of dimension at most `3`, which embeds isometrically
into `EuclideanSpace ℝ (Fin 3)`. -/
theorem isSupermetric_of_innerProductSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsSupermetric E := by
  intro u
  classical
  let s : Set E := {u 1 - u 0, u 2 - u 0, u 3 - u 0}
  let W : Submodule ℝ E := Submodule.span ℝ s
  have hfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (by simp [s])
  have hcard : s.toFinset.card ≤ 3 := by
    have hsub : s.toFinset ⊆ ({u 1 - u 0, u 2 - u 0, u 3 - u 0} : Finset E) := by
      intro x hx
      simpa only [s, Set.mem_toFinset, Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton] using hx
    refine le_trans (Finset.card_le_card hsub) ?_
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
  have hle : Module.finrank ℝ W ≤ 3 := le_trans (finrank_span_le_card s) hcard
  let b := stdOrthonormalBasis ℝ W
  have hmem : ∀ i : Fin 4, u i - u 0 ∈ W := by
    intro i
    fin_cases i
    · simp [W]
    · exact Submodule.subset_span (by simp [s])
    · exact Submodule.subset_span (by simp [s])
    · exact Submodule.subset_span (by simp [s])
  let embed : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 (fun k : Fin 3 ↦
      if hk : k.1 < Module.finrank ℝ W then x ⟨k.1, hk⟩ else 0)
  have hembed_dist : ∀ x y, dist (embed x) (embed y) = dist x y := by
    intro x y
    have hsq : dist (embed x) (embed y) ^ 2 = dist x y ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
      let ι : Fin (Module.finrank ℝ W) ↪ Fin 3 :=
        ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hle⟩,
          fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub : Finset.univ.map ι ⊆ (Finset.univ : Finset (Fin 3)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change dist (if hk : i.1 < Module.finrank ℝ W then x ⟨i.1, hk⟩ else 0)
          (if hk : i.1 < Module.finrank ℝ W then y ⟨i.1, hk⟩ else 0) ^ 2 = dist (x i) (y i) ^ 2
        simp [i.2]
      · intro k _ hk
        have hnot : ¬ k.1 < Module.finrank ℝ W := by
          intro hlt
          apply hk
          rw [Finset.mem_map]
          exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [embed, hnot]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  refine ⟨fun i ↦ embed (b.repr ⟨u i - u 0, hmem i⟩), fun i j ↦ ?_⟩
  rw [hembed_dist, b.repr.dist_map]
  change dist (u i) (u j) = dist (u i - u 0) (u j - u 0)
  rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]

/-- Any pseudometric space admitting an isometry into a real inner product (or Hilbert) space is
supermetric (`main.tex` Section 1.2, L151). -/
theorem isSupermetric_of_isometry_innerProductSpace {U E : Type*} [PseudoMetricSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : U → E} (hf : Isometry f) :
    IsSupermetric U :=
  (isSupermetric_of_innerProductSpace E).of_isometry hf

/-- Any pseudometric space admitting an isometry into a real inner product (or Hilbert) space is
Ptolemaic (`main.tex` Section 1.2, L156). -/
theorem isPtolemaic_of_isometry_innerProductSpace {U E : Type*} [PseudoMetricSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : U → E} (hf : Isometry f) :
    IsPtolemaic U :=
  (isSupermetric_of_isometry_innerProductSpace hf).isPtolemaic

/-- Quadratic-form / Mahalanobis pullback pseudometric induced by a map `f : U → E` into a real
inner product space is supermetric (`main.tex` Section 1.2, L156). -/
theorem isSupermetric_induced_innerProductSpace {U E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : U → E) :
    @IsSupermetric U (PseudoMetricSpace.induced f inferInstance) := by
  let _ : PseudoMetricSpace U := PseudoMetricSpace.induced f inferInstance
  exact isSupermetric_of_isometry_innerProductSpace (f := f) (fun _ _ ↦ rfl)

/-! ### 3. Strictness of Supermetric ⊂ Ptolemaic via the Four-Point Tripod -/

/-- The four-point star graph (tripod `K_{1,3}`): one center vertex at distance `1` from three
leaves that are pairwise at distance `2`. -/
inductive Tripod4 : Type
  /-- The central vertex of the star `K_{1,3}`. -/
  | center
  /-- First leaf vertex. -/
  | a
  /-- Second leaf vertex. -/
  | b
  /-- Third leaf vertex. -/
  | c
  deriving DecidableEq

/-- Shortest-path graph distance on `Tripod4`: `0` on the diagonal, `1` between the center and
any leaf, and `2` between distinct leaves. -/
def tripodDist (x y : Tripod4) : ℝ :=
  if x = y then 0 else if x = .center ∨ y = .center then 1 else 2

private lemma tripodDist_nonneg (x y : Tripod4) : 0 ≤ tripodDist x y := by
  cases x <;> cases y <;> simp [tripodDist]

private lemma tripodDist_comm (x y : Tripod4) : tripodDist x y = tripodDist y x := by
  cases x <;> cases y <;> simp [tripodDist]

private lemma tripodDist_self (x : Tripod4) : tripodDist x x = 0 := by
  simp [tripodDist]

/-- Metric space instance on the four-point star `Tripod4`. -/
instance instMetricSpaceTripod4 : MetricSpace Tripod4 where
  dist := tripodDist
  dist_self x := by simp [tripodDist]
  dist_comm x y := by cases x <;> cases y <;> simp [tripodDist]
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> norm_num [tripodDist]
  eq_of_dist_eq_zero {x y} h := by cases x <;> cases y <;> simp [tripodDist] at h ⊢

/-- Explicit distance formula on `Tripod4`. -/
theorem dist_tripod4 (x y : Tripod4) : dist x y = tripodDist x y := rfl

/-- Evaluation of `tripodDist` in closed conditional form. -/
theorem dist_tripod4_eq_ite (x y : Tripod4) :
    dist x y = if x = y then 0 else if x = .center ∨ y = .center then 1 else 2 := by
  rfl

/-- `Tripod4` is a Ptolemaic metric space. -/
theorem isPtolemaic_tripod4 : IsPtolemaic Tripod4 := by
  intro u₀ u₁ u₂ u₃
  simp only [dist_tripod4]
  by_cases h02 : u₀ = u₂
  · subst h02; rw [tripodDist_self, zero_mul]
    exact add_nonneg (mul_nonneg (tripodDist_nonneg _ _) (tripodDist_nonneg _ _))
      (mul_nonneg (tripodDist_nonneg _ _) (tripodDist_nonneg _ _))
  by_cases h13 : u₁ = u₃
  · subst h13; rw [tripodDist_self, mul_zero]
    exact add_nonneg (mul_nonneg (tripodDist_nonneg _ _) (tripodDist_nonneg _ _))
      (mul_nonneg (tripodDist_nonneg _ _) (tripodDist_nonneg _ _))
  by_cases h01 : u₀ = u₁
  · subst h01
    rw [tripodDist_self, zero_mul, zero_add, tripodDist_comm u₃ u₀]
  by_cases h03 : u₀ = u₃
  · subst h03
    rw [tripodDist_self, mul_zero, add_zero, tripodDist_comm u₁ u₀, tripodDist_comm u₂ u₀,
      mul_comm]
  by_cases h12 : u₁ = u₂
  · subst h12
    rw [tripodDist_self, zero_mul, add_zero]
  by_cases h23 : u₂ = u₃
  · subst h23
    rw [tripodDist_self, mul_zero, zero_add, tripodDist_comm u₂ u₀, mul_comm]
  -- Now all four vertices are pairwise distinct, so every opposite product equals `1 * 2 = 2`.
  have hprod : ∀ x y z w : Tripod4, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      tripodDist x z * tripodDist y w = 2 := by
    intro x y z w hxy hxz hxw hyz hyw hzw
    cases x <;> cases y <;> cases z <;> cases w <;>
      first | exact False.elim (hxy rfl) | exact False.elim (hxz rfl) |
        exact False.elim (hxw rfl) | exact False.elim (hyz rfl) |
        exact False.elim (hyw rfl) | exact False.elim (hzw rfl) |
        norm_num [tripodDist]
  have hL := hprod u₀ u₁ u₂ u₃ h01 h02 h03 h12 h13 h23
  have hR1 := hprod u₀ u₂ u₁ u₃ h02 h01 h03 (Ne.symm h12) h23 h13
  have hR2 := hprod u₁ u₀ u₂ u₃ (Ne.symm h01) h12 h13 h02 h03 h23
  rw [tripodDist_comm u₃ u₀]
  linarith

/-- `Tripod4` does **not** satisfy the four-point property (it cannot embed isometrically into
`EuclideanSpace ℝ (Fin 3)`). -/
theorem not_isSupermetric_tripod4 : ¬ IsSupermetric Tripod4 := by
  intro hsup
  obtain ⟨v, hv⟩ := hsup ![.center, .a, .b, .c]
  let x : EuclideanSpace ℝ (Fin 3) := v 1 - v 0
  let y : EuclideanSpace ℝ (Fin 3) := v 2 - v 0
  let z : EuclideanSpace ℝ (Fin 3) := v 3 - v 0
  have hx : ‖x‖ = 1 := by
    have h := hv 1 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_tripod4, tripodDist,
      reduceCtorEq, or_true, ↓reduceIte] at h
    simpa [x, dist_eq_norm] using h.symm
  have hy : ‖y‖ = 1 := by
    have h := hv 2 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val, dist_tripod4, tripodDist,
      reduceCtorEq, or_true, ↓reduceIte] at h
    simpa [y, dist_eq_norm] using h.symm
  have hz : ‖z‖ = 1 := by
    have h := hv 3 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val, dist_tripod4, tripodDist,
      reduceCtorEq, or_true, ↓reduceIte] at h
    simpa [z, dist_eq_norm] using h.symm
  have hxy : ‖x - y‖ = 2 := by
    have h := hv 1 2
    simp only [Matrix.cons_val_one, Matrix.cons_val, dist_tripod4, tripodDist,
      reduceCtorEq, or_self, ↓reduceIte] at h
    have heq : x - y = v 1 - v 2 := by simp [x, y]
    rw [heq, ← dist_eq_norm]; exact h.symm
  have hxz : ‖x - z‖ = 2 := by
    have h := hv 1 3
    simp only [Matrix.cons_val_one, Matrix.cons_val, dist_tripod4, tripodDist,
      reduceCtorEq, or_self, ↓reduceIte] at h
    have heq : x - z = v 1 - v 3 := by simp [x, z]
    rw [heq, ← dist_eq_norm]; exact h.symm
  have hyz : ‖y - z‖ = 2 := by
    have h := hv 2 3
    simp only [Matrix.cons_val, dist_tripod4, tripodDist,
      reduceCtorEq, or_self, ↓reduceIte] at h
    have heq : y - z = v 2 - v 3 := by simp [y, z]
    rw [heq, ← dist_eq_norm]; exact h.symm
  have hpar_xy := parallelogram_law_with_norm ℝ x y
  have hpar_xz := parallelogram_law_with_norm ℝ x z
  have hxy0 : ‖x + y‖ = 0 := by
    have hsq : ‖x + y‖ ^ 2 = 0 := by nlinarith [norm_nonneg (x + y)]
    exact sq_eq_zero_iff.mp hsq
  have hxz0 : ‖x + z‖ = 0 := by
    have hsq : ‖x + z‖ ^ 2 = 0 := by nlinarith [norm_nonneg (x + z)]
    exact sq_eq_zero_iff.mp hsq
  have hy_eq : y = -x := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp hxy0)
  have hz_eq : z = -x := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp hxz0)
  rw [hy_eq, hz_eq, sub_self, norm_zero] at hyz
  norm_num at hyz

/-- **Strict separation of Ptolemaic and supermetric spaces** (`main.tex` Section 1.3, L173:
"The four-point property thus implies the Ptolemaic property, but not vice-versa"). -/
theorem exists_isPtolemaic_not_isSupermetric :
    ∃ (U : Type) (_ : MetricSpace U), IsPtolemaic U ∧ ¬ IsSupermetric U :=
  ⟨Tripod4, instMetricSpaceTripod4, isPtolemaic_tripod4, not_isSupermetric_tripod4⟩

/-! ### 4. Hadamard and CAT(0) Spaces Are Ptolemaic -/

/-- Algebraic core of the Foertsch–Lytchak–Schroeder / Buckley–Falk–Wraith theorem:
any pseudometric space admitting geodesic points satisfying the CAT(0) squared-distance
comparison inequality is Ptolemaic. -/
private lemma isPtolemaic_of_cat0_point {U : Type*} [PseudoMetricSpace U]
    (hcat : ∀ (x y : U) (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∃ m : U, ∀ z : U,
        dist z m ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    IsPtolemaic U := by
  intro a b c d
  set A := dist a b
  set B := dist b c
  set C := dist c d
  set D := dist d a
  set E := dist a c
  set F := dist b d
  have hA0 : 0 ≤ A := dist_nonneg
  have hB0 : 0 ≤ B := dist_nonneg
  have hC0 : 0 ≤ C := dist_nonneg
  have hD0 : 0 ≤ D := dist_nonneg
  have hE0 : 0 ≤ E := dist_nonneg
  have hF0 : 0 ≤ F := dist_nonneg
  -- Degenerate cases reduce directly to the triangle inequality.
  by_cases hE : E = 0
  · rw [hE, zero_mul]; positivity
  by_cases hA : A = 0
  · have h4 : E ≤ B := by
      have h := dist_triangle a b c
      rw [show dist a b = A from rfl, hA, zero_add] at h
      exact h
    have h5 : F ≤ D := by
      have h := dist_triangle b a d
      rw [dist_comm b a, dist_comm a d, show dist a b = A from rfl, hA, zero_add] at h
      exact h
    rw [hA, zero_mul, zero_add]
    exact mul_le_mul h4 h5 hF0 hB0
  by_cases hB : B = 0
  · have h4 : E ≤ A := by
      have h := dist_triangle a b c
      rw [show dist b c = B from rfl, hB, add_zero] at h
      exact h
    have h5 : F ≤ C := by
      have h := dist_triangle b c d
      rw [show dist b c = B from rfl, hB, zero_add] at h
      exact h
    rw [hB, zero_mul, add_zero]
    exact mul_le_mul h4 h5 hF0 hA0
  by_cases hC : C = 0
  · have h4 : E ≤ D := by
      have h := dist_triangle a d c
      rw [dist_comm a d, dist_comm d c, show dist c d = C from rfl, hC, add_zero] at h
      exact h
    have h5 : F ≤ B := by
      have h := dist_triangle b c d
      rw [show dist c d = C from rfl, hC, add_zero] at h
      exact h
    rw [hC, mul_zero, zero_add, mul_comm B D]
    exact mul_le_mul h4 h5 hF0 hD0
  by_cases hD : D = 0
  · have h4 : E ≤ C := by
      have h := dist_triangle a d c
      rw [dist_comm a d, dist_comm d c, show dist d a = D from rfl, hD, zero_add] at h
      exact h
    have h5 : F ≤ A := by
      have h := dist_triangle b a d
      rw [dist_comm b a, dist_comm a d, show dist d a = D from rfl, hD, add_zero] at h
      exact h
    rw [hD, mul_zero, add_zero, mul_comm A C]
    exact mul_le_mul h4 h5 hF0 hC0
  -- Strictly positive edge lengths: choose `t = A * D / (A * D + B * C)`.
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC)
  have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hD)
  set Q := A * D + B * C
  set P := A * C + B * D
  have hQpos : 0 < Q := by positivity
  set t := A * D / Q
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one hQpos]; linarith [mul_pos hBpos hCpos]
  have h1mt : 1 - t = B * C / Q := by
    dsimp [t, Q]; field_simp; ring
  obtain ⟨m, hm⟩ := hcat a c t ht0 ht1
  set rb := dist b m
  set rd := dist d m
  have hcat_b : rb ^ 2 ≤ (1 - t) * A ^ 2 + t * B ^ 2 - t * (1 - t) * E ^ 2 := by
    simpa [rb, A, B, E, dist_comm b a] using hm b
  have hcat_d : rd ^ 2 ≤ (1 - t) * D ^ 2 + t * C ^ 2 - t * (1 - t) * E ^ 2 := by
    simpa [rd, D, C, E, dist_comm d c] using hm d
  have hQb : Q ^ 2 * rb ^ 2 ≤ A * B * (Q * P - C * D * E ^ 2) := by
    have hmul : Q ^ 2 * rb ^ 2 ≤
        Q ^ 2 * ((1 - t) * A ^ 2 + t * B ^ 2 - t * (1 - t) * E ^ 2) :=
      mul_le_mul_of_nonneg_left hcat_b (sq_nonneg Q)
    have hid : Q ^ 2 * ((1 - t) * A ^ 2 + t * B ^ 2 - t * (1 - t) * E ^ 2) =
        A * B * (Q * P - C * D * E ^ 2) := by
      rw [h1mt]; dsimp [t, P, Q]; field_simp
    linarith
  have hQd : Q ^ 2 * rd ^ 2 ≤ C * D * (Q * P - A * B * E ^ 2) := by
    have hmul : Q ^ 2 * rd ^ 2 ≤
        Q ^ 2 * ((1 - t) * D ^ 2 + t * C ^ 2 - t * (1 - t) * E ^ 2) :=
      mul_le_mul_of_nonneg_left hcat_d (sq_nonneg Q)
    have hid : Q ^ 2 * ((1 - t) * D ^ 2 + t * C ^ 2 - t * (1 - t) * E ^ 2) =
        C * D * (Q * P - A * B * E ^ 2) := by
      rw [h1mt]; dsimp [t, P, Q]; field_simp; ring
    linarith
  have hABpos : 0 < A * B := mul_pos hApos hBpos
  have hCDpos : 0 < C * D := mul_pos hCpos hDpos
  -- Eliminate square roots via `(A * B * E - Q * rb)^2 ≥ 0` and `(C * D * E - Q * rd)^2 ≥ 0`.
  have h1 : 2 * Q * E * rb ≤ A * B * E ^ 2 + (Q * P - C * D * E ^ 2) := by
    have hsq : 0 ≤ (A * B * E - Q * rb) ^ 2 := sq_nonneg _
    have hexp : (A * B * E - Q * rb) ^ 2 =
        (A * B) ^ 2 * E ^ 2 - 2 * (A * B) * (Q * E * rb) + Q ^ 2 * rb ^ 2 := by ring
    have hcomb : (A * B) * (2 * Q * E * rb) ≤
        (A * B) * (A * B * E ^ 2 + (Q * P - C * D * E ^ 2)) := by
      have hrhs : (A * B) * (A * B * E ^ 2 + (Q * P - C * D * E ^ 2)) =
          (A * B) ^ 2 * E ^ 2 + A * B * (Q * P - C * D * E ^ 2) := by ring
      linarith [hsq, hexp, hQb, hrhs]
    exact le_of_mul_le_mul_left hcomb hABpos
  have h2 : 2 * Q * E * rd ≤ C * D * E ^ 2 + (Q * P - A * B * E ^ 2) := by
    have hsq : 0 ≤ (C * D * E - Q * rd) ^ 2 := sq_nonneg _
    have hexp : (C * D * E - Q * rd) ^ 2 =
        (C * D) ^ 2 * E ^ 2 - 2 * (C * D) * (Q * E * rd) + Q ^ 2 * rd ^ 2 := by ring
    have hcomb : (C * D) * (2 * Q * E * rd) ≤
        (C * D) * (C * D * E ^ 2 + (Q * P - A * B * E ^ 2)) := by
      have hrhs : (C * D) * (C * D * E ^ 2 + (Q * P - A * B * E ^ 2)) =
          (C * D) ^ 2 * E ^ 2 + C * D * (Q * P - A * B * E ^ 2) := by ring
      linarith [hsq, hexp, hQd, hrhs]
    exact le_of_mul_le_mul_left hcomb hCDpos
  have hsum : E * (rb + rd) ≤ P := by
    have h2Q : (2 * Q) * (E * (rb + rd)) ≤ (2 * Q) * P := by linarith
    exact le_of_mul_le_mul_left h2Q (by positivity)
  have htri : F ≤ rb + rd := by
    have h := dist_triangle b m d
    rw [dist_comm m d] at h
    exact h
  exact le_trans (mul_le_mul_of_nonneg_left htri hE0) hsum

/-- **Every Hadamard space (`Cslib.CompleteCAT0Space`) is Ptolemaic** (`main.tex` Section 1.2,
L153). -/
theorem isPtolemaic_of_completeCAT0Space (U : Type*) [MetricSpace U]
    [Cslib.CompleteCAT0Space U] : IsPtolemaic U := by
  refine isPtolemaic_of_cat0_point fun x y t ht0 ht1 ↦ ?_
  obtain ⟨m, hm⟩ := Cslib.CAT0.exists_isPointAt x y ht0 ht1
  refine ⟨m, fun z ↦ ?_⟩
  have h := hm z
  linarith

/-- **Every CAT(0) geodesic space (`TauCeti.IsCATZeroSpace`) is Ptolemaic** (`main.tex` Section
1.2, L153). -/
theorem isPtolemaic_of_isCATZeroSpace (U : Type*) [PseudoMetricSpace U]
    [TauCeti.IsCATZeroSpace U] : IsPtolemaic U := by
  refine isPtolemaic_of_cat0_point fun x y t ht0 ht1 ↦ ?_
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  exact ⟨γ t, fun z ↦ hγ.dist_sq_le z ⟨ht0, ht1⟩⟩

/-! ### 5. Blumenthal's Theorem: Square-Root Metrics Are Supermetric and Ptolemaic -/

/-- Pattern `(+, +, +, -)` of Blumenthal's four-point negative-type inequality. -/
private lemma four_point_negType_three_one {U : Type*} [PseudoMetricSpace U]
    (u : Fin 4 → U) {c₁ c₂ c₃ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) :
    0 ≤ c₁ ^ 2 * dist (u 0) (u 1) + c₂ ^ 2 * dist (u 0) (u 2) + c₃ ^ 2 * dist (u 0) (u 3) +
      c₁ * c₂ * (dist (u 0) (u 1) + dist (u 0) (u 2) - dist (u 1) (u 2)) +
      c₁ * c₃ * (dist (u 0) (u 1) + dist (u 0) (u 3) - dist (u 1) (u 3)) +
      c₂ * c₃ * (dist (u 0) (u 2) + dist (u 0) (u 3) - dist (u 2) (u 3)) := by
  have h12 : 0 ≤ dist (u 0) (u 1) + dist (u 0) (u 2) - dist (u 1) (u 2) := by
    have := dist_triangle (u 1) (u 0) (u 2); rw [dist_comm (u 1) (u 0)] at this; linarith
  have h13 : 0 ≤ dist (u 0) (u 1) + dist (u 0) (u 3) - dist (u 1) (u 3) := by
    have := dist_triangle (u 1) (u 0) (u 3); rw [dist_comm (u 1) (u 0)] at this; linarith
  have h23 : 0 ≤ dist (u 0) (u 2) + dist (u 0) (u 3) - dist (u 2) (u 3) := by
    have := dist_triangle (u 2) (u 0) (u 3); rw [dist_comm (u 2) (u 0)] at this; linarith
  have hd01 : 0 ≤ dist (u 0) (u 1) := dist_nonneg
  have hd02 : 0 ≤ dist (u 0) (u 2) := dist_nonneg
  have hd03 : 0 ≤ dist (u 0) (u 3) := dist_nonneg
  nlinarith [sq_nonneg c₁, sq_nonneg c₂, sq_nonneg c₃,
    mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3]

/-- Pattern `(+, +, -, -)` of Blumenthal's four-point negative-type inequality. -/
private lemma four_point_negType_two_two {U : Type*} [PseudoMetricSpace U]
    (u₀ u₁ u₂ u₃ : U) {x₀ x₁ y₂ y₃ : ℝ}
    (hx0 : 0 ≤ x₀) (hy3 : 0 ≤ y₃) (hsum : x₀ + x₁ = y₂ + y₃) (hle : x₀ ≤ y₂) :
    0 ≤ -x₀ * x₁ * dist u₀ u₁ + x₀ * y₂ * dist u₀ u₂ + x₀ * y₃ * dist u₀ u₃ +
      x₁ * y₂ * dist u₁ u₂ + x₁ * y₃ * dist u₁ u₃ - y₂ * y₃ * dist u₂ u₃ := by
  set a := x₀
  set b := y₂ - x₀
  set c := y₃
  have ha : 0 ≤ a := hx0
  have hb : 0 ≤ b := sub_nonneg.mpr hle
  have hc : 0 ≤ c := hy3
  have hx1_eq : x₁ = b + c := by linarith
  have hy2_eq : y₂ = a + b := by linarith
  have htri1 : 0 ≤ dist u₀ u₂ + dist u₁ u₂ - dist u₀ u₁ := by
    have := dist_triangle u₀ u₂ u₁; rw [dist_comm u₂ u₁] at this; linarith
  have htri2 : 0 ≤ dist u₁ u₂ + dist u₁ u₃ - dist u₂ u₃ := by
    have := dist_triangle u₂ u₁ u₃; rw [dist_comm u₂ u₁] at this; linarith
  have hd12 : 0 ≤ dist u₁ u₂ := dist_nonneg
  have hd02 : 0 ≤ dist u₀ u₂ := dist_nonneg
  have hd13 : 0 ≤ dist u₁ u₃ := dist_nonneg
  set M := dist u₀ u₁ + dist u₂ u₃ - dist u₀ u₃ - dist u₁ u₂
  have hident :
      -x₀ * x₁ * dist u₀ u₁ + x₀ * y₂ * dist u₀ u₂ + x₀ * y₃ * dist u₀ u₃ +
        x₁ * y₂ * dist u₁ u₂ + x₁ * y₃ * dist u₁ u₃ - y₂ * y₃ * dist u₂ u₃ =
      (a ^ 2 * dist u₀ u₂ + c ^ 2 * dist u₁ u₃ - M * a * c) +
        b ^ 2 * dist u₁ u₂ + a * b * (dist u₀ u₂ + dist u₁ u₂ - dist u₀ u₁) +
        b * c * (dist u₁ u₂ + dist u₁ u₃ - dist u₂ u₃) := by
    rw [hx1_eq, hy2_eq]; dsimp [a, c, M]; ring
  rw [hident]
  have hquad : 0 ≤ a ^ 2 * dist u₀ u₂ + c ^ 2 * dist u₁ u₃ - M * a * c := by
    by_cases hM : M ≤ 0
    · nlinarith [sq_nonneg a, sq_nonneg c, mul_nonneg ha hc]
    · push Not at hM
      have hM_le_02 : M ≤ 2 * dist u₀ u₂ := by
        have h1 := dist_triangle u₀ u₂ u₁
        have h2 := dist_triangle u₂ u₀ u₃
        rw [dist_comm u₂ u₁] at h1
        rw [dist_comm u₂ u₀] at h2
        dsimp [M]; linarith
      have hM_le_13 : M ≤ 2 * dist u₁ u₃ := by
        have h1 := dist_triangle u₀ u₃ u₁
        have h2 := dist_triangle u₂ u₁ u₃
        rw [dist_comm u₃ u₁] at h1
        rw [dist_comm u₂ u₁] at h2
        dsimp [M]; linarith
      have hd02_pos : 0 < dist u₀ u₂ := by linarith
      have hMsq : M ^ 2 ≤ 4 * dist u₀ u₂ * dist u₁ u₃ := by nlinarith
      have h4 : 0 ≤ 4 * dist u₀ u₂ * (a ^ 2 * dist u₀ u₂ + c ^ 2 * dist u₁ u₃ - M * a * c) := by
        have hfact :
            4 * dist u₀ u₂ * (a ^ 2 * dist u₀ u₂ + c ^ 2 * dist u₁ u₃ - M * a * c) =
              (2 * a * dist u₀ u₂ - M * c) ^ 2 + (4 * dist u₀ u₂ * dist u₁ u₃ - M ^ 2) * c ^ 2 := by
          ring
        rw [hfact]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hMsq) (sq_nonneg c))
      exact nonneg_of_mul_nonneg_right h4 (by positivity)
  nlinarith [sq_nonneg b, mul_nonneg ha hb, mul_nonneg hb hc]

/-- Symmetric form of Blumenthal's four-point negative-type inequality:
for any four points `u₀, u₁, u₂, u₃` in a pseudometric space and any real weights
`c₀ + c₁ + c₂ + c₃ = 0`, we have `0 ≤ -∑_{i<j} c_i c_j d(u_i, u_j)`. -/
private lemma four_point_negType {U : Type*} [PseudoMetricSpace U]
    (u₀ u₁ u₂ u₃ : U) {c₀ c₁ c₂ c₃ : ℝ} (hsum : c₀ + c₁ + c₂ + c₃ = 0) :
    0 ≤ -(c₀ * c₁ * dist u₀ u₁ + c₀ * c₂ * dist u₀ u₂ + c₀ * c₃ * dist u₀ u₃ +
      c₁ * c₂ * dist u₁ u₂ + c₁ * c₃ * dist u₁ u₃ + c₂ * c₃ * dist u₂ u₃) := by
  have h31 : ∀ (v₀ v₁ v₂ v₃ : U) (w₀ w₁ w₂ w₃ : ℝ),
      w₀ + w₁ + w₂ + w₃ = 0 → w₀ ≤ 0 → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ →
      0 ≤ -(w₀ * w₁ * dist v₀ v₁ + w₀ * w₂ * dist v₀ v₂ + w₀ * w₃ * dist v₀ v₃ +
        w₁ * w₂ * dist v₁ v₂ + w₁ * w₃ * dist v₁ v₃ + w₂ * w₃ * dist v₂ v₃) := by
    intro v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ hs _ h1 h2 h3
    have hw0 : w₀ = -(w₁ + w₂ + w₃) := by linarith
    have hcore := four_point_negType_three_one ![v₀, v₁, v₂, v₃] h1 h2 h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcore
    rw [hw0]; linarith
  have h22 : ∀ (v₀ v₁ v₂ v₃ : U) (w₀ w₁ w₂ w₃ : ℝ),
      w₀ + w₁ + w₂ + w₃ = 0 → 0 ≤ w₀ → 0 ≤ w₁ → w₂ ≤ 0 → w₃ ≤ 0 →
      0 ≤ -(w₀ * w₁ * dist v₀ v₁ + w₀ * w₂ * dist v₀ v₂ + w₀ * w₃ * dist v₀ v₃ +
        w₁ * w₂ * dist v₁ v₂ + w₁ * w₃ * dist v₁ v₃ + w₂ * w₃ * dist v₂ v₃) := by
    intro v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ hs h0 h1 h2 h3
    set y₂ := -w₂
    set y₃ := -w₃
    have hy2 : 0 ≤ y₂ := neg_nonneg.mpr h2
    have hy3 : 0 ≤ y₃ := neg_nonneg.mpr h3
    have hxy : w₀ + w₁ = y₂ + y₃ := by dsimp [y₂, y₃]; linarith
    by_cases h02 : w₀ ≤ y₂
    · have h := four_point_negType_two_two v₀ v₁ v₂ v₃ (x₁ := w₁) h0 hy3 hxy h02
      dsimp [y₂, y₃] at h; linarith
    · by_cases h03 : w₀ ≤ y₃
      · have h := four_point_negType_two_two v₀ v₁ v₃ v₂ (x₁ := w₁) h0 hy2 (by linarith) h03
        rw [dist_comm v₃ v₂] at h
        dsimp [y₂, y₃] at h; linarith
      · have h12 : w₁ ≤ y₂ := by linarith
        have h := four_point_negType_two_two v₁ v₀ v₂ v₃ (x₁ := w₀) h1 hy3 (by linarith) h12
        rw [dist_comm v₁ v₀] at h
        dsimp [y₂, y₃] at h; linarith
  rcases le_or_gt 0 c₀ with hc0 | hc0 <;> rcases le_or_gt 0 c₁ with hc1 | hc1 <;>
    rcases le_or_gt 0 c₂ with hc2 | hc2 <;> rcases le_or_gt 0 c₃ with hc3 | hc3
  · have : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := ⟨by linarith, by linarith, by linarith, by linarith⟩
    rcases this with ⟨rfl, rfl, rfl, rfl⟩; norm_num
  · have h := h31 u₃ u₀ u₁ u₂ c₃ c₀ c₁ c₂ (by linarith) hc3.le hc0 hc1 hc2
    rw [dist_comm u₃ u₀, dist_comm u₃ u₁, dist_comm u₃ u₂] at h; linarith
  · have h := h31 u₂ u₀ u₁ u₃ c₂ c₀ c₁ c₃ (by linarith) hc2.le hc0 hc1 hc3
    rw [dist_comm u₂ u₀, dist_comm u₂ u₁] at h; linarith
  · exact h22 u₀ u₁ u₂ u₃ c₀ c₁ c₂ c₃ hsum hc0 hc1 hc2.le hc3.le
  · have h := h31 u₁ u₀ u₂ u₃ c₁ c₀ c₂ c₃ (by linarith) hc1.le hc0 hc2 hc3
    rw [dist_comm u₁ u₀] at h; linarith
  · have h := h22 u₀ u₂ u₁ u₃ c₀ c₂ c₁ c₃ (by linarith) hc0 hc2 hc1.le hc3.le
    rw [dist_comm u₂ u₁] at h; linarith
  · have h := h22 u₀ u₃ u₁ u₂ c₀ c₃ c₁ c₂ (by linarith) hc0 hc3 hc1.le hc2.le
    rw [dist_comm u₃ u₁, dist_comm u₃ u₂] at h; linarith
  · have h := h31 u₀ u₁ u₂ u₃ (-c₀) (-c₁) (-c₂) (-c₃) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    linarith
  · exact h31 u₀ u₁ u₂ u₃ c₀ c₁ c₂ c₃ hsum hc0.le hc1 hc2 hc3
  · have h := h22 u₁ u₂ u₀ u₃ c₁ c₂ c₀ c₃ (by linarith) hc1 hc2 hc0.le hc3.le
    rw [dist_comm u₁ u₀, dist_comm u₂ u₀] at h; linarith
  · have h := h22 u₁ u₃ u₀ u₂ c₁ c₃ c₀ c₂ (by linarith) hc1 hc3 hc0.le hc2.le
    rw [dist_comm u₁ u₀, dist_comm u₃ u₀, dist_comm u₃ u₂] at h; linarith
  · have h := h31 u₁ u₀ u₂ u₃ (-c₁) (-c₀) (-c₂) (-c₃) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    rw [dist_comm u₁ u₀] at h; linarith
  · have h := h22 u₂ u₃ u₀ u₁ c₂ c₃ c₀ c₁ (by linarith) hc2 hc3 hc0.le hc1.le
    rw [dist_comm u₂ u₀, dist_comm u₂ u₁, dist_comm u₃ u₀, dist_comm u₃ u₁] at h; linarith
  · have h := h31 u₂ u₀ u₁ u₃ (-c₂) (-c₀) (-c₁) (-c₃) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    rw [dist_comm u₂ u₀, dist_comm u₂ u₁] at h; linarith
  · have h := h31 u₃ u₀ u₁ u₂ (-c₃) (-c₀) (-c₁) (-c₂) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    rw [dist_comm u₃ u₀, dist_comm u₃ u₁, dist_comm u₃ u₂] at h; linarith
  · linarith

/-- Explicit 3D Cholesky realization: any symmetric positive semidefinite `3 × 3` matrix is the
Gram matrix of three vectors in `EuclideanSpace ℝ (Fin 3)`. -/
private lemma exists_gram_vectors_fin3 (g11 g12 g13 g22 g23 g33 : ℝ)
    (hpsd : ∀ c1 c2 c3 : ℝ,
      0 ≤ c1 ^ 2 * g11 + c2 ^ 2 * g22 + c3 ^ 2 * g33 +
        2 * c1 * c2 * g12 + 2 * c1 * c3 * g13 + 2 * c2 * c3 * g23) :
    ∃ v1 v2 v3 : EuclideanSpace ℝ (Fin 3),
      inner ℝ v1 v1 = g11 ∧ inner ℝ v2 v2 = g22 ∧ inner ℝ v3 v3 = g33 ∧
      inner ℝ v1 v2 = g12 ∧ inner ℝ v1 v3 = g13 ∧ inner ℝ v2 v3 = g23 := by
  have hg11 : 0 ≤ g11 := by simpa using hpsd 1 0 0
  have hg22 : 0 ≤ g22 := by simpa using hpsd 0 1 0
  have hg33 : 0 ≤ g33 := by simpa using hpsd 0 0 1
  let a11 : ℝ := Real.sqrt g11
  have ha11_sq : a11 ^ 2 = g11 := Real.sq_sqrt hg11
  have hg11_zero : g11 = 0 → g12 = 0 ∧ g13 = 0 := by
    intro h0
    constructor
    · by_contra hne
      have h := hpsd (-g22 / g12 - 1 / g12) 1 0
      rw [h0] at h
      have hlin : 2 * (-g22 / g12 - 1 / g12) * 1 * g12 = -2 * g22 - 2 := by field_simp
      nlinarith
    · by_contra hne
      have h := hpsd (-g33 / g13 - 1 / g13) 0 1
      rw [h0] at h
      have hlin : 2 * (-g33 / g13 - 1 / g13) * 1 * g13 = -2 * g33 - 2 := by field_simp
      nlinarith
  let a21 : ℝ := if g11 = 0 then 0 else g12 / a11
  let a31 : ℝ := if g11 = 0 then 0 else g13 / a11
  have ha11_21 : a11 * a21 = g12 := by
    by_cases h0 : g11 = 0
    · simp [a21, h0, (hg11_zero h0).1]
    · have ha11_ne : a11 ≠ 0 := by
        intro h; apply h0; rw [← ha11_sq, h]; norm_num
      simp only [a21, h0, ↓reduceIte]
      exact mul_div_cancel₀ g12 ha11_ne
  have ha11_31 : a11 * a31 = g13 := by
    by_cases h0 : g11 = 0
    · simp [a31, h0, (hg11_zero h0).2]
    · have ha11_ne : a11 ≠ 0 := by
        intro h; apply h0; rw [← ha11_sq, h]; norm_num
      simp only [a31, h0, ↓reduceIte]
      exact mul_div_cancel₀ g13 ha11_ne
  have hg22_ge : a21 ^ 2 ≤ g22 := by
    by_cases h0 : g11 = 0
    · simp [a21, h0, hg22]
    · have hg11_pos : 0 < g11 := lt_of_le_of_ne hg11 (Ne.symm h0)
      have h := hpsd (-g12) g11 0
      have hdet : g12 ^ 2 ≤ g11 * g22 := by nlinarith
      simp only [a21, h0, ↓reduceIte]
      rw [div_pow, ha11_sq, div_le_iff₀ hg11_pos]
      linarith
  let a22 : ℝ := Real.sqrt (g22 - a21 ^ 2)
  have ha22_sq : a22 ^ 2 = g22 - a21 ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hg22_ge)
  have ha22_zero : a22 = 0 → g23 - a21 * a31 = 0 := by
    intro h0
    have h22eq : g22 = a21 ^ 2 := by nlinarith
    by_cases hg0 : g11 = 0
    · have ha21_0 : a21 = 0 := by simp [a21, hg0]
      have ha31_0 : a31 = 0 := by simp [a31, hg0]
      have hg22_0 : g22 = 0 := by rw [h22eq, ha21_0]; norm_num
      rw [ha21_0, ha31_0, mul_zero, sub_zero]
      by_contra hne
      have h := hpsd 0 (-g33 / g23 - 1 / g23) 1
      rw [hg22_0] at h
      have hlin : 2 * (-g33 / g23 - 1 / g23) * 1 * g23 = -2 * g33 - 2 := by field_simp
      nlinarith
    · have ha11_ne : a11 ≠ 0 := by
        intro h; apply hg0; rw [← ha11_sq, h]; norm_num
      by_contra hne
      set δ := g23 - a21 * a31
      set s := -g33 / δ - 1 / δ
      have h := hpsd (-s * a21 / a11) s 1
      have hquad_zero :
          (-s * a21 / a11) ^ 2 * g11 + s ^ 2 * g22 + 2 * (-s * a21 / a11) * s * g12 = 0 := by
        rw [← ha11_sq, ← ha11_21, h22eq]
        field_simp [ha11_ne]
        ring
      have hlin : 2 * (-s * a21 / a11) * 1 * g13 + 2 * s * 1 * g23 = 2 * s * δ := by
        rw [← ha11_31]
        dsimp [δ]
        field_simp [ha11_ne]
        ring
      have hsδ : 2 * s * δ = -2 * g33 - 2 := by
        dsimp [s]; field_simp [hne]
      nlinarith
  let a32 : ℝ := if a22 = 0 then 0 else (g23 - a21 * a31) / a22
  have ha22_32 : a21 * a31 + a22 * a32 = g23 := by
    by_cases h0 : a22 = 0
    · simp only [a32, h0, ↓reduceIte, mul_zero, add_zero]
      linarith [ha22_zero h0]
    · simp only [a32, h0, ↓reduceIte]
      rw [mul_div_cancel₀ _ h0]; ring
  have hg33_ge : a31 ^ 2 + a32 ^ 2 ≤ g33 := by
    by_cases h2 : a22 = 0
    · have ha32_0 : a32 = 0 := by simp [a32, h2]
      rw [ha32_0, zero_pow two_ne_zero, add_zero]
      by_cases h1 : g11 = 0
      · simp [a31, h1, hg33]
      · have ha11_ne : a11 ≠ 0 := by
          intro h; apply h1; rw [← ha11_sq, h]; norm_num
        have h := hpsd (-a31 / a11) 0 1
        have heq : (-a31 / a11) ^ 2 * g11 + 2 * (-a31 / a11) * 1 * g13 = -a31 ^ 2 := by
          rw [← ha11_sq, ← ha11_31]; field_simp [ha11_ne]; ring
        linarith
    · by_cases h1 : g11 = 0
      · have ha21_0 : a21 = 0 := by simp [a21, h1]
        have ha31_0 : a31 = 0 := by simp [a31, h1]
        have hg22_eq : g22 = a22 ^ 2 := by rw [ha21_0] at ha22_sq; linarith
        have hg23_eq : g23 = a22 * a32 := by rw [ha21_0] at ha22_32; linarith
        have h := hpsd 0 (-a32 / a22) 1
        have heq : (-a32 / a22) ^ 2 * g22 + 2 * (-a32 / a22) * 1 * g23 = -a32 ^ 2 := by
          rw [hg22_eq, hg23_eq]; field_simp [h2]; ring
        rw [ha31_0]; linarith
      · have ha11_ne : a11 ≠ 0 := by
          intro h; apply h1; rw [← ha11_sq, h]; norm_num
        set c2 := -a32 / a22
        set c1 := -(a31 + c2 * a21) / a11
        have h := hpsd c1 c2 1
        have heq :
            c1 ^ 2 * g11 + c2 ^ 2 * g22 + 2 * c1 * c2 * g12 +
              2 * c1 * 1 * g13 + 2 * c2 * 1 * g23 = -(a31 ^ 2 + a32 ^ 2) := by
          have hg22_eq : g22 = a21 ^ 2 + a22 ^ 2 := by linarith
          rw [← ha11_sq, ← ha11_21, ← ha11_31, hg22_eq, ← ha22_32]
          dsimp [c1, c2]
          field_simp [ha11_ne, h2]
          ring
        linarith
  let a33 : ℝ := Real.sqrt (g33 - (a31 ^ 2 + a32 ^ 2))
  have ha33_sq : a33 ^ 2 = g33 - (a31 ^ 2 + a32 ^ 2) := Real.sq_sqrt (sub_nonneg.mpr hg33_ge)
  let v1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a11, 0, 0]
  let v2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a21, a22, 0]
  let v3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a31, a32, a33]
  refine ⟨v1, v2, v3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [PiLp.inner_apply, Fin.sum_univ_three] <;>
    simp only [v1, v2, v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial] <;>
    linarith [ha11_sq, ha22_sq, ha33_sq, ha11_21, ha11_31, ha22_32]

/-- **Blumenthal's theorem for square-root metrics** (`main.tex` Section 1.2, L156):
for any pseudometric space `U`, the square-root metric `Metric.Snowflaking U (1 / 2) ...`
(where `dist' x y = (dist x y) ^ (1 / 2) = √(dist x y)`) is a supermetric (four-point) space. -/
theorem isSupermetric_snowflaking_half (U : Type*) [PseudoMetricSpace U]
    (h₀ : (0 : ℝ) < 1 / 2 := by norm_num) (h₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num) :
    IsSupermetric (Metric.Snowflaking U (1 / 2 : ℝ) h₀ h₁) := by
  intro u
  let x : Fin 4 → U := fun i ↦ (u i).ofSnowflaking
  let g11 := dist (x 0) (x 1)
  let g22 := dist (x 0) (x 2)
  let g33 := dist (x 0) (x 3)
  let g12 := (dist (x 0) (x 1) + dist (x 0) (x 2) - dist (x 1) (x 2)) / 2
  let g13 := (dist (x 0) (x 1) + dist (x 0) (x 3) - dist (x 1) (x 3)) / 2
  let g23 := (dist (x 0) (x 2) + dist (x 0) (x 3) - dist (x 2) (x 3)) / 2
  have hpsd : ∀ c1 c2 c3 : ℝ,
      0 ≤ c1 ^ 2 * g11 + c2 ^ 2 * g22 + c3 ^ 2 * g33 +
        2 * c1 * c2 * g12 + 2 * c1 * c3 * g13 + 2 * c2 * c3 * g23 := by
    intro c1 c2 c3
    have hnt := four_point_negType (x 0) (x 1) (x 2) (x 3)
      (c₀ := -(c1 + c2 + c3)) (c₁ := c1) (c₂ := c2) (c₃ := c3) (by ring)
    dsimp [g11, g22, g33, g12, g13, g23]
    linarith
  obtain ⟨v1, v2, v3, hv11, hv22, hv33, hv12, hv13, hv23⟩ :=
    exists_gram_vectors_fin3 g11 g12 g13 g22 g23 g33 hpsd
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![0, v1, v2, v3]
  have hdist_sq : ∀ i j : Fin 4, dist (u i) (u j) ^ 2 = dist (x i) (x j) := by
    intro i j
    have hpow : dist (u i) (u j) = dist (x i) (x j) ^ ((1 : ℝ) / 2) := by
      have hi : u i = Metric.Snowflaking.toSnowflaking (x i) :=
        (Metric.Snowflaking.toSnowflaking_ofSnowflaking (u i)).symm
      have hj : u j = Metric.Snowflaking.toSnowflaking (x j) :=
        (Metric.Snowflaking.toSnowflaking_ofSnowflaking (u j)).symm
      rw [hi, hj, Metric.Snowflaking.dist_toSnowflaking_toSnowflaking]
    rw [hpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt dist_nonneg]
  have hv_sq : ∀ i j : Fin 4, dist (v i) (v j) ^ 2 = dist (x i) (x j) := by
    have hpair : ∀ a b : EuclideanSpace ℝ (Fin 3),
        dist a b ^ 2 = inner ℝ a a - 2 * inner ℝ a b + inner ℝ b b := by
      intro a b
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hv21 : inner ℝ v2 v1 = g12 := by rw [real_inner_comm]; exact hv12
    have hv31 : inner ℝ v3 v1 = g13 := by rw [real_inner_comm]; exact hv13
    have hv32 : inner ℝ v3 v2 = g23 := by rw [real_inner_comm]; exact hv23
    have h00 : inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := inner_zero_left _
    have h01 : inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) v1 = 0 := inner_zero_left _
    have h02 : inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) v2 = 0 := inner_zero_left _
    have h03 : inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) v3 = 0 := inner_zero_left _
    have h10 : inner ℝ v1 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := inner_zero_right _
    have h20 : inner ℝ v2 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := inner_zero_right _
    have h30 : inner ℝ v3 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := inner_zero_right _
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp [v] <;>
      rw [hpair] <;>
      dsimp [g11, g22, g33, g12, g13, g23] at hv11 hv22 hv33 hv12 hv13 hv23 hv21 hv31 hv32 <;>
      linarith [hv11, hv22, hv33, hv12, hv13, hv23, hv21, hv31, hv32,
        h00, h01, h02, h03, h10, h20, h30,
        dist_self (x 0), dist_self (x 1), dist_self (x 2), dist_self (x 3),
        dist_comm (x 0) (x 1), dist_comm (x 0) (x 2), dist_comm (x 0) (x 3),
        dist_comm (x 1) (x 2), dist_comm (x 1) (x 3), dist_comm (x 2) (x 3)]
  refine ⟨v, fun i j ↦ ?_⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [hdist_sq, hv_sq])

/-- The square-root metric `Metric.Snowflaking U (1 / 2) ...` of any pseudometric space is
Ptolemaic (`main.tex` Section 1.2, L156). -/
theorem isPtolemaic_snowflaking_half (U : Type*) [PseudoMetricSpace U]
    (h₀ : (0 : ℝ) < 1 / 2 := by norm_num) (h₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num) :
    IsPtolemaic (Metric.Snowflaking U (1 / 2 : ℝ) h₀ h₁) :=
  (isSupermetric_snowflaking_half U h₀ h₁).isPtolemaic

end Papers.arxiv_2208_09324

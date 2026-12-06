module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shangyou Zhang, "The nodal basis of
   $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial
   grids", arXiv:2202.05837, https://arxiv.org/abs/2202.05837. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_05837.BarycentricPartition
public import Papers.arxiv_2202_05837.SimplicialGluing
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange

import Papers.arxiv_2202_05837.JetCalculus
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Interval.Set.Infinite

/-!
# Polynomial Determinant Transport, Reference Simplex, and Equivariant Weight Lifting

Univariate polynomial determinant (`Matrix.det`) transport for `Submodule.IsUnisolvent` and
$S_{n+1}$-equivariant barycentric sub-simplex lifting on `stdSimplex` for
`main.tex`.

## Main declarations

* `Papers.arxiv_2202_05837.isUnisolvent_of_matrix_det_ne_zero`,
  `exists_mem_Ioo_isUnisolvent`, `polyDetParam`: polynomial determinant transport of unisolvency.
* `Papers.arxiv_2202_05837.stdSimplexPts`, `stdSimplex`, `simplexPermEquiv`: canonical reference
  unit right simplex and its affine vertex-permutation automorphisms.
* `Papers.arxiv_2202_05837.baryPoint`, `liftFaceWeights`, `liftFaceWeights_perm`:
  barycentric point evaluation and $S_{n+1}$-equivariant sub-simplex weight lifting.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function Metric Set

/-! ### 1. Determinant Transport for `Submodule.IsUnisolvent` -/

section DetTransport

/-- When `Module.finrank ℝ P = Fintype.card ι` and a basis `b` of `P` evaluates under `σ` to an
invertible matrix, `(P, σ)` is unisolvent. -/
theorem isUnisolvent_of_matrix_det_ne_zero {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Submodule ℝ V} [Module.Finite ℝ P] [Fintype ι] [DecidableEq ι]
    (hdim : Module.finrank ℝ P = Fintype.card ι) (b : Module.Basis ι ℝ P)
    (σ : ι → (V →ₗ[ℝ] ℝ)) (hdet : (Matrix.of fun i j ↦ σ i (b j : V)).det ≠ 0) :
    P.IsUnisolvent σ := by
  rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim]
  intro p hp hp0
  let M : Matrix ι ι ℝ := Matrix.of fun i j ↦ σ i (b j : V)
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet)
  have hinj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  let c : ι → ℝ := fun j ↦ b.repr ⟨p, hp⟩ j
  have hc : M.mulVec c = 0 := funext fun i ↦ by
    have hsum : (∑ j : ι, c j • (b j : V)) = p := by
      calc ∑ j : ι, c j • (b j : V) = ((∑ j : ι, c j • b j : P) : V) := by simp
        _ = p := congrArg Subtype.val (b.sum_repr ⟨p, hp⟩)
    calc (M.mulVec c) i = ∑ j : ι, σ i (b j : V) * c j := rfl
      _ = ∑ j : ι, c j * σ i (b j : V) := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = σ i (∑ j : ι, c j • (b j : V)) := by simp [map_sum, map_smul, smul_eq_mul]
      _ = σ i p := by rw [hsum]
      _ = 0 := hp0 i
  have hc0 : c = 0 := hinj (hc.trans M.mulVec_zero.symm)
  have hsub : (⟨p, hp⟩ : P) = 0 := by
    rw [← b.sum_repr ⟨p, hp⟩]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : b.repr ⟨p, hp⟩ j = 0 := congrFun hc0 j
    simp [hj]
  exact congrArg Subtype.val hsub

/-- Conversely, unisolvency of `(P, σ)` implies nonzero evaluation determinant on any basis `b`. -/
theorem matrix_det_ne_zero_of_isUnisolvent {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Submodule ℝ V} [Module.Finite ℝ P] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ P) (σ : ι → (V →ₗ[ℝ] ℝ)) (h : P.IsUnisolvent σ) :
    (Matrix.of fun i j ↦ σ i (b j : V)).det ≠ 0 := by
  let M : Matrix ι ι ℝ := Matrix.of fun i j ↦ σ i (b j : V)
  have hdim : Module.finrank ℝ P = Fintype.card ι := h.finrank_eq
  have hzero := (Submodule.isUnisolvent_iff_forall_eq_zero _ hdim).mp h
  have hinj : Function.Injective M.mulVec := fun c₁ c₂ hc ↦ by
    let c : ι → ℝ := c₁ - c₂
    have hmc : M.mulVec c = 0 := by
      rw [show M.mulVec c = M.mulVecLin (c₁ - c₂) from rfl, map_sub]
      change M.mulVec c₁ - M.mulVec c₂ = 0
      rw [hc, sub_self]
    let p : P := ∑ j : ι, c j • b j
    have hp0 : ∀ i : ι, σ i (p : V) = 0 := fun i ↦ by
      have hi := congrFun hmc i
      change ∑ j : ι, σ i (b j : V) * c j = 0 at hi
      simpa [p, Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, smul_eq_mul, mul_comm]
        using hi
    have hpz' : ∑ j : ι, c j • b j = 0 := Subtype.ext (hzero p.1 p.2 hp0)
    have hc0 : ∀ j : ι, c j = 0 := fun j ↦
      (Fintype.linearIndependent_iff.mp b.linearIndependent) c hpz' j
    ext j; exact sub_eq_zero.mp (hc0 j)
  have hunit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero

/-- If `(P, σ 0)` is unisolvent on `P ≤ Module.polyFunSubmodule E k` and every functional
`σ t i` is either independent of `t` or evaluates at an affine line `(1 - t) • p₀ + t • p₁`,
then `(P, σ t)` is unisolvent for some `t ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem exists_mem_Ioo_isUnisolvent {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {P : Submodule ℝ (E → ℝ)} [Module.Finite ℝ P]
    (hP : P ≤ Module.polyFunSubmodule E k) [Fintype ι]
    (hdim : Module.finrank ℝ P = Fintype.card ι)
    (σ : ℝ → ι → ((E → ℝ) →ₗ[ℝ] ℝ))
    (hσ : ∀ i : ι, (∀ t : ℝ, σ t i = σ 0 i) ∨
      (∃ p₀ p₁ : E, ∀ (t : ℝ) (f : E → ℝ), σ t i f = f ((1 - t) • p₀ + t • p₁)))
    (h0 : P.IsUnisolvent (σ 0)) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, P.IsUnisolvent (σ t) := by
  classical
  let e_b : Fin (Module.finrank ℝ P) ≃ ι :=
    (Fintype.equivFinOfCardEq hdim.symm).symm
  let b : Module.Basis ι ℝ P := (Module.finBasis ℝ P).reindex e_b
  have hpoly : ∀ i j : ι, ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t = σ t i (b j : E → ℝ) := by
    intro i j
    rcases hσ i with hfix | ⟨p₀, p₁, hline⟩
    · refine ⟨Polynomial.C (σ 0 i (b j : E → ℝ)), fun t ↦ by simp [hfix t]⟩
    · obtain ⟨Q, _, hQ, _⟩ := exists_polynomial_line_of_mem_polyFunSubmodule
        (hP (b j).2) p₀ (p₁ - p₀)
      refine ⟨Q, fun t ↦ ?_⟩
      rw [hline t (b j : E → ℝ), ← hQ t,
        show (1 - t) • p₀ + t • p₁ = p₀ + t • (p₁ - p₀) by
          simp only [sub_smul, one_smul, smul_sub]; abel_nf]
  choose entry hentry using hpoly
  let D : Polynomial ℝ := (Matrix.of entry).det
  have hD_eval : ∀ t : ℝ, D.eval t = (Matrix.of fun i j ↦ σ t i (b j : E → ℝ)).det := fun t ↦ by
    change (Polynomial.evalRingHom t) ((Matrix.of entry).det) = _
    rw [RingHom.map_det]; congr 1; ext i j; simp [hentry i j t]
  have hD0 : D ≠ 0 := fun hD ↦ by
    have h0' := hD_eval 0; rw [hD, Polynomial.eval_zero] at h0'
    exact matrix_det_ne_zero_of_isUnisolvent b (σ 0) h0 h0'.symm
  have hinf : (Set.Ioo (0 : ℝ) 1 \ (D.roots.toFinset : Set ℝ)).Nonempty :=
    ((Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).sdiff
      D.roots.toFinset.finite_toSet).nonempty
  obtain ⟨t, ht_Ioo, ht_root⟩ := hinf
  have hDt : D.eval t ≠ 0 := fun ht0 ↦ ht_root <|
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD0).mpr ht0))
  refine ⟨t, ht_Ioo, isUnisolvent_of_matrix_det_ne_zero hdim b (σ t) ?_⟩
  rwa [← hD_eval t]

/-- Canonical `t ∈ Set.Ioo (0 : ℝ) 1` selected by polynomial determinant transport. -/
@[nolint defsWithUnderscore]
noncomputable def polyDetParam {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {P : Submodule ℝ (E → ℝ)} [Module.Finite ℝ P]
    (hP : P ≤ Module.polyFunSubmodule E k) [Fintype ι]
    (hdim : Module.finrank ℝ P = Fintype.card ι) (σ : ℝ → ι → ((E → ℝ) →ₗ[ℝ] ℝ))
    (hσ : ∀ i : ι, (∀ t : ℝ, σ t i = σ 0 i) ∨
      (∃ p₀ p₁ : E, ∀ (t : ℝ) (f : E → ℝ), σ t i f = f ((1 - t) • p₀ + t • p₁)))
    (h0 : P.IsUnisolvent (σ 0)) : ℝ :=
  (exists_mem_Ioo_isUnisolvent hP hdim σ hσ h0).choose

theorem polyDetParam_mem_Ioo {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {P : Submodule ℝ (E → ℝ)} [Module.Finite ℝ P]
    (hP : P ≤ Module.polyFunSubmodule E k) [Fintype ι]
    (hdim : Module.finrank ℝ P = Fintype.card ι) (σ : ℝ → ι → ((E → ℝ) →ₗ[ℝ] ℝ))
    (hσ : ∀ i : ι, (∀ t : ℝ, σ t i = σ 0 i) ∨
      (∃ p₀ p₁ : E, ∀ (t : ℝ) (f : E → ℝ), σ t i f = f ((1 - t) • p₀ + t • p₁)))
    (h0 : P.IsUnisolvent (σ 0)) :
    polyDetParam hP hdim σ hσ h0 ∈ Set.Ioo (0 : ℝ) 1 :=
  (exists_mem_Ioo_isUnisolvent hP hdim σ hσ h0).choose_spec.1

theorem polyDetParam_isUnisolvent {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {P : Submodule ℝ (E → ℝ)} [Module.Finite ℝ P]
    (hP : P ≤ Module.polyFunSubmodule E k) [Fintype ι]
    (hdim : Module.finrank ℝ P = Fintype.card ι) (σ : ℝ → ι → ((E → ℝ) →ₗ[ℝ] ℝ))
    (hσ : ∀ i : ι, (∀ t : ℝ, σ t i = σ 0 i) ∨
      (∃ p₀ p₁ : E, ∀ (t : ℝ) (f : E → ℝ), σ t i f = f ((1 - t) • p₀ + t • p₁)))
    (h0 : P.IsUnisolvent (σ 0)) :
    P.IsUnisolvent (σ (polyDetParam hP hdim σ hσ h0)) :=
  (exists_mem_Ioo_isUnisolvent hP hdim σ hσ h0).choose_spec.2

end DetTransport

/-! ### 2. Reference Simplex, Barycentric Points, and Equivariant Weight Lifting -/

section ReferenceSimplex

/-- Vertices of the standard unit right `n`-simplex in `Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
def stdSimplexPts (n : ℕ) : Fin (n + 1) → (Fin n → ℝ) :=
  Fin.lastCases 0 (fun j ↦ Pi.single j 1)

theorem stdSimplexPts_castSucc (n : ℕ) (j : Fin n) :
    stdSimplexPts n (Fin.castSucc j) = Pi.single j 1 := by
  simp [stdSimplexPts]

theorem stdSimplexPts_last (n : ℕ) : stdSimplexPts n (Fin.last n) = 0 := by
  simp [stdSimplexPts]

theorem stdSimplexPts_independent (n : ℕ) : AffineIndependent ℝ (stdSimplexPts n) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (stdSimplexPts n) (Fin.last n)]
  have heq : (fun i : {x : Fin (n + 1) // x ≠ Fin.last n} ↦
        stdSimplexPts n i -ᵥ stdSimplexPts n (Fin.last n)) =
      (fun j : Fin n ↦ Pi.single j (1 : ℝ)) ∘ (finSuccAboveEquiv (Fin.last n)).symm := by
    ext ⟨x, hx⟩ j
    have hsucc : Fin.castSucc ((finSuccAboveEquiv (Fin.last n)).symm ⟨x, hx⟩) = x := by
      rw [← Fin.succAbove_last]
      exact congrArg Subtype.val ((finSuccAboveEquiv (Fin.last n)).apply_symm_apply ⟨x, hx⟩)
    rw [Function.comp_apply, vsub_eq_sub, stdSimplexPts_last, sub_zero]
    change stdSimplexPts n x j = _
    conv_lhs => rw [← hsucc, stdSimplexPts_castSucc]
  rw [heq, linearIndependent_equiv]
  exact Fintype.linearIndependent_iff.mpr fun g hg j ↦ by
    simpa [Pi.single_apply] using congrFun hg j

/-- Canonical standard unit right `n`-simplex on `Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
def stdSimplex (n : ℕ) : Affine.Simplex ℝ (Fin n → ℝ) n :=
  ⟨stdSimplexPts n, stdSimplexPts_independent n⟩

theorem stdSimplex_points (n : ℕ) : (stdSimplex n).points = stdSimplexPts n := by rfl

theorem refAffineEquiv_stdSimplex_eq_refl (n : ℕ) :
    (stdSimplex n).refAffineEquiv (Module.finrank_fin_fun ℝ) = AffineEquiv.refl ℝ (Fin n → ℝ) := by
  ext x j
  rw [(stdSimplex n).refAffineEquiv_apply (Module.finrank_fin_fun ℝ) x, AffineEquiv.refl_apply,
    stdSimplex_points, stdSimplexPts_last, zero_add]
  simp only [stdSimplexPts_castSucc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
  simp

theorem baryCoord_stdSimplex_castSucc (n : ℕ) (j : Fin n) (x : Fin n → ℝ) :
    baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) (Fin.castSucc j) x = x j := by
  have hcom := affineCombination_baryCoord_eq_self (stdSimplex n) (Module.finrank_fin_fun ℝ) x
  rw [Finset.univ.affineCombination_eq_linear_combination _ _
    (sum_baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) x), Fin.sum_univ_castSucc] at hcom
  have hj := congrFun hcom j
  simp only [stdSimplex_points, stdSimplexPts_last, stdSimplexPts_castSucc, smul_zero, add_zero,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (by simp)] at hj
  simpa using hj

theorem baryCoord_stdSimplex_last (n : ℕ) (x : Fin n → ℝ) :
    baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) (Fin.last n) x = 1 - ∑ j : Fin n, x j := by
  have hsum := sum_baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) x
  rw [Fin.sum_univ_castSucc] at hsum
  simp_rw [baryCoord_stdSimplex_castSucc] at hsum
  linarith

/-- Barycentric affine combination of vertices of `T` with weights `w`. -/
@[nolint defsWithUnderscore]
noncomputable def baryPoint {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (T : Affine.Simplex ℝ E d) (w : Fin (d + 1) → ℝ) : E :=
  Finset.univ.affineCombination ℝ T.points w

theorem baryPoint_def {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (T : Affine.Simplex ℝ E d) (w : Fin (d + 1) → ℝ) :
    baryPoint T w = Finset.univ.affineCombination ℝ T.points w := by rfl

theorem baryPoint_eq_sum_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (T : Affine.Simplex ℝ E d) (w : Fin (d + 1) → ℝ) (hw : ∑ i : Fin (d + 1), w i = 1) :
    baryPoint T w = ∑ i : Fin (d + 1), w i • T.points i :=
  Finset.univ.affineCombination_eq_linear_combination T.points w hw

theorem baryPoint_stdSimplex (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∑ i : Fin (n + 1), w i = 1) :
    baryPoint (stdSimplex n) w = fun j : Fin n ↦ w (Fin.castSucc j) := by
  rw [baryPoint_eq_sum_smul _ w hw, Fin.sum_univ_castSucc]
  ext j
  simp only [stdSimplex_points, stdSimplexPts_last, stdSimplexPts_castSucc, smul_zero, add_zero,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
  simp

theorem baryPoint_mem_interior_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ E d) {w : Fin (d + 1) → ℝ} (hw : ∑ i : Fin (d + 1), w i = 1) :
    baryPoint T w ∈ T.interior ↔ ∀ i : Fin (d + 1), 0 < w i := by
  rw [baryPoint_def, T.affineCombination_mem_interior_iff hw]
  refine ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, ?_⟩⟩
  let j : Fin (d + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ else 0
  have hij : j ≠ i := by
    by_cases h' : i = 0
    · simp [j, h', Fin.ext_iff]
    · simp only [j, h', ↓reduceIte]; exact Ne.symm h'
  have hsplit : ∑ t : Fin (d + 1), w t = w i + ∑ t ∈ Finset.univ.erase i, w t :=
    (Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)).symm
  have hpos_j : 0 < ∑ t ∈ Finset.univ.erase i, w t :=
    lt_of_lt_of_le (h j) (Finset.single_le_sum (fun t _ ↦ (h t).le)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩))
  linarith

theorem baryCoord_baryPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (T : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d)
    {w : Fin (d + 1) → ℝ} (hw : ∑ i : Fin (d + 1), w i = 1) (i : Fin (d + 1)) :
    baryCoord T hdim i (baryPoint T w) = w i := by
  rw [baryPoint_def]
  exact baryCoord_affineCombination_of_mem T hdim hw i

theorem refAffineEquiv_baryPoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (T : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d)
    {w : Fin (d + 1) → ℝ} (hw : ∑ i : Fin (d + 1), w i = 1) :
    T.refAffineEquiv hdim (baryPoint (stdSimplex d) w) = baryPoint T w := by
  have hlast : 1 - ∑ j : Fin d, w (Fin.castSucc j) = w (Fin.last d) := by
    rw [← hw, Fin.sum_univ_castSucc, add_sub_cancel_left]
  rw [baryPoint_stdSimplex d w hw, T.refAffineEquiv_apply_eq_barycentric hdim, hlast,
    baryPoint_eq_sum_smul T w hw, Fin.sum_univ_castSucc, add_comm]

theorem baryPoint_face_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {d m' : ℕ}
    (T : Affine.Simplex ℝ E d) {I : Finset (Fin (d + 1))} (hI : I.card = m' + 1)
    {u : Fin (m' + 1) → ℝ} (hu : ∑ i : Fin (m' + 1), u i = 1) :
    baryPoint (T.face hI) u =
      baryPoint T (fun v ↦ if hv : v ∈ I then u ((I.orderIsoOfFin hI).symm ⟨v, hv⟩) else 0) := by
  classical
  let w : Fin (d + 1) → ℝ :=
    fun v ↦ if hv : v ∈ I then u ((I.orderIsoOfFin hI).symm ⟨v, hv⟩) else 0
  have hsymm_emb : ∀ i : Fin (m' + 1), (I.orderIsoOfFin hI).symm
      ⟨I.orderEmbOfFin hI i, Finset.orderEmbOfFin_mem I hI i⟩ = i := fun i ↦
    (I.orderIsoOfFin hI).symm_apply_apply i
  have hw : ∑ v : Fin (d + 1), w v = 1 := by
    calc ∑ v : Fin (d + 1), w v = ∑ v ∈ I, w v :=
          (Finset.sum_subset (Finset.subset_univ I) fun v _ hv ↦ by simp [w, hv]).symm
      _ = ∑ i : Fin (m' + 1), w (I.orderEmbOfFin hI i) :=
          Finset.sum_bij (fun i _ ↦ (I.orderEmbOfFin hI i))
            (fun i _ ↦ Finset.orderEmbOfFin_mem I hI i)
            (fun _ _ _ _ h ↦ (I.orderEmbOfFin hI).injective h)
            (fun v hv ↦ ⟨(I.orderIsoOfFin hI).symm ⟨v, hv⟩, Finset.mem_univ _,
              congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨v, hv⟩)⟩)
            (fun _ _ ↦ rfl) |>.symm
      _ = ∑ i : Fin (m' + 1), u i := Finset.sum_congr rfl fun i _ ↦ by
          have hi : I.orderEmbOfFin hI i ∈ I := Finset.orderEmbOfFin_mem I hI i
          simp only [w, hi, ↓reduceDIte, hsymm_emb]
      _ = 1 := hu
  rw [baryPoint_eq_sum_smul _ u hu, baryPoint_eq_sum_smul T w hw]
  calc ∑ i : Fin (m' + 1), u i • (T.face hI).points i
      = ∑ i : Fin (m' + 1), w (I.orderEmbOfFin hI i) • T.points (I.orderEmbOfFin hI i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hi : I.orderEmbOfFin hI i ∈ I := Finset.orderEmbOfFin_mem I hI i
            simp only [w, hi, ↓reduceDIte, hsymm_emb, Affine.Simplex.face_points]
    _ = ∑ v ∈ I, w v • T.points v :=
          Finset.sum_bij (fun i _ ↦ I.orderEmbOfFin hI i)
            (fun i _ ↦ Finset.orderEmbOfFin_mem I hI i)
            (fun _ _ _ _ h ↦ (I.orderEmbOfFin hI).injective h)
            (fun v hv ↦ ⟨(I.orderIsoOfFin hI).symm ⟨v, hv⟩, Finset.mem_univ _,
              congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨v, hv⟩)⟩)
            (fun _ _ ↦ rfl)
    _ = ∑ v : Fin (d + 1), w v • T.points v :=
          Finset.sum_subset (Finset.subset_univ I) fun v _ hv ↦ by simp [w, hv]

/-- Equivariant lifting of sub-simplex weights supported on `F` to `Fin (n + 1) → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def liftFaceWeights {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ) (b : Fin (n + 1) → ℕ) :
    Fin (n + 1) → ℝ :=
  fun v ↦ if hv : v ∈ F then
    w_fn (fun j ↦ b (F.orderEmbOfFin hF j)) ((F.orderIsoOfFin hF).symm ⟨v, hv⟩)
  else 0

theorem liftFaceWeights_def {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ) (b : Fin (n + 1) → ℕ)
    (v : Fin (n + 1)) :
    liftFaceWeights F hF w_fn b v = if hv : v ∈ F then
      w_fn (fun j ↦ b (F.orderEmbOfFin hF j)) ((F.orderIsoOfFin hF).symm ⟨v, hv⟩)
    else 0 := by rfl

@[simp]
theorem liftFaceWeights_of_notMem {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ) (b : Fin (n + 1) → ℕ)
    {v : Fin (n + 1)} (hv : v ∉ F) :
    liftFaceWeights F hF w_fn b v = 0 :=
  dite_eq_right hv

@[simp]
theorem liftFaceWeights_orderEmbOfFin {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ) (b : Fin (n + 1) → ℕ)
    (j : Fin (m' + 1)) :
    liftFaceWeights F hF w_fn b (F.orderEmbOfFin hF j) =
      w_fn (fun i ↦ b (F.orderEmbOfFin hF i)) j := by
  have hj : F.orderEmbOfFin hF j ∈ F := Finset.orderEmbOfFin_mem F hF j
  rw [liftFaceWeights_def, dite_eq_left hj]
  congr 1
  exact (F.orderIsoOfFin hF).symm_apply_apply j

theorem liftFaceWeights_nonneg {n m' : ℕ} {F : Finset (Fin (n + 1))} (hF : F.card = m' + 1)
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ) (b : Fin (n + 1) → ℕ)
    (hw : ∀ j : Fin (m' + 1), 0 ≤ w_fn (fun i ↦ b (F.orderEmbOfFin hF i)) j)
    (v : Fin (n + 1)) :
    0 ≤ liftFaceWeights F hF w_fn b v := by
  rw [liftFaceWeights_def]
  split_ifs
  · exact hw _
  · exact le_rfl

theorem sum_liftFaceWeights_of_eq_one {n m' : ℕ} {F : Finset (Fin (n + 1))} (hF : F.card = m' + 1)
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ) (b : Fin (n + 1) → ℕ)
    (hw : ∑ j : Fin (m' + 1), w_fn (fun i ↦ b (F.orderEmbOfFin hF i)) j = 1) :
    ∑ v : Fin (n + 1), liftFaceWeights F hF w_fn b v = 1 := by
  calc ∑ v : Fin (n + 1), liftFaceWeights F hF w_fn b v
      = ∑ v ∈ F, liftFaceWeights F hF w_fn b v :=
          (Finset.sum_subset (Finset.subset_univ F) fun v _ hv ↦ by simp [hv]).symm
    _ = ∑ j : Fin (m' + 1), w_fn (fun i ↦ b (F.orderEmbOfFin hF i)) j :=
          Finset.sum_bij (fun j _ ↦ F.orderEmbOfFin hF j)
            (fun j _ ↦ Finset.orderEmbOfFin_mem F hF j)
            (fun _ _ _ _ h ↦ (F.orderEmbOfFin hF).injective h)
            (fun v hv ↦ ⟨(F.orderIsoOfFin hF).symm ⟨v, hv⟩, Finset.mem_univ _,
              congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply ⟨v, hv⟩)⟩)
            (fun j _ ↦ (liftFaceWeights_orderEmbOfFin F hF w_fn b j).symm) |>.symm
    _ = 1 := hw

theorem simplexParamMap_baryPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m' : ℕ}
    (F : Affine.Simplex ℝ E m') {u : Fin (m' + 1) → ℝ} (hu : ∑ i : Fin (m' + 1), u i = 1) :
    simplexParamMap F (baryPoint (stdSimplex m') u) = baryPoint F u := by
  have hlast : 1 - ∑ j : Fin m', u (Fin.castSucc j) = u (Fin.last m') := by
    rw [← hu, Fin.sum_univ_castSucc, add_sub_cancel_left]
  rw [baryPoint_stdSimplex m' u hu, simplexParamMap_apply, baryPoint_eq_sum_smul F u hu,
    Fin.sum_univ_castSucc, ← hlast]
  simp only [sub_smul, one_smul, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
  abel

theorem baryPoint_face_eq_liftFaceWeights {E : Type*} [AddCommGroup E] [Module ℝ E] {d m' : ℕ}
    (T : Affine.Simplex ℝ E d) {I : Finset (Fin (d + 1))} (hI : I.card = m' + 1)
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ) (b : Fin (d + 1) → ℕ)
    (hu : ∑ i : Fin (m' + 1), w_fn (fun j ↦ b (I.orderEmbOfFin hI j)) i = 1) :
    baryPoint (T.face hI) (w_fn (fun j ↦ b (I.orderEmbOfFin hI j))) =
      baryPoint T (liftFaceWeights I hI w_fn b) :=
  baryPoint_face_eq T hI hu

theorem liftFaceWeights_perm {n m' : ℕ} {F₁ F₂ : Finset (Fin (n + 1))}
    (hF₁ : F₁.card = m' + 1) (hF₂ : F₂.card = m' + 1)
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin (m' + 1))) (c : Fin (m' + 1) → ℕ) (j : Fin (m' + 1)),
      w_fn (c ∘ σ) j = w_fn c (σ j))
    (τ : Equiv.Perm (Fin (n + 1))) (hmap : F₂.map τ.toEmbedding = F₁)
    (b : Fin (n + 1) → ℕ) (v : Fin (n + 1)) :
    liftFaceWeights F₂ hF₂ w_fn (b ∘ τ) v = liftFaceWeights F₁ hF₁ w_fn b (τ v) := by
  by_cases hv : v ∈ F₂
  · have hτv : τ v ∈ F₁ := hmap ▸ Finset.mem_map_of_mem τ.toEmbedding hv
    simp only [liftFaceWeights, hv, hτv, ↓reduceDIte]
    let e₁ : Fin (m' + 1) ≃ F₁ := (F₁.orderIsoOfFin hF₁).toEquiv
    let e₂ : Fin (m' + 1) ≃ F₂ := (F₂.orderIsoOfFin hF₂).toEquiv
    let isoF : F₂ ≃ F₁ :=
      { toFun := fun x ↦ ⟨τ x.1, hmap ▸ Finset.mem_map_of_mem τ.toEmbedding x.2⟩
        invFun := fun y ↦ ⟨τ.symm y.1, by
          have hy : y.1 ∈ F₂.map τ.toEmbedding := by rw [hmap]; exact y.2
          obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp hy
          simpa [← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (τ.apply_symm_apply y.1) }
    let σ : Equiv.Perm (Fin (m' + 1)) := e₂.trans (isoF.trans e₁.symm)
    have he₁_val : ∀ i : Fin (m' + 1), (e₁ i).1 = F₁.orderEmbOfFin hF₁ i := fun _ ↦ rfl
    have he₂_val : ∀ j : Fin (m' + 1), (e₂ j).1 = F₂.orderEmbOfFin hF₂ j := fun _ ↦ rfl
    have hcomp : (fun j ↦ (b ∘ τ) (F₂.orderEmbOfFin hF₂ j)) =
        (fun i ↦ b (F₁.orderEmbOfFin hF₁ i)) ∘ σ := by
      ext j; simp only [Function.comp_apply, σ, Equiv.trans_apply, ← he₁_val,
        Equiv.apply_symm_apply]; rfl
    have hidx : σ ((F₂.orderIsoOfFin hF₂).symm ⟨v, hv⟩) =
        (F₁.orderIsoOfFin hF₁).symm ⟨τ v, hτv⟩ := by
      change e₁.symm (isoF (e₂ (e₂.symm ⟨v, hv⟩))) = e₁.symm ⟨τ v, hτv⟩
      rw [Equiv.apply_symm_apply]; rfl
    rw [hcomp, hw_perm σ, hidx]
  · have hτv : τ v ∉ F₁ := fun h ↦ hv <| by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp (hmap ▸ h)
      exact (τ.injective hxy) ▸ hx
    simp [hv, hτv]

theorem sum_liftFaceWeights {n m' : ℕ} {F : Finset (Fin (n + 1))} (hF : F.card = m' + 1)
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ)
    (hw : ∀ c, ∑ j : Fin (m' + 1), w_fn c j = 1) (b : Fin (n + 1) → ℕ) :
    ∑ v : Fin (n + 1), liftFaceWeights F hF w_fn b v = 1 :=
  sum_liftFaceWeights_of_eq_one hF w_fn b (hw _)

/-- Affine automorphism of `Fin d → ℝ` permuting vertices of `stdSimplex d` by `σ`. -/
@[nolint defsWithUnderscore]
noncomputable def simplexPermEquiv (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
  let Tperm : Affine.Simplex ℝ (Fin d → ℝ) d :=
    ⟨stdSimplexPts d ∘ σ, (stdSimplexPts_independent d).comp_embedding σ.toEmbedding⟩
  Tperm.refAffineEquiv (Module.finrank_fin_fun ℝ)

theorem simplexPermEquiv_apply (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) (y : Fin d → ℝ) :
    simplexPermEquiv d σ y =
      (1 - ∑ j : Fin d, y j) • stdSimplexPts d (σ (Fin.last d)) +
        ∑ j : Fin d, y j • stdSimplexPts d (σ (Fin.castSucc j)) :=
  (⟨stdSimplexPts d ∘ σ, (stdSimplexPts_independent d).comp_embedding
    σ.toEmbedding⟩ : Affine.Simplex ℝ (Fin d → ℝ) d).refAffineEquiv_apply_eq_barycentric
    (Module.finrank_fin_fun ℝ) y

theorem simplexPermEquiv_zero (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    simplexPermEquiv d σ 0 = stdSimplexPts d (σ (Fin.last d)) := by
  simp [simplexPermEquiv]

theorem simplexPermEquiv_single (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) (j : Fin d) :
    simplexPermEquiv d σ (Pi.single j 1) = stdSimplexPts d (σ (Fin.castSucc j)) := by
  simp [simplexPermEquiv]

theorem simplexPermEquiv_points (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) (i : Fin (d + 1)) :
    simplexPermEquiv d σ (stdSimplexPts d i) = stdSimplexPts d (σ i) := by
  cases i using Fin.lastCases with
  | last => rw [stdSimplexPts_last, simplexPermEquiv_zero]
  | cast j => rw [stdSimplexPts_castSucc, simplexPermEquiv_single]

theorem baryCoord_simplexPermEquiv (d : ℕ) (σ : Equiv.Perm (Fin (d + 1)))
    (i : Fin (d + 1)) (y : Fin d → ℝ) :
    baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) (σ i) (simplexPermEquiv d σ y) =
      baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i y := by
  let b := baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ)
  have h1 := affineCombination_baryCoord_eq_self (stdSimplex d) (Module.finrank_fin_fun ℝ)
    (simplexPermEquiv d σ y)
  have hsum1 := sum_baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) (simplexPermEquiv d σ y)
  have hy_comb := affineCombination_baryCoord_eq_self (stdSimplex d) (Module.finrank_fin_fun ℝ) y
  have hsumy := sum_baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) y
  have hsum_symm : ∑ t : Fin (d + 1), b (σ.symm t) y = 1 := by
    rw [Equiv.sum_comp σ.symm (fun t ↦ b t y)]; exact hsumy
  have hpts_map : (⇑(simplexPermEquiv d σ).toAffineMap ∘ (stdSimplex d).points) =
      fun t ↦ (stdSimplex d).points (σ t) := funext fun t ↦ simplexPermEquiv_points d σ t
  have hmap : simplexPermEquiv d σ y =
      Finset.univ.affineCombination ℝ (stdSimplex d).points (fun t ↦ b (σ.symm t) y) := by
    calc simplexPermEquiv d σ y
        = (simplexPermEquiv d σ).toAffineMap (Finset.univ.affineCombination ℝ (stdSimplex d).points
            (fun t ↦ b t y)) := congrArg (simplexPermEquiv d σ) hy_comb.symm
      _ = Finset.univ.affineCombination ℝ (⇑(simplexPermEquiv d σ).toAffineMap ∘
            (stdSimplex d).points) (fun t ↦ b t y) :=
            Finset.univ.map_affineCombination (stdSimplex d).points (fun t ↦ b t y) hsumy
              (simplexPermEquiv d σ).toAffineMap
      _ = Finset.univ.affineCombination ℝ (fun t ↦ (stdSimplex d).points (σ t))
            (fun t ↦ b t y) := by rw [hpts_map]
      _ = Finset.univ.affineCombination ℝ (stdSimplex d).points (fun t ↦ b (σ.symm t) y) := by
            rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsumy,
              Finset.univ.affineCombination_eq_linear_combination _ _ hsum_symm,
              ← Equiv.sum_comp σ (fun t ↦ b (σ.symm t) y • (stdSimplex d).points t)]
            simp [b]
  have hw := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
    (stdSimplex d).points).mp (stdSimplex d).independent _ _ hsum1 hsum_symm (h1.trans hmap)
  simpa [b] using congrFun hw (σ i)

theorem prod_baryCoord_simplexPermEquiv (d r : ℕ) (σ : Equiv.Perm (Fin (d + 1)))
    (y : Fin d → ℝ) :
    (∏ i : Fin (d + 1),
      (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i (simplexPermEquiv d σ y)) ^ r) =
      ∏ i : Fin (d + 1), (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i y) ^ r := by
  rw [← Equiv.prod_comp σ (fun i ↦
    (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i (simplexPermEquiv d σ y)) ^ r)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [baryCoord_simplexPermEquiv]

end ReferenceSimplex

end Papers.arxiv_2202_05837

end

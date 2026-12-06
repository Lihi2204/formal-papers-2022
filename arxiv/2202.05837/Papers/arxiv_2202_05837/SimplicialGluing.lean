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

public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

import Papers.arxiv_2202_05837.JetCalculus
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Basic
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Intrinsic Barycentric Coordinates, Simplicial Bubble Factorization, and Global $C^m$ Gluing

Simplicial transport and global finite-element gluing infrastructure for
`main.tex`: intrinsic barycentric coordinates `baryCoord`,
sub-simplex parametrizations `simplexParamMap`, simplicial facet bubble factorization
(`exists_polyFunSubmodule_subset_bubble_mul_of_faceOpposite`), conforming simplicial grids
(`IsSimplicialGrid`), locally finite $C^m$ gluing (`contDiffOn_of_locallyFinite_closed_cover`,
`IsSimplicialGrid.contDiffOn_of_face_iteratedFDeriv_eq`, `memLp_of_contDiffOn_of_finite`), and a
3D two-tetrahedron non-vacuity witness (`witnessTet_isSimplicialGrid`).

## Main declarations

* `Papers.arxiv_2202_05837.simplexParamMap`, `simplexBaryBasis`, `baryCoord`: intrinsic
  barycentric coordinates and face parametrizations on `Affine.Simplex`.
* `Papers.arxiv_2202_05837.exists_polyFunSubmodule_pow_mul_baryCoord_of_faceOpposite`,
  `exists_polyFunSubmodule_subset_bubble_mul_of_faceOpposite`,
  `exists_polyFunSubmodule_bubble_mul_of_faceOpposite`: simplicial bubble factorizations.
* `Papers.arxiv_2202_05837.IsSimplicialGrid`, `contDiffOn_of_finite_closed_cover`,
  `contDiffOn_of_locallyFinite_closed_cover`,
  `IsSimplicialGrid.contDiffOn_of_face_iteratedFDeriv_eq`, `gluedGridFun`,
  `IsSimplicialGrid.memLp_of_contDiffOn_of_isBounded`,
  `IsSimplicialGrid.memLp_of_contDiffOn_of_finite`: global $C^m$ gluing and
  $L^p(\Omega)$ membership on conforming simplicial grids.
* `Papers.arxiv_2202_05837.exists_nonempty_isSimplicialGrid_euclidean_three`: 3D non-vacuity.

## Source correspondence

* `main.tex`:
  * Section 2, Theorem 2.1 (bubble identity `(2.7)`) and Theorem 2.2: simplicial bubble
    factorization and global $C^m$ conformity across shared faces.
  * Section 3, bubble identity `(3.10)` and Theorem 3.2 (4D $C^m$ conformity).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

private lemma natCast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top

/-! ### 4. Intrinsic Barycentric Coordinates, Simplex Face Maps, and Bubble Factorization -/

section SimplicialTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit continuous affine parametrization `(Fin m' → ℝ) →ᴬ[ℝ] E` of an `m'`-simplex `F`. -/
@[nolint defsWithUnderscore]
noncomputable def simplexParamMap {m' : ℕ} (F : Affine.Simplex ℝ E m') : (Fin m' → ℝ) →ᴬ[ℝ] E :=
  let f : (Fin m' → ℝ) →ᵃ[ℝ] E :=
    { toFun := fun y ↦ F.points (Fin.last m') +
        ∑ j : Fin m', y j • (F.points (Fin.castSucc j) - F.points (Fin.last m'))
      linear :=
        { toFun := fun y ↦ ∑ j : Fin m', y j • (F.points (Fin.castSucc j) - F.points (Fin.last m'))
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, smul_smul,
            Finset.smul_sum, RingHom.id_apply] }
      map_vadd' := fun _ _ ↦ by simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk,
        AddHom.coe_mk, add_smul, Finset.sum_add_distrib]; abel }
  ⟨f, f.continuous_of_finiteDimensional⟩

@[simp, grind =] theorem simplexParamMap_apply {m' : ℕ} (F : Affine.Simplex ℝ E m')
    (y : Fin m' → ℝ) : simplexParamMap F y = F.points (Fin.last m') +
      ∑ j : Fin m', y j • (F.points (Fin.castSucc j) - F.points (Fin.last m')) := by rfl

theorem simplexParamMap_injective {m' : ℕ} (F : Affine.Simplex ℝ E m') :
    Function.Injective (simplexParamMap F) := fun y₁ y₂ h ↦ by
  have hsub : ∑ j : Fin m', (y₁ j - y₂ j) •
      (F.points (Fin.castSucc j) - F.points (Fin.last m')) = 0 := by
    have := congrArg (· - F.points (Fin.last m')) h
    simp only [simplexParamMap_apply, add_sub_cancel_left] at this
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this; simpa only [sub_smul] using this
  ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp F.linearIndependent_edgeVectors
    (fun j ↦ y₁ j - y₂ j) hsub j)

theorem simplexParamMap_mem_closedInterior_iff {m' : ℕ} (F : Affine.Simplex ℝ E m')
    (y : Fin m' → ℝ) :
    simplexParamMap F y ∈ F.closedInterior ↔ (∀ j : Fin m', 0 ≤ y j) ∧ ∑ j : Fin m', y j ≤ 1 := by
  let w : Fin (m' + 1) → ℝ := Fin.snoc y (1 - ∑ j : Fin m', y j)
  have hw_sum : ∑ i : Fin (m' + 1), w i = 1 := by rw [Fin.sum_univ_castSucc]; simp [w]
  have hw_comb : Finset.univ.affineCombination ℝ F.points w = simplexParamMap F y := by
    rw [Finset.univ.affineCombination_eq_linear_combination (w := w) (p := F.points) hw_sum,
      Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last, simplexParamMap_apply, sub_smul, one_smul,
      Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]; abel
  rw [← hw_comb, F.affineCombination_mem_closedInterior_iff hw_sum]
  refine ⟨fun h ↦ ⟨fun j ↦ by simpa [w] using (h (Fin.castSucc j)).1,
    by simpa [w] using (h (Fin.last m')).1⟩, fun ⟨hy0, hysum⟩ i ↦ ?_⟩
  cases i using Fin.lastCases with
  | last =>
    simp only [w, Fin.snoc_last, mem_Icc, sub_nonneg, tsub_le_iff_right]
    exact ⟨hysum, by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hy0 j]⟩
  | cast j =>
    simp only [w, Fin.snoc_castSucc, mem_Icc]
    exact ⟨hy0 j, (Finset.single_le_sum (fun t _ ↦ hy0 t) (Finset.mem_univ j)).trans hysum⟩

variable [FiniteDimensional ℝ E]

/-- Intrinsic barycentric affine basis of an affine `d`-simplex `T`. -/
@[nolint defsWithUnderscore]
noncomputable def simplexBaryBasis {d : ℕ} (T : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) : AffineBasis (Fin (d + 1)) ℝ E :=
  AffineBasis.mk T.points T.independent <|
    T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, hdim])

/-- The `i`-th intrinsic barycentric coordinate `baryCoord T hdim i : E →ᵃ[ℝ] ℝ` of `T`. -/
@[nolint defsWithUnderscore]
noncomputable def baryCoord {d : ℕ} (T : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (i : Fin (d + 1)) : E →ᵃ[ℝ] ℝ :=
  (simplexBaryBasis T hdim).coord i

theorem baryCoord_def {d : ℕ} (T : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (i : Fin (d + 1)) :
    baryCoord T hdim i = (simplexBaryBasis T hdim).coord i := by rfl

theorem baryCoord_affineCombination_of_mem {d : ℕ} (T : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) {w : Fin (d + 1) → ℝ}
    (hw : ∑ i : Fin (d + 1), w i = 1) (i : Fin (d + 1)) :
    baryCoord T hdim i (Finset.univ.affineCombination ℝ T.points w) = w i :=
  (simplexBaryBasis T hdim).coord_apply_combination_of_mem (Finset.mem_univ i) hw

theorem affineCombination_baryCoord_eq_self {d : ℕ} (T : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (x : E) :
    Finset.univ.affineCombination ℝ T.points (fun i ↦ baryCoord T hdim i x) = x :=
  (simplexBaryBasis T hdim).affineCombination_coord_eq_self x

@[simp, grind =] theorem baryCoord_apply_vertex {d : ℕ} (T : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) [DecidableEq (Fin (d + 1))] (i j : Fin (d + 1)) :
    baryCoord T hdim i (T.points j) = if i = j then 1 else 0 :=
  (simplexBaryBasis T hdim).coord_apply i j

theorem sum_baryCoord {d : ℕ} (T : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d)
    (x : E) : ∑ i : Fin (d + 1), baryCoord T hdim i x = 1 :=
  (simplexBaryBasis T hdim).sum_coord_apply_eq_one x

theorem baryCoord_linear_ne_zero {d : ℕ} [NeZero d] (T : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (i : Fin (d + 1)) : (baryCoord T hdim i).linear ≠ 0 := by
  classical
  let j : Fin (d + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ else 0
  have hij : i ≠ j := by by_cases hi0 : i = 0 <;> simp [j, hi0, Fin.ext_iff]
  intro h0
  have hdiff : baryCoord T hdim i (T.points i) - baryCoord T hdim i (T.points j) =
      (baryCoord T hdim i).linear (T.points i - T.points j) := by
    rw [← vsub_eq_sub, ← AffineMap.linear_apply_vsub]; rfl
  simp only [baryCoord_apply_vertex, ↓reduceIte, hij, h0, LinearMap.zero_apply] at hdiff
  norm_num at hdiff

theorem baryCoord_eq_barycentricCoord {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    baryCoord T finrank_euclideanSpace_fin i = FiniteElement.barycentricCoord T i := by rfl

theorem mem_closedInterior_iff_baryCoord_nonneg {d : ℕ} (T : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) {x : E} :
    x ∈ T.closedInterior ↔ ∀ i : Fin (d + 1), 0 ≤ baryCoord T hdim i x := by
  conv_lhs => rw [← affineCombination_baryCoord_eq_self T hdim x,
    T.affineCombination_mem_closedInterior_iff (sum_baryCoord T hdim x)]
  refine ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, ?_⟩⟩
  rw [← sum_baryCoord T hdim x]; exact Finset.single_le_sum (fun j _ ↦ h j) (Finset.mem_univ i)

theorem baryCoord_eq_zero_of_mem_faceOpposite {d : ℕ} [NeZero d] (T : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (i : Fin (d + 1)) {x : E}
    (hx : x ∈ (T.faceOpposite i).closedInterior) : baryCoord T hdim i x = 0 := by
  rw [← affineCombination_baryCoord_eq_self T hdim x, Affine.Simplex.faceOpposite,
    T.affineCombination_mem_closedInterior_face_iff_nonneg _ (sum_baryCoord T hdim x)] at hx
  exact hx.2 i (by simp)

theorem baryCoord_pos_of_mem_faceOpposite_interior {d : ℕ} [NeZero d] (T : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) {i j : Fin (d + 1)} (hji : j ≠ i) {x : E}
    (hx : x ∈ (T.faceOpposite i).interior) : 0 < baryCoord T hdim j x := by
  rw [← affineCombination_baryCoord_eq_self T hdim x, Affine.Simplex.faceOpposite,
    T.affineCombination_mem_interior_face_iff_mem_Ioo _ (sum_baryCoord T hdim x)] at hx
  rcases Nat.eq_or_lt_of_le (NeZero.one_le (n := d)) with hd1 | _
  · have hsum := sum_baryCoord T hdim x
    rw [Finset.sum_eq_single j (fun m _ hm ↦ by
      have hmi : m = i := Fin.ext <| by
        have hm' := m.isLt; have hi' := i.isLt; have hj' := j.isLt
        have hne1 : m.1 ≠ j.1 := Fin.val_ne_of_ne hm
        have hne2 : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
        omega
      exact hmi ▸ hx.2 m (by simp [hmi])) (by simp)] at hsum
    linarith
  · exact (hx.1 j (by simp [hji])).1

/-- Pullback of `f ∈ Module.polyFunSubmodule E k` along `simplexParamMap F`. -/
theorem comp_simplexParamMap_mem_polyFunSubmodule {m' k : ℕ} (F : Affine.Simplex ℝ E m')
    {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k) :
    (fun y ↦ f (simplexParamMap F y)) ∈ Module.polyFunSubmodule (Fin m' → ℝ) k := by
  let e := (Module.finBasis ℝ E).equivFun
  obtain ⟨P, hP, hfP⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hf
  let g : Fin (Module.finrank ℝ E) → MvPolynomial (Fin m') ℝ := fun i ↦
    MvPolynomial.C (e (simplexParamMap F 0) i) +
      ∑ j : Fin m', MvPolynomial.C (e ((simplexParamMap F).contLinear (Pi.single j 1)) i) *
        MvPolynomial.X j
  have hg_deg : ∀ i, (g i).totalDegree ≤ 1 := fun i ↦ (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        rcases subsingleton_or_nontrivial ℝ with _ | _
        · simp [Subsingleton.elim (MvPolynomial.X j : MvPolynomial (Fin m') ℝ) 0]
        · exact (MvPolynomial.totalDegree_X j).le)))
  refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv
    (AffineEquiv.refl ℝ (Fin m' → ℝ))).mpr ⟨MvPolynomial.aeval g P,
      MvPolynomial.aeval_mem_restrictTotalDegree hg_deg hP, fun y ↦ ?_⟩
  have heval : ∀ q : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ,
      MvPolynomial.eval y (MvPolynomial.aeval g q) =
        MvPolynomial.eval (fun i ↦ MvPolynomial.eval y (g i)) q := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C a => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp]
  rw [hfP (simplexParamMap F y), AffineEquiv.refl_apply, heval]
  refine congrArg (fun z ↦ MvPolynomial.eval z P) (funext fun i ↦ ?_)
  have hy_lin : (simplexParamMap F).contLinear y =
      ∑ j : Fin m', y j • (simplexParamMap F).contLinear (Pi.single j 1) := by
    conv_lhs => rw [show y = ∑ j : Fin m', y j • Pi.single j (1 : ℝ) from
      funext fun t ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  rw [show simplexParamMap F y = simplexParamMap F 0 + (simplexParamMap F).contLinear y from by
    simpa [vadd_eq_add, add_comm] using
      (simplexParamMap F).toAffineMap.map_vadd (0 : Fin m' → ℝ) y,
    map_add, hy_lin, map_sum, Pi.add_apply, Finset.sum_apply, show MvPolynomial.eval y (g i) =
      e (simplexParamMap F 0) i + ∑ j : Fin m', e ((simplexParamMap F).contLinear
        (Pi.single j 1)) i * y j by simp [g]]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm])

private lemma exists_ball_inter_baryCoord_zero_subset {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) (i : Fin (d + 1)) :
    ∃ x₀ ∈ (T.faceOpposite i).closedInterior, ∃ δ > 0,
      Metric.ball x₀ δ ∩ {x | baryCoord T hdim i x = 0} ⊆
        {x ∈ (T.faceOpposite i).closedInterior | ∀ j ≠ i, 0 < baryCoord T hdim j x} := by
  let w₀ : Fin (d + 1) → ℝ := fun j ↦ if j = i then 0 else (1 : ℝ) / (d : ℝ)
  have hw₀_sum : ∑ j : Fin (d + 1), w₀ j = 1 := by
    have hconst : ∑ j ∈ Finset.univ.erase i, w₀ j = ∑ _ ∈ Finset.univ.erase i, ((1 : ℝ) / d) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [w₀, (Finset.mem_erase.mp hj).1]
    rw [← Finset.add_sum_erase Finset.univ w₀ (Finset.mem_univ i), hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne d))]; simp [w₀]
  let x₀ : E := Finset.univ.affineCombination ℝ T.points w₀
  have hx₀_bary : ∀ j, baryCoord T hdim j x₀ = w₀ j := fun j ↦
    (simplexBaryBasis T hdim).coord_apply_combination_of_mem (Finset.mem_univ j) hw₀_sum
  have hx₀_mem : x₀ ∈ (T.faceOpposite i).closedInterior := by
    rw [Affine.Simplex.faceOpposite,
      T.affineCombination_mem_closedInterior_face_iff_nonneg _ hw₀_sum]
    exact ⟨fun _ _ ↦ by simp only [w₀]; split_ifs <;> positivity,
      fun j hj ↦ by simp [w₀, (by simpa using hj : j = i)]⟩
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ j : Fin (d + 1), j ≠ i → 0 < baryCoord T hdim j x :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hji : j = i; · exact Filter.Eventually.of_forall fun _ h ↦ absurd hji h
      have hpos : 0 < baryCoord T hdim j x₀ := by
        rw [hx₀_bary j]
        have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
        simp [w₀, hji, hd]
      exact Filter.Eventually.mono ((isOpen_lt continuous_const
        (baryCoord T hdim j).continuous_of_finiteDimensional).mem_nhds hpos) fun _ hx _ ↦ hx
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨x₀, hx₀_mem, δ, hδ, fun x ⟨hxball, hxℓ⟩ ↦ ⟨?_, hball x hxball⟩⟩
  rw [← affineCombination_baryCoord_eq_self T hdim x, Affine.Simplex.faceOpposite,
    T.affineCombination_mem_closedInterior_face_iff_nonneg _ (sum_baryCoord T hdim x)]
  refine ⟨fun j _ ↦ ?_, fun j hj ↦ by rw [(by simpa using hj : j = i)]; exact hxℓ⟩
  by_cases hji : j = i; · subst hji; exact le_of_eq hxℓ.symm
  · exact (hball x hxball j hji).le

/-- **Simplicial subset bubble factorization**. -/
theorem exists_polyFunSubmodule_subset_bubble_mul_of_faceOpposite {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) (S : Finset (Fin (d + 1)))
    {k r : ℕ} {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k) (v : Fin (d + 1) → E)
    (hv : ∀ i ∈ S, (baryCoord T hdim i).linear (v i) ≠ 0)
    (hvan : ∀ i ∈ S, ∀ j < r, ∀ x ∈ (T.faceOpposite i).closedInterior,
      TauCeti.iteratedFDerivAlong ℝ (List.replicate j (v i)) f x = 0) :
    (∃ g ∈ Module.polyFunSubmodule E (k - S.card * r),
      ∀ x : E, f x = (∏ i ∈ S, (baryCoord T hdim i x) ^ r) * g x) ∧ (k < S.card * r → f = 0) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp only [Finset.card_empty, zero_mul, Nat.sub_zero, Finset.prod_empty, one_mul,
      Nat.not_lt_zero, IsEmpty.forall_iff, and_true]; exact ⟨f, hf, fun _ ↦ rfl⟩
  | @insert a S ha ih =>
    obtain ⟨⟨g, hgmem, hfg⟩, hltS⟩ := ih hf (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hvan i (Finset.mem_insert_of_mem hi))
    let U : E → ℝ := fun x ↦ ∏ i ∈ S, (baryCoord T hdim i x) ^ r
    have hU_cont : ContDiff ℝ (∞ : ℕ∞ω) U := contDiff_prod fun i _ ↦ (contDiff_continuousAffineMap
      (⟨baryCoord T hdim i,
        (baryCoord T hdim i).continuous_of_finiteDimensional⟩ : E →ᴬ[ℝ] ℝ) ∞).pow r
    have hg_cont : ContDiff ℝ (∞ : ℕ∞ω) g := contDiff_of_mem_polyFunSubmodule hgmem ∞
    have hg_line_van : ∀ j < r, ∀ x ∈ (T.faceOpposite a).closedInterior,
        (∀ i ∈ S, baryCoord T hdim i x ≠ 0) →
        TauCeti.iteratedFDerivAlong ℝ (List.replicate j (v a)) g x = 0 := fun j hj x hxF hxU ↦ by
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        have hfg0 := hvan a (Finset.mem_insert_self a S) j hj x hxF
        have h0f := iteratedFDerivAlong_replicate_eq_iteratedDeriv
          (contDiff_of_mem_polyFunSubmodule hf ∞) (natCast_le_infty j) x (v a) 0
        simp only [zero_smul, add_zero] at h0f; rw [h0f] at hfg0
        have hU_at : ContDiffAt ℝ (j : ℕ∞ω) (fun s : ℝ ↦ U (x + s • v a)) 0 :=
          ((hU_cont.of_le (natCast_le_infty j)).comp
            (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
        have hg_at : ContDiffAt ℝ (j : ℕ∞ω) (fun s : ℝ ↦ g (x + s • v a)) 0 :=
          ((hg_cont.of_le (natCast_le_infty j)).comp
            (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
        rw [show (fun s : ℝ ↦ f (x + s • v a)) = fun s ↦ U (x + s • v a) * g (x + s • v a) from
            funext fun s ↦ hfg (x + s • v a),
          iteratedDeriv_fun_mul hU_at hg_at, Finset.sum_eq_single 0] at hfg0
        · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_smul, add_zero,
            iteratedDeriv_zero, Nat.sub_zero, mul_eq_zero] at hfg0
          have h0g := iteratedFDerivAlong_replicate_eq_iteratedDeriv hg_cont
            (natCast_le_infty j) x (v a) 0
          simp only [zero_smul, add_zero] at h0g; rw [h0g]
          exact hfg0.resolve_left (Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero r (hxU i hi))
        · intro l hl _; have hjl : j - l < j := by rw [Finset.mem_range] at hl; omega
          have hgjl := ihj (j - l) hjl (hjl.trans hj)
          have h0gl := iteratedFDerivAlong_replicate_eq_iteratedDeriv hg_cont
            (natCast_le_infty (j - l)) x (v a) 0
          simp only [zero_smul, add_zero] at h0gl; rw [h0gl] at hgjl; simp [hgjl]
        · intro h0; simp at h0
    obtain ⟨x₀, hx₀_mem, δ, hδ, hball⟩ := exists_ball_inter_baryCoord_zero_subset T hdim a
    obtain ⟨⟨g', hg'mem, hgg'⟩, hlt_a⟩ := exists_polyFunSubmodule_pow_mul_of_vanish hgmem
      (baryCoord T hdim a) (hv a (Finset.mem_insert_self a S)) fun j hj ↦
      polyFunSubmodule_eq_zero_on_hyperplane_of_openSubset
        (by simpa using
          (iteratedFDerivAlong_mem_polyFunSubmodule hgmem (List.replicate j (v a))).1)
        (baryCoord T hdim a) (baryCoord_linear_ne_zero T hdim a)
        (S := Metric.ball x₀ δ ∩ {x | baryCoord T hdim a x = 0}) (fun _ hx ↦ hx.2)
        ⟨x₀, ⟨Metric.mem_ball_self hδ, baryCoord_eq_zero_of_mem_faceOpposite T hdim a hx₀_mem⟩,
          δ, hδ, Subset.rfl⟩ fun x hx ↦ hg_line_van j hj x (hball hx).1 fun i hi ↦
          ((hball hx).2 i (fun hia ↦ ha (hia ▸ hi))).ne'
    have hcard : (insert a S).card * r = S.card * r + r := by
      rw [Finset.card_insert_of_notMem ha, add_mul, one_mul]
    refine ⟨⟨g', by rwa [hcard, ← Nat.sub_sub], fun x ↦ by
      rw [hfg x, hgg' x, Finset.prod_insert ha]; ring⟩, fun hlt ↦ ?_⟩
    rw [hcard] at hlt; by_cases hkS : k < S.card * r; · exact hltS hkS
    · ext x; simp [hfg x, hlt_a (by omega)]

/-- **Barycentric facet vanishing and division** on `(T.faceOpposite i).closedInterior`. -/
theorem exists_polyFunSubmodule_pow_mul_baryCoord_of_faceOpposite {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) (i : Fin (d + 1))
    {k r : ℕ} {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k) {v : E}
    (hv : (baryCoord T hdim i).linear v ≠ 0)
    (hvan : ∀ j < r, ∀ x ∈ (T.faceOpposite i).closedInterior,
      TauCeti.iteratedFDerivAlong ℝ (List.replicate j v) f x = 0) :
    (∃ g ∈ Module.polyFunSubmodule E (k - r),
      ∀ x : E, f x = (baryCoord T hdim i x) ^ r * g x) ∧ (k < r → f = 0) := by
  obtain ⟨⟨g, hg, hfg⟩, hlt⟩ := exists_polyFunSubmodule_subset_bubble_mul_of_faceOpposite
    T hdim {i} hf (fun _ ↦ v) (by simpa using hv) (by simpa using hvan)
  exact ⟨⟨g, by simpa using hg, fun x ↦ by simpa using hfg x⟩, fun hk ↦ hlt (by simpa using hk)⟩

/-- **Full simplicial bubble factorization**. -/
theorem exists_polyFunSubmodule_bubble_mul_of_faceOpposite {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) {k r : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) (v : Fin (d + 1) → E)
    (hv : ∀ i : Fin (d + 1), (baryCoord T hdim i).linear (v i) ≠ 0)
    (hvan : ∀ i : Fin (d + 1), ∀ j < r, ∀ x ∈ (T.faceOpposite i).closedInterior,
      TauCeti.iteratedFDerivAlong ℝ (List.replicate j (v i)) f x = 0) :
    (∃ g ∈ Module.polyFunSubmodule E (k - (d + 1) * r),
      ∀ x : E, f x = (∏ i : Fin (d + 1), (baryCoord T hdim i x) ^ r) * g x) ∧
      (k < (d + 1) * r → f = 0) := by
  simpa using exists_polyFunSubmodule_subset_bubble_mul_of_faceOpposite T hdim Finset.univ hf v
    (fun i _ ↦ hv i) (fun i _ ↦ hvan i)
end SimplicialTransport

/-! ### 5. Simplicial Grids, Global $C^m$ Gluing, and Non-Vacuity Witness -/

section SimplicialGridAndGluing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isCompact_closedInterior_finiteDim [FiniteDimensional ℝ E] {d : ℕ}
    (T : Affine.Simplex ℝ E d) : IsCompact T.closedInterior := by
  rw [← T.convexHull_eq_closedInterior]; exact IsCompact.convexHull (Set.finite_range _).isCompact

private lemma isClosed_closedInterior_finiteDim [FiniteDimensional ℝ E] {d : ℕ}
    (T : Affine.Simplex ℝ E d) : IsClosed T.closedInterior :=
  (isCompact_closedInterior_finiteDim T).isClosed

/-- A conforming simplicial grid of `d`-simplices covering an open domain `Ω ⊆ E`. -/
structure IsSimplicialGrid {d : ℕ} {ι : Type*} (Ω : Set E)
    (T : ι → Affine.Simplex ℝ E d) : Prop where
  isOpen : IsOpen Ω
  subset_iUnion : Ω ⊆ ⋃ t : ι, (T t).closedInterior
  locallyFinite : LocallyFinite fun t : ι ↦ (T t).closedInterior
  conforming : ∀ t₁ t₂ : ι, t₁ ≠ t₂ → ((T t₁).closedInterior ∩ (T t₂).closedInterior = ∅) ∨
    (∃ (m : ℕ) (_ : m < d) (I₁ I₂ : Finset (Fin (d + 1)))
      (h₁ : I₁.card = m + 1) (_h₂ : I₂.card = m + 1),
      (T t₁).points '' (I₁ : Set (Fin (d + 1))) = (T t₂).points '' (I₂ : Set (Fin (d + 1))) ∧
      (T t₁).closedInterior ∩ (T t₂).closedInterior = ((T t₁).face h₁).closedInterior)

/-- Smart constructor for finite conforming simplicial grids. -/
theorem IsSimplicialGrid.of_finite {d : ℕ} {ι : Type*} [Finite ι] (Ω : Set E)
    (T : ι → Affine.Simplex ℝ E d) (hopen : IsOpen Ω) (hcov : Ω ⊆ ⋃ t : ι, (T t).closedInterior)
    (hconf : ∀ t₁ t₂ : ι, t₁ ≠ t₂ → ((T t₁).closedInterior ∩ (T t₂).closedInterior = ∅) ∨
      (∃ (m : ℕ) (_ : m < d) (I₁ I₂ : Finset (Fin (d + 1)))
        (h₁ : I₁.card = m + 1) (_h₂ : I₂.card = m + 1),
        (T t₁).points '' (I₁ : Set (Fin (d + 1))) = (T t₂).points '' (I₂ : Set (Fin (d + 1))) ∧
        (T t₁).closedInterior ∩ (T t₂).closedInterior = ((T t₁).face h₁).closedInterior)) :
    IsSimplicialGrid Ω T :=
  ⟨hopen, hcov, fun _ ↦ ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩, hconf⟩

/-- Distinct simplices in a conforming simplicial grid have disjoint open interiors. -/
theorem IsSimplicialGrid.disjoint_interior {d : ℕ} {ι : Type*} {Ω : Set E}
    {T : ι → Affine.Simplex ℝ E d} (hgrid : IsSimplicialGrid Ω T) {t₁ t₂ : ι} (hne : t₁ ≠ t₂) :
    Disjoint (T t₁).interior (T t₂).interior := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
  have hx : x ∈ (T t₁).closedInterior ∩ (T t₂).closedInterior :=
    ⟨(T t₁).interior_subset_closedInterior hx₁, (T t₂).interior_subset_closedInterior hx₂⟩
  rcases hgrid.conforming t₁ t₂ hne with hemp | ⟨m, hm, I₁, _, h₁, _, _, hinter⟩
  · rw [hemp] at hx; exact hx
  · exact Set.disjoint_left.mp ((T t₁).disjoint_interior_closedInterior_face (fun hu ↦ by
      have hc := congrArg Finset.card hu; rw [h₁, Finset.card_univ, Fintype.card_fin] at hc; omega)
      h₁) hx₁ (hinter ▸ hx)

/-- **Finite closed-cover $C^m$ gluing**. -/
theorem contDiffOn_of_finite_closed_cover {ι : Type*} (s : Finset ι) (A : ι → Set E)
    (hA : ∀ t ∈ s, IsClosed (A t)) {m : ℕ} (p : ι → E → ℝ)
    (hp : ∀ t ∈ s, ContDiff ℝ (m : ℕ∞ω) (p t)) {f : E → ℝ}
    (hf : ∀ t ∈ s, ∀ x ∈ A t, f x = p t x)
    (hmatch : ∀ t₁ ∈ s, ∀ t₂ ∈ s, ∀ k ≤ m, ∀ x ∈ A t₁ ∩ A t₂,
      iteratedFDeriv ℝ k (p t₁) x = iteratedFDeriv ℝ k (p t₂) x) :
    ContDiffOn ℝ (m : ℕ∞ω) f (⋃ t ∈ s, A t) := by
  classical
  let P : E → FormalMultilinearSeries ℝ E ℝ := fun x k ↦
    if h : ∃ t ∈ s, x ∈ A t then iteratedFDeriv ℝ k (p h.choose) x else 0
  have htaylor : ∀ t ∈ s, HasFTaylorSeriesUpToOn (m : ℕ∞ω) f P (A t) := fun t ht ↦ by
    refine (((hp t ht).contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ).mono
      (Set.subset_univ (A t)) |>.congr fun x hx ↦ hf t ht x hx).congr_series
        fun k hk x hx ↦ ?_
    have hex : ∃ t' ∈ s, x ∈ A t' := ⟨t, ht, hx⟩
    change iteratedFDerivWithin ℝ k (p t) Set.univ x = P x k
    rw [iteratedFDerivWithin_univ]; simp only [P, dite_eq_left hex]
    exact (hmatch hex.choose hex.choose_spec.1 t ht k (by exact_mod_cast hk) x
      ⟨hex.choose_spec.2, hx⟩).symm
  suffices h : ∀ u : Finset ι, (∀ t ∈ u, IsClosed (A t)) →
      (∀ t ∈ u, HasFTaylorSeriesUpToOn (m : ℕ∞ω) f P (A t)) →
      IsClosed (⋃ t ∈ u, A t) ∧ HasFTaylorSeriesUpToOn (m : ℕ∞ω) f P (⋃ t ∈ u, A t) from
    (h s hA htaylor).2.contDiffOn
  intro u; induction u using Finset.induction_on with
  | empty => intro _ _; simp [hasFTaylorSeriesUpToOn_empty]
  | @insert a u _ ih =>
    intro huc hut
    obtain ⟨hcu, htu⟩ := ih (fun t ht ↦ huc t (Finset.mem_insert_of_mem ht))
      (fun t ht ↦ hut t (Finset.mem_insert_of_mem ht))
    rw [show (⋃ t ∈ insert a u, A t) = A a ∪ ⋃ t ∈ u, A t by ext x; simp]
    exact ⟨(huc a (Finset.mem_insert_self a u)).union hcu,
      (hut a (Finset.mem_insert_self a u)).union_of_isClosed htu
        (huc a (Finset.mem_insert_self a u)) hcu⟩

/-- **Locally finite closed-cover $C^m$ gluing on an open set `Ω`**. -/
theorem contDiffOn_of_locallyFinite_closed_cover {ι : Type*} {Ω : Set E} (hΩ : IsOpen Ω)
    (A : ι → Set E) (hA_closed : ∀ t, IsClosed (A t)) (hA_lf : LocallyFinite A)
    (hcov : Ω ⊆ ⋃ t, A t) {m : ℕ} (p : ι → E → ℝ) (hp : ∀ t, ContDiff ℝ (m : ℕ∞ω) (p t))
    {f : E → ℝ} (hf : ∀ t, ∀ x ∈ A t ∩ Ω, f x = p t x)
    (hmatch : ∀ t₁ t₂, ∀ k ≤ m, ∀ x ∈ A t₁ ∩ A t₂ ∩ Ω,
      iteratedFDeriv ℝ k (p t₁) x = iteratedFDeriv ℝ k (p t₂) x) :
    ContDiffOn ℝ (m : ℕ∞ω) f Ω := fun x hxΩ ↦ by
  obtain ⟨U, hUx, hUfin⟩ := hA_lf x
  obtain ⟨U', hU'sub, hU'open, hxU'⟩ := _root_.mem_nhds_iff.mp hUx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hΩ.inter hU'open) x ⟨hxΩ, hxU'⟩
  have hcb_sub : Metric.closedBall x (ε / 2) ⊆ Ω ∩ U' :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  exact (((contDiffOn_of_finite_closed_cover hUfin.toFinset (fun t ↦ A t ∩ Metric.closedBall x
    (ε / 2)) (fun t _ ↦ (hA_closed t).inter Metric.isClosed_closedBall) p (fun t _ ↦ hp t)
    (fun t _ y hy ↦ hf t y ⟨hy.1, (hcb_sub hy.2).1⟩) (fun t₁ _ t₂ _ k hk y hy ↦
      hmatch t₁ t₂ k hk y ⟨⟨hy.1.1, hy.2.1⟩, (hcb_sub hy.1.2).1⟩)).mono
      (Metric.ball_subset_closedBall.trans fun y hy ↦ by
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hcov (hcb_sub hy).1)
        exact Set.mem_biUnion (hUfin.mem_toFinset.mpr ⟨y, ht, hU'sub (hcb_sub hy).2⟩)
          ⟨ht, hy⟩)).contDiffAt
    (Metric.ball_mem_nhds x (half_pos hε))).contDiffWithinAt

/-- **Global $C^m$ conformity on a simplicial grid**. -/
theorem IsSimplicialGrid.contDiffOn_of_face_iteratedFDeriv_eq [FiniteDimensional ℝ E] {d : ℕ}
    {ι : Type*} {Ω : Set E} {T : ι → Affine.Simplex ℝ E d} (hgrid : IsSimplicialGrid Ω T)
    {m : ℕ} (p : ι → E → ℝ) (hp : ∀ t, ContDiff ℝ (m : ℕ∞ω) (p t)) {f : E → ℝ}
    (hf : ∀ t, ∀ x ∈ (T t).closedInterior ∩ Ω, f x = p t x)
    (hface : ∀ t₁ t₂ : ι, t₁ ≠ t₂ → ∀ (m' : ℕ) (_ : m' < d) (I₁ I₂ : Finset (Fin (d + 1)))
        (h₁ : I₁.card = m' + 1) (_h₂ : I₂.card = m' + 1),
        (T t₁).points '' (I₁ : Set (Fin (d + 1))) = (T t₂).points '' (I₂ : Set (Fin (d + 1))) →
        (T t₁).closedInterior ∩ (T t₂).closedInterior = ((T t₁).face h₁).closedInterior →
        ∀ k ≤ m, ∀ x ∈ ((T t₁).face h₁).closedInterior,
          iteratedFDeriv ℝ k (p t₁) x = iteratedFDeriv ℝ k (p t₂) x) :
    ContDiffOn ℝ (m : ℕ∞ω) f Ω := by
  refine contDiffOn_of_locallyFinite_closed_cover hgrid.isOpen (fun t ↦ (T t).closedInterior)
    (fun t ↦ isClosed_closedInterior_finiteDim (T t)) hgrid.locallyFinite hgrid.subset_iUnion
    p hp hf fun t₁ t₂ k hk x ⟨⟨hx₁, hx₂⟩, _⟩ ↦ ?_
  by_cases heq : t₁ = t₂; · subst heq; rfl
  rcases hgrid.conforming t₁ t₂ heq with hemp | ⟨m', hm', I₁, I₂, h₁, h₂, hpts, hinter⟩
  · exact absurd (hemp ▸ ⟨hx₁, hx₂⟩ : x ∈ (∅ : Set E)) (Set.notMem_empty x)
  · exact hface t₁ t₂ heq m' hm' I₁ I₂ h₁ h₂ hpts hinter k hk x (hinter ▸ ⟨hx₁, hx₂⟩)

/-- Canonical glued function associated to `p : ι → E → ℝ` on a simplicial grid `T`. -/
@[nolint defsWithUnderscore]
noncomputable def gluedGridFun {d : ℕ} {ι : Type*} (T : ι → Affine.Simplex ℝ E d)
    (p : ι → E → ℝ) (x : E) : ℝ := by
  classical
  exact if h : ∃ t : ι, x ∈ (T t).closedInterior then p h.choose x else 0

theorem gluedGridFun_eq_of_agree {d : ℕ} {ι : Type*} (T : ι → Affine.Simplex ℝ E d)
    (p : ι → E → ℝ)
    (hagree : ∀ t₁ t₂, ∀ x ∈ (T t₁).closedInterior ∩ (T t₂).closedInterior, p t₁ x = p t₂ x)
    (t : ι) {x : E} (hx : x ∈ (T t).closedInterior) : gluedGridFun T p x = p t x := by
  classical
  have hex : ∃ t' : ι, x ∈ (T t').closedInterior := ⟨t, hx⟩
  simp only [gluedGridFun, dite_eq_left hex]; exact hagree hex.choose t x ⟨hex.choose_spec, hx⟩

/-- Boundedness of `Ω` for any finite simplicial grid covering `Ω`. -/
theorem IsSimplicialGrid.isBounded_of_finite [FiniteDimensional ℝ E] {d : ℕ} {ι : Type*}
    [Finite ι] {Ω : Set E} {T : ι → Affine.Simplex ℝ E d} (hgrid : IsSimplicialGrid Ω T) :
    Bornology.IsBounded Ω :=
  (isCompact_iUnion fun t ↦ isCompact_closedInterior_finiteDim (T t)).isBounded.subset
    hgrid.subset_iUnion

/-- Uniform bound on `Ω` for piecewise continuous functions on any locally finite simplicial grid
over a bounded domain `Ω`. -/
theorem IsSimplicialGrid.exists_bound_of_isBounded [FiniteDimensional ℝ E] {d : ℕ} {ι : Type*}
    {Ω : Set E} {T : ι → Affine.Simplex ℝ E d} (hgrid : IsSimplicialGrid Ω T)
    (hΩ : Bornology.IsBounded Ω) (p : ι → E → ℝ) (hp : ∀ t, Continuous (p t)) {f : E → ℝ}
    (hf : ∀ t, ∀ x ∈ (T t).closedInterior ∩ Ω, f x = p t x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ‖f x‖ ≤ C := by
  classical
  have hfin : {t : ι | ((T t).closedInterior ∩ closure Ω).Nonempty}.Finite := by
    choose U hUx hUfin using hgrid.locallyFinite
    obtain ⟨c, _, hcU⟩ := hΩ.isCompact_closure.elim_nhds_subcover U fun x _ ↦ hUx x
    refine (c.finite_toSet.biUnion fun x _ ↦ hUfin x).subset fun t ⟨y, hyT, hyΩ⟩ ↦ ?_
    obtain ⟨x, hxc, hxU⟩ := Set.mem_iUnion₂.mp (hcU hyΩ)
    exact Set.mem_biUnion hxc ⟨y, hyT, hxU⟩
  let s := hfin.toFinset
  have hbdd : ∀ t : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (T t).closedInterior, ‖p t x‖ ≤ C := fun t ↦ by
    obtain ⟨C, hC⟩ := (isCompact_closedInterior_finiteDim (T t)).exists_bound_of_continuousOn
      (hp t).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩
  choose C hC0 hC using hbdd
  refine ⟨∑ t ∈ s, C t, Finset.sum_nonneg fun t _ ↦ hC0 t, fun x hxΩ ↦ ?_⟩
  obtain ⟨t, htx⟩ := Set.mem_iUnion.mp (hgrid.subset_iUnion hxΩ)
  have hts : t ∈ s := hfin.mem_toFinset.mpr ⟨x, htx, subset_closure hxΩ⟩
  rw [hf t x ⟨htx, hxΩ⟩]
  exact (hC t x htx).trans (Finset.single_le_sum (fun t' _ ↦ hC0 t') hts)

/-- Boundedness on finite simplicial grids. -/
theorem IsSimplicialGrid.exists_bound_of_finite [FiniteDimensional ℝ E] {d : ℕ} {ι : Type*}
    [Finite ι] {Ω : Set E} {T : ι → Affine.Simplex ℝ E d} (hgrid : IsSimplicialGrid Ω T)
    (p : ι → E → ℝ) (hp : ∀ t, Continuous (p t)) {f : E → ℝ}
    (hf : ∀ t, ∀ x ∈ (T t).closedInterior ∩ Ω, f x = p t x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ‖f x‖ ≤ C :=
  hgrid.exists_bound_of_isBounded hgrid.isBounded_of_finite p hp hf

/-- **$L^p(\Omega)$ membership** (in particular $L^2(\Omega)$ for `p_exp = 2`) on any locally
finite simplicial grid over a bounded domain `Ω`. -/
theorem IsSimplicialGrid.memLp_of_contDiffOn_of_isBounded [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {d : ℕ} {ι : Type*} {Ω : Set E}
    {T : ι → Affine.Simplex ℝ E d} (hgrid : IsSimplicialGrid Ω T)
    (hΩ : Bornology.IsBounded Ω) {m : ℕ} (p : ι → E → ℝ)
    (hp : ∀ t, Continuous (p t)) {f : E → ℝ}
    (hf : ∀ t, ∀ x ∈ (T t).closedInterior ∩ Ω, f x = p t x)
    (hcd : ContDiffOn ℝ (m : ℕ∞ω) f Ω) (p_exp : ℝ≥0∞) : MemLp f p_exp (μ.restrict Ω) := by
  have : Fact (μ Ω < ⊤) := ⟨(measure_mono subset_closure).trans_lt
    hΩ.isCompact_closure.measure_lt_top⟩
  obtain ⟨C, _, hC⟩ := hgrid.exists_bound_of_isBounded hΩ p hp hf
  exact MemLp.of_bound (ContinuousOn.aestronglyMeasurable hcd.continuousOn
    hgrid.isOpen.measurableSet) C (ae_restrict_of_forall_mem hgrid.isOpen.measurableSet hC)

/-- **$L^p(\Omega)$ membership** (in particular $L^2(\Omega)$ for `p_exp = 2`) on finite grids. -/
theorem IsSimplicialGrid.memLp_of_contDiffOn_of_finite [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {d : ℕ} {ι : Type*} [Finite ι] {Ω : Set E}
    {T : ι → Affine.Simplex ℝ E d} (hgrid : IsSimplicialGrid Ω T) {m : ℕ} (p : ι → E → ℝ)
    (hp : ∀ t, Continuous (p t)) {f : E → ℝ}
    (hf : ∀ t, ∀ x ∈ (T t).closedInterior ∩ Ω, f x = p t x)
    (hcd : ContDiffOn ℝ (m : ℕ∞ω) f Ω) (p_exp : ℝ≥0∞) : MemLp f p_exp (μ.restrict Ω) :=
  hgrid.memLp_of_contDiffOn_of_isBounded μ hgrid.isBounded_of_finite p hp hf hcd p_exp
end SimplicialGridAndGluing

/-! ### 6. Non-Vacuity Witness -/

section Witnesses

/-- Vertices of the 3D tetrahedron witness with apex `(0, 0, s)`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessTetPts (s : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => 0 | 1 => EuclideanSpace.single 0 (1 : ℝ)
  | 2 => EuclideanSpace.single 1 (1 : ℝ) | 3 => EuclideanSpace.single 2 s

lemma witnessTetIndep {s : ℝ} (hs : s ≠ 0) : AffineIndependent ℝ (witnessTetPts s) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (witnessTetPts s) 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have hj := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u j) hg; rw [Fin.sum_univ_three] at hj
  simp only [Function.comp_apply, finSuccAboveEquiv_apply, vsub_eq_sub, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, witnessTetPts, sub_zero,
    EuclideanSpace.single, WithLp.ofLp_zero, Pi.zero_apply] at hj
  fin_cases j <;> [simpa using hj; simpa using hj;
    exact (mul_eq_zero.mp (by simpa using hj : g 2 * s = 0)).resolve_right hs]

/-- Reflection-symmetric 3D two-tetrahedron family `witnessTet`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessTet (b : Bool) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  if b then ⟨witnessTetPts 1, witnessTetIndep one_ne_zero⟩
  else ⟨witnessTetPts (-1), witnessTetIndep (neg_ne_zero.mpr one_ne_zero)⟩

theorem witnessTet_points_zero (b : Bool) : (witnessTet b).points 0 = 0 := by
  cases b <;> rfl

theorem witnessTet_points_one (b : Bool) :
    (witnessTet b).points 1 = EuclideanSpace.single 0 (1 : ℝ) := by
  cases b <;> rfl

theorem witnessTet_points_two (b : Bool) :
    (witnessTet b).points 2 = EuclideanSpace.single 1 (1 : ℝ) := by
  cases b <;> rfl

theorem witnessTet_points_three (b : Bool) :
    (witnessTet b).points 3 = EuclideanSpace.single 2 (if b then (1 : ℝ) else -1) := by
  cases b <;> rfl

private lemma witnessTet_points_ne_three {b₁ b₂ : Bool} {j : Fin 4} (hj : j ≠ 3) :
    (witnessTet b₁).points j = (witnessTet b₂).points j := by
  fin_cases j <;> [skip; skip; skip; exact absurd rfl hj] <;> cases b₁ <;> cases b₂ <;> rfl

private lemma witnessTet_coord2_sign {b : Bool} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (witnessTet b).closedInterior) : if b then 0 ≤ y 2 else y 2 ≤ 0 := by
  rcases hy with ⟨w, hw1, hw01, rfl⟩
  rw [Finset.univ.affineCombination_eq_linear_combination (w := w) _ hw1, Fin.sum_univ_four]
  cases b <;> simp [witnessTet, witnessTetPts, EuclideanSpace.single] <;> linarith [(hw01 3).1]

private lemma witnessTet_mem_closedInterior {b : Bool} {y : EuclideanSpace ℝ (Fin 3)}
    (h0 : 0 ≤ y 0) (h1 : 0 ≤ y 1) (h2 : if b then 0 ≤ y 2 else y 2 ≤ 0)
    (hs : y 0 + y 1 + (if b then y 2 else -y 2) ≤ 1) : y ∈ (witnessTet b).closedInterior := by
  let z : ℝ := if b then y 2 else -y 2; let w : Fin 4 → ℝ := ![1 - y 0 - y 1 - z, y 0, y 1, z]
  have hz : 0 ≤ z := by cases b <;> simp [z] at h2 ⊢ <;> linarith
  have hzs : y 0 + y 1 + z ≤ 1 := by cases b <;> simp [z] at hs ⊢ <;> linarith
  have hw1 : ∑ i : Fin 4, w i = 1 := by simp [w, Fin.sum_univ_four]; ring
  refine ⟨w, hw1, fun i ↦ by fin_cases i <;> simp [w] <;> constructor <;> linarith, ?_⟩
  rw [Finset.univ.affineCombination_eq_linear_combination (w := w) _ hw1]; ext i
  fin_cases i <;> cases b <;>
    simp [witnessTet, witnessTetPts, w, z, Fin.sum_univ_four, EuclideanSpace.single]

private lemma witnessTet_ball_mem_interior : WithLp.toLp 2 ![1 / 4, 1 / 4, 0] ∈
    interior ((witnessTet true).closedInterior ∪ (witnessTet false).closedInterior) := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 1 / 4, 0]
  refine (interior_maximal (fun y hy ↦ ?_) Metric.isOpen_ball)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))
  have hd : ∀ i : Fin 3, |y i - x₀ i| < 1 / 8 := fun i ↦
    (PiLp.norm_apply_le (y - x₀) i).trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hy)
  obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 0)
  obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 1)
  obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 2)
  by_cases hy2 : 0 ≤ y 2 <;> [exact Or.inl <| witnessTet_mem_closedInterior (by linarith)
    (by linarith) (by simp [hy2]) (by simp; linarith); exact Or.inr <|
    witnessTet_mem_closedInterior (by linarith) (by linarith) (by simp; linarith)
      (by simp; linarith)]

/-- `witnessTet` forms a conforming 3D simplicial grid on `Ω`. -/
theorem witnessTet_isSimplicialGrid : IsSimplicialGrid
    (interior ((witnessTet true).closedInterior ∪ (witnessTet false).closedInterior))
    witnessTet := by
  let I : Finset (Fin 4) := {0, 1, 2}; have hI : I.card = 2 + 1 := by decide
  have hface_pts : ((witnessTet true).face hI).points = ((witnessTet false).face hI).points := by
    ext i : 1; simp only [Affine.Simplex.face_points]
    exact witnessTet_points_ne_three fun h ↦ by
      have hm := Finset.orderEmbOfFin_mem I hI i; rw [h] at hm; simp [I] at hm
  have hinter : (witnessTet true).closedInterior ∩ (witnessTet false).closedInterior =
      ((witnessTet true).face hI).closedInterior := by
    refine Set.Subset.antisymm (fun y ⟨hyT, hyF⟩ ↦ ?_) fun y hy ↦ ?_
    · have hy2 : y 2 = 0 := le_antisymm (by simpa using witnessTet_coord2_sign hyF)
        (by simpa using witnessTet_coord2_sign hyT)
      rcases hyT with ⟨w, hw1, hw01, rfl⟩
      have hw3 : w 3 = 0 := by
        rw [Finset.univ.affineCombination_eq_linear_combination (w := w) _ hw1] at hy2
        simpa [witnessTet, witnessTetPts, Fin.sum_univ_four, EuclideanSpace.single] using hy2
      rw [(witnessTet true).affineCombination_mem_closedInterior_face_iff_mem_Icc hI hw1]
      exact ⟨fun i _ ↦ hw01 i, fun i hi ↦ by fin_cases i <;> simp_all [I]⟩
    · refine ⟨(witnessTet true).closedInterior_face_subset_closedInterior _ hy, ?_⟩
      rcases hy with ⟨w, hw1, hw01, rfl⟩; rw [hface_pts]
      exact (witnessTet false).closedInterior_face_subset_closedInterior _ ⟨w, hw1, hw01, rfl⟩
  refine IsSimplicialGrid.of_finite _ witnessTet isOpen_interior (interior_subset.trans fun _ h ↦
    h.elim (fun hT ↦ ⟨_, ⟨true, rfl⟩, hT⟩) (fun hF ↦ ⟨_, ⟨false, rfl⟩, hF⟩))
    fun b₁ b₂ hne ↦ Or.inr ⟨2, by decide, I, I, hI, hI, ?_, ?_⟩
  · ext z; exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h ▸ (witnessTet_points_ne_three
        (by intro e; subst e; simp [I] at hj)).symm⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h ▸
        witnessTet_points_ne_three (by intro e; subst e; simp [I] at hj)⟩⟩
  · have hf_eq : (witnessTet true).face hI = (witnessTet false).face hI :=
      Affine.Simplex.ext (fun i ↦ congrFun hface_pts i)
    cases b₁ <;> cases b₂ <;> [exact absurd rfl hne; rw [Set.inter_comm, hinter, hf_eq];
      exact hinter; exact absurd rfl hne]

/-- **3D two-tetrahedron simplicial grid non-vacuity witness**. -/
theorem exists_nonempty_isSimplicialGrid_euclidean_three :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3)))
      (T : Bool → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3),
      Ω.Nonempty ∧ IsSimplicialGrid Ω T :=
  ⟨_, witnessTet, ⟨_, witnessTet_ball_mem_interior⟩, witnessTet_isSimplicialGrid⟩
end Witnesses

end Papers.arxiv_2202_05837

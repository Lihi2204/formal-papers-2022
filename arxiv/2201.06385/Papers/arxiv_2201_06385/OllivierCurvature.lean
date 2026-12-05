/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Renaud Lambiotte,
   "Discrete curvature on graphs from the effective resistance", arXiv:2201.06385 (v3),
   https://arxiv.org/abs/2201.06385v3, DOI: https://doi.org/10.1088/2632-072x/ac730d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Papers.arxiv_2201_06385.HeatAndVariance

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Resistance Ollivier–Ricci and Lin–Lu–Yau Curvature (`arXiv:2201.06385v3`)

Formalization of Section 4.2.2 and Appendix D.2 of Devriendt & Lambiotte,
*Discrete curvature on graphs from the effective resistance* (`main_arXiv.tex`,
`arXiv:2201.06385v3`):
the resistance metric space wrapper `WithResistanceMetric`, lazy and degree-normalized lazy
random walks on finite resistor networks, primal discrete-coupling and Kantorovich–Rubinstein
bounds, resistance Ollivier–Ricci curvature `resistanceOllivierRicci` and Proposition 2
(lower bound by `linkCurvature` and cut-link equality via bridge resistance additivity), and
degree-normalized Lin–Lu–Yau curvature `resistanceLLYCurvature`.

## Main declarations

- **Resistance metric wrapper & lazy random walks**:
  `Papers.arxiv_2201_06385.WithResistanceMetric`,
  `Papers.arxiv_2201_06385.toResistanceMetric`,
  `Papers.arxiv_2201_06385.ofResistanceMetric`,
  `Papers.arxiv_2201_06385.instMetricSpaceWithResistanceMetric`,
  `Papers.arxiv_2201_06385.lipschitzWith_one_withResistanceMetric_iff`,
  `Papers.arxiv_2201_06385.lazyWalkVec`,
  `Papers.arxiv_2201_06385.isGraphDistribution_lazyWalkVec`,
  `Papers.arxiv_2201_06385.isWeightVec_lazyWalkVec`,
  `Papers.arxiv_2201_06385.lazyWalkMeasure`,
  `Papers.arxiv_2201_06385.normalizedLazyWalkVec`,
  `Papers.arxiv_2201_06385.isGraphDistribution_normalizedLazyWalkVec`,
  `Papers.arxiv_2201_06385.isWeightVec_normalizedLazyWalkVec`,
  `Papers.arxiv_2201_06385.normalizedLazyWalkMeasure`,
  `Papers.arxiv_2201_06385.wassersteinEDist_lazyWalkMeasure_ne_top`,
  `Papers.arxiv_2201_06385.wassersteinEDist_lazyWalkMeasure_le_of_isDiscreteCoupling`,
  `Papers.arxiv_2201_06385.le_wassersteinEDist_lazyWalkMeasure_of_lipschitz`.
- **Ollivier–Ricci curvature & Proposition 2**:
  `Papers.arxiv_2201_06385.resistanceOllivierRicci`,
  `Papers.arxiv_2201_06385.tendsto_resistanceOllivierRicci`,
  `Papers.arxiv_2201_06385.wassersteinEDist_lazyWalkMeasure_le`,
  `Papers.arxiv_2201_06385.linkCurvature_le_resistanceOllivierRicci`,
  `Papers.arxiv_2201_06385.effectiveResistance_bridge_split`,
  `Papers.arxiv_2201_06385.wassersteinEDist_lazyWalkMeasure_ge_of_isBridge`,
  `Papers.arxiv_2201_06385.resistanceOllivierRicci_eq_linkCurvature_of_isBridge`.
- **Degree-normalized Lin–Lu–Yau curvature**:
  `Papers.arxiv_2201_06385.resistanceLLYCurvature`,
  `Papers.arxiv_2201_06385.tendsto_resistanceLLYCurvature`,
  `Papers.arxiv_2201_06385.wassersteinEDist_normalizedLazyWalkMeasure_le`,
  `Papers.arxiv_2201_06385.normalizedLinkCurvature_le_resistanceLLYCurvature`,
  `Papers.arxiv_2201_06385.resistanceLLYCurvature_eq_of_isBridge`.

## Source correspondence

`main_arXiv.tex`:
- §4.2.2 (`\label{SSS 2: OR curvature}`, L369–401) & App. D.2 (`\label{A: correspondence with
  Ollivier curvature}`, L807–850): lazy random walks, `resistanceOllivierRicci`,
  `tendsto_resistanceOllivierRicci`, `\eqref{eq: bound for wasserstein}`, Proposition 2
  (`\label{prop: bounds for OR curvature}`, `linkCurvature_le_resistanceOllivierRicci`,
  `resistanceOllivierRicci_eq_linkCurvature_of_isBridge`), and
  `\eqref{eq: OR curvature and degree-normalized curvature}` (`resistanceLLYCurvature`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_06385

open Filter MeasureTheory Set Topology ElectricalNetwork
open scoped ENNReal NNReal BigOperators

/-! ### 1. Resistance Metric Wrapper and Lazy Random Walks -/

section WithResistanceMetric

variable {V : Type*} (N : ResistorNetwork V) (hconn : N.Connected)

/-- Vertex type `V` equipped with the effective-resistance metric `N.effectiveResistance` and
the discrete measurable structure. -/
def WithResistanceMetric (_N : ResistorNetwork V) (_hconn : _N.Connected) : Type _ := V

/-- Canonical equivalence sending vertices of `N` into `WithResistanceMetric N hconn`. -/
def toResistanceMetric : V ≃ WithResistanceMetric N hconn := Equiv.refl V

/-- Canonical equivalence reading vertices back from `WithResistanceMetric N hconn`. -/
def ofResistanceMetric : WithResistanceMetric N hconn ≃ V := (toResistanceMetric N hconn).symm

/-- `ofResistanceMetric` is left inverse to `toResistanceMetric`. -/
@[simp, grind =]
theorem ofResistanceMetric_toResistanceMetric (v : V) :
    ofResistanceMetric N hconn (toResistanceMetric N hconn v) = v := rfl

/-- `toResistanceMetric` is left inverse to `ofResistanceMetric`. -/
@[simp, grind =]
theorem toResistanceMetric_ofResistanceMetric (x : WithResistanceMetric N hconn) :
    toResistanceMetric N hconn (ofResistanceMetric N hconn x) = x := rfl

/-- Symmetry of `toResistanceMetric` equals `ofResistanceMetric`. -/
@[simp] theorem toResistanceMetric_symm_eq :
    (toResistanceMetric N hconn).symm = ofResistanceMetric N hconn := rfl

/-- Symmetry of `ofResistanceMetric` equals `toResistanceMetric`. -/
@[simp] theorem ofResistanceMetric_symm_eq :
    (ofResistanceMetric N hconn).symm = toResistanceMetric N hconn := rfl

/-- Canonical `MetricSpace` structure on `WithResistanceMetric N hconn` induced by
`N.effectiveResistance`. -/
noncomputable instance instMetricSpaceWithResistanceMetric [Fintype V] :
    MetricSpace (WithResistanceMetric N hconn) where
  dist x y := N.effectiveResistance (ofResistanceMetric N hconn x) (ofResistanceMetric N hconn y)
  dist_self x := N.effectiveResistance_self _
  dist_comm x y := N.effectiveResistance_symm _ _
  dist_triangle x y z :=
    effectiveResistance_triangle_of_reachable N (hconn.preconnected _ _) (hconn.preconnected _ _)
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have hinj : ofResistanceMetric N hconn x ≠ ofResistanceMetric N hconn y :=
      fun heq ↦ hne ((ofResistanceMetric N hconn).injective heq)
    exact (N.effectiveResistance_pos_of_ne_of_reachable hinj (hconn.preconnected _ _)).ne' h

/-- Distance on `WithResistanceMetric N hconn` equals `N.effectiveResistance`. -/
@[simp, grind =]
theorem dist_withResistanceMetric [Fintype V] (x y : WithResistanceMetric N hconn) :
    dist x y =
      N.effectiveResistance (ofResistanceMetric N hconn x) (ofResistanceMetric N hconn y) := rfl

/-- Extended distance on `WithResistanceMetric N hconn` equals
`ENNReal.ofReal (N.effectiveResistance _ _)`. -/
@[simp, grind =]
theorem edist_withResistanceMetric [Fintype V] (x y : WithResistanceMetric N hconn) :
    EDist.edist x y = ENNReal.ofReal
      (N.effectiveResistance (ofResistanceMetric N hconn x) (ofResistanceMetric N hconn y)) :=
  edist_dist x y

/-- Discrete measurable space on `WithResistanceMetric N hconn`. -/
instance instMeasurableSpaceWithResistanceMetric :
    MeasurableSpace (WithResistanceMetric N hconn) := ⊤

/-- Every set on `WithResistanceMetric N hconn` is measurable. -/
instance instDiscreteMeasurableSpaceWithResistanceMetric :
    DiscreteMeasurableSpace (WithResistanceMetric N hconn) := ⟨fun _ ↦ trivial⟩

/-- Finiteness transfers from `V` to `WithResistanceMetric N hconn`. -/
instance instFintypeWithResistanceMetric [Fintype V] :
    Fintype (WithResistanceMetric N hconn) :=
  Fintype.ofEquiv V (toResistanceMetric N hconn)

/-- A real function on `WithResistanceMetric N hconn` is `1`-Lipschitz iff differences are bounded
by effective resistance. -/
theorem lipschitzWith_one_withResistanceMetric_iff [Fintype V]
    {f : WithResistanceMetric N hconn → ℝ} :
    LipschitzWith 1 f ↔
      ∀ x y : V, |f (toResistanceMetric N hconn x) - f (toResistanceMetric N hconn y)| ≤
        N.effectiveResistance x y := by
  refine ⟨fun hf x y ↦ ?_, fun hf ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · simpa [Real.dist_eq] using
      hf.dist_le_mul (toResistanceMetric N hconn x) (toResistanceMetric N hconn y)
  · simpa [Real.dist_eq, one_mul] using
      hf (ofResistanceMetric N hconn x) (ofResistanceMetric N hconn y)

end WithResistanceMetric

section LazyWalks

variable {V : Type*} [Fintype V]

/-- Lazy random walk transition vector `μ_{t, i} = (I - t Q) e_i` starting at vertex `i`. -/
noncomputable def lazyWalkVec (N : ResistorNetwork V) (t : ℝ) (i : V) : V → ℝ := by
  classical
  exact ((1 : Matrix V V ℝ) - t • N.laplacianMatrix).mulVec (Pi.single i (1 : ℝ))

/-- Definitional equation for `lazyWalkVec`. -/
theorem lazyWalkVec_def (N : ResistorNetwork V) (t : ℝ) (i : V) :
    lazyWalkVec N t i = by
      classical
      exact ((1 : Matrix V V ℝ) - t • N.laplacianMatrix).mulVec (Pi.single i (1 : ℝ)) := rfl

/-- Matrix-vector form of `lazyWalkVec` when `[DecidableEq V]` is available. -/
theorem lazyWalkVec_eq_mulVec [DecidableEq V] (N : ResistorNetwork V) (t : ℝ) (i : V) :
    lazyWalkVec N t i =
      ((1 : Matrix V V ℝ) - t • N.laplacianMatrix).mulVec (Pi.single i (1 : ℝ)) := by
  rw [lazyWalkVec_def]; congr!

/-- Entrywise evaluation of `lazyWalkVec`. -/
@[simp, grind =]
theorem lazyWalkVec_apply [DecidableEq V] (N : ResistorNetwork V) (t : ℝ) (i j : V) :
    lazyWalkVec N t i j =
      if j = i then 1 - t * weightedDegree N i else t * N.conductance i j := by
  rw [lazyWalkVec_eq_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hji : j = i
  · subst hji
    rw [N.laplacianMatrix_apply_diag, ← weightedDegree_def, ite_eq_left rfl, ite_eq_left rfl]
  · rw [N.laplacianMatrix_apply_ne hji, N.conductance_symm j i, ite_eq_right hji, ite_eq_right hji]
    ring

/-- Diagonal entry of `lazyWalkVec`. -/
theorem lazyWalkVec_apply_self (N : ResistorNetwork V) (t : ℝ) (i : V) :
    lazyWalkVec N t i i = 1 - t * weightedDegree N i := by
  classical simp

/-- Off-diagonal entry of `lazyWalkVec`. -/
theorem lazyWalkVec_apply_of_ne (N : ResistorNetwork V) (t : ℝ) {i j : V} (hji : j ≠ i) :
    lazyWalkVec N t i j = t * N.conductance i j := by
  classical simp [hji]

/-- At laziness parameter `t = 0`, `lazyWalkVec` is the point mass `Pi.single i 1`. -/
@[simp]
theorem lazyWalkVec_zero [DecidableEq V] (N : ResistorNetwork V) (i : V) :
    lazyWalkVec N 0 i = Pi.single i (1 : ℝ) := by
  ext j; by_cases hji : j = i <;> simp [hji]

private lemma sum_col_laplacian [DecidableEq V] (N : ResistorNetwork V) (i : V) :
    ∑ j : V, N.laplacianMatrix j i = 0 := by
  have hsym : ∑ j : V, N.laplacianMatrix j i = ∑ j : V, N.laplacianMatrix i j :=
    Finset.sum_congr rfl fun j _ ↦ by
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun N.laplacianMatrix_transpose.symm j) i
  rw [hsym]
  simpa [Matrix.mulVec, dotProduct] using congrFun (N.laplacianMatrix_mulVec_const 1) i

/-- Entries of `lazyWalkVec` sum to `1` for every `t`. -/
theorem sum_lazyWalkVec (N : ResistorNetwork V) (t : ℝ) (i : V) :
    ∑ j : V, lazyWalkVec N t i j = 1 := by
  classical
  have hterm : ∀ j : V, lazyWalkVec N t i j =
      (if j = i then (1 : ℝ) else 0) - t * N.laplacianMatrix j i := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [lazyWalkVec_apply_self, N.laplacianMatrix_apply_diag, ← weightedDegree_def]
      simp
    · rw [lazyWalkVec_apply_of_ne N t hji, N.laplacianMatrix_apply_ne hji, N.conductance_symm j i]
      simp only [hji, ite_false, zero_sub, mul_neg, neg_neg]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum, sum_col_laplacian, mul_zero, sub_zero]

/-- Nonnegativity of `lazyWalkVec t i` for `0 ≤ t` and `t * k_i ≤ 1`. -/
theorem lazyWalkVec_nonneg {N : ResistorNetwork V} {t : ℝ} {i : V} (ht0 : 0 ≤ t)
    (htk : t * weightedDegree N i ≤ 1) (j : V) : 0 ≤ lazyWalkVec N t i j := by
  by_cases hji : j = i
  · subst hji; rw [lazyWalkVec_apply_self]; linarith
  · rw [lazyWalkVec_apply_of_ne N t hji]; exact mul_nonneg ht0 (N.conductance_nonneg i j)

/-- `lazyWalkVec t i` is a graph probability distribution for `0 ≤ t` and `t * k_i ≤ 1`. -/
theorem isGraphDistribution_lazyWalkVec {N : ResistorNetwork V} {t : ℝ} {i : V} (ht0 : 0 ≤ t)
    (htk : t * weightedDegree N i ≤ 1) : IsGraphDistribution (lazyWalkVec N t i) := by
  rw [isGraphDistribution_iff]; exact ⟨lazyWalkVec_nonneg ht0 htk, sum_lazyWalkVec N t i⟩

/-- `lazyWalkVec t i` is a `MeasureTheory.IsWeightVec` for `0 ≤ t` and `t * k_i ≤ 1`. -/
theorem isWeightVec_lazyWalkVec {N : ResistorNetwork V} {t : ℝ} {i : V} (ht0 : 0 ≤ t)
    (htk : t * weightedDegree N i ≤ 1) : MeasureTheory.IsWeightVec (lazyWalkVec N t i) :=
  ⟨lazyWalkVec_nonneg ht0 htk, sum_lazyWalkVec N t i⟩

/-- Degree-normalized lazy random walk vector `ν_{t, i} = (I - t Q diag(k)⁻¹) e_i`. -/
noncomputable def normalizedLazyWalkVec (N : ResistorNetwork V) (t : ℝ) (i : V) : V → ℝ := by
  classical
  exact ((1 : Matrix V V ℝ) - t • (N.laplacianMatrix *
    Matrix.diagonal (fun x ↦ (weightedDegree N x)⁻¹))).mulVec (Pi.single i (1 : ℝ))

/-- Definitional equation for `normalizedLazyWalkVec`. -/
theorem normalizedLazyWalkVec_def (N : ResistorNetwork V) (t : ℝ) (i : V) :
    normalizedLazyWalkVec N t i = by
      classical
      exact ((1 : Matrix V V ℝ) - t • (N.laplacianMatrix *
        Matrix.diagonal (fun x ↦ (weightedDegree N x)⁻¹))).mulVec (Pi.single i (1 : ℝ)) := rfl

/-- Matrix-vector form of `normalizedLazyWalkVec` when `[DecidableEq V]` is available. -/
theorem normalizedLazyWalkVec_eq_mulVec [DecidableEq V] (N : ResistorNetwork V) (t : ℝ) (i : V) :
    normalizedLazyWalkVec N t i = ((1 : Matrix V V ℝ) - t • (N.laplacianMatrix *
      Matrix.diagonal (fun x ↦ (weightedDegree N x)⁻¹))).mulVec (Pi.single i (1 : ℝ)) := by
  rw [normalizedLazyWalkVec_def]; congr!

/-- `normalizedLazyWalkVec t i` coincides with `lazyWalkVec (t * (weightedDegree i)⁻¹) i`. -/
theorem normalizedLazyWalkVec_eq_lazyWalkVec (N : ResistorNetwork V) (t : ℝ) (i : V) :
    normalizedLazyWalkVec N t i = lazyWalkVec N (t * (weightedDegree N i)⁻¹) i := by
  classical
  rw [normalizedLazyWalkVec_eq_mulVec, lazyWalkVec_eq_mulVec]
  ext j
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
  have hdiag : (Matrix.diagonal fun x : V ↦ (weightedDegree N x)⁻¹).mulVec (Pi.single i (1 : ℝ)) =
      (weightedDegree N i)⁻¹ • Pi.single i (1 : ℝ) := by
    ext x
    rw [Matrix.mulVec_diagonal]
    by_cases hxi : x = i <;> simp [hxi]
  rw [hdiag, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Entrywise evaluation of `normalizedLazyWalkVec`. -/
@[simp, grind =]
theorem normalizedLazyWalkVec_apply [DecidableEq V] (N : ResistorNetwork V) (t : ℝ) (i j : V) :
    normalizedLazyWalkVec N t i j =
      if j = i then 1 - t * (weightedDegree N i * (weightedDegree N i)⁻¹)
      else t * N.conductance i j * (weightedDegree N i)⁻¹ := by
  rw [normalizedLazyWalkVec_eq_lazyWalkVec, lazyWalkVec_apply]
  by_cases hji : j = i <;> simp [hji, mul_assoc, mul_comm, mul_left_comm]

/-- Entries of `normalizedLazyWalkVec` sum to `1` for every `t`. -/
theorem sum_normalizedLazyWalkVec (N : ResistorNetwork V) (t : ℝ) (i : V) :
    ∑ j : V, normalizedLazyWalkVec N t i j = 1 := by
  rw [normalizedLazyWalkVec_eq_lazyWalkVec]; exact sum_lazyWalkVec N _ i

private lemma mul_inv_mul_le_one {k t : ℝ} (hk : 0 ≤ k) (ht1 : t ≤ 1) : t * k⁻¹ * k ≤ 1 := by
  rcases eq_or_lt_of_le hk with rfl | hkpos
  · simp
  · rw [mul_assoc, inv_mul_cancel₀ hkpos.ne', mul_one]; exact ht1

/-- `normalizedLazyWalkVec t i` is a graph distribution for `0 ≤ t ≤ 1`. -/
theorem isGraphDistribution_normalizedLazyWalkVec {N : ResistorNetwork V} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : V) : IsGraphDistribution (normalizedLazyWalkVec N t i) := by
  rw [normalizedLazyWalkVec_eq_lazyWalkVec]
  exact isGraphDistribution_lazyWalkVec
    (mul_nonneg ht0 (inv_nonneg.mpr (weightedDegree_nonneg N i)))
    (mul_inv_mul_le_one (weightedDegree_nonneg N i) ht1)

/-- `normalizedLazyWalkVec t i` is a `MeasureTheory.IsWeightVec` for `0 ≤ t ≤ 1`. -/
theorem isWeightVec_normalizedLazyWalkVec {N : ResistorNetwork V} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : V) :
    MeasureTheory.IsWeightVec (normalizedLazyWalkVec N t i) := by
  rw [normalizedLazyWalkVec_eq_lazyWalkVec]
  exact isWeightVec_lazyWalkVec
    (mul_nonneg ht0 (inv_nonneg.mpr (weightedDegree_nonneg N i)))
    (mul_inv_mul_le_one (weightedDegree_nonneg N i) ht1)

/-- Lazy random walk probability measure `μ_{t, i}` on `WithResistanceMetric N hconn`. -/
noncomputable def lazyWalkMeasure (N : ResistorNetwork V) (hconn : N.Connected)
    (t : ℝ) (i : V) : Measure (WithResistanceMetric N hconn) :=
  MeasureTheory.finiteProbMeasure (toResistanceMetric N hconn) (lazyWalkVec N t i)

/-- Definitional equation for `lazyWalkMeasure`. -/
theorem lazyWalkMeasure_def (N : ResistorNetwork V) (hconn : N.Connected) (t : ℝ) (i : V) :
    lazyWalkMeasure N hconn t i =
      MeasureTheory.finiteProbMeasure (toResistanceMetric N hconn) (lazyWalkVec N t i) := rfl

/-- `lazyWalkMeasure` is a probability measure whenever `0 ≤ t` and `t * k_i ≤ 1`. -/
theorem isProbabilityMeasure_lazyWalkMeasure {N : ResistorNetwork V} (hconn : N.Connected)
    {t : ℝ} {i : V} (ht0 : 0 ≤ t) (htk : t * weightedDegree N i ≤ 1) :
    IsProbabilityMeasure (lazyWalkMeasure N hconn t i) :=
  MeasureTheory.isProbabilityMeasure_finiteProbMeasure _ (isWeightVec_lazyWalkVec ht0 htk)

/-- Bochner integration against `lazyWalkMeasure`. -/
theorem integral_lazyWalkMeasure {N : ResistorNetwork V} (hconn : N.Connected)
    {t : ℝ} {i : V} (ht0 : 0 ≤ t) (htk : t * weightedDegree N i ≤ 1)
    (f : WithResistanceMetric N hconn → ℝ) :
    ∫ x, f x ∂(lazyWalkMeasure N hconn t i) =
      ∑ j : V, lazyWalkVec N t i j * f (toResistanceMetric N hconn j) := by
  rw [lazyWalkMeasure_def, MeasureTheory.integral_finiteProbMeasure _
    (lazyWalkVec_nonneg ht0 htk)]
  rfl

/-- Normalized lazy random walk probability measure `ν_{t, i}` on `WithResistanceMetric N hconn`. -/
noncomputable def normalizedLazyWalkMeasure (N : ResistorNetwork V) (hconn : N.Connected)
    (t : ℝ) (i : V) : Measure (WithResistanceMetric N hconn) :=
  MeasureTheory.finiteProbMeasure (toResistanceMetric N hconn) (normalizedLazyWalkVec N t i)

/-- Definitional equation for `normalizedLazyWalkMeasure`. -/
theorem normalizedLazyWalkMeasure_def (N : ResistorNetwork V) (hconn : N.Connected)
    (t : ℝ) (i : V) :
    normalizedLazyWalkMeasure N hconn t i =
      MeasureTheory.finiteProbMeasure (toResistanceMetric N hconn)
        (normalizedLazyWalkVec N t i) := rfl

/-- `normalizedLazyWalkMeasure hconn t i` equals
`lazyWalkMeasure hconn (t * (weightedDegree i)⁻¹) i`. -/
theorem normalizedLazyWalkMeasure_eq_lazyWalkMeasure (N : ResistorNetwork V) (hconn : N.Connected)
    (t : ℝ) (i : V) :
    normalizedLazyWalkMeasure N hconn t i =
      lazyWalkMeasure N hconn (t * (weightedDegree N i)⁻¹) i := by
  rw [normalizedLazyWalkMeasure_def, lazyWalkMeasure_def, normalizedLazyWalkVec_eq_lazyWalkVec]

/-- `normalizedLazyWalkMeasure` is a probability measure whenever `0 ≤ t ≤ 1`. -/
theorem isProbabilityMeasure_normalizedLazyWalkMeasure {N : ResistorNetwork V}
    (hconn : N.Connected) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : V) :
    IsProbabilityMeasure (normalizedLazyWalkMeasure N hconn t i) :=
  MeasureTheory.isProbabilityMeasure_finiteProbMeasure _
    (isWeightVec_normalizedLazyWalkVec ht0 ht1 i)

/-- Bochner integration against `normalizedLazyWalkMeasure`. -/
theorem integral_normalizedLazyWalkMeasure {N : ResistorNetwork V} (hconn : N.Connected)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : V) (f : WithResistanceMetric N hconn → ℝ) :
    ∫ x, f x ∂(normalizedLazyWalkMeasure N hconn t i) =
      ∑ j : V, normalizedLazyWalkVec N t i j * f (toResistanceMetric N hconn j) := by
  rw [normalizedLazyWalkMeasure_eq_lazyWalkMeasure, integral_lazyWalkMeasure hconn
    (mul_nonneg ht0 (inv_nonneg.mpr (weightedDegree_nonneg N i)))
    (mul_inv_mul_le_one (weightedDegree_nonneg N i) ht1)]
  simp only [normalizedLazyWalkVec_eq_lazyWalkVec]

end LazyWalks

/-! ### 2. Primal Coupling, Kantorovich Duality, and Ollivier–Ricci Curvature (§4.2.2 & App. D.2) -/

section OptimalTransportHelpers

variable {V : Type*} [Fintype V]

private lemma sum_ofReal_mul_edist_withResistanceMetric {N : ResistorNetwork V}
    (hconn : N.Connected) (W : V → V → ℝ) (hW : ∀ x y, 0 ≤ W x y) :
    (∑ x : V, ∑ y : V, ENNReal.ofReal (W x y) *
        EDist.edist (toResistanceMetric N hconn x) (toResistanceMetric N hconn y)) =
      ENNReal.ofReal (∑ x : V, ∑ y : V, W x y * N.effectiveResistance x y) := by
  simp only [edist_withResistanceMetric, ofResistanceMetric_toResistanceMetric]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (hW x y) (N.effectiveResistance_nonneg x y))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
    mul_nonneg (hW x y) (N.effectiveResistance_nonneg x y))]
  exact Finset.sum_congr rfl fun y _ ↦ (ENNReal.ofReal_mul (hW x y)).symm

/-- Every discrete coupling matrix `W` between `lazyWalkVec s₁ i` and `lazyWalkVec s₂ j`
upper-bounds the `1`-Wasserstein distance by its resistance transport cost. -/
theorem wassersteinEDist_lazyWalkMeasure_le_of_isDiscreteCoupling {N : ResistorNetwork V}
    (hconn : N.Connected) {s₁ s₂ : ℝ} {i j : V} {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling (lazyWalkVec N s₁ i) (lazyWalkVec N s₂ j) W) :
    (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn s₁ i) (lazyWalkMeasure N hconn s₂ j)).toReal ≤
      ∑ x : V, ∑ y : V, W x y * N.effectiveResistance x y := by
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (toResistanceMetric N hconn) (toResistanceMetric N hconn) hW
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, ← lazyWalkMeasure_def] at hle
  rw [sum_ofReal_mul_edist_withResistanceMetric hconn W hW.nonneg] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (hW.nonneg x y) (N.effectiveResistance_nonneg x y))] at hreal

/-- The `1`-Wasserstein distance between valid lazy walk measures is finite (`≠ ⊤`). -/
theorem wassersteinEDist_lazyWalkMeasure_ne_top {N : ResistorNetwork V} (hconn : N.Connected)
    {s₁ s₂ : ℝ} {i j : V} (hs₁0 : 0 ≤ s₁) (hs₁k : s₁ * weightedDegree N i ≤ 1)
    (hs₂0 : 0 ≤ s₂) (hs₂k : s₂ * weightedDegree N j ≤ 1) :
    TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn s₁ i) (lazyWalkMeasure N hconn s₂ j) ≠ ⊤ := by
  have hW := MeasureTheory.isDiscreteCoupling_mul
    (isWeightVec_lazyWalkVec hs₁0 hs₁k) (isWeightVec_lazyWalkVec hs₂0 hs₂k)
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (toResistanceMetric N hconn) (toResistanceMetric N hconn) hW
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, ← lazyWalkMeasure_def] at hle
  rw [sum_ofReal_mul_edist_withResistanceMetric hconn _ hW.nonneg] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- **Weak Kantorovich–Rubinstein duality for lazy walk measures**: any `1`-Lipschitz real function
with respect to `N.effectiveResistance` lower-bounds `W₁(μ_{s₁,i}, μ_{s₂,j}).toReal`. -/
theorem le_wassersteinEDist_lazyWalkMeasure_of_lipschitz {N : ResistorNetwork V}
    (hconn : N.Connected) {s₁ s₂ : ℝ} {i j : V}
    (hs₁0 : 0 ≤ s₁) (hs₁k : s₁ * weightedDegree N i ≤ 1)
    (hs₂0 : 0 ≤ s₂) (hs₂k : s₂ * weightedDegree N j ≤ 1)
    {fV : V → ℝ} (hf : ∀ x y : V, |fV x - fV y| ≤ N.effectiveResistance x y) :
    (∑ x : V, lazyWalkVec N s₁ i x * fV x) - (∑ y : V, lazyWalkVec N s₂ j y * fV y) ≤
      (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn s₁ i) (lazyWalkMeasure N hconn s₂ j)).toReal := by
  let f : WithResistanceMetric N hconn → ℝ := fun z ↦ fV (ofResistanceMetric N hconn z)
  have hlip : LipschitzWith 1 f :=
    (lipschitzWith_one_withResistanceMetric_iff N hconn).2 (by simpa [f] using hf)
  have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip
    (MeasureTheory.integrable_finiteProbMeasure
      (toResistanceMetric N hconn) (lazyWalkVec N s₁ i) f)
    (MeasureTheory.integrable_finiteProbMeasure
      (toResistanceMetric N hconn) (lazyWalkVec N s₂ j) f)
  rw [← lazyWalkMeasure_def, ← lazyWalkMeasure_def] at hkr
  have hkr_real := (ENNReal.ofReal_le_iff_le_toReal
    (wassersteinEDist_lazyWalkMeasure_ne_top hconn hs₁0 hs₁k hs₂0 hs₂k)).1 hkr
  rw [integral_lazyWalkMeasure hconn hs₁0 hs₁k,
    integral_lazyWalkMeasure hconn hs₂0 hs₂k] at hkr_real
  simpa [f] using hkr_real

/-- Symmetry of `W₁` on lazy random walk measures. -/
theorem wassersteinEDist_lazyWalkMeasure_comm {N : ResistorNetwork V} (hconn : N.Connected)
    (s₁ s₂ : ℝ) (i j : V) :
    TauCeti.wassersteinEDist 1 (lazyWalkMeasure N hconn s₁ i) (lazyWalkMeasure N hconn s₂ j) =
      TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn s₂ j) (lazyWalkMeasure N hconn s₁ i) :=
  TauCeti.wassersteinEDist_comm Measurable.of_discrete 1 _ _

private lemma lazyWalkVec_convex_comb [DecidableEq V] (N : ResistorNetwork V) {t s a : ℝ}
    (hs : 0 < s) (i : V) :
    ∀ x : V, lazyWalkVec N (t * a) i x =
      (1 - t / s) * (if x = i then (1 : ℝ) else 0) + (t / s) * lazyWalkVec N (s * a) i x := by
  intro x
  by_cases hxi : x = i
  · subst hxi; rw [lazyWalkVec_apply_self, lazyWalkVec_apply_self, ite_eq_left rfl]
    field_simp [hs.ne']; ring
  · rw [lazyWalkVec_apply_of_ne N _ hxi, lazyWalkVec_apply_of_ne N _ hxi, ite_eq_right hxi]
    field_simp [hs.ne']; ring

private lemma wasserstein_scaled_convex_le {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} {aᵢ aⱼ t s : ℝ} (haᵢ : 0 ≤ aᵢ) (haⱼ : 0 ≤ aⱼ)
    (ht0 : 0 < t) (hts : t ≤ s)
    (hsᵢ : s * aᵢ * weightedDegree N i ≤ 1) (hsⱼ : s * aⱼ * weightedDegree N j ≤ 1) :
    (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn (t * aᵢ) i) (lazyWalkMeasure N hconn (t * aⱼ) j)).toReal ≤
      (1 - t / s) * N.effectiveResistance i j + (t / s) *
        (TauCeti.wassersteinEDist 1
          (lazyWalkMeasure N hconn (s * aᵢ) i) (lazyWalkMeasure N hconn (s * aⱼ) j)).toReal := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le ht0 hts
  have hlam0 : 0 ≤ t / s := div_nonneg ht0.le hs0.le
  have hlam1 : 0 ≤ 1 - t / s := sub_nonneg.mpr ((div_le_one hs0).mpr hts)
  obtain ⟨Ws, hWs, hWseq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (toResistanceMetric N hconn) (toResistanceMetric N hconn)
    (isWeightVec_lazyWalkVec (mul_nonneg hs0.le haᵢ) hsᵢ)
    (isWeightVec_lazyWalkVec (mul_nonneg hs0.le haⱼ) hsⱼ)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, ← lazyWalkMeasure_def] at hWseq
  rw [sum_ofReal_mul_edist_withResistanceMetric hconn Ws hWs.nonneg] at hWseq
  have hWs_real : (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn (s * aᵢ) i) (lazyWalkMeasure N hconn (s * aⱼ) j)).toReal =
      ∑ x : V, ∑ y : V, Ws x y * N.effectiveResistance x y := by
    rw [hWseq, ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (hWs.nonneg x y) (N.effectiveResistance_nonneg x y))]
  let Wt : V → V → ℝ := fun x y ↦
    (1 - t / s) * (if x = i ∧ y = j then 1 else 0) + (t / s) * Ws x y
  have hWt_coup : MeasureTheory.IsDiscreteCoupling
      (lazyWalkVec N (t * aᵢ) i) (lazyWalkVec N (t * aⱼ) j) Wt := by
    refine ⟨fun x y ↦ add_nonneg (mul_nonneg hlam1 (by split_ifs <;> norm_num))
      (mul_nonneg hlam0 (hWs.nonneg x y)), fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [Wt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hδ : (∑ y : V, if x = i ∧ y = j then (1 : ℝ) else 0) = if x = i then 1 else 0 := by
        by_cases hxi : x = i <;> simp [hxi]
      rw [hδ, hWs.sum_snd x, ← lazyWalkVec_convex_comb N hs0 i x]
    · simp only [Wt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hδ : (∑ x : V, if x = i ∧ y = j then (1 : ℝ) else 0) = if y = j then 1 else 0 := by
        by_cases hyj : y = j <;> simp [hyj]
      rw [hδ, hWs.sum_fst y, ← lazyWalkVec_convex_comb N hs0 j y]
  refine (wassersteinEDist_lazyWalkMeasure_le_of_isDiscreteCoupling hconn hWt_coup).trans_eq ?_
  simp only [Wt, add_mul, Finset.sum_add_distrib]
  congr 1
  · have hterm : ∀ x y : V,
        (1 - t / s) * (if x = i ∧ y = j then (1 : ℝ) else 0) * N.effectiveResistance x y =
        if x = i ∧ y = j then (1 - t / s) * N.effectiveResistance i j else 0 := fun x y ↦ by
      by_cases hx : x = i <;> by_cases hy : y = j <;> simp [hx, hy]
    simp_rw [hterm]
    rw [Finset.sum_eq_single i (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp
  · simp only [mul_assoc, ← Finset.mul_sum, hWs_real]

private lemma scaled_ratio_antitoneOn_and_bddAbove {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} (hij : i ≠ j) {aᵢ aⱼ T₀ : ℝ} (haᵢ : 0 ≤ aᵢ) (haⱼ : 0 ≤ aⱼ) (hT₀ : 0 < T₀)
    (hT₀ᵢ : T₀ * aᵢ * weightedDegree N i ≤ 1) (hT₀ⱼ : T₀ * aⱼ * weightedDegree N j ≤ 1) :
    let φ : ℝ → ℝ := fun t ↦ (1 / t) * (1 - (TauCeti.wassersteinEDist 1
      (lazyWalkMeasure N hconn (t * aᵢ) i)
      (lazyWalkMeasure N hconn (t * aⱼ) j)).toReal / N.effectiveResistance i j)
    AntitoneOn φ (Set.Ioc 0 T₀) ∧ BddAbove (φ '' Set.Ioc 0 T₀) ∧
      Tendsto φ (𝓝[>] 0) (𝓝 (sSup (φ '' Set.Ioc 0 T₀))) := by
  intro φ
  have hωpos : 0 < N.effectiveResistance i j :=
    N.effectiveResistance_pos_of_ne_of_reachable hij (hconn.preconnected i j)
  have hanti : AntitoneOn φ (Set.Ioc 0 T₀) := by
    intro t ht s hs hts
    have hsᵢ : s * aᵢ * weightedDegree N i ≤ 1 := by
      nlinarith [hs.2, mul_nonneg haᵢ (weightedDegree_nonneg N i)]
    have hsⱼ : s * aⱼ * weightedDegree N j ≤ 1 := by
      nlinarith [hs.2, mul_nonneg haⱼ (weightedDegree_nonneg N j)]
    have hconv := wasserstein_scaled_convex_le hconn haᵢ haⱼ ht.1 hts hsᵢ hsⱼ
    have hdiv := div_le_div_of_nonneg_right hconv hωpos.le
    rw [add_div, mul_div_assoc, div_self hωpos.ne', mul_one, mul_div_assoc] at hdiv
    have h1 : (t / s) * (1 - (TauCeti.wassersteinEDist 1 (lazyWalkMeasure N hconn (s * aᵢ) i)
          (lazyWalkMeasure N hconn (s * aⱼ) j)).toReal / N.effectiveResistance i j) ≤
        1 - (TauCeti.wassersteinEDist 1 (lazyWalkMeasure N hconn (t * aᵢ) i)
          (lazyWalkMeasure N hconn (t * aⱼ) j)).toReal / N.effectiveResistance i j := by
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr ht.1.le))
    dsimp only [φ]; field_simp [ht.1.ne', hs.1.ne']; rfl
  have hbdd : BddAbove (φ '' Set.Ioc 0 T₀) := by
    refine ⟨aᵢ * weightedDegree N i +
        aⱼ * (∑ y : V, N.conductance j y * N.effectiveResistance y j) /
          N.effectiveResistance i j, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have htaᵢ0 : 0 ≤ t * aᵢ := mul_nonneg ht.1.le haᵢ
    have htaⱼ0 : 0 ≤ t * aⱼ := mul_nonneg ht.1.le haⱼ
    have htaᵢk : t * aᵢ * weightedDegree N i ≤ 1 := by
      nlinarith [ht.2, mul_nonneg haᵢ (weightedDegree_nonneg N i)]
    have htaⱼk : t * aⱼ * weightedDegree N j ≤ 1 := by
      nlinarith [ht.2, mul_nonneg haⱼ (weightedDegree_nonneg N j)]
    let gV : V → ℝ := fun z ↦ N.effectiveResistance j z
    have hg_lip : ∀ x y : V, |gV x - gV y| ≤ N.effectiveResistance x y := fun x y ↦ by
      have h1 := effectiveResistance_triangle_of_reachable N
        (hconn.preconnected j x) (hconn.preconnected x y)
      have h2 := effectiveResistance_triangle_of_reachable N
        (hconn.preconnected j y) (hconn.preconnected y x)
      rw [N.effectiveResistance_symm y x] at h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hkr := le_wassersteinEDist_lazyWalkMeasure_of_lipschitz
      hconn htaᵢ0 htaᵢk htaⱼ0 htaⱼk hg_lip
    have hI1 : (1 - t * aᵢ * weightedDegree N i) * N.effectiveResistance i j ≤
        ∑ x : V, lazyWalkVec N (t * aᵢ) i x * gV x := by
      calc (1 - t * aᵢ * weightedDegree N i) * N.effectiveResistance i j
          = lazyWalkVec N (t * aᵢ) i i * gV i := by
            simp [gV, lazyWalkVec_apply_self, N.effectiveResistance_symm]
        _ ≤ ∑ x : V, lazyWalkVec N (t * aᵢ) i x * gV x :=
            Finset.single_le_sum (f := fun x : V ↦ lazyWalkVec N (t * aᵢ) i x * gV x)
              (fun x _ ↦ mul_nonneg (lazyWalkVec_nonneg htaᵢ0 htaᵢk x)
                (N.effectiveResistance_nonneg j x)) (Finset.mem_univ i)
    have hI2 : ∑ y : V, lazyWalkVec N (t * aⱼ) j y * gV y =
        t * aⱼ * ∑ y : V, N.conductance j y * N.effectiveResistance y j := by
      have hterm : ∀ y : V, lazyWalkVec N (t * aⱼ) j y * gV y =
          (t * aⱼ) * (N.conductance j y * N.effectiveResistance y j) := fun y ↦ by
        by_cases hyj : y = j
        · subst hyj; simp [gV]
        · rw [lazyWalkVec_apply_of_ne N _ hyj]; simp [gV, N.effectiveResistance_symm, mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum]
    have hW_ge : (1 - t * aᵢ * weightedDegree N i) * N.effectiveResistance i j -
        t * aⱼ * ∑ y : V, N.conductance j y * N.effectiveResistance y j ≤
        (TauCeti.wassersteinEDist 1 (lazyWalkMeasure N hconn (t * aᵢ) i)
          (lazyWalkMeasure N hconn (t * aⱼ) j)).toReal := by linarith
    have h1 : 1 - (TauCeti.wassersteinEDist 1 (lazyWalkMeasure N hconn (t * aᵢ) i)
        (lazyWalkMeasure N hconn (t * aⱼ) j)).toReal / N.effectiveResistance i j ≤
        t * (aᵢ * weightedDegree N i + aⱼ * (∑ y : V, N.conductance j y *
          N.effectiveResistance y j) / N.effectiveResistance i j) := by
      have hdiv := div_le_div_of_nonneg_right hW_ge hωpos.le
      rw [sub_div, mul_div_cancel_right₀ _ hωpos.ne'] at hdiv
      linarith [show (t * aⱼ * ∑ y : V, N.conductance j y * N.effectiveResistance y j) /
          N.effectiveResistance i j =
        t * (aⱼ * (∑ y : V, N.conductance j y * N.effectiveResistance y j) /
          N.effectiveResistance i j) by ring]
    dsimp only [φ]
    exact (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr ht.1.le)).trans_eq
      (by field_simp [ht.1.ne'])
  have hne_S : (φ '' Set.Ioc 0 T₀).Nonempty := ⟨φ T₀, T₀, ⟨hT₀, le_rfl⟩, rfl⟩
  refine ⟨hanti, hbdd, tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩, has⟩ := exists_lt_of_lt_csSup hne_S ha
    filter_upwards [Ioo_mem_nhdsGT hs.1] with t ht
    exact has.trans_le (hanti ⟨ht.1, ht.2.le.trans hs.2⟩ hs ht.2.le)
  · filter_upwards [Ioc_mem_nhdsGT hT₀] with t ht
    exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hb

private lemma sSup_div_zero_eq_zero (P : ℝ → Prop)
    (hex : ∀ M : ℝ, ∃ t : ℝ, P t ∧ 0 < t ∧ M < 1 / t) (F : ℝ → ℝ) :
    sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ P t ∧ r = (1 / t) * (1 - F t / 0) } = 0 := by
  apply Real.sSup_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨t, hPt, ht0, hMt⟩ := hex M
  have hbound := hM ⟨t, ht0, hPt, rfl⟩
  simp only [div_zero, sub_zero, mul_one] at hbound
  linarith

private lemma laplacianMatrix_mul_resistanceMatrix_mul_laplacianMatrix [DecidableEq V]
    {N : ResistorNetwork V} (hconn : N.Connected) :
    N.laplacianMatrix * resistanceMatrix N * N.laplacianMatrix =
      (-2 : ℝ) • N.laplacianMatrix := by
  let u : V → ℝ := fun _ ↦ 1
  have hzero : Matrix.vecMulVec (nodeCurvatureVec N) u * N.laplacianMatrix = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply, u, mul_one, ← Finset.mul_sum, Matrix.zero_apply,
      sum_col_laplacian, mul_zero]
  rw [laplacianMatrix_mul_resistanceMatrix hconn, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, hzero, smul_zero, add_zero]

private lemma two_param_product_coupling_bound {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} (hij : i ≠ j) {s₁ s₂ : ℝ} (hs₁0 : 0 ≤ s₁) (hs₁k : s₁ * weightedDegree N i ≤ 1)
    (hs₂0 : 0 ≤ s₂) (hs₂k : s₂ * weightedDegree N j ≤ 1) :
    (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn s₁ i) (lazyWalkMeasure N hconn s₂ j)).toReal ≤
      N.effectiveResistance i j - 2 * (s₁ * nodeCurvature N i + s₂ * nodeCurvature N j) +
        2 * s₁ * s₂ * N.conductance i j := by
  classical
  have hle := wassersteinEDist_lazyWalkMeasure_le_of_isDiscreteCoupling hconn
    (MeasureTheory.isDiscreteCoupling_mul
      (isWeightVec_lazyWalkVec hs₁0 hs₁k) (isWeightVec_lazyWalkVec hs₂0 hs₂k))
  refine hle.trans_eq ?_
  have hquad : (∑ x : V, ∑ y : V,
        lazyWalkVec N s₁ i x * lazyWalkVec N s₂ j y * N.effectiveResistance x y) =
      (((1 : Matrix V V ℝ) - s₁ • N.laplacianMatrix) * resistanceMatrix N *
        ((1 : Matrix V V ℝ) - s₂ • N.laplacianMatrix)) i j := by
    rw [← avgResistanceDist_def N (lazyWalkVec N s₁ i) (lazyWalkVec N s₂ j),
      avgResistanceDist_eq_dotProduct N, lazyWalkVec_eq_mulVec, lazyWalkVec_eq_mulVec]
    set A₁ : Matrix V V ℝ := (1 : Matrix V V ℝ) - s₁ • N.laplacianMatrix
    set A₂ : Matrix V V ℝ := (1 : Matrix V V ℝ) - s₂ • N.laplacianMatrix
    have hA₁T : Matrix.transpose A₁ = A₁ := by
      simp [A₁, Matrix.transpose_sub, Matrix.transpose_smul, N.laplacianMatrix_transpose]
    calc A₁.mulVec (Pi.single i (1 : ℝ)) ⬝ᵥ (resistanceMatrix N).mulVec
          (A₂.mulVec (Pi.single j (1 : ℝ)))
        = Matrix.vecMul (Pi.single i (1 : ℝ)) (Matrix.transpose A₁) ⬝ᵥ
            (resistanceMatrix N).mulVec (A₂.mulVec (Pi.single j (1 : ℝ))) := by
          rw [Matrix.vecMul_transpose]
      _ = (Pi.single i (1 : ℝ)) ⬝ᵥ
            ((A₁ * resistanceMatrix N * A₂).mulVec (Pi.single j (1 : ℝ))) := by
          rw [hA₁T, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
      _ = (A₁ * resistanceMatrix N * A₂) i j := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hquad, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul,
    laplacianMatrix_mul_resistanceMatrix_mul_laplacianMatrix hconn,
    laplacianMatrix_mul_resistanceMatrix hconn, resistanceMatrix_mul_laplacianMatrix hconn]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne hij, Matrix.vecMulVec_apply, nodeCurvatureVec_apply,
    resistanceMatrix_apply, N.laplacianMatrix_apply_ne hij, mul_one, one_mul, mul_zero]
  ring

private lemma sum_update_two [DecidableEq V] {i j : V} (hij : i ≠ j) (a b : ℝ) (g : V → ℝ) :
    (∑ z : V, if z = i then a else if z = j then b else g z) =
      a + b + (∑ z : V, g z) - g i - g j := by
  have h : ∀ z : V, (if z = i then a else if z = j then b else g z) =
      g z + (if z = i then a - g i else 0) + (if z = j then b - g j else 0) := fun z ↦ by
    by_cases hzi : z = i <;> by_cases hzj : z = j <;> simp [hzi, hzj, hij, hij.symm]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

private lemma two_param_bridge_dual_lower_bound {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} (hbr : N.supportGraph.IsBridge s(i, j)) {s₁ s₂ : ℝ} (hs₁0 : 0 ≤ s₁)
    (hs₁k : s₁ * weightedDegree N i ≤ 1) (hs₂0 : 0 ≤ s₂) (hs₂k : s₂ * weightedDegree N j ≤ 1)
    (hsplit : ∀ x y : V,
      (N.supportGraph.deleteEdges {s(i, j)}).Reachable i x →
      (N.supportGraph.deleteEdges {s(i, j)}).Reachable j y →
        N.effectiveResistance x y =
          N.effectiveResistance x i + N.effectiveResistance i j + N.effectiveResistance j y) :
    N.effectiveResistance i j - 2 * (s₁ * nodeCurvature N i + s₂ * nodeCurvature N j) ≤
      (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn s₁ i) (lazyWalkMeasure N hconn s₂ j)).toReal := by
  classical
  have hadj : N.supportGraph.Adj i j := hbr.reachable_iff_adj.mp (hconn.preconnected i j)
  let H : SimpleGraph V := N.supportGraph.deleteEdges {s(i, j)}
  have hnot_ij : ¬ H.Reachable i j := SimpleGraph.isBridge_iff.1 hbr
  have hpart : ∀ z : V, H.Reachable i z ∨ H.Reachable j z := by
    intro z
    have hwalk : ∀ {a b : V}, N.supportGraph.Walk a b →
        H.Reachable a b ∨ (H.Reachable a i ∧ H.Reachable j b) ∨
          (H.Reachable a j ∧ H.Reachable i b) := by
      intro a b p
      induction p with
      | nil => exact Or.inl SimpleGraph.Reachable.rfl
      | @cons a b c hab _ ih =>
        by_cases he : s(a, b) = s(i, j)
        · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with hbc | ⟨hbi, hjc⟩ | ⟨_, hic⟩
            · exact Or.inr (Or.inl ⟨.rfl, hbc⟩)
            · exact absurd hbi.symm hnot_ij
            · exact Or.inl hic
          · rcases ih with hac | ⟨_, hjc⟩ | ⟨hijH, _⟩
            · exact Or.inr (Or.inr ⟨.rfl, hac⟩)
            · exact Or.inl hjc
            · exact absurd hijH hnot_ij
        · have habH : H.Adj a b := SimpleGraph.deleteEdges_adj.2 ⟨hab, by simpa using he⟩
          rcases ih with hbc | ⟨hbi, hjc⟩ | ⟨hbj, hic⟩
          · exact Or.inl (habH.reachable.trans hbc)
          · exact Or.inr (Or.inl ⟨habH.reachable.trans hbi, hjc⟩)
          · exact Or.inr (Or.inr ⟨habH.reachable.trans hbj, hic⟩)
    obtain ⟨p⟩ := hconn.preconnected i z
    rcases hwalk p with hiz | ⟨_, hjz⟩ | ⟨hijH, _⟩
    · exact Or.inl hiz
    · exact Or.inr hjz
    · exact absurd hijH hnot_ij
  let fV : V → ℝ := fun z ↦
    if H.Reachable i z then N.effectiveResistance i j + N.effectiveResistance z i
    else -N.effectiveResistance j z
  have hlip : ∀ x y : V, |fV x - fV y| ≤ N.effectiveResistance x y := by
    intro x y
    rcases hpart x with hx | hx <;> rcases hpart y with hy | hy
    · dsimp only [fV]; rw [ite_eq_left hx, ite_eq_left hy]
      have h1 := effectiveResistance_triangle_of_reachable N
        (hconn.preconnected x y) (hconn.preconnected y i)
      have h2 := effectiveResistance_triangle_of_reachable N
        (hconn.preconnected y x) (hconn.preconnected x i)
      rw [N.effectiveResistance_symm y x] at h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have hnoty : ¬ H.Reachable i y := fun h ↦ hnot_ij (h.trans hy.symm)
      dsimp only [fV]; rw [ite_eq_left hx, ite_eq_right hnoty]
      rw [show N.effectiveResistance i j + N.effectiveResistance x i -
            (-N.effectiveResistance j y) =
          N.effectiveResistance x i + N.effectiveResistance i j + N.effectiveResistance j y by ring,
        ← hsplit x y hx hy, abs_of_nonneg (N.effectiveResistance_nonneg x y)]
    · have hnotx : ¬ H.Reachable i x := fun h ↦ hnot_ij (h.trans hx.symm)
      dsimp only [fV]; rw [ite_eq_right hnotx, ite_eq_left hy]
      rw [show -N.effectiveResistance j x -
            (N.effectiveResistance i j + N.effectiveResistance y i) =
          -(N.effectiveResistance y i + N.effectiveResistance i j + N.effectiveResistance j x) by
            ring,
        ← hsplit y x hy hx, abs_neg, abs_of_nonneg (N.effectiveResistance_nonneg y x),
        N.effectiveResistance_symm]
    · have hnotx : ¬ H.Reachable i x := fun h ↦ hnot_ij (h.trans hx.symm)
      have hnoty : ¬ H.Reachable i y := fun h ↦ hnot_ij (h.trans hy.symm)
      dsimp only [fV]; rw [ite_eq_right hnotx, ite_eq_right hnoty]
      have h1 := effectiveResistance_triangle_of_reachable N
        (hconn.preconnected j x) (hconn.preconnected x y)
      have h2 := effectiveResistance_triangle_of_reachable N
        (hconn.preconnected j y) (hconn.preconnected y x)
      rw [N.effectiveResistance_symm y x] at h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hkr := le_wassersteinEDist_lazyWalkMeasure_of_lipschitz
    hconn hs₁0 hs₁k hs₂0 hs₂k hlip
  have hrel_ij : N.conductance i j * N.effectiveResistance i j = 1 := by
    rw [← relativeResistance_def N, (relativeResistance_eq_one_iff_isBridge hadj).2 hbr]
  have hInt1 : (∑ z : V, lazyWalkVec N s₁ i z * fV z) =
      N.effectiveResistance i j - 2 * s₁ * nodeCurvature N i := by
    have hterm : ∀ z : V, lazyWalkVec N s₁ i z * fV z =
        if z = i then (1 - s₁ * weightedDegree N i) * N.effectiveResistance i j
        else if z = j then 0
        else s₁ * N.conductance i z *
          (N.effectiveResistance i j + N.effectiveResistance i z) := fun z ↦ by
      by_cases hzi : z = i
      · subst hzi; simp [fV]
      · by_cases hzj : z = j
        · subst hzj; simp [fV, hzi, hnot_ij]
        · rw [lazyWalkVec_apply_of_ne N s₁ hzi, ite_eq_right hzi, ite_eq_right hzj]
          rcases eq_or_lt_of_le (N.conductance_nonneg i z) with hc0 | hcpos
          · rw [← hc0]; simp
          · have hHz : H.Adj i z := SimpleGraph.deleteEdges_adj.2
              ⟨(N.supportGraph_adj i z).2 hcpos, by simp [hadj.ne, hzj]⟩
            simp [fV, hHz.reachable, N.effectiveResistance_symm z i]
    simp_rw [hterm, sum_update_two hadj.ne]
    have hg1 : (∑ z : V, s₁ * N.conductance i z * N.effectiveResistance i j) =
        s₁ * weightedDegree N i * N.effectiveResistance i j := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← weightedDegree_def]
    have hg2 : (∑ z : V, s₁ * N.conductance i z * N.effectiveResistance i z) =
        s₁ * (2 * (1 - nodeCurvature N i)) := by
      have hp := nodeCurvature_def N i; simp_rw [relativeResistance_def N] at hp
      rw [show (∑ z : V, s₁ * N.conductance i z * N.effectiveResistance i z) =
            s₁ * ∑ z : V, N.conductance i z * N.effectiveResistance i z by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      rw [show ∑ z : V, N.conductance i z * N.effectiveResistance i z =
          2 * (1 - nodeCurvature N i) by linarith]
    have hg : (∑ z : V, s₁ * N.conductance i z *
          (N.effectiveResistance i j + N.effectiveResistance i z)) =
        s₁ * weightedDegree N i * N.effectiveResistance i j +
          s₁ * (2 * (1 - nodeCurvature N i)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, hg1, hg2]
    rw [hg, N.conductance_self, mul_zero, zero_mul, sub_zero]
    have hgj : s₁ * N.conductance i j *
        (N.effectiveResistance i j + N.effectiveResistance i j) = 2 * s₁ := by
      rw [show s₁ * N.conductance i j *
            (N.effectiveResistance i j + N.effectiveResistance i j) =
          2 * s₁ * (N.conductance i j * N.effectiveResistance i j) by ring, hrel_ij, mul_one]
    rw [hgj]; ring
  have hInt2 : (∑ z : V, lazyWalkVec N s₂ j z * fV z) = 2 * s₂ * nodeCurvature N j := by
    have hterm : ∀ z : V, lazyWalkVec N s₂ j z * fV z =
        if z = j then (0 : ℝ)
        else if z = i then s₂ * N.conductance j i * N.effectiveResistance i j
        else -s₂ * (N.conductance j z * N.effectiveResistance j z) := fun z ↦ by
      by_cases hzj : z = j
      · subst hzj; simp [fV, hnot_ij]
      · by_cases hzi : z = i
        · subst hzi; rw [lazyWalkVec_apply_of_ne N s₂ hzj, ite_eq_right hzj, ite_eq_left rfl]
          simp [fV, mul_assoc]
        · rw [lazyWalkVec_apply_of_ne N s₂ hzj, ite_eq_right hzj, ite_eq_right hzi]
          rcases eq_or_lt_of_le (N.conductance_nonneg j z) with hc0 | hcpos
          · rw [← hc0]; simp
          · have hHz : H.Adj j z := SimpleGraph.deleteEdges_adj.2
              ⟨(N.supportGraph_adj j z).2 hcpos, by simp [hadj.ne.symm, hzi]⟩
            have hnot_iz : ¬ H.Reachable i z := fun h ↦ hnot_ij (h.trans hHz.symm.reachable)
            simp [fV, hnot_iz]; ring
    simp_rw [hterm, sum_update_two hadj.ne.symm]
    have hg : (∑ z : V, -s₂ * (N.conductance j z * N.effectiveResistance j z)) =
        -s₂ * (2 * (1 - nodeCurvature N j)) := by
      have hp := nodeCurvature_def N j; simp_rw [relativeResistance_def N] at hp
      rw [← Finset.mul_sum, show ∑ z : V, N.conductance j z * N.effectiveResistance j z =
          2 * (1 - nodeCurvature N j) by linarith]
    rw [hg, N.conductance_self, zero_mul, mul_zero, sub_zero, N.conductance_symm j i,
      N.effectiveResistance_symm j i, mul_assoc s₂, hrel_ij, mul_one]
    ring
  linarith

end OptimalTransportHelpers

section OllivierRicci

variable {V : Type*} [Fintype V]

/-- **Ollivier–Ricci curvature with respect to the resistance metric and lazy random walk**:
the `t → 0⁺` limit `(1 / t) * (1 - W₁(μ_{t, i}, μ_{t, j}) / ω_{ij})`, defined unconditionally as
the supremum over valid `t > 0` (`t * k_i ≤ 1 ∧ t * k_j ≤ 1`). -/
noncomputable def resistanceOllivierRicci (N : ResistorNetwork V) (hconn : N.Connected)
    (i j : V) : ℝ :=
  sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ t * weightedDegree N i ≤ 1 ∧ t * weightedDegree N j ≤ 1 ∧
    r = (1 / t) * (1 - (TauCeti.wassersteinEDist 1
      (lazyWalkMeasure N hconn t i) (lazyWalkMeasure N hconn t j)).toReal /
      N.effectiveResistance i j) }

/-- Definitional equation for `resistanceOllivierRicci`. -/
theorem resistanceOllivierRicci_def (N : ResistorNetwork V) (hconn : N.Connected) (i j : V) :
    resistanceOllivierRicci N hconn i j =
      sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ t * weightedDegree N i ≤ 1 ∧ t * weightedDegree N j ≤ 1 ∧
        r = (1 / t) * (1 - (TauCeti.wassersteinEDist 1
          (lazyWalkMeasure N hconn t i) (lazyWalkMeasure N hconn t j)).toReal /
          N.effectiveResistance i j) } := rfl

/-- `resistanceOllivierRicci` vanishes on the diagonal `i = j`. -/
@[simp]
theorem resistanceOllivierRicci_self (N : ResistorNetwork V) (hconn : N.Connected) (i : V) :
    resistanceOllivierRicci N hconn i i = 0 := by
  rw [resistanceOllivierRicci_def, N.effectiveResistance_self]
  have hset : { r : ℝ | ∃ t : ℝ, 0 < t ∧ t * weightedDegree N i ≤ 1 ∧
        t * weightedDegree N i ≤ 1 ∧
        r = (1 / t) * (1 - (TauCeti.wassersteinEDist 1 (lazyWalkMeasure N hconn t i)
          (lazyWalkMeasure N hconn t i)).toReal / 0) } =
      { r : ℝ | ∃ t : ℝ, 0 < t ∧ t * weightedDegree N i ≤ 1 ∧
        r = (1 / t) * (1 - (TauCeti.wassersteinEDist 1 (lazyWalkMeasure N hconn t i)
          (lazyWalkMeasure N hconn t i)).toReal / 0) } := by
    ext r; simp only [Set.mem_ofPred_eq, and_self_left]
  rw [hset]
  refine sSup_div_zero_eq_zero (fun t ↦ t * weightedDegree N i ≤ 1) (fun M ↦ ?_) _
  let t : ℝ := (max M 0 + weightedDegree N i + 1)⁻¹
  have hden : 0 < max M 0 + weightedDegree N i + 1 := by
    linarith [le_max_right M 0, weightedDegree_nonneg N i]
  have htk : t * weightedDegree N i ≤ 1 := by
    have hle : weightedDegree N i ≤ max M 0 + weightedDegree N i + 1 := by
      linarith [le_max_right M 0]
    calc t * weightedDegree N i
        ≤ t * (max M 0 + weightedDegree N i + 1) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr hden).le
      _ = 1 := inv_mul_cancel₀ hden.ne'
  refine ⟨t, htk, inv_pos.mpr hden, ?_⟩
  simp only [t, one_div, inv_inv]
  linarith [le_max_left M 0, weightedDegree_nonneg N i]

/-- Symmetry of `resistanceOllivierRicci`. -/
theorem resistanceOllivierRicci_comm (N : ResistorNetwork V) (hconn : N.Connected) (i j : V) :
    resistanceOllivierRicci N hconn i j = resistanceOllivierRicci N hconn j i := by
  rw [resistanceOllivierRicci_def, resistanceOllivierRicci_def]
  congr 1; ext r; constructor <;>
  · rintro ⟨t, ht0, h1, h2, rfl⟩
    exact ⟨t, ht0, h2, h1,
      by rw [wassersteinEDist_lazyWalkMeasure_comm, N.effectiveResistance_symm]⟩

private lemma set_resistanceOllivierRicci_eq_image {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} (hij : i ≠ j) :
    let T₀ := min (weightedDegree N i)⁻¹ (weightedDegree N j)⁻¹
    { r : ℝ | ∃ t : ℝ, 0 < t ∧ t * weightedDegree N i ≤ 1 ∧ t * weightedDegree N j ≤ 1 ∧
      r = (1 / t) * (1 - (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn t i) (lazyWalkMeasure N hconn t j)).toReal /
        N.effectiveResistance i j) } =
    (fun t : ℝ ↦ (1 / t) * (1 - (TauCeti.wassersteinEDist 1
      (lazyWalkMeasure N hconn (t * 1) i) (lazyWalkMeasure N hconn (t * 1) j)).toReal /
      N.effectiveResistance i j)) '' Set.Ioc 0 T₀ := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
  have hki : 0 < weightedDegree N i := weightedDegree_pos_of_connected hconn hcard i
  have hkj : 0 < weightedDegree N j := weightedDegree_pos_of_connected hconn hcard j
  ext r; constructor
  · rintro ⟨t, ht0, hti, htj, rfl⟩
    refine ⟨t, ⟨ht0, le_min (by simpa [one_div] using (le_div_iff₀ hki).2 hti)
      (by simpa [one_div] using (le_div_iff₀ hkj).2 htj)⟩, by simp⟩
  · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
    have hti : t * weightedDegree N i ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (htT.trans (min_le_left _ _)) hki.le
      rwa [inv_mul_cancel₀ hki.ne'] at this
    have htj : t * weightedDegree N j ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (htT.trans (min_le_right _ _)) hkj.le
      rwa [inv_mul_cancel₀ hkj.ne'] at this
    exact ⟨t, ht0, hti, htj, by simp⟩

/-- **Limit convergence of Ollivier–Ricci curvature**: for distinct vertices `i ≠ j` in a connected
network, `(1 / t) * (1 - W₁(μ_{t,i}, μ_{t,j}) / ω_{ij}) → resistanceOllivierRicci N hconn i j`
along `𝓝[>] 0`. -/
theorem tendsto_resistanceOllivierRicci {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} (hij : i ≠ j) :
    Tendsto (fun t : ℝ ↦ (1 / t) * (1 - (TauCeti.wassersteinEDist 1
      (lazyWalkMeasure N hconn t i) (lazyWalkMeasure N hconn t j)).toReal /
      N.effectiveResistance i j)) (𝓝[>] 0) (𝓝 (resistanceOllivierRicci N hconn i j)) := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
  have hki : 0 < weightedDegree N i := weightedDegree_pos_of_connected hconn hcard i
  have hkj : 0 < weightedDegree N j := weightedDegree_pos_of_connected hconn hcard j
  let T₀ := min (weightedDegree N i)⁻¹ (weightedDegree N j)⁻¹
  have hT₀ : 0 < T₀ := lt_min (inv_pos.mpr hki) (inv_pos.mpr hkj)
  have hT₀ᵢ : T₀ * 1 * weightedDegree N i ≤ 1 := by
    rw [mul_one]
    have := mul_le_mul_of_nonneg_right (min_le_left (weightedDegree N i)⁻¹ (weightedDegree N j)⁻¹)
      hki.le
    rwa [inv_mul_cancel₀ hki.ne'] at this
  have hT₀ⱼ : T₀ * 1 * weightedDegree N j ≤ 1 := by
    rw [mul_one]
    have := mul_le_mul_of_nonneg_right (min_le_right (weightedDegree N i)⁻¹ (weightedDegree N j)⁻¹)
      hkj.le
    rwa [inv_mul_cancel₀ hkj.ne'] at this
  have hres := (scaled_ratio_antitoneOn_and_bddAbove hconn hij zero_le_one zero_le_one
    hT₀ hT₀ᵢ hT₀ⱼ).2.2
  rw [resistanceOllivierRicci_def, set_resistanceOllivierRicci_eq_image hconn hij]
  simpa only [mul_one] using hres

/-- Product-coupling Wasserstein upper bound: for `i ≠ j`, `0 ≤ t`, `t * k_i ≤ 1`, and
`t * k_j ≤ 1`, `W₁(μ_{t,i}, μ_{t,j}) ≤ ω_{ij} - 2 t (p_i + p_j) + 2 t^2 c_{ij}`. -/
theorem wassersteinEDist_lazyWalkMeasure_le {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} (hij : i ≠ j) {t : ℝ} (ht0 : 0 ≤ t)
    (hti : t * weightedDegree N i ≤ 1) (htj : t * weightedDegree N j ≤ 1) :
    (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn t i) (lazyWalkMeasure N hconn t j)).toReal ≤
      N.effectiveResistance i j - 2 * t * (nodeCurvature N i + nodeCurvature N j) +
        2 * t ^ 2 * N.conductance i j := by
  have h := two_param_product_coupling_bound hconn hij ht0 hti ht0 htj
  linarith

/-- Lower bound on resistance Ollivier–Ricci curvature: for any active link `N.supportGraph.Adj i j`
in a connected resistor network, `linkCurvature N i j ≤ resistanceOllivierRicci N hconn i j`. -/
theorem linkCurvature_le_resistanceOllivierRicci {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} (hadj : N.supportGraph.Adj i j) :
    linkCurvature N i j ≤ resistanceOllivierRicci N hconn i j := by
  have hωpos : 0 < N.effectiveResistance i j := effectiveResistance_pos_of_adj hadj
  have hki : 0 < weightedDegree N i := weightedDegree_pos_of_adj hadj
  have hkj : 0 < weightedDegree N j := weightedDegree_pos_of_adj hadj.symm
  let T₀ := min (weightedDegree N i)⁻¹ (weightedDegree N j)⁻¹
  have hT₀ : 0 < T₀ := lt_min (inv_pos.mpr hki) (inv_pos.mpr hkj)
  have hlow : Tendsto
      (fun t : ℝ ↦ linkCurvature N i j - 2 * t * N.conductance i j / N.effectiveResistance i j)
      (𝓝[>] 0) (𝓝 (linkCurvature N i j)) := by
    have hcont : Continuous
        (fun t : ℝ ↦ linkCurvature N i j - 2 * t * N.conductance i j / N.effectiveResistance i j) :=
      by fun_prop
    convert hcont.continuousWithinAt.tendsto using 2; simp
  refine le_of_tendsto_of_tendsto hlow (tendsto_resistanceOllivierRicci hconn hadj.ne) ?_
  filter_upwards [Ioc_mem_nhdsGT hT₀] with t ht
  have hti : t * weightedDegree N i ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (ht.2.trans (min_le_left _ _)) hki.le
    rwa [inv_mul_cancel₀ hki.ne'] at this
  have htj : t * weightedDegree N j ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (ht.2.trans (min_le_right _ _)) hkj.le
    rwa [inv_mul_cancel₀ hkj.ne'] at this
  have hW := wassersteinEDist_lazyWalkMeasure_le hconn hadj.ne ht.1.le hti htj
  have h1 : (2 * t * (nodeCurvature N i + nodeCurvature N j) - 2 * t ^ 2 * N.conductance i j) /
      N.effectiveResistance i j ≤
      1 - (TauCeti.wassersteinEDist 1 (lazyWalkMeasure N hconn t i)
        (lazyWalkMeasure N hconn t j)).toReal / N.effectiveResistance i j := by
    rw [show (2 * t * (nodeCurvature N i + nodeCurvature N j) - 2 * t ^ 2 * N.conductance i j) /
        N.effectiveResistance i j = 1 - (N.effectiveResistance i j -
        2 * t * (nodeCurvature N i + nodeCurvature N j) + 2 * t ^ 2 * N.conductance i j) /
        N.effectiveResistance i j by field_simp [hωpos.ne']; ring]
    linarith [div_le_div_of_nonneg_right hW hωpos.le]
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr ht.1.le)))
  rw [linkCurvature_eq_of_adj hadj]; field_simp [ht.1.ne', hωpos.ne']; ring_nf; rfl

/-! #### Cut-Link Resistance Additivity and Cut-Link Equality (Proposition 2) -/

private lemma constant_on_bridge_component {N : ResistorNetwork V}
    {a b : V} (hadj : N.supportGraph.Adj a b) (hbr : N.supportGraph.IsBridge s(a, b))
    {ψ : V → ℝ}
    (hharm : ∀ w : V, (N.supportGraph.deleteEdges {s(a, b)}).Reachable a w → w ≠ a →
      N.netCurrent ψ w = 0) :
    ∀ w : V, (N.supportGraph.deleteEdges {s(a, b)}).Reachable a w → ψ w = ψ a := by
  classical
  let H := N.supportGraph.deleteEdges {s(a, b)}
  have hnot_ab : ¬ H.Reachable a b := SimpleGraph.isBridge_iff.1 hbr
  let S : Finset V := Finset.univ.filter (fun w : V ↦ H.Reachable a w)
  have hsum0 : ∑ w ∈ S, (ψ w - ψ a) * N.netCurrent ψ w = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by
      by_cases hwa : w = a
      · subst hwa; simp
      · rw [hharm w (Finset.mem_filter.1 hw).2 hwa, mul_zero]
  have hsplit : (∑ w ∈ S, (ψ w - ψ a) * N.netCurrent ψ w) =
      ∑ w ∈ S, ∑ z ∈ S, N.conductance w z * (ψ w - ψ a) * (ψ w - ψ z) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [N.netCurrent_apply, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : V ↦ z ∈ S)]
    have hout : (∑ z ∈ Finset.univ.filter (fun z : V ↦ z ∉ S),
        (ψ w - ψ a) * (N.conductance w z * (ψ w - ψ z))) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        have hwS : H.Reachable a w := (Finset.mem_filter.1 hw).2
        have hzS : ¬ H.Reachable a z := fun h ↦
          (Finset.mem_filter.1 hz).2 (Finset.mem_filter.2 ⟨Finset.mem_univ z, h⟩)
        rcases eq_or_lt_of_le (N.conductance_nonneg w z) with hc0 | hcpos
        · rw [← hc0, zero_mul, mul_zero]
        · have he : s(w, z) = s(a, b) := by
            by_contra hne
            exact hzS (hwS.trans (SimpleGraph.deleteEdges_adj.2
              ⟨(N.supportGraph_adj w z).2 hcpos, by simpa using hne⟩).reachable)
          rcases Sym2.eq_iff.1 he with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
          · simp
          · exact absurd hwS hnot_ab
    have hfilt : Finset.univ.filter (fun z : V ↦ z ∈ S) = S := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hout, add_zero, hfilt]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad : (∑ w ∈ S, ∑ z ∈ S, N.conductance w z * (ψ w - ψ a) * (ψ w - ψ z)) =
      (1 / 2 : ℝ) * ∑ w ∈ S, ∑ z ∈ S, N.conductance w z * (ψ w - ψ z) ^ 2 := by
    have hswap : (∑ w ∈ S, ∑ z ∈ S, N.conductance w z * (ψ z - ψ a) * (ψ z - ψ w)) =
        ∑ w ∈ S, ∑ z ∈ S, N.conductance w z * (ψ w - ψ a) * (ψ w - ψ z) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ by
        rw [N.conductance_symm w z]
    linarith [show (∑ w ∈ S, ∑ z ∈ S, N.conductance w z * (ψ w - ψ a) * (ψ w - ψ z)) +
        (∑ w ∈ S, ∑ z ∈ S, N.conductance w z * (ψ z - ψ a) * (ψ z - ψ w)) =
        ∑ w ∈ S, ∑ z ∈ S, N.conductance w z * (ψ w - ψ z) ^ 2 by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring]
  have hE0 : (∑ w ∈ S, ∑ z ∈ S, N.conductance w z * (ψ w - ψ z) ^ 2) = 0 := by linarith
  have hadj_eq : ∀ u v : V, H.Reachable a u → H.Adj u v → ψ u = ψ v := fun u v hu huv ↦ by
    have hv : H.Reachable a v := hu.trans huv.reachable
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (N.conductance_nonneg x y) (sq_nonneg _)).1 hE0
      u (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (N.conductance_nonneg u y) (sq_nonneg _)).1 hrow
      v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
    have hGuv : 0 < N.conductance u v :=
      (N.supportGraph_adj u v).1 (SimpleGraph.deleteEdges_le _ huv)
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left hGuv.ne'))
  intro w ⟨p⟩
  suffices h : ∀ {x y : V} (q : H.Walk x y), H.Reachable a x → ψ x = ψ y from
    (h p SimpleGraph.Reachable.rfl).symm
  intro x y q hx
  induction q with
  | nil => rfl
  | @cons u v _ huv _ ih => exact (hadj_eq u v hx huv).trans (ih (hx.trans huv.reachable))

private lemma eq_other_side_of_netCurrent_zero_on_bridge {N : ResistorNetwork V}
    {a b : V} (hadj : N.supportGraph.Adj a b) (hbr : N.supportGraph.IsBridge s(a, b))
    {ψ : V → ℝ}
    (hharm : ∀ w : V, (N.supportGraph.deleteEdges {s(a, b)}).Reachable a w → N.netCurrent ψ w = 0) :
    ψ b = ψ a := by
  classical
  let H := N.supportGraph.deleteEdges {s(a, b)}
  have hconst := constant_on_bridge_component hadj hbr (fun w hw _ ↦ hharm w hw)
  have ha0 : N.netCurrent ψ a = 0 := hharm a SimpleGraph.Reachable.rfl
  rw [N.netCurrent_apply] at ha0
  have hterm : ∀ z : V, N.conductance a z * (ψ a - ψ z) =
      if z = b then N.conductance a b * (ψ a - ψ b) else 0 := fun z ↦ by
    by_cases hzb : z = b
    · subst hzb; simp
    · rw [ite_eq_right hzb]
      rcases eq_or_lt_of_le (N.conductance_nonneg a z) with hc0 | hcpos
      · rw [← hc0, zero_mul]
      · have hHz : H.Adj a z := SimpleGraph.deleteEdges_adj.2
          ⟨(N.supportGraph_adj a z).2 hcpos, by simp [hadj.ne, hzb]⟩
        rw [hconst z hHz.reachable, sub_self, mul_zero]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z] at ha0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ha0
  linarith [(mul_eq_zero.1 ha0).resolve_left ((N.supportGraph_adj a b).1 hadj).ne']

/-- **Bridge effective-resistance splitting**: if `s(i, j)` is a bridge in a connected resistor
network, then for any `x` on the `i`-side and `y` on the `j`-side of `G \ {s(i, j)}`,
`ω_{xy} = ω_{xi} + ω_{ij} + ω_{jy}`. -/
theorem effectiveResistance_bridge_split {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} (hbr : N.supportGraph.IsBridge s(i, j)) {x y : V}
    (hx : (N.supportGraph.deleteEdges {s(i, j)}).Reachable i x)
    (hy : (N.supportGraph.deleteEdges {s(i, j)}).Reachable j y) :
    N.effectiveResistance x y =
      N.effectiveResistance x i + N.effectiveResistance i j + N.effectiveResistance j y := by
  let H := N.supportGraph.deleteEdges {s(i, j)}
  have hadj : N.supportGraph.Adj i j := hbr.reachable_iff_adj.mp (hconn.preconnected i j)
  have hnot_ij : ¬ H.Reachable i j := SimpleGraph.isBridge_iff.1 hbr
  have hbr_ji : N.supportGraph.IsBridge s(j, i) := by rwa [Sym2.eq_swap]
  have hH_ji : N.supportGraph.deleteEdges {s(j, i)} = H := by simp [H, Sym2.eq_swap]
  obtain ⟨φ₁, hφ₁⟩ := (N.exists_isUnitPotential_iff_reachable x i).2 (hconn.preconnected x i)
  obtain ⟨φ₂, hφ₂⟩ := (N.exists_isUnitPotential_iff_reachable i j).2 (hconn.preconnected i j)
  obtain ⟨φ₃, hφ₃⟩ := (N.exists_isUnitPotential_iff_reachable j y).2 (hconn.preconnected j y)
  have hφ₁_harm : ∀ w : V, (N.supportGraph.deleteEdges {s(j, i)}).Reachable j w →
      N.netCurrent φ₁ w = 0 := fun w hw ↦ by
    rw [hH_ji] at hw
    exact (hφ₁ w).trans (unitDemand_apply_of_ne (fun h ↦ hnot_ij (hx.trans (h ▸ hw.symm)))
      (fun h ↦ hnot_ij (h ▸ hw.symm)))
  have hφ₁_const := constant_on_bridge_component hadj.symm hbr_ji (fun w hw _ ↦ hφ₁_harm w hw)
  have hφ₁_ji := eq_other_side_of_netCurrent_zero_on_bridge hadj.symm hbr_ji hφ₁_harm
  have hφ₁_y : φ₁ y = φ₁ i := by linarith [hφ₁_const y (by rwa [hH_ji])]
  have hφ₂_i : φ₂ x = φ₂ i := constant_on_bridge_component hadj hbr (fun w hw hwa ↦
    (hφ₂ w).trans (unitDemand_apply_of_ne hwa (fun h ↦ hnot_ij (h ▸ hw)))) x hx
  have hφ₂_j : φ₂ y = φ₂ j := constant_on_bridge_component hadj.symm hbr_ji (fun w hw hwb ↦ by
    rw [hH_ji] at hw
    exact (hφ₂ w).trans (unitDemand_apply_of_ne (fun h ↦ hnot_ij (h ▸ hw.symm)) hwb))
    y (by rwa [hH_ji])
  have hφ₃_harm : ∀ w : V, H.Reachable i w → N.netCurrent φ₃ w = 0 := fun w hw ↦
    (hφ₃ w).trans (unitDemand_apply_of_ne (fun h ↦ hnot_ij (h ▸ hw))
      (fun h ↦ hnot_ij (hw.trans (h ▸ hy.symm))))
  have hφ₃_const := constant_on_bridge_component hadj hbr (fun w hw _ ↦ hφ₃_harm w hw)
  have hφ₃_ij := eq_other_side_of_netCurrent_zero_on_bridge hadj hbr hφ₃_harm
  have hφ₃_x : φ₃ x = φ₃ j := by linarith [hφ₃_const x hx]
  rw [N.effectiveResistance_eq_of_isUnitPotential
      (isUnitPotential_add (isUnitPotential_add hφ₁ hφ₂) hφ₃),
    N.effectiveResistance_eq_of_isUnitPotential hφ₁,
    N.effectiveResistance_eq_of_isUnitPotential hφ₂,
    N.effectiveResistance_eq_of_isUnitPotential hφ₃]
  simp only [Pi.add_apply]; linarith

/-- **Bridge Kantorovich dual lower bound on `W₁`**: if `s(i, j)` is a bridge in `N`, then
`ω_{ij} - 2 t (p_i + p_j) ≤ W₁(μ_{t,i}, μ_{t,j})`. -/
theorem wassersteinEDist_lazyWalkMeasure_ge_of_isBridge {N : ResistorNetwork V}
    (hconn : N.Connected) {i j : V} (hbr : N.supportGraph.IsBridge s(i, j))
    {t : ℝ} (ht0 : 0 ≤ t) (hti : t * weightedDegree N i ≤ 1)
    (htj : t * weightedDegree N j ≤ 1) :
    N.effectiveResistance i j - 2 * t * (nodeCurvature N i + nodeCurvature N j) ≤
      (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn t i) (lazyWalkMeasure N hconn t j)).toReal := by
  have h := two_param_bridge_dual_lower_bound hconn hbr ht0 hti ht0 htj
    (fun _ _ hx hy ↦ effectiveResistance_bridge_split hconn hbr hx hy)
  linarith

/-- Cut-link equality for resistance Ollivier–Ricci curvature: if `s(i, j)` is a bridge in a
connected resistor network, then `resistanceOllivierRicci N hconn i j = linkCurvature N i j`. -/
theorem resistanceOllivierRicci_eq_linkCurvature_of_isBridge {N : ResistorNetwork V}
    (hconn : N.Connected) {i j : V} (hbr : N.supportGraph.IsBridge s(i, j)) :
    resistanceOllivierRicci N hconn i j = linkCurvature N i j := by
  have hadj : N.supportGraph.Adj i j := hbr.reachable_iff_adj.mp (hconn.preconnected i j)
  refine le_antisymm ?_ (linkCurvature_le_resistanceOllivierRicci hconn hadj)
  have hωpos : 0 < N.effectiveResistance i j := effectiveResistance_pos_of_adj hadj
  have hki : 0 < weightedDegree N i := weightedDegree_pos_of_adj hadj
  have hkj : 0 < weightedDegree N j := weightedDegree_pos_of_adj hadj.symm
  refine le_of_tendsto_of_tendsto (tendsto_resistanceOllivierRicci hconn hadj.ne)
    tendsto_const_nhds ?_
  filter_upwards [Ioc_mem_nhdsGT (lt_min (inv_pos.mpr hki) (inv_pos.mpr hkj))] with t ht
  have hti : t * weightedDegree N i ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (ht.2.trans (min_le_left _ _)) hki.le
    rwa [inv_mul_cancel₀ hki.ne'] at this
  have htj : t * weightedDegree N j ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (ht.2.trans (min_le_right _ _)) hkj.le
    rwa [inv_mul_cancel₀ hkj.ne'] at this
  have hW := wassersteinEDist_lazyWalkMeasure_ge_of_isBridge hconn hbr ht.1.le hti htj
  have h1 : 1 - (TauCeti.wassersteinEDist 1 (lazyWalkMeasure N hconn t i)
        (lazyWalkMeasure N hconn t j)).toReal / N.effectiveResistance i j ≤
      2 * t * (nodeCurvature N i + nodeCurvature N j) / N.effectiveResistance i j := by
    rw [show 2 * t * (nodeCurvature N i + nodeCurvature N j) / N.effectiveResistance i j =
        1 - (N.effectiveResistance i j - 2 * t * (nodeCurvature N i + nodeCurvature N j)) /
          N.effectiveResistance i j by field_simp [hωpos.ne']; ring]
    linarith [div_le_div_of_nonneg_right hW hωpos.le]
  refine (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr ht.1.le)).trans_eq ?_
  rw [linkCurvature_eq_of_adj hadj]; field_simp [ht.1.ne', hωpos.ne']

end OllivierRicci

/-! ### 3. Degree-Normalized Lin–Lu–Yau Curvature (§4.2.2) -/

section ResistanceLLY

variable {V : Type*} [Fintype V]

/-- **Degree-normalized Lin–Lu–Yau curvature with respect to the resistance metric**:
the `t → 0⁺` limit `(1 / t) * (1 - W₁(ν_{t, i}, ν_{t, j}) / ω_{ij})` for normalized lazy random
walks `ν_{t, i} = (I - t Q diag(k)⁻¹) e_i`, defined unconditionally as the supremum over
`0 < t ≤ 1`. -/
noncomputable def resistanceLLYCurvature (N : ResistorNetwork V) (hconn : N.Connected)
    (i j : V) : ℝ :=
  sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    r = (1 / t) * (1 - (TauCeti.wassersteinEDist 1
      (normalizedLazyWalkMeasure N hconn t i)
      (normalizedLazyWalkMeasure N hconn t j)).toReal /
      N.effectiveResistance i j) }

/-- Definitional equation for `resistanceLLYCurvature`. -/
theorem resistanceLLYCurvature_def (N : ResistorNetwork V) (hconn : N.Connected) (i j : V) :
    resistanceLLYCurvature N hconn i j =
      sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
        r = (1 / t) * (1 - (TauCeti.wassersteinEDist 1
          (normalizedLazyWalkMeasure N hconn t i)
          (normalizedLazyWalkMeasure N hconn t j)).toReal /
          N.effectiveResistance i j) } := rfl

/-- `resistanceLLYCurvature` vanishes on the diagonal `i = j`. -/
@[simp]
theorem resistanceLLYCurvature_self (N : ResistorNetwork V) (hconn : N.Connected) (i : V) :
    resistanceLLYCurvature N hconn i i = 0 := by
  rw [resistanceLLYCurvature_def, N.effectiveResistance_self]
  refine sSup_div_zero_eq_zero (fun t ↦ t ≤ 1) (fun M ↦ ?_) _
  let t : ℝ := (max M 1 + 1)⁻¹
  have hden : 1 ≤ max M 1 + 1 := by linarith [le_max_right M 1]
  refine ⟨t, by simpa [t] using inv_anti₀ zero_lt_one hden, inv_pos.mpr (by linarith), ?_⟩
  simp only [t, one_div, inv_inv]
  linarith [le_max_left M 1]

/-- Symmetry of `resistanceLLYCurvature`. -/
theorem resistanceLLYCurvature_comm (N : ResistorNetwork V) (hconn : N.Connected) (i j : V) :
    resistanceLLYCurvature N hconn i j = resistanceLLYCurvature N hconn j i := by
  rw [resistanceLLYCurvature_def, resistanceLLYCurvature_def]
  congr 1; ext r; constructor <;>
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ht0, ht1, ?_⟩
    rw [normalizedLazyWalkMeasure_eq_lazyWalkMeasure, normalizedLazyWalkMeasure_eq_lazyWalkMeasure,
      wassersteinEDist_lazyWalkMeasure_comm, N.effectiveResistance_symm,
      ← normalizedLazyWalkMeasure_eq_lazyWalkMeasure,
      ← normalizedLazyWalkMeasure_eq_lazyWalkMeasure]

private lemma set_resistanceLLYCurvature_eq_image {N : ResistorNetwork V} (hconn : N.Connected)
    (i j : V) :
    { r : ℝ | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      r = (1 / t) * (1 - (TauCeti.wassersteinEDist 1
        (normalizedLazyWalkMeasure N hconn t i)
        (normalizedLazyWalkMeasure N hconn t j)).toReal /
        N.effectiveResistance i j) } =
    (fun t : ℝ ↦ (1 / t) * (1 - (TauCeti.wassersteinEDist 1
      (lazyWalkMeasure N hconn (t * (weightedDegree N i)⁻¹) i)
      (lazyWalkMeasure N hconn (t * (weightedDegree N j)⁻¹) j)).toReal /
      N.effectiveResistance i j)) '' Set.Ioc 0 1 := by
  ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioc,
    normalizedLazyWalkMeasure_eq_lazyWalkMeasure]
  exact ⟨fun ⟨t, ht0, ht1, h⟩ ↦ ⟨t, ⟨ht0, ht1⟩, h.symm⟩,
    fun ⟨t, ⟨ht0, ht1⟩, h⟩ ↦ ⟨t, ht0, ht1, h.symm⟩⟩

/-- **Limit convergence of resistance Lin–Lu–Yau curvature**: for `i ≠ j` in a connected network,
`(1 / t) * (1 - W₁(ν_{t,i}, ν_{t,j}) / ω_{ij}) → resistanceLLYCurvature N hconn i j` along
`𝓝[>] 0`. -/
theorem tendsto_resistanceLLYCurvature {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} (hij : i ≠ j) :
    Tendsto (fun t : ℝ ↦ (1 / t) * (1 - (TauCeti.wassersteinEDist 1
      (normalizedLazyWalkMeasure N hconn t i)
      (normalizedLazyWalkMeasure N hconn t j)).toReal /
      N.effectiveResistance i j)) (𝓝[>] 0) (𝓝 (resistanceLLYCurvature N hconn i j)) := by
  have hres := (scaled_ratio_antitoneOn_and_bddAbove hconn hij
    (inv_nonneg.mpr (weightedDegree_nonneg N i))
    (inv_nonneg.mpr (weightedDegree_nonneg N j))
    zero_lt_one
    (by simpa using mul_inv_mul_le_one (weightedDegree_nonneg N i) le_rfl)
    (by simpa using mul_inv_mul_le_one (weightedDegree_nonneg N j) le_rfl)).2.2
  rw [resistanceLLYCurvature_def, set_resistanceLLYCurvature_eq_image]
  simpa only [normalizedLazyWalkMeasure_eq_lazyWalkMeasure] using hres

/-- **Normalized product-coupling Wasserstein upper bound**: for `i ≠ j` and `0 ≤ t ≤ 1`,
`W₁(ν_{t,i}, ν_{t,j}) ≤ ω_{ij} - 2 t (p_i / k_i + p_j / k_j) + 2 t^2 c_{ij} / (k_i k_j)`. -/
theorem wassersteinEDist_normalizedLazyWalkMeasure_le {N : ResistorNetwork V}
    (hconn : N.Connected) {i j : V} (hij : i ≠ j) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (TauCeti.wassersteinEDist 1
        (normalizedLazyWalkMeasure N hconn t i)
        (normalizedLazyWalkMeasure N hconn t j)).toReal ≤
      N.effectiveResistance i j -
        2 * t * (nodeCurvature N i / weightedDegree N i +
          nodeCurvature N j / weightedDegree N j) +
        2 * t ^ 2 * N.conductance i j / (weightedDegree N i * weightedDegree N j) := by
  rw [normalizedLazyWalkMeasure_eq_lazyWalkMeasure, normalizedLazyWalkMeasure_eq_lazyWalkMeasure]
  have h := two_param_product_coupling_bound hconn hij
    (mul_nonneg ht0 (inv_nonneg.mpr (weightedDegree_nonneg N i)))
    (mul_inv_mul_le_one (weightedDegree_nonneg N i) ht1)
    (mul_nonneg ht0 (inv_nonneg.mpr (weightedDegree_nonneg N j)))
    (mul_inv_mul_le_one (weightedDegree_nonneg N j) ht1)
  refine h.trans_eq ?_
  simp only [div_eq_mul_inv]; ring

/-- Lower bound on degree-normalized resistance Lin–Lu–Yau curvature: for an active link
`N.supportGraph.Adj i j` in a connected network,
`normalizedLinkCurvature N i j ≤ resistanceLLYCurvature N hconn i j`. -/
theorem normalizedLinkCurvature_le_resistanceLLYCurvature {N : ResistorNetwork V}
    (hconn : N.Connected) {i j : V} (hadj : N.supportGraph.Adj i j) :
    normalizedLinkCurvature N i j ≤ resistanceLLYCurvature N hconn i j := by
  have hωpos : 0 < N.effectiveResistance i j := effectiveResistance_pos_of_adj hadj
  have hlow : Tendsto
      (fun t : ℝ ↦ normalizedLinkCurvature N i j -
        2 * t * N.conductance i j /
          ((weightedDegree N i * weightedDegree N j) * N.effectiveResistance i j))
      (𝓝[>] 0) (𝓝 (normalizedLinkCurvature N i j)) := by
    have hcont : Continuous (fun t : ℝ ↦ normalizedLinkCurvature N i j -
        2 * t * N.conductance i j /
          ((weightedDegree N i * weightedDegree N j) * N.effectiveResistance i j)) := by
      fun_prop
    convert hcont.continuousWithinAt.tendsto using 2; simp
  refine le_of_tendsto_of_tendsto hlow (tendsto_resistanceLLYCurvature hconn hadj.ne) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hW := wassersteinEDist_normalizedLazyWalkMeasure_le hconn hadj.ne ht.1.le ht.2
  have h1 : (2 * t * (nodeCurvature N i / weightedDegree N i +
          nodeCurvature N j / weightedDegree N j) -
        2 * t ^ 2 * N.conductance i j / (weightedDegree N i * weightedDegree N j)) /
      N.effectiveResistance i j ≤
      1 - (TauCeti.wassersteinEDist 1 (normalizedLazyWalkMeasure N hconn t i)
        (normalizedLazyWalkMeasure N hconn t j)).toReal / N.effectiveResistance i j := by
    rw [show (2 * t * (nodeCurvature N i / weightedDegree N i +
          nodeCurvature N j / weightedDegree N j) -
        2 * t ^ 2 * N.conductance i j / (weightedDegree N i * weightedDegree N j)) /
        N.effectiveResistance i j =
        1 - (N.effectiveResistance i j - 2 * t * (nodeCurvature N i / weightedDegree N i +
            nodeCurvature N j / weightedDegree N j) +
          2 * t ^ 2 * N.conductance i j / (weightedDegree N i * weightedDegree N j)) /
          N.effectiveResistance i j by field_simp [hωpos.ne']; ring]
    linarith [div_le_div_of_nonneg_right hW hωpos.le]
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr ht.1.le)))
  rw [normalizedLinkCurvature_eq_of_adj hadj]; field_simp [ht.1.ne', hωpos.ne']; ring_nf; rfl

/-- **Normalized cut-link equality**: if `s(i, j)` is a bridge in a connected resistor network,
then `resistanceLLYCurvature N hconn i j = normalizedLinkCurvature N i j`. -/
theorem resistanceLLYCurvature_eq_of_isBridge {N : ResistorNetwork V}
    (hconn : N.Connected) {i j : V} (hbr : N.supportGraph.IsBridge s(i, j)) :
    resistanceLLYCurvature N hconn i j = normalizedLinkCurvature N i j := by
  have hadj : N.supportGraph.Adj i j := hbr.reachable_iff_adj.mp (hconn.preconnected i j)
  refine le_antisymm ?_ (normalizedLinkCurvature_le_resistanceLLYCurvature hconn hadj)
  have hωpos : 0 < N.effectiveResistance i j := effectiveResistance_pos_of_adj hadj
  refine le_of_tendsto_of_tendsto (tendsto_resistanceLLYCurvature hconn hadj.ne)
    tendsto_const_nhds ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hW := two_param_bridge_dual_lower_bound hconn hbr
    (mul_nonneg ht.1.le (inv_nonneg.mpr (weightedDegree_nonneg N i)))
    (mul_inv_mul_le_one (weightedDegree_nonneg N i) ht.2)
    (mul_nonneg ht.1.le (inv_nonneg.mpr (weightedDegree_nonneg N j)))
    (mul_inv_mul_le_one (weightedDegree_nonneg N j) ht.2)
    (fun _ _ hx hy ↦ effectiveResistance_bridge_split hconn hbr hx hy)
  rw [← normalizedLazyWalkMeasure_eq_lazyWalkMeasure,
    ← normalizedLazyWalkMeasure_eq_lazyWalkMeasure] at hW
  have h1 : 1 - (TauCeti.wassersteinEDist 1 (normalizedLazyWalkMeasure N hconn t i)
        (normalizedLazyWalkMeasure N hconn t j)).toReal / N.effectiveResistance i j ≤
      2 * t * (nodeCurvature N i / weightedDegree N i +
        nodeCurvature N j / weightedDegree N j) / N.effectiveResistance i j := by
    rw [show 2 * t * (nodeCurvature N i / weightedDegree N i +
          nodeCurvature N j / weightedDegree N j) / N.effectiveResistance i j =
        1 - (N.effectiveResistance i j - 2 * (t * (weightedDegree N i)⁻¹ * nodeCurvature N i +
          t * (weightedDegree N j)⁻¹ * nodeCurvature N j)) /
          N.effectiveResistance i j by field_simp [hωpos.ne']; ring]
    linarith [div_le_div_of_nonneg_right hW hωpos.le]
  refine (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr ht.1.le)).trans_eq ?_
  rw [normalizedLinkCurvature_eq_of_adj hadj]; field_simp [ht.1.ne', hωpos.ne']

end ResistanceLLY

end Papers.arxiv_2201_06385

end

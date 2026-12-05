module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2206_07525.BorsukCap

import PaperLib.Geometry.Sphere.Slerp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2206_07525.Generalizations
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Random Antipodal Borsuk Approximations with High Minimum Degree

Formalization under standard Lean axioms of the probabilistic `N`-antipodal-pair construction in
Maya Sankar, *Homotopy and the Homomorphism Threshold of Odd Cycles* (`arXiv:2206.07525v1`), §5
(lines 887–897, part of `\label{cor:bound-dhom}`): sampling `N = M + 1` points `ω₀, …, ω_M`
independently and uniformly on `Sphere n` and forming `V = {ω₀, -ω₀, …, ω_M, -ω_M}` yields, for
large `M`, a `δ`-approximation `(borsukGraph n ε).induce V` of order `2 * (M + 1)` with minimum
degree at least `(1 - δ) * capMeasure n ε * |V|` (`exists_isBorsukApproxSet_minDegree_ge`,
`exists_fin_borsukApprox_minDegree_ge`).

## Source correspondence

* `main.tex`, Section 5 (proof of Corollary 5.8,
  `\label{cor:bound-dhom}`, lines 887–897): `randomAntipodalSet`, `doubleCap`,
  `exists_isBorsukApproxSet_minDegree_ge`, `exists_fin_borsukApprox_minDegree_ge`.
-/

public section

namespace Papers.arxiv_2206_07525

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Antipodal Double Caps and Cap Measure Bounds -/

/-- Union of the two open spherical caps of angular radius `ε` centered at `-x` and `x`. -/
def doubleCap (n : ℕ) (ε : ℝ) (x : Sphere n) : Set (Sphere n) :=
  sphericalAngleBall n (-x) ε ∪ sphericalAngleBall n x ε

lemma doubleCap_def (n : ℕ) (ε : ℝ) (x : Sphere n) :
    doubleCap n ε x = sphericalAngleBall n (-x) ε ∪ sphericalAngleBall n x ε := by rfl

@[simp] lemma mem_doubleCap {n : ℕ} {ε : ℝ} {x y : Sphere n} :
    y ∈ doubleCap n ε x ↔ sphereAngle y (-x) < ε ∨ sphereAngle y x < ε := by simp [doubleCap]

/-- For `ε ≤ π / 2`, the open spherical caps around `-x` and `x` of radius `ε` are disjoint. -/
theorem disjoint_sphericalAngleBall_neg {n : ℕ} {ε : ℝ} (hε : ε ≤ Real.pi / 2) (x : Sphere n) :
    Disjoint (sphericalAngleBall n (-x) ε) (sphericalAngleBall n x ε) :=
  Set.disjoint_left.mpr fun y h₁ h₂ ↦ by
    rw [mem_sphericalAngleBall] at h₁ h₂; rw [sphereAngle_neg_right] at h₁; linarith

/-- Every antipodal double cap `doubleCap n ε x` is open in `Sphere n`. -/
theorem isOpen_doubleCap (n : ℕ) (ε : ℝ) (x : Sphere n) : IsOpen (doubleCap n ε x) :=
  (isOpen_sphericalAngleBall n (-x) ε).union (isOpen_sphericalAngleBall n x ε)
private def sphereMeasure (n : ℕ) : Measure (Sphere n) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))
private instance instIsProbSphereMeasure (n : ℕ) : IsProbabilityMeasure (sphereMeasure n) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨⟨(sphereBasePoint n : EuclideanSpace ℝ (Fin (n + 1))), 0,
      ne_zero_of_mem_sphere one_ne_zero _⟩⟩
  dsimp only [sphereMeasure]; infer_instance
private def spherePiMeasure (n m : ℕ) : Measure (Fin m → Sphere n) :=
  Measure.pi fun _ : Fin m ↦ sphereMeasure n
private instance instIsProbSpherePiMeasure (n m : ℕ) :
    IsProbabilityMeasure (spherePiMeasure n m) := by dsimp only [spherePiMeasure]; infer_instance

/-- For `1 ≤ n` and `ε ≤ π / 2`, `doubleCap n ε x` has normalized surface measure
`2 * capMeasure n ε`. -/
theorem measureReal_doubleCap {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ≤ Real.pi / 2) (x : Sphere n) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).real
      (doubleCap n ε x) = 2 * capMeasure n ε := by
  change (sphereMeasure n).real (doubleCap n ε x) = 2 * capMeasure n ε
  rw [doubleCap_def, measureReal_union (disjoint_sphericalAngleBall_neg hε x)
    (isOpen_sphericalAngleBall n x ε).measurableSet]
  change (TauCeti.Probability.uniformSphereMeasure _).real _ +
    (TauCeti.Probability.uniformSphereMeasure _).real _ = _
  rw [measureReal_sphericalAngleBall_eq_capMeasure hn (-x) ε,
    measureReal_sphericalAngleBall_eq_capMeasure hn x ε]; ring

/-- Normalized cap measure never exceeds `1`. -/
theorem capMeasure_le_one (n : ℕ) (θ : ℝ) : capMeasure n θ ≤ 1 := by
  rw [capMeasure_def]
  change (sphereMeasure n).real (sphericalAngleBall n (sphereBasePoint n) θ) ≤ 1
  exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

/-- For `1 ≤ n` and `ε ≤ π / 2`, `2 * capMeasure n ε ≤ 1`. -/
theorem two_mul_capMeasure_le_one {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ≤ Real.pi / 2) :
    2 * capMeasure n ε ≤ 1 := by
  rw [← measureReal_doubleCap hn hε (sphereBasePoint n)]
  change (sphereMeasure n).real (doubleCap n ε (sphereBasePoint n)) ≤ 1
  exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
private lemma sphereMeasure_singleton_eq_zero {n : ℕ} (hn : 1 ≤ n) (z : Sphere n) :
    sphereMeasure n {z} = 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hdim : 2 ≤ Module.finrank ℝ E := by simp [E]; omega
  have hsub : ({z} : Set (Sphere n)) ⊆ (fun u : Sphere n ↦ ⟪(z : E), (u : E)⟫) ⁻¹' {1} := by
    intro u hu; rw [Set.mem_singleton_iff] at hu; subst hu
    simp [Set.mem_preimage, norm_eq_of_mem_sphere]
  have hle : sphereMeasure n {z} ≤
      ((sphereMeasure n).map (fun u : Sphere n ↦ ⟪(z : E), (u : E)⟫)) {1} := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 1)]; exact measure_mono hsub
  dsimp only [sphereMeasure] at hle
  rw [TauCeti.Probability.map_inner_uniformSphereMeasure hdim (z : E),
    norm_eq_of_mem_sphere z] at hle
  simp only [one_mul] at hle
  rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity,
    withDensity_apply _ (measurableSet_singleton 1),
    setLIntegral_measure_zero _ _ (measure_singleton 1)] at hle
  exact nonpos_iff_eq_zero.mp hle

/-! ### 2. Random Antipodal Point Sets and Bad Events -/

/-- The `2 * (M + 1)`-point antipodal vertex set `{ω₀, -ω₀, …, ω_M, -ω_M} ⊆ Sphere n`. -/
def randomAntipodalSet (n M : ℕ) (ω : Fin (M + 1) → Sphere n) : Set (Sphere n) :=
  ⋃ i : Fin (M + 1), ({ω i, -(ω i)} : Set (Sphere n))
lemma randomAntipodalSet_def (n M : ℕ) (ω : Fin (M + 1) → Sphere n) :
    randomAntipodalSet n M ω = ⋃ i : Fin (M + 1), ({ω i, -(ω i)} : Set (Sphere n)) := by rfl
@[simp] lemma mem_randomAntipodalSet {n M : ℕ} {ω : Fin (M + 1) → Sphere n} {v : Sphere n} :
    v ∈ randomAntipodalSet n M ω ↔ ∃ i : Fin (M + 1), v = ω i ∨ v = -(ω i) := by
  simp [randomAntipodalSet]

/-- Every `randomAntipodalSet n M ω` is closed under antipodal negation. -/
theorem neg_mem_randomAntipodalSet {n M : ℕ} {ω : Fin (M + 1) → Sphere n} {v : Sphere n}
    (hv : v ∈ randomAntipodalSet n M ω) : -v ∈ randomAntipodalSet n M ω := by
  rcases mem_randomAntipodalSet.mp hv with ⟨i, rfl | rfl⟩
  · exact mem_randomAntipodalSet.mpr ⟨i, Or.inr rfl⟩
  · exact mem_randomAntipodalSet.mpr ⟨i, Or.inl (neg_neg _)⟩

/-- Every `randomAntipodalSet n M ω` is finite. -/
theorem finite_randomAntipodalSet (n M : ℕ) (ω : Fin (M + 1) → Sphere n) :
    (randomAntipodalSet n M ω).Finite :=
  Set.finite_iUnion fun i ↦ (Set.finite_singleton (-(ω i))).insert (ω i)
private def antipodalEnum {n M : ℕ} (ω : Fin (M + 1) → Sphere n) (p : Fin (M + 1) × Bool) :
    Sphere n := if p.2 then -(ω p.1) else ω p.1
private lemma range_antipodalEnum {n M : ℕ} (ω : Fin (M + 1) → Sphere n) :
    Set.range (antipodalEnum ω) = randomAntipodalSet n M ω := by
  ext v; simp only [Set.mem_range, Prod.exists, Bool.exists_bool, antipodalEnum, Bool.false_eq_true,
    ↓reduceIte, mem_randomAntipodalSet]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, h.imp Eq.symm Eq.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, h.imp Eq.symm Eq.symm⟩⟩
private def splitCoord (n M : ℕ) (i : Fin (M + 1)) :
    (Fin (M + 1) → Sphere n) ≃ᵐ Sphere n × (Fin M → Sphere n) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Sphere n) i
private lemma measurePreserving_splitCoord (n M : ℕ) (i : Fin (M + 1)) :
    MeasurePreserving (splitCoord n M i) (spherePiMeasure n (M + 1))
      ((sphereMeasure n).prod (spherePiMeasure n M)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ sphereMeasure n) i
private def badPair (n M : ℕ) (i : Fin (M + 1)) (j : Fin M) : Set (Fin (M + 1) → Sphere n) :=
  splitCoord n M i ⁻¹' {p : Sphere n × (Fin M → Sphere n) | p.2 j = p.1 ∨ p.2 j = -p.1}
private def badNet (n M : ℕ) (η : ℝ) (z : Sphere n) : Set (Fin (M + 1) → Sphere n) :=
  Set.pi Set.univ fun _ : Fin (M + 1) ↦ (sphericalAngleBall n z η)ᶜ
private def capDev (n : ℕ) (ε : ℝ) (x y : Sphere n) : ℝ :=
  2 * capMeasure n ε - (doubleCap n ε x).indicator (fun _ ↦ (1 : ℝ)) y
private def badDegSlice (n M : ℕ) (δ ε : ℝ) : Set (Sphere n × (Fin M → Sphere n)) :=
  {p | 2 * δ * capMeasure n ε * (M : ℝ) ≤ ∑ j : Fin M, capDev n ε p.1 (p.2 j)}
private def badDeg (n M : ℕ) (δ ε : ℝ) (i : Fin (M + 1)) : Set (Fin (M + 1) → Sphere n) :=
  splitCoord n M i ⁻¹' badDegSlice n M δ ε

/-! ### 3. Probabilistic Estimates on the Three Bad Events -/

private lemma measure_badPair_eq_zero {n M : ℕ} (hn : 1 ≤ n) (i : Fin (M + 1)) (j : Fin M) :
    spherePiMeasure n (M + 1) (badPair n M i j) = 0 := by
  let S : Set (Sphere n × (Fin M → Sphere n)) := {p | p.2 j = p.1} ∪ {p | p.2 j = -p.1}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.union
      (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  change spherePiMeasure n (M + 1) (splitCoord n M i ⁻¹' S) = 0
  rw [(measurePreserving_splitCoord n M i).measure_preimage hS_meas.nullMeasurableSet,
    Measure.prod_apply hS_meas]
  have hslice : ∀ x : Sphere n, spherePiMeasure n M (Prod.mk x ⁻¹' S) = 0 := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' S =
        Function.eval (β := fun _ : Fin M ↦ Sphere n) j ⁻¹' ({x} ∪ {-x}) := by
      ext ω'; simp [S, or_comm]
    rw [hpre]
    exact Measure.pi_eval_preimage_null _ (measure_union_null
      (sphereMeasure_singleton_eq_zero hn x) (sphereMeasure_singleton_eq_zero hn (-x)))
  simp [hslice]
private lemma measureReal_iUnion_badPair_eq_zero {n M : ℕ} (hn : 1 ≤ n) :
    (spherePiMeasure n (M + 1)).real (⋃ (i : Fin (M + 1)) (j : Fin M), badPair n M i j) = 0 := by
  have hnull : spherePiMeasure n (M + 1)
      (⋃ (i : Fin (M + 1)) (j : Fin M), badPair n M i j) = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_badPair_eq_zero hn i j
  simp [Measure.real, hnull]
private lemma measureReal_badNet {n M : ℕ} (hn : 1 ≤ n) (η : ℝ) (z : Sphere n) :
    (spherePiMeasure n (M + 1)).real (badNet n M η z) = (1 - capMeasure n η) ^ (M + 1) := by
  have hm : MeasurableSet (sphericalAngleBall n z η) :=
    (isOpen_sphericalAngleBall n z η).measurableSet
  have hpi : spherePiMeasure n (M + 1) (badNet n M η z) =
      (sphereMeasure n (sphericalAngleBall n z η)ᶜ) ^ (M + 1) := by
    simp [badNet, spherePiMeasure, Measure.pi_pi]
  have hc : (sphereMeasure n).real (sphericalAngleBall n z η)ᶜ = 1 - capMeasure n η := by
    rw [measureReal_compl hm, probReal_univ]
    change 1 - (TauCeti.Probability.uniformSphereMeasure _).real _ = _
    rw [measureReal_sphericalAngleBall_eq_capMeasure hn z η]
  rw [Measure.real, hpi, ENNReal.toReal_pow, ← Measure.real, hc]
private lemma measureReal_biUnion_badNet_le {n M : ℕ} (hn : 1 ≤ n) (η : ℝ)
    (U : Finset (Sphere n)) :
    (spherePiMeasure n (M + 1)).real (⋃ z ∈ U, badNet n M η z) ≤
      (U.card : ℝ) * (1 - capMeasure n η) ^ (M + 1) :=
  measureReal_le_card_mul_of_subset_biUnion (spherePiMeasure n (M + 1)) _ U
    (badNet n M η) ((1 - capMeasure n η) ^ (M + 1)) subset_rfl
    fun z _ ↦ (measureReal_badNet hn η z).le
private lemma measurable_capDev_pair {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {n : ℕ} {ε : ℝ} {f g : X → Sphere n}
    (hf : Continuous f) (hg : Continuous g) :
    Measurable fun p : X ↦ capDev n ε (f p) (g p) := by
  let D : Set X := {p | g p ∈ doubleCap n ε (f p)}
  have hD_open : IsOpen D := by
    change IsOpen {p : X | g p ∈ doubleCap n ε (f p)}; simp only [mem_doubleCap]
    exact (isOpen_lt (continuous_sphereAngle.comp (hg.prodMk (continuous_neg.comp hf)))
      continuous_const).union
      (isOpen_lt (continuous_sphereAngle.comp (hg.prodMk hf)) continuous_const)
  have heq : (fun p : X ↦ capDev n ε (f p) (g p)) =
      fun p : X ↦ 2 * capMeasure n ε - D.indicator (fun _ ↦ (1 : ℝ)) p := by
    ext p; by_cases hp : p ∈ D
    · have hp' : g p ∈ doubleCap n ε (f p) := hp
      dsimp only [capDev]; rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
    · have hp' : g p ∉ doubleCap n ε (f p) := hp
      dsimp only [capDev]; rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
  rw [heq]; exact measurable_const.sub (measurable_const.indicator hD_open.measurableSet)
private lemma measurableSet_badDegSlice (n M : ℕ) (δ ε : ℝ) :
    MeasurableSet (badDegSlice n M δ ε) :=
  measurableSet_le measurable_const <| Finset.measurable_fun_sum Finset.univ fun j _ ↦
    measurable_capDev_pair continuous_fst ((continuous_apply j).comp continuous_snd)
private lemma hasSubgaussianMGF_capDev {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ≤ Real.pi / 2)
    (x : Sphere n) : HasSubgaussianMGF (capDev n ε x) (1 / 4) (sphereMeasure n) := by
  let p : ℝ := 2 * capMeasure n ε
  have hm : Measurable (capDev n ε x) := measurable_capDev_pair continuous_const continuous_id
  have hIcc : ∀ y : Sphere n, capDev n ε x y ∈ Set.Icc (p - 1) p := fun y ↦ by
    by_cases hy : y ∈ doubleCap n ε x <;> simp [capDev, p, hy]
  have hint : ∫ y, capDev n ε x y ∂(sphereMeasure n) = 0 := by
    have hi₂ : Integrable ((doubleCap n ε x).indicator fun _ : Sphere n ↦ (1 : ℝ))
        (sphereMeasure n) :=
      (integrable_const (1 : ℝ)).indicator (isOpen_doubleCap n ε x).measurableSet
    change ∫ y, (p - (doubleCap n ε x).indicator (fun _ ↦ (1 : ℝ)) y) ∂(sphereMeasure n) = 0
    rw [integral_sub (integrable_const p) hi₂, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ (isOpen_doubleCap n ε x).measurableSet, smul_eq_mul, mul_one]
    change p - (TauCeti.Probability.uniformSphereMeasure _).real (doubleCap n ε x) = 0
    rw [measureReal_doubleCap hn hε x, sub_self]
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm.aemeasurable
    (Filter.Eventually.of_forall hIcc) hint
  have hparam : ((‖p - (p - 1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by
    rw [show p - (p - 1) = 1 by ring, nnNorm_one]; ext; push_cast; norm_num
  rwa [hparam] at hsub
private lemma measureReal_badDegSlice_le {n M : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hε_le : ε ≤ Real.pi / 2) (hδ_pos : 0 < δ) (x : Sphere n) :
    (spherePiMeasure n M).real (Prod.mk x ⁻¹' badDegSlice n M δ ε) ≤
      Real.exp (-(8 * δ ^ 2 * capMeasure n ε ^ 2) * (M : ℝ)) := by
  let X : Fin M → (Fin M → Sphere n) → ℝ := fun j ω' ↦ capDev n ε x (ω' j)
  let t : ℝ := 2 * δ * capMeasure n ε * (M : ℝ)
  have ht : 0 ≤ t := by have := capMeasure_nonneg n ε; positivity
  have hmZ : Measurable (capDev n ε x) := measurable_capDev_pair continuous_const continuous_id
  have hindep : iIndepFun X (spherePiMeasure n M) := iIndepFun_pi fun _ ↦ hmZ.aemeasurable
  have hZ := hasSubgaussianMGF_capDev hn hε_le x
  have hsubG : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      HasSubgaussianMGF (X j) (1 / 4) (spherePiMeasure n M) := fun j _ ↦ by
    change HasSubgaussianMGF ((capDev n ε x) ∘ Function.eval j) (1 / 4) (spherePiMeasure n M)
    refine HasSubgaussianMGF.of_map (measurable_pi_apply j).aemeasurable ?_
    dsimp only [spherePiMeasure]
    rwa [(measurePreserving_eval (μ := fun _ : Fin M ↦ sphereMeasure n) j).map_eq]
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG ht
  have hexp : -t ^ 2 / (2 * ((∑ _j ∈ (Finset.univ : Finset (Fin M)), (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) =
      -(8 * δ ^ 2 * capMeasure n ε ^ 2) * (M : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, t]
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    · have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM; field_simp; ring
  rwa [hexp] at htail
private lemma measureReal_badDeg_le {n M : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hε_le : ε ≤ Real.pi / 2) (hδ_pos : 0 < δ) (i : Fin (M + 1)) :
    (spherePiMeasure n (M + 1)).real (badDeg n M δ ε i) ≤
      Real.exp (-(8 * δ ^ 2 * capMeasure n ε ^ 2) * (M : ℝ)) := by
  set r : ℝ := Real.exp (-(8 * δ ^ 2 * capMeasure n ε ^ 2) * (M : ℝ))
  have hS := measurableSet_badDegSlice n M δ ε
  have hle : spherePiMeasure n (M + 1) (badDeg n M δ ε i) ≤ ENNReal.ofReal r := by
    rw [badDeg, (measurePreserving_splitCoord n M i).measure_preimage hS.nullMeasurableSet,
      Measure.prod_apply hS]
    calc ∫⁻ x, spherePiMeasure n M (Prod.mk x ⁻¹' badDegSlice n M δ ε) ∂(sphereMeasure n)
      _ ≤ ∫⁻ _x, ENNReal.ofReal r ∂(sphereMeasure n) := lintegral_mono fun x ↦ by
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (measureReal_badDegSlice_le hn hε_le hδ_pos x)
      _ = ENNReal.ofReal r := by simp
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_nonneg _))
private lemma measureReal_iUnion_badDeg_le {n M : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hε_le : ε ≤ Real.pi / 2) (hδ_pos : 0 < δ) :
    (spherePiMeasure n (M + 1)).real (⋃ i : Fin (M + 1), badDeg n M δ ε i) ≤
      ((M : ℝ) + 1) * Real.exp (-(8 * δ ^ 2 * capMeasure n ε ^ 2) * (M : ℝ)) := by
  have hcov : (⋃ i : Fin (M + 1), badDeg n M δ ε i) ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin (M + 1))), badDeg n M δ ε i := by simp
  simpa [Nat.cast_add, Nat.cast_one] using measureReal_le_card_mul_of_subset_biUnion
    (spherePiMeasure n (M + 1)) _ Finset.univ (badDeg n M δ ε)
    (Real.exp (-(8 * δ ^ 2 * capMeasure n ε ^ 2) * (M : ℝ))) hcov
    fun i _ ↦ measureReal_badDeg_le hn hε_le hδ_pos i
private lemma tendsto_linear_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) * Real.exp (-c * (M : ℝ))) Filter.atTop (𝓝 0) := by
  have hu : Filter.Tendsto (fun M : ℕ ↦ c * (M : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have hsum := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).const_mul (1 / c)).add
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hu)
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr fun M ↦ ?_
  dsimp only [Function.comp_def]; have : c ≠ 0 := hc.ne'
  rw [pow_one, show -(c * (M : ℝ)) = -c * (M : ℝ) by ring]; field_simp

private lemma exists_good_sample {n : ℕ} {δ ε : ℝ} (hn : 1 ≤ n) (hε_pos : 0 < ε)
    (hε_le : ε ≤ Real.pi / 2) (hδ_pos : 0 < δ) (U : Finset (Sphere n)) :
    ∃ (M : ℕ) (ω : Fin (M + 1) → Sphere n),
      (∀ (i : Fin (M + 1)) (j : Fin M), ω ∉ badPair n M i j) ∧
      (∀ z ∈ U, ω ∉ badNet n M (δ / 2) z) ∧
      (∀ i : Fin (M + 1), ω ∉ badDeg n M δ ε i) := by
  set c : ℝ := 8 * δ ^ 2 * capMeasure n ε ^ 2
  have hc_pos : 0 < c := by have := capMeasure_pos n hε_pos; positivity
  set q : ℝ := 1 - capMeasure n (δ / 2)
  have hq_nonneg : 0 ≤ q := sub_nonneg.mpr (capMeasure_le_one n (δ / 2))
  have hq_lt_one : q < 1 := by linarith [capMeasure_pos n (half_pos hδ_pos)]
  have ht₁ : Filter.Tendsto (fun M : ℕ ↦ (U.card : ℝ) * q ^ (M + 1)) Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul (U.card : ℝ)
  have ht₂ := tendsto_linear_mul_exp_neg hc_pos
  obtain ⟨M, hM⟩ := ((ht₁.add ht₂).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1))).exists
  let B₁ := ⋃ (i : Fin (M + 1)) (j : Fin M), badPair n M i j
  let B₂ := ⋃ z ∈ U, badNet n M (δ / 2) z
  let B₃ := ⋃ i : Fin (M + 1), badDeg n M δ ε i
  have hlt : (spherePiMeasure n (M + 1)).real (B₁ ∪ B₂ ∪ B₃) < 1 := by
    calc (spherePiMeasure n (M + 1)).real (B₁ ∪ B₂ ∪ B₃)
      _ ≤ (spherePiMeasure n (M + 1)).real (B₁ ∪ B₂) + (spherePiMeasure n (M + 1)).real B₃ :=
          measureReal_union_le _ _
      _ ≤ (spherePiMeasure n (M + 1)).real B₁ + (spherePiMeasure n (M + 1)).real B₂ +
            (spherePiMeasure n (M + 1)).real B₃ := by
          linarith [measureReal_union_le (μ := spherePiMeasure n (M + 1)) B₁ B₂]
      _ ≤ 0 + (U.card : ℝ) * q ^ (M + 1) + ((M : ℝ) + 1) * Real.exp (-c * (M : ℝ)) := by
          have h₁ := measureReal_iUnion_badPair_eq_zero (M := M) hn
          have h₂ := measureReal_biUnion_badNet_le (M := M) hn (δ / 2) U
          have h₃ := measureReal_iUnion_badDeg_le (M := M) hn hε_le hδ_pos
          rw [show -(8 * δ ^ 2 * capMeasure n ε ^ 2) * (M : ℝ) = -c * (M : ℝ) by ring] at h₃
          linarith
      _ < 1 := by linarith
  have hne_univ : B₁ ∪ B₂ ∪ B₃ ≠ Set.univ := fun heq ↦ by
    rw [heq, probReal_univ] at hlt; exact lt_irrefl 1 hlt
  obtain ⟨ω, hω⟩ := Set.nonempty_compl.mpr hne_univ
  rw [Set.mem_compl_iff, Set.mem_union, Set.mem_union, not_or, not_or] at hω
  exact ⟨M, ω, fun i j hij ↦ hω.1.1 (Set.mem_iUnion₂.mpr ⟨i, j, hij⟩),
    fun z hz hzn ↦ hω.1.2 (Set.mem_iUnion₂.mpr ⟨z, hz, hzn⟩),
    fun i hi ↦ hω.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩

/-! ### 4. Deterministic Graph Properties and Minimum Degree Bound -/

private lemma splitCoord_apply {n M : ℕ} (i : Fin (M + 1)) (ω : Fin (M + 1) → Sphere n) :
    splitCoord n M i ω = (ω i, fun j : Fin M ↦ ω (i.succAbove j)) := rfl
private lemma injective_antipodalEnum_of_not_badPair {n M : ℕ} {ω : Fin (M + 1) → Sphere n}
    (hpair : ∀ (i : Fin (M + 1)) (j : Fin M), ω ∉ badPair n M i j) :
    Function.Injective (antipodalEnum ω) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
  by_cases hi : i₁ = i₂
  · subst hi; cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (Metric.unitSphere_ne_neg_self (ω i₁) heq)
    · exact False.elim (Metric.unitSphere_ne_neg_self (ω i₁) heq.symm)
    · rfl
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    refine False.elim (hpair i₁ j ?_)
    rw [badPair, Set.mem_preimage, splitCoord_apply]; dsimp only [Set.mem_ofPred_eq]; rw [hj]
    cases b₁ <;> cases b₂ <;> dsimp only [antipodalEnum, Bool.false_eq_true, ↓reduceIte] at heq
    · exact Or.inl heq.symm
    · exact Or.inr (neg_eq_iff_eq_neg.mp heq.symm)
    · exact Or.inr heq.symm
    · exact Or.inl (neg_inj.mp heq.symm)
private def antipodalEquiv {n M : ℕ} {ω : Fin (M + 1) → Sphere n}
    (hpair : ∀ (i : Fin (M + 1)) (j : Fin M), ω ∉ badPair n M i j) :
    Fin (M + 1) × Bool ≃ randomAntipodalSet n M ω :=
  Equiv.ofBijective
    (fun p ↦ ⟨antipodalEnum ω p, by rw [← range_antipodalEnum]; exact ⟨p, rfl⟩⟩)
    ⟨fun _ _ h ↦ injective_antipodalEnum_of_not_badPair hpair (Subtype.ext_iff.mp h),
      fun ⟨v, hv⟩ ↦ by rw [← range_antipodalEnum] at hv; obtain ⟨p, rfl⟩ := hv; exact ⟨p, rfl⟩⟩
private lemma card_randomAntipodalSet {n M : ℕ} {ω : Fin (M + 1) → Sphere n}
    (hpair : ∀ (i : Fin (M + 1)) (j : Fin M), ω ∉ badPair n M i j)
    (instF : Fintype (randomAntipodalSet n M ω)) :
    @Fintype.card (randomAntipodalSet n M ω) instF = 2 * (M + 1) := by
  let _ := instF; rw [← Fintype.card_congr (antipodalEquiv hpair)]; simp [mul_comm]
private lemma isBorsukApproxSet_randomAntipodalSet {n M : ℕ} {δ ε : ℝ} {U₀ : Set (Sphere n)}
    (hU₀ : IsBorsukApproxSet n (δ / 2) ε U₀) (hδ_lt_ε : δ < ε) {ω : Fin (M + 1) → Sphere n}
    (hnet : ∀ z ∈ hU₀.finite.toFinset, ω ∉ badNet n M (δ / 2) z) :
    IsBorsukApproxSet n δ ε (randomAntipodalSet n M ω) := by
  rw [isBorsukApproxSet_def]
  refine ⟨hU₀.one_le, by linarith [hU₀.delta_pos], hδ_lt_ε, finite_randomAntipodalSet n M ω,
    fun _ hv ↦ neg_mem_randomAntipodalSet hv, fun x ↦ ?_⟩
  obtain ⟨z, hzU, hzx⟩ := hU₀.exists_close x
  have hnot := hnet z (hU₀.finite.mem_toFinset.mpr hzU)
  simp only [badNet, Set.mem_pi, Set.mem_univ, Set.mem_compl_iff, mem_sphericalAngleBall,
    forall_true_left, not_forall, not_lt] at hnot
  obtain ⟨i, hiz⟩ := hnot
  exact ⟨ω i, mem_randomAntipodalSet.mpr ⟨i, Or.inl rfl⟩,
    (sphereAngle_triangle (ω i) z x).trans_lt (by linarith)⟩
private def induceNegIso {n : ℕ} (ε : ℝ) {V : Set (Sphere n)} (hneg : ∀ v ∈ V, -v ∈ V) :
    (borsukGraph n ε).induce V ≃g (borsukGraph n ε).induce V where
  toFun u := ⟨-u.1, hneg u.1 u.2⟩
  invFun u := ⟨-u.1, hneg u.1 u.2⟩
  left_inv u := Subtype.ext (neg_neg u.1)
  right_inv u := Subtype.ext (neg_neg u.1)
  map_rel_iff' {u w} := borsukGraph_adj_neg_symm n ε u.1 w.1

private lemma degree_omega_ge_of_good {n M : ℕ} {δ ε : ℝ} (hn : 1 ≤ n) (hε_pos : 0 < ε)
    (hε_le : ε ≤ Real.pi / 2) (hδ_pos : 0 < δ) {ω : Fin (M + 1) → Sphere n}
    (hpair : ∀ (k : Fin (M + 1)) (j : Fin M), ω ∉ badPair n M k j)
    (hdeg : ∀ k : Fin (M + 1), ω ∉ badDeg n M δ ε k) :
    let V := randomAntipodalSet n M ω
    let G := (borsukGraph n ε).induce V
    ∀ [Fintype V] [DecidableRel G.Adj] (i : Fin (M + 1)),
      (1 - δ) * capMeasure n ε * (2 * ((M : ℝ) + 1)) ≤
        (G.degree ⟨ω i, mem_randomAntipodalSet.mpr ⟨i, Or.inl rfl⟩⟩ : ℝ) := by
  intro V G instF instD i
  let e := antipodalEquiv hpair
  have he_val : ∀ p : Fin (M + 1) × Bool, (e p).1 = antipodalEnum ω p := fun _ ↦ rfl
  let vi : V := e (i, false)
  have hvi : vi = ⟨ω i, mem_randomAntipodalSet.mpr ⟨i, Or.inl rfl⟩⟩ := Subtype.ext rfl
  rw [← hvi]
  let nvi : V := e (i, true)
  have hε_pi : ε ≤ Real.pi := hε_le.trans (by linarith [Real.pi_pos])
  have hadj_nvi : G.Adj vi nvi := by
    change (borsukGraph n ε).Adj (e (i, false)).1 (e (i, true)).1
    rw [he_val, he_val, borsukGraph_adj_iff_of_le_pi hε_pi]; simpa [antipodalEnum] using hε_pos
  let pred : Fin M → Prop := fun j ↦ ω (i.succAbove j) ∈ doubleCap n ε (ω i)
  let decPred : DecidablePred pred := Classical.decPred pred
  let J : Finset (Fin M) := @Finset.filter (Fin M) pred decPred Finset.univ
  let flag : Fin M → Bool := fun j ↦
    @decide (sphereAngle (ω (i.succAbove j)) (-(ω i)) < ε) (Classical.propDecidable _)
  let nbr : Fin M → V := fun j ↦ e (i.succAbove j, !flag j)
  have hnbr_inj : Function.Injective nbr := fun _ _ h ↦
    Fin.succAbove_right_injective (Prod.ext_iff.mp (e.injective h)).1
  have hnot_mem : nvi ∉ J.image nbr := by
    rw [Finset.mem_image]; rintro ⟨j, _, hj⟩
    have hfst : i.succAbove j = i := (Prod.ext_iff.mp (e.injective hj)).1
    exact Fin.succAbove_ne i j hfst
  have hsub : insert nvi (J.image nbr) ⊆ G.neighborFinset vi := by
    intro w hw; rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hadj_nvi
    · obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hw'
      have hj_cap : ω (i.succAbove j) ∈ doubleCap n ε (ω i) :=
        (@Finset.mem_filter (Fin M) pred decPred Finset.univ j).mp hjJ |>.2
      change (borsukGraph n ε).Adj (e (i, false)).1 (e (i.succAbove j, !flag j)).1
      rw [he_val, he_val, borsukGraph_adj_iff_of_le_pi hε_pi]; dsimp only [antipodalEnum]
      by_cases hfl : sphereAngle (ω (i.succAbove j)) (-(ω i)) < ε
      · have htrue : flag j = true := @decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr hfl
        simp only [htrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rwa [← sphereAngle_neg_neg (ω i) (-ω (i.succAbove j)), neg_neg, sphereAngle_comm]
      · have hfalse : flag j = false :=
          @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr hfl
        simp only [hfalse, Bool.not_false, Bool.false_eq_true, ↓reduceIte, neg_neg]
        rw [sphereAngle_comm]; exact (mem_doubleCap.mp hj_cap).resolve_left hfl
  have hcard_le : 1 + J.card ≤ G.degree vi := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc 1 + J.card = (insert nvi (J.image nbr)).card := by
          rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hnbr_inj,
            add_comm]
      _ ≤ (G.neighborFinset vi).card := Finset.card_le_card hsub
  have hnot_deg := hdeg i
  rw [badDeg, Set.mem_preimage, splitCoord_apply, badDegSlice, Set.mem_ofPred_eq,
    not_le] at hnot_deg
  have hsum_eq : (∑ j : Fin M, capDev n ε (ω i) (ω (i.succAbove j))) =
      2 * capMeasure n ε * (M : ℝ) - (J.card : ℝ) := by
    let _ : DecidablePred pred := decPred
    have hind : (∑ j : Fin M,
        (doubleCap n ε (ω i)).indicator (fun _ ↦ (1 : ℝ)) (ω (i.succAbove j))) = (J.card : ℝ) := by
      have hcongr : ∀ j : Fin M,
          (doubleCap n ε (ω i)).indicator (fun _ ↦ (1 : ℝ)) (ω (i.succAbove j)) =
            if pred j then 1 else 0 := fun j ↦ by
        by_cases hj : pred j
        · rw [Set.indicator_of_mem hj]; simp only [hj, ↓reduceIte]
        · rw [Set.indicator_of_notMem hj]; simp only [hj, ↓reduceIte]
      simp_rw [hcongr]; simp [J, Finset.sum_boole]
    simp only [capDev, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hind]; ring
  rw [hsum_eq] at hnot_deg
  have h2cap : 2 * capMeasure n ε ≤ 1 := two_mul_capMeasure_le_one hn hε_le
  have hprod_le_one : (1 - δ) * (2 * capMeasure n ε) ≤ 1 := by nlinarith [capMeasure_nonneg n ε]
  have hdeg_cast : (1 : ℝ) + (J.card : ℝ) ≤ (G.degree vi : ℝ) := by exact_mod_cast hcard_le
  linarith

/-- Probabilistic antipodal-pair existence theorem: for `1 ≤ n`, `0 < ε ≤ π / 2`, and
`0 < δ < min 1 ε`, there exists a `δ`-approximation `V ⊆ Sphere n` to `borsukGraph n ε` whose
induced subgraph has minimum degree at least `(1 - δ) * capMeasure n ε * |V|`. -/
theorem exists_isBorsukApproxSet_minDegree_ge {n : ℕ} {δ ε : ℝ} (hn : 1 ≤ n)
    (hε_pos : 0 < ε) (hε_le : ε ≤ Real.pi / 2) (hδ_pos : 0 < δ) (hδ_lt : δ < min 1 ε) :
    ∃ V : Set (Sphere n), IsBorsukApproxSet n δ ε V ∧
      ∀ (instF : Fintype V) (instD : DecidableRel ((borsukGraph n ε).induce V).Adj),
        (1 - δ) * capMeasure n ε * (@Fintype.card V instF : ℝ) ≤
          ((@SimpleGraph.minDegree V ((borsukGraph n ε).induce V) instF instD) : ℝ) := by
  have hδ_lt_ε : δ < ε := (lt_min_iff.mp hδ_lt).2
  obtain ⟨U₀, hU₀⟩ := exists_isBorsukApproxSet hn (half_pos hδ_pos) (by linarith : δ / 2 < ε)
  obtain ⟨M, ω, hpair, hnet, hdeg⟩ :=
    exists_good_sample hn hε_pos hε_le hδ_pos hU₀.finite.toFinset
  let V := randomAntipodalSet n M ω
  have hV : IsBorsukApproxSet n δ ε V := isBorsukApproxSet_randomAntipodalSet hU₀ hδ_lt_ε hnet
  refine ⟨V, hV, fun instF instD ↦ ?_⟩
  let _ := instF; let _ := instD
  let G := (borsukGraph n ε).induce V
  have : Nonempty V := hV.nonempty.to_subtype
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv, card_randomAntipodalSet hpair instF]; push_cast
  rcases mem_randomAntipodalSet.mp v.2 with ⟨i, hv_eq | hv_eq⟩
  · rw [show v = ⟨ω i, mem_randomAntipodalSet.mpr ⟨i, Or.inl rfl⟩⟩ from Subtype.ext hv_eq]
    exact degree_omega_ge_of_good hn hε_pos hε_le hδ_pos hpair hdeg i
  · let iso := induceNegIso ε (V := V) (fun _ hu ↦ neg_mem_randomAntipodalSet hu)
    let u : V := ⟨ω i, mem_randomAntipodalSet.mpr ⟨i, Or.inl rfl⟩⟩
    rw [show v = iso u from Subtype.ext hv_eq, iso.degree_eq u]
    exact degree_omega_ge_of_good hn hε_pos hε_le hδ_pos hpair hdeg i

/-- Finite-vertex-indexed formulation of `exists_isBorsukApproxSet_minDegree_ge`: there exist
`m > 0`, a graph `G` on `Fin m`, a `δ`-approximation `V ⊆ Sphere n`, and a graph isomorphism
`G ≃g (borsukGraph n ε).induce V` with `(1 - δ) * capMeasure n ε * m ≤ G.minDegree`. -/
theorem exists_fin_borsukApprox_minDegree_ge {n : ℕ} {δ ε : ℝ} (hn : 1 ≤ n)
    (hε_pos : 0 < ε) (hε_le : ε ≤ Real.pi / 2) (hδ_pos : 0 < δ) (hδ_lt : δ < min 1 ε) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)) (V : Set (Sphere n)),
      IsBorsukApproxSet n δ ε V ∧
        ∃ (_ : G ≃g (borsukGraph n ε).induce V),
          0 < m ∧ ∀ [DecidableRel G.Adj],
            (1 - δ) * capMeasure n ε * (m : ℝ) ≤ (G.minDegree : ℝ) := by
  obtain ⟨V, hV, hmin⟩ := exists_isBorsukApproxSet_minDegree_ge hn hε_pos hε_le hδ_pos hδ_lt
  let _ : Fintype V := hV.finite.fintype
  have : Nonempty V := hV.nonempty.to_subtype
  let m : ℕ := Fintype.card V
  let eV : Fin m ≃ V := (Fintype.equivFin V).symm
  let G : SimpleGraph (Fin m) := ((borsukGraph n ε).induce V).comap eV
  let eG : G ≃g (borsukGraph n ε).induce V := { toEquiv := eV, map_rel_iff' := Iff.rfl }
  refine ⟨m, G, V, hV, eG, Fintype.card_pos, fun [instDG : DecidableRel G.Adj] ↦ ?_⟩
  let instDV : DecidableRel ((borsukGraph n ε).induce V).Adj := Classical.decRel _
  rw [eG.minDegree_eq]; exact hmin _ instDV

end

end Papers.arxiv_2206_07525

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable
public import Papers.arxiv_2206_11094.DyadicUniform
public import Papers.arxiv_2206_11094.GeometricChiSquared

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Support

/-!
# Geometry and Scope of the Dyadic Uniform Mixture Hull

Formalization of the extreme-point, Riemann-integrable density, and counterexample results for the
dyadic uniform mixture hull from Ludwig Baringhaus and Rudolf Grübel, *Discrete mixture
representations of parametric distribution families: geometry and statistics*
(`arXiv:2206.11094v1`).

## Main declarations

- **Generator family**: `dyadicUniformFamily`, `dyadicIntervalSet`, `dyadicUniformOnSet`,
  `discreteMixtureHull_dyadicUniformFamily_eq_mixtureHull`,
  `discreteMixtureHull_dyadicUniformOnSet_eq`, `mixtureHull_dyadicUniformOnSet_eq`,
  `uniformMeasure_mem_discreteMixtureHull_dyadicUniformFamily`.
- **Absence of extreme measures**: `dyadicUniformFamily_eq_sum_subintervals`,
  `not_dyadicUniformFamily_zero_eq_shifted_subinterval_sum`,
  `exists_distinct_half_decomp_dyadicUniformFamily`,
  `not_isExtremeMeasure_dyadicUniformMixtureHull`,
  `extremeMeasures_dyadicUniformMixtureHull_eq_empty`,
  `not_isBarycenterExtremeMeasure_dyadicUniformMixtureHull`.
- **Locally Riemann-integrable densities**: `dyadicLowerStep`, `dyadicLowerStep_nonneg`,
  `dyadicLowerStep_mono_succ`, `dyadicLowerStep_le`, `tendsto_integral_dyadicLowerStep`,
  `unitIntervalCond_mem_discreteMixtureHull_dyadicUniformFamily`,
  `mem_discreteMixtureHull_dyadicUniformFamily_of_riemannIntegrable_density`,
  `mem_dyadicUniformMixtureHull_of_riemannIntegrable_density`,
  `mem_dyadicUniformMixtureHull_of_exists_riemannIntegrable_density`.
- **Absolutely continuous counterexample**: `denseOpenRationalUnion`,
  `denseOpenComplementMeasure`, `exists_Ioo_subset_support_of_mem_dyadicUniformMixtureHull`,
  `not_Ioo_subset_support_denseOpenComplementMeasure`,
  `denseOpenComplementMeasure_notMem_dyadicUniformMixtureHull`,
  `exists_ac_prob_notMem_dyadicUniformMixtureHull`.

## Source correspondence

From `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`),
Sec. 4 (`lines 735–758`), Theorem 11 (`\label{thm:unifconv}`) & App. (`lines 1545–1602`):
- Theorem 11(a) (`lines 745, 1546–1562`): `not_isExtremeMeasure_dyadicUniformMixtureHull`,
  `extremeMeasures_dyadicUniformMixtureHull_eq_empty`,
  `not_isBarycenterExtremeMeasure_dyadicUniformMixtureHull`.
- Theorem 11(b) (`lines 749–751, 1564–1584`): `dyadicLowerStep`,
  `mem_discreteMixtureHull_dyadicUniformFamily_of_riemannIntegrable_density`,
  `mem_dyadicUniformMixtureHull_of_exists_riemannIntegrable_density`.
- Theorem 11(c) (`lines 755–758, 1586–1602`): `denseOpenComplementMeasure`,
  `exists_ac_prob_notMem_dyadicUniformMixtureHull`.
-/

public section
noncomputable section
namespace Papers.arxiv_2206_11094

open BoxIntegral Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

private lemma hasSum_of_tsum_ofReal_unif {ι : Type*} {f : ι → ℝ} {r : ℝ}
    (hf_nonneg : ∀ i, 0 ≤ f i) (hr : 0 ≤ r)
    (hsum : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal r) : HasSum f r := by
  have hne : ∑' i, ((f i).toNNReal : ℝ≥0∞) ≠ ⊤ := by
    simpa [ENNReal.ofReal] using hsum ▸ ENNReal.ofReal_ne_top
  have hreal : Summable f := (NNReal.summable_coe.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)).congr fun i ↦ Real.coe_toNNReal _ (hf_nonneg i)
  have htsum : ∑' i, f i = r := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nonneg) hr,
      ENNReal.ofReal_tsum_of_nonneg hf_nonneg hreal, hsum]
  exact htsum ▸ hreal.hasSum

/-! ### Canonical dyadic uniform generator family -/

/-- Countable family of uniform measures on `((k : ℝ) * 2 ^ m, (k + 1) * 2 ^ m)` (`k, m : ℤ`). -/
def dyadicUniformFamily (km : ℤ × ℤ) : Measure ℝ :=
  uniformMeasure (dyadicInterval km.1 km.2).1 (dyadicInterval km.1 km.2).2

/-- Unfolding lemma for `dyadicUniformFamily`. -/
theorem dyadicUniformFamily_def (km : ℤ × ℤ) : dyadicUniformFamily km =
    uniformMeasure (dyadicInterval km.1 km.2).1 (dyadicInterval km.1 km.2).2 := by rfl

@[simp] theorem dyadicUniformFamily_apply (km : ℤ × ℤ) : dyadicUniformFamily km =
    uniformMeasure ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 : ℝ) + 1) * (2 : ℝ) ^ km.2) := by
  rw [dyadicUniformFamily_def, dyadicInterval_def]; simp only [Int.cast_add, Int.cast_one]

/-- Every dyadic uniform generator is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_dyadicUniformFamily (km : ℤ × ℤ) :
    IsProbabilityMeasure (dyadicUniformFamily km) := by
  rw [dyadicUniformFamily_apply]; have : (0 : ℝ) < (2 : ℝ) ^ km.2 := by positivity
  exact isProbabilityMeasure_uniformMeasure (by linarith)

/-- The set `E = {(k * 2 ^ m, (k + 1) * 2 ^ m) : k, m ∈ ℤ} ⊆ ℝ × ℝ` of dyadic endpoint pairs. -/
def dyadicIntervalSet : Set (ℝ × ℝ) := Set.range (Function.uncurry dyadicInterval)

/-- Membership characterization for `dyadicIntervalSet`. -/
theorem mem_dyadicIntervalSet_iff (pq : ℝ × ℝ) : pq ∈ dyadicIntervalSet ↔
    ∃ k m : ℤ, pq = ((k : ℝ) * (2 : ℝ) ^ m, ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m) :=
  ⟨fun ⟨⟨k, m⟩, h⟩ ↦ ⟨k, m, h.symm.trans (dyadicInterval_def k m)⟩,
    fun ⟨k, m, h⟩ ↦ ⟨(k, m), (dyadicInterval_def k m).trans h.symm⟩⟩

/-- The dyadic uniform family indexed directly by endpoint pairs `(p, q) ∈ dyadicIntervalSet`. -/
def dyadicUniformOnSet (pq : dyadicIntervalSet) : Measure ℝ := uniformMeasure pq.1.1 pq.1.2

/-- Unfolding lemma for `dyadicUniformOnSet`. -/
theorem dyadicUniformOnSet_def (pq : dyadicIntervalSet) :
    dyadicUniformOnSet pq = uniformMeasure pq.1.1 pq.1.2 := by rfl

@[simp] theorem dyadicUniformOnSet_apply (pq : dyadicIntervalSet) :
    dyadicUniformOnSet pq = uniformMeasure pq.1.1 pq.1.2 := by rfl

/-- On `ℤ × ℤ`, the discrete and general mixture hulls of `dyadicUniformFamily` coincide. -/
theorem discreteMixtureHull_dyadicUniformFamily_eq_mixtureHull :
    discreteMixtureHull dyadicUniformFamily = mixtureHull dyadicUniformFamily :=
  discreteMixtureHull_eq_mixtureHull dyadicUniformFamily

private def dyadicIntervalEquiv : (ℤ × ℤ) ≃ dyadicIntervalSet :=
  Equiv.ofInjective (Function.uncurry dyadicInterval) fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    dyadicInterval_injective h
private lemma dyadicUniformOnSet_comp_equiv (km : ℤ × ℤ) :
    dyadicUniformOnSet (dyadicIntervalEquiv km) = dyadicUniformFamily km := rfl

/-- Indexing the discrete mixture hull over `dyadicIntervalSet` agrees with `ℤ × ℤ`. -/
theorem discreteMixtureHull_dyadicUniformOnSet_eq :
    discreteMixtureHull dyadicUniformOnSet = discreteMixtureHull dyadicUniformFamily := by
  ext P; constructor <;> rintro ⟨w, hw, hsum, rfl⟩
  · refine ⟨w ∘ dyadicIntervalEquiv, fun _ ↦ hw _, dyadicIntervalEquiv.hasSum_iff.mpr hsum, ?_⟩
    ext s hs; simp only [Measure.sum_apply _ hs, _root_.smul_apply, smul_eq_mul,
      Function.comp_apply, ← dyadicIntervalEquiv.tsum_eq]; rfl
  · refine ⟨w ∘ dyadicIntervalEquiv.symm, fun _ ↦ hw _,
      dyadicIntervalEquiv.symm.hasSum_iff.mpr hsum, ?_⟩
    ext s hs; simp only [Measure.sum_apply _ hs, _root_.smul_apply, smul_eq_mul,
      Function.comp_apply, ← dyadicIntervalEquiv.symm.tsum_eq]
    refine tsum_congr fun pq ↦ ?_; have heq := dyadicUniformOnSet_comp_equiv
      (dyadicIntervalEquiv.symm pq); rw [dyadicIntervalEquiv.apply_symm_apply] at heq; rw [heq]

/-- Indexing the general mixture hull over `dyadicIntervalSet` agrees with `ℤ × ℤ`. -/
theorem mixtureHull_dyadicUniformOnSet_eq :
    mixtureHull dyadicUniformOnSet = mixtureHull dyadicUniformFamily := by
  have : Countable dyadicIntervalSet := dyadicIntervalEquiv.symm.injective.countable
  have : DiscreteMeasurableSpace dyadicIntervalSet := ⟨fun s ↦ by
    have hu : s = ⋃ x ∈ s, ({x} : Set dyadicIntervalSet) := by ext y; simp
    exact hu ▸ MeasurableSet.biUnion s.to_countable fun x _ ↦ measurableSet_singleton x⟩
  rw [← discreteMixtureHull_eq_mixtureHull, discreteMixtureHull_dyadicUniformOnSet_eq,
    discreteMixtureHull_dyadicUniformFamily_eq_mixtureHull]

/-- Every generator `dyadicUniformFamily km` lies in `discreteMixtureHull dyadicUniformFamily`. -/
theorem dyadicUniformFamily_mem_discreteMixtureHull (km : ℤ × ℤ) :
    dyadicUniformFamily km ∈ discreteMixtureHull dyadicUniformFamily := by
  classical
  refine ⟨fun idx ↦ if idx = km then 1 else 0, fun _ ↦ by dsimp only; split_ifs <;> norm_num,
    hasSum_ite_eq km (1 : ℝ), ?_⟩
  ext s hs; simp only [Measure.sum_apply _ hs, _root_.smul_apply, smul_eq_mul]
  rw [tsum_eq_single km (fun idx hne ↦ by simp [hne])]; simp

/-- Every `uniformMeasure a b` (`a < b`) lies in `discreteMixtureHull dyadicUniformFamily`. -/
theorem uniformMeasure_mem_discreteMixtureHull_dyadicUniformFamily {a b : ℝ} (hab : a < b) :
    uniformMeasure a b ∈ discreteMixtureHull dyadicUniformFamily :=
  ⟨dyadicWeight a b, dyadicWeight_nonneg a b, hasSum_dyadicWeight hab,
    uniformMeasure_eq_sum_dyadic hab⟩

/-! ### Absence of extreme measures in the dyadic uniform mixture hull -/

private def subintervalIdx (k m : ℤ) (n : ℕ) : ℤ × ℤ :=
  ((2 : ℤ) ^ (n + 1) * k + 1, m - (n + 1 : ℤ))
private def subintervalIoo (k m : ℤ) (n : ℕ) : Set ℝ :=
  Set.Ioo ((k : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ (m - (n + 1 : ℤ)))
    ((k : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ (m - (n : ℤ)))
private lemma subinterval_endpoints (k m : ℤ) (n : ℕ) :
    (((subintervalIdx k m n).1 : ℝ) * (2 : ℝ) ^ (subintervalIdx k m n).2 =
        (k : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ (m - (n + 1 : ℤ))) ∧
      ((((subintervalIdx k m n).1 : ℝ) + 1) * (2 : ℝ) ^ (subintervalIdx k m n).2 =
        (k : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ (m - (n : ℤ))) := by
  dsimp only [subintervalIdx]; have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hpow1 : ((2 : ℝ) ^ (n + 1 : ℕ)) * (2 : ℝ) ^ (m - (n + 1 : ℤ)) = (2 : ℝ) ^ m := by
    rw [← zpow_natCast, ← zpow_add₀ h2]; congr 1; push_cast; ring
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (m - (n + 1 : ℤ)) = (2 : ℝ) ^ (m - (n : ℤ)) := by
    simpa only [show 1 + (m - ((n : ℤ) + 1)) = m - (n : ℤ) by ring] using
      (zpow_one_add₀ h2 (m - ((n : ℤ) + 1))).symm
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
  exact ⟨by linear_combination (k : ℝ) * hpow1, by linear_combination (k : ℝ) * hpow1 + hpow2⟩
private lemma subinterval_pairwiseDisjoint (k m : ℤ) :
    Pairwise fun n₁ n₂ : ℕ ↦ Disjoint (subintervalIoo k m n₁) (subintervalIoo k m n₂) := by
  intro n₁ n₂ hne; rw [Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : m - (n₂ : ℤ) ≤ m - (n₁ + 1))
    linarith [hx₁.1, hx₂.2]
  · have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : m - (n₁ : ℤ) ≤ m - (n₂ + 1))
    linarith [hx₂.1, hx₁.2]
private lemma subinterval_iUnion_ae_eq_Ioo (k m : ℤ) :
    (⋃ n : ℕ, subintervalIoo k m n) =ᵐ[volume]
      Set.Ioo ((k : ℝ) * (2 : ℝ) ^ m) (((k : ℝ) + 1) * (2 : ℝ) ^ m) := by
  let N : Set ℝ := Set.range fun n : ℕ ↦ (k : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ (m - (n + 1 : ℤ))
  have hU_sub : (⋃ n : ℕ, subintervalIoo k m n) ⊆
      Set.Ioo ((k : ℝ) * (2 : ℝ) ^ m) (((k : ℝ) + 1) * (2 : ℝ) ^ m) :=
    Set.iUnion_subset fun n _ hx ↦
      ⟨by have : (0 : ℝ) < (2 : ℝ) ^ (m - (n + 1 : ℤ)) := by positivity
          linarith [hx.1],
       by have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : m - (n : ℤ) ≤ m)
          linarith [hx.2]⟩
  have hIoo_sub : Set.Ioo ((k : ℝ) * (2 : ℝ) ^ m) (((k : ℝ) + 1) * (2 : ℝ) ^ m) \ N ⊆
      ⋃ n : ℕ, subintervalIoo k m n := by
    rintro x ⟨⟨hx1, hx2⟩, hxN⟩
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    set y : ℝ := (x - (k : ℝ) * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-m)
    have hy_eq : x = (k : ℝ) * (2 : ℝ) ^ m + y * (2 : ℝ) ^ m := by
      dsimp only [y]; rw [mul_assoc, ← zpow_add₀ h2, neg_add_cancel, zpow_zero, mul_one]; ring
    have hy0 : 0 < y := mul_pos (sub_pos.mpr hx1) (by positivity)
    have hy1 : y < 1 :=
      lt_of_mul_lt_mul_right (by linarith : y * (2 : ℝ) ^ m < 1 * (2 : ℝ) ^ m) hm_pos.le
    classical
    have hex : ∃ M : ℕ, (2 : ℝ) ^ (-(M : ℤ)) < y :=
      let ⟨M, hM⟩ := pow_unbounded_of_one_lt y⁻¹ (by norm_num : (1 : ℝ) < 2)
      ⟨M, by rw [zpow_neg, zpow_natCast]; exact inv_lt_of_inv_lt₀ hy0 hM⟩
    have hspec : (2 : ℝ) ^ (-(Nat.find hex : ℤ)) < y := Nat.find_spec hex
    have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hspec; norm_num at hspec; linarith
    let n : ℕ := Nat.find hex - 1
    have hn1 : Nat.find hex = n + 1 := (Nat.sub_add_cancel hpos).symm
    have hy_gt : (2 : ℝ) ^ (-(n + 1 : ℤ)) < y := by
      rwa [hn1, show -(((n + 1 : ℕ) : ℤ)) = -(n + 1 : ℤ) by push_cast; ring] at hspec
    have hy_lt : y < (2 : ℝ) ^ (-(n : ℤ)) :=
      lt_of_le_of_ne (not_lt.mp (Nat.find_min hex (by omega))) fun hEq ↦ by
        rcases n with _ | n'
        · simp at hEq; linarith
        · have hexp : -(((n' + 1 : ℕ) : ℤ)) + m = m - ((n' : ℤ) + 1) := by push_cast; ring
          exact hxN ⟨n', by rw [hy_eq, hEq, ← zpow_add₀ h2, hexp]⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩; dsimp only [subintervalIoo]; rw [hy_eq]
    have hmul1 : (2 : ℝ) ^ (-(n + 1 : ℤ)) * (2 : ℝ) ^ m = (2 : ℝ) ^ (m - (n + 1 : ℤ)) := by
      rw [← zpow_add₀ h2]; congr 1; ring
    have hmul2 : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ m = (2 : ℝ) ^ (m - (n : ℤ)) := by
      rw [← zpow_add₀ h2]; congr 1; ring
    exact ⟨by linarith [mul_lt_mul_of_pos_right hy_gt hm_pos],
      by linarith [mul_lt_mul_of_pos_right hy_lt hm_pos]⟩
  have hae : ∀ᵐ x ∂volume, x ∉ N := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
    exact (Set.countable_range _).measure_zero volume
  filter_upwards [hae] with x hxN
  exact ⟨fun hxU ↦ hU_sub hxU, fun hxI ↦ hIoo_sub ⟨hxI, hxN⟩⟩

/-- Every dyadic uniform generator `dyadicUniformFamily (k, m)` decomposes as the geometric series
of dyadic subinterval uniforms indexed by `((2 : ℤ) ^ (n + 1) * k + 1, m - (n + 1))`. -/
theorem dyadicUniformFamily_eq_sum_subintervals (k m : ℤ) :
    dyadicUniformFamily (k, m) =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(n + 1 : ℤ))) •
        dyadicUniformFamily ((2 : ℤ) ^ (n + 1) * k + 1, m - (n + 1 : ℤ)) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  ext A hA; rw [dyadicUniformFamily_apply, uniformMeasure_apply,
    measure_sum_ofReal_smul_apply _ _ hA,
    show ((k : ℝ) + 1) * (2 : ℝ) ^ m - (k : ℝ) * (2 : ℝ) ^ m = (2 : ℝ) ^ m by ring]
  have hU_ae : A ∩ Set.Ioc ((k : ℝ) * (2 : ℝ) ^ m) (((k : ℝ) + 1) * (2 : ℝ) ^ m) =ᵐ[volume]
      ⋃ n : ℕ, A ∩ subintervalIoo k m n := by
    have h1 := (ae_eq_set_inter (Eventually.of_forall fun _ ↦ Iff.rfl : A =ᵐ[volume] A)
      (subinterval_iUnion_ae_eq_Ioo k m)).symm
    rw [Set.inter_iUnion] at h1
    exact ((ae_eq_set_inter (Eventually.of_forall fun _ ↦ Iff.rfl : A =ᵐ[volume] A)
      Ioo_ae_eq_Ioc).symm).trans h1
  rw [measure_congr hU_ae, measure_iUnion (fun n₁ n₂ hne ↦ (subinterval_pairwiseDisjoint k m
      hne).mono Set.inter_subset_right Set.inter_subset_right) fun _ ↦ hA.inter measurableSet_Ioo,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  change (ENNReal.ofReal ((2 : ℝ) ^ m))⁻¹ * volume (A ∩ subintervalIoo k m n) =
    ENNReal.ofReal ((2 : ℝ) ^ (-(n + 1 : ℤ))) * dyadicUniformFamily (subintervalIdx k m n) A
  dsimp only [subintervalIoo]; rw [dyadicUniformFamily_apply, uniformMeasure_apply,
    (subinterval_endpoints k m n).1, (subinterval_endpoints k m n).2,
    measure_congr (ae_eq_set_inter (Eventually.of_forall fun _ ↦ Iff.rfl : A =ᵐ[volume] A)
      Ioo_ae_eq_Ioc)]
  have hlen : ((k : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ (m - (n : ℤ))) -
      ((k : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ (m - (n + 1 : ℤ))) = (2 : ℝ) ^ (m - (n + 1 : ℤ)) := by
    have : (2 : ℝ) ^ (m - (n : ℤ)) = 2 * (2 : ℝ) ^ (m - (n + 1 : ℤ)) := by
      simpa only [show 1 + (m - ((n : ℤ) + 1)) = m - (n : ℤ) by ring] using
        zpow_one_add₀ h2 (m - ((n : ℤ) + 1))
    linarith
  have hprod : (2 : ℝ) ^ (-(n + 1 : ℤ)) * (2 : ℝ) ^ m = (2 : ℝ) ^ (m - (n + 1 : ℤ)) := by
    rw [← zpow_add₀ h2]; congr 1; ring
  have hw_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n + 1 : ℤ)) := by positivity
  rw [hlen, ← mul_assoc]; congr 1; rw [← hprod, ENNReal.ofReal_mul hw_pos.le,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hw_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hw_pos).ne' ENNReal.ofReal_ne_top,
    one_mul]

private lemma volume_Ioc_inter_Ioc_of_le {a b c d : ℝ} (h : d ≤ a) :
    volume (Set.Ioc a b ∩ Set.Ioc c d) = 0 := by
  rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]
  exact ENNReal.ofReal_of_nonpos (by linarith [le_max_left a c, min_le_right b d])

/-- Counterexample to the shifted `r ≥ 1` display with `2^{r+1} k + 1` and `2^{m - r - 1}` at
`(k, m) = (0, 0)`: the series assigns mass `0` to `(1 / 2, 1]` vs `1 / 2`. -/
theorem not_dyadicUniformFamily_zero_eq_shifted_subinterval_sum :
    dyadicUniformFamily (0, 0) ≠
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(n + 1 : ℤ))) •
        dyadicUniformFamily (1, -(n + 2 : ℤ)) := by
  intro h; have heval := congrArg (fun ν : Measure ℝ ↦ ν (Set.Ioc (1 / 2 : ℝ) 1)) h
  have hlhs : dyadicUniformFamily (0, 0) (Set.Ioc (1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    rw [dyadicUniformFamily_apply, uniformMeasure_apply, Set.Ioc_inter_Ioc, Real.volume_Ioc]
    norm_num
  have hrhs : (Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(n + 1 : ℤ))) •
      dyadicUniformFamily (1, -(n + 2 : ℤ))) (Set.Ioc (1 / 2 : ℝ) 1) = 0 := by
    rw [measure_sum_ofReal_smul_apply _ _ measurableSet_Ioc]
    refine tsum_eq_zero_iff.mpr fun n ↦ ?_
    rw [dyadicUniformFamily_apply, uniformMeasure_apply]
    have h2 : (((1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(n + 2 : ℤ)) ≤ 1 / 2 := by
      have hp : (2 : ℝ) * (2 : ℝ) ^ (-(n + 2 : ℤ)) = (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
        simpa only [show 1 + (-((n : ℤ) + 2)) = -((n : ℤ) + 1) by ring] using
          (zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0) (-((n : ℤ) + 2))).symm
      have hle := (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : -(n + 1 : ℤ) ≤ -1)).trans_eq (by norm_num : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2)
      push_cast; linarith
    rw [volume_Ioc_inter_Ioc_of_le h2, mul_zero, mul_zero]
  rw [hlhs, hrhs] at heval
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne' heval

private lemma hasSum_geometric_two_inv : HasSum (fun n : ℕ ↦ (2 : ℝ) ^ (-(n + 1 : ℤ))) 1 := by
  have hmul := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left (2 : ℝ)⁻¹
  rw [show (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 by norm_num] at hmul
  exact hmul.congr_fun fun n ↦ by
    rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      pow_succ', mul_inv, inv_pow]

/-- Every dyadic uniform generator `dyadicUniformFamily km` splits as
`(1 / 2) • μ₁ + (1 / 2) • μ₂` for distinct `μ₁, μ₂ ∈ discreteMixtureHull dyadicUniformFamily`. -/
theorem exists_distinct_half_decomp_dyadicUniformFamily (km : ℤ × ℤ) :
    ∃ μ₁ μ₂ : Measure ℝ, μ₁ ∈ discreteMixtureHull dyadicUniformFamily ∧
      μ₂ ∈ discreteMixtureHull dyadicUniformFamily ∧ μ₁ ≠ μ₂ ∧
      dyadicUniformFamily km = ENNReal.ofReal (1 / 2) • μ₁ + ENNReal.ofReal (1 / 2) • μ₂ := by
  rcases km with ⟨k, m⟩; let μ₁ : Measure ℝ := dyadicUniformFamily (subintervalIdx k m 0)
  let μ₂ : Measure ℝ := Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((2 : ℝ) ^ (-(n + 1 : ℤ))) • dyadicUniformFamily (subintervalIdx k m (n + 1))
  have hne : μ₁ ≠ μ₂ := fun hEq ↦ by
    let S : Set ℝ := Set.Ioc (((subintervalIdx k m 0).1 : ℝ) * (2 : ℝ) ^ (subintervalIdx k m 0).2)
      ((((subintervalIdx k m 0).1 : ℝ) + 1) * (2 : ℝ) ^ (subintervalIdx k m 0).2)
    have heval := congrArg (fun ν : Measure ℝ ↦ ν S) hEq
    have h1 : μ₁ S = 1 := by
      dsimp only [μ₁, S]
      rw [dyadicUniformFamily_apply, uniformMeasure_apply, Set.inter_self, Real.volume_Ioc]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (subintervalIdx k m 0).2 := by positivity
      exact ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
    have h2 : μ₂ S = 0 := by
      dsimp only [μ₂, S]; rw [measure_sum_ofReal_smul_apply _ _ measurableSet_Ioc]
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_; rw [dyadicUniformFamily_apply, uniformMeasure_apply]
      have hle : (((subintervalIdx k m (n + 1)).1 : ℝ) + 1) *
          (2 : ℝ) ^ (subintervalIdx k m (n + 1)).2 ≤
          ((subintervalIdx k m 0).1 : ℝ) * (2 : ℝ) ^ (subintervalIdx k m 0).2 := by
        rw [(subinterval_endpoints k m 0).1, (subinterval_endpoints k m (n + 1)).2]
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by omega : m - ((n + 1 : ℕ) : ℤ) ≤ m - ((0 : ℕ) + 1))
        linarith
      rw [volume_Ioc_inter_Ioc_of_le hle, mul_zero, mul_zero]
    rw [h1, h2] at heval; exact one_ne_zero heval
  refine ⟨μ₁, μ₂, dyadicUniformFamily_mem_discreteMixtureHull _,
    sum_mem_discreteMixtureHull dyadicUniformFamily
      (fun _ ↦ dyadicUniformFamily_mem_discreteMixtureHull _) (fun _ ↦ by positivity)
      hasSum_geometric_two_inv, hne, ?_⟩
  ext A hA; rw [dyadicUniformFamily_eq_sum_subintervals k m, measure_sum_ofReal_smul_apply _ _ hA,
    tsum_eq_zero_add' CompleteLattice.summable]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [show ENNReal.ofReal ((2 : ℝ) ^ (-((0 : ℕ) + 1 : ℤ))) = ENNReal.ofReal (1 / 2) by norm_num]
  congr 1; dsimp only [μ₂]; rw [measure_sum_ofReal_smul_apply _ _ hA, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hmul : (2 : ℝ) ^ (-((n + 1 : ℕ) + 1 : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
  rw [hmul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]; rfl

private lemma isExtremeMeasure_of_isBarycenterExtremeMeasure {S : Type*} [MeasurableSpace S]
    {M : Set (Measure S)} {P : Measure S} (h : IsBarycenterExtremeMeasure M P) :
    IsExtremeMeasure M P := by
  rw [isBarycenterExtremeMeasure_iff] at h; rcases h with ⟨hP, hbar⟩
  refine ⟨hP, fun P₁ P₂ hP₁ hP₂ α hα0 hα1 hdecomp ↦ ?_⟩
  let Ξ : Measure M := ENNReal.ofReal α • Measure.dirac ⟨P₁, hP₁⟩ +
    ENNReal.ofReal (1 - α) • Measure.dirac ⟨P₂, hP₂⟩
  have hΞ_prob : IsProbabilityMeasure Ξ := ⟨by
    simp only [Ξ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hα0.le (sub_pos.mpr hα1).le, add_sub_cancel, ENNReal.ofReal_one]⟩
  have hbind : Ξ.bind Subtype.val = P := by
    ext A hA; have hm : Measurable fun R : M ↦ R.1 A :=
      (Measure.measurable_coe hA).comp measurable_subtype_coe
    rw [Measure.bind_apply hA measurable_subtype_coe.aemeasurable]
    simp only [Ξ, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac' _ hm, hdecomp, _root_.add_apply, _root_.smul_apply]
  have hΞ_dirac : Ξ = Measure.dirac ⟨P, hP⟩ := hbar hP Ξ hΞ_prob hbind
  ext A hA; let E : Set M := (fun R : M ↦ R.1 A) ⁻¹' ({P A}ᶜ)
  have hE : MeasurableSet E :=
    ((Measure.measurable_coe hA).comp measurable_subtype_coe) (measurableSet_singleton _).compl
  have hΞE : Ξ E = 0 := by
    rw [hΞ_dirac, Measure.dirac_apply' _ hE, Set.indicator_of_notMem (by simp [E])]
  simp only [Ξ, _root_.add_apply, _root_.smul_apply, smul_eq_mul, add_eq_zero] at hΞE
  have h1 : ⟨P₁, hP₁⟩ ∉ E := fun hmem ↦ (ENNReal.ofReal_pos.mpr hα0).ne'
    (by simpa [Measure.dirac_apply' _ hE, hmem] using hΞE.1)
  have h2 : ⟨P₂, hP₂⟩ ∉ E := fun hmem ↦ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα1)).ne'
    (by simpa [Measure.dirac_apply' _ hE, hmem] using hΞE.2)
  simp only [E, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at h1 h2
  exact h1.trans h2.symm

/-- `discreteMixtureHull dyadicUniformFamily` has no extreme measures. -/
theorem not_isExtremeMeasure_dyadicUniformMixtureHull (P : Measure ℝ) :
    ¬ IsExtremeMeasure (discreteMixtureHull dyadicUniformFamily) P := by
  intro hext; obtain ⟨km, rfl⟩ := extreme_subset_range_of_discreteMixtureHull _ hext
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hne, hdecomp⟩ := exists_distinct_half_decomp_dyadicUniformFamily km
  have hdecomp' : dyadicUniformFamily km =
      ENNReal.ofReal (1 / 2) • μ₁ + ENNReal.ofReal (1 - 1 / 2) • μ₂ := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact hdecomp
  exact hne (hext.2 μ₁ μ₂ hμ₁ hμ₂ (1 / 2) (by norm_num) (by norm_num) hdecomp')

/-- The set of extreme measures of `mixtureHull dyadicUniformFamily` is empty. -/
theorem extremeMeasures_dyadicUniformMixtureHull_eq_empty :
    {P : Measure ℝ | IsExtremeMeasure (mixtureHull dyadicUniformFamily) P} = ∅ := by
  ext P; rw [← discreteMixtureHull_dyadicUniformFamily_eq_mixtureHull]
  simp [not_isExtremeMeasure_dyadicUniformMixtureHull P]

/-- The mixture hull `mixtureHull dyadicUniformFamily` has no barycentric extreme measures. -/
theorem not_isBarycenterExtremeMeasure_dyadicUniformMixtureHull (P : Measure ℝ) :
    ¬ IsBarycenterExtremeMeasure (mixtureHull dyadicUniformFamily) P := by
  rw [← discreteMixtureHull_dyadicUniformFamily_eq_mixtureHull]
  exact fun hbar ↦ not_isExtremeMeasure_dyadicUniformMixtureHull P
    (isExtremeMeasure_of_isBarycenterExtremeMeasure hbar)

/-! ### Locally Riemann-integrable densities in the dyadic uniform mixture hull -/

private def dyadicGridPt (M : ℤ) (m k : ℕ) : ℝ := (M : ℝ) + (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ))
private def dyadicLowerCoeff (f : ℝ → ℝ) (M : ℤ) (m k : ℕ) : ℝ :=
  sInf (f '' Set.Icc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1)))

/-- The lower Darboux dyadic step function on `(M, M + 1]` at refinement level `m : ℕ`. -/
def dyadicLowerStep (f : ℝ → ℝ) (M : ℤ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ m), Set.indicator (Set.Ioc ((M : ℝ) + (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
      ((M : ℝ) + ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ))))
    (fun _ ↦ sInf (f '' Set.Icc ((M : ℝ) + (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
      ((M : ℝ) + ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ))))) x

/-- Unfolding lemma for `dyadicLowerStep`. -/
theorem dyadicLowerStep_def (f : ℝ → ℝ) (M : ℤ) (m : ℕ) (x : ℝ) :
    dyadicLowerStep f M m x = ∑ k ∈ Finset.range (2 ^ m),
      Set.indicator (Set.Ioc ((M : ℝ) + (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
        ((M : ℝ) + ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ))))
        (fun _ ↦ sInf (f '' Set.Icc ((M : ℝ) + (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
          ((M : ℝ) + ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ))))) x := by rfl

private lemma dyadicGridPt_sub (M : ℤ) (m k : ℕ) :
    dyadicGridPt M m (k + 1) - dyadicGridPt M m k = (2 : ℝ) ^ (-(m : ℤ)) := by
  dsimp only [dyadicGridPt]; push_cast; ring
private lemma dyadicGridPt_lt_succ (M : ℤ) (m k : ℕ) :
    dyadicGridPt M m k < dyadicGridPt M m (k + 1) := by
  have : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  linarith [dyadicGridPt_sub M m k]
private lemma dyadicGridPt_mono (M : ℤ) (m : ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    dyadicGridPt M m k₁ ≤ dyadicGridPt M m k₂ := by dsimp only [dyadicGridPt]; gcongr
private lemma dyadicGridPt_zero (M : ℤ) (m : ℕ) : dyadicGridPt M m 0 = (M : ℝ) := by
  simp [dyadicGridPt]
private lemma dyadicGridPt_two_pow (M : ℤ) (m : ℕ) : dyadicGridPt M m (2 ^ m) = (M : ℝ) + 1 := by
  dsimp only [dyadicGridPt]; rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
private lemma dyadicGridPt_succ_mul_two (M : ℤ) (m k : ℕ) :
    dyadicGridPt M (m + 1) (2 * k) = dyadicGridPt M m k := by
  dsimp only [dyadicGridPt]; push_cast
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (-((m : ℤ) + 1)) = (2 : ℝ) ^ (-(m : ℤ)) := by
    simpa only [show 1 + (-((m : ℤ) + 1)) = -(m : ℤ) by ring] using
      (zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0) (-((m : ℤ) + 1))).symm
  linear_combination (k : ℝ) * h2
private lemma dyadicGridPt_succ_bounds (M : ℤ) (m j : ℕ) :
    dyadicGridPt M m (j / 2) ≤ dyadicGridPt M (m + 1) j ∧
      dyadicGridPt M (m + 1) (j + 1) ≤ dyadicGridPt M m (j / 2 + 1) :=
  ⟨(dyadicGridPt_succ_mul_two M m (j / 2)).symm.trans_le
      (@dyadicGridPt_mono M (m + 1) (2 * (j / 2)) j (by omega)),
   (@dyadicGridPt_mono M (m + 1) (j + 1) (2 * (j / 2 + 1)) (by omega)).trans_eq
      (dyadicGridPt_succ_mul_two M m (j / 2 + 1))⟩
private lemma dyadicGridPt_disjoint (M : ℤ) (m : ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (Set.Ioc (dyadicGridPt M m k₁) (dyadicGridPt M m (k₁ + 1)))
      (Set.Ioc (dyadicGridPt M m k₂) (dyadicGridPt M m (k₂ + 1))) := by
  rw [Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hx₁.2, hx₂.1, dyadicGridPt_mono M m (Nat.succ_le_of_lt hlt)]
  · linarith [hx₂.2, hx₁.1, dyadicGridPt_mono M m (Nat.succ_le_of_lt hgt)]
private lemma dyadicGridPt_biUnion_Ioc (M : ℤ) (m : ℕ) :
    (⋃ k ∈ Finset.range (2 ^ m), Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1))) =
      Set.Ioc (M : ℝ) ((M : ℝ) + 1) := by
  induction m with
  | zero => ext x; simp [dyadicGridPt]
  | succ m ih =>
    rw [← ih]; ext x; simp only [Set.mem_iUnion, Finset.mem_range]; constructor
    · rintro ⟨j, hj, hxj⟩; rw [pow_succ'] at hj; have hb := dyadicGridPt_succ_bounds M m j
      exact ⟨j / 2, by omega, lt_of_le_of_lt hb.1 hxj.1, hxj.2.trans hb.2⟩
    · rintro ⟨k, hk, hxk⟩; rw [← dyadicGridPt_succ_mul_two M m k,
        ← dyadicGridPt_succ_mul_two M m (k + 1), show 2 * (k + 1) = 2 * k + 2 by ring] at hxk
      by_cases hmid : x ≤ dyadicGridPt M (m + 1) (2 * k + 1)
      · exact ⟨2 * k, by rw [pow_succ']; omega, ⟨hxk.1, hmid⟩⟩
      · exact ⟨2 * k + 1, by rw [pow_succ']; omega, ⟨not_le.mp hmid, hxk.2⟩⟩
private lemma exists_mem_dyadicGrid (M : ℤ) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioc (M : ℝ) ((M : ℝ) + 1)) :
    ∃ k < 2 ^ m, x ∈ Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1)) := by
  rw [← dyadicGridPt_biUnion_Ioc M m, Set.mem_iUnion₂] at hx
  rcases hx with ⟨k, hk, hxk⟩; exact ⟨k, Finset.mem_range.mp hk, hxk⟩
private lemma dyadicLowerStep_eq_coeff (f : ℝ → ℝ) {M : ℤ} {m k : ℕ} {x : ℝ} (hk : k < 2 ^ m)
    (hx : x ∈ Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1))) :
    dyadicLowerStep f M m x = dyadicLowerCoeff f M m k := by
  change ∑ j ∈ Finset.range (2 ^ m), Set.indicator
    (Set.Ioc (dyadicGridPt M m j) (dyadicGridPt M m (j + 1)))
    (fun _ ↦ dyadicLowerCoeff f M m j) x = _
  rw [Finset.sum_eq_single k (fun j _ hne ↦ Set.indicator_of_notMem
      (fun h ↦ Set.disjoint_left.mp (dyadicGridPt_disjoint M m hne) h hx) _)
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h), Set.indicator_of_mem hx]
private lemma dyadicLowerStep_of_notMem (f : ℝ → ℝ) {M : ℤ} {m : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ioc (M : ℝ) ((M : ℝ) + 1)) : dyadicLowerStep f M m x = 0 :=
  Finset.sum_eq_zero fun _ hk ↦ Set.indicator_of_notMem
    (fun hxk ↦ hx (dyadicGridPt_biUnion_Ioc M m ▸ Set.mem_biUnion hk hxk)) _
private lemma dyadicLowerCoeff_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (M : ℤ) (m k : ℕ) :
    0 ≤ dyadicLowerCoeff f M m k :=
  le_csInf ⟨f (dyadicGridPt M m k), dyadicGridPt M m k,
    ⟨le_rfl, (dyadicGridPt_lt_succ M m k).le⟩, rfl⟩ (by rintro _ ⟨y, _, rfl⟩; exact hf y)
private lemma dyadicLowerCoeff_mono {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (M : ℤ) (m j : ℕ) :
    dyadicLowerCoeff f M m (j / 2) ≤ dyadicLowerCoeff f M (m + 1) j := by
  have hb := dyadicGridPt_succ_bounds M m j
  exact csInf_le_csInf ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hf y⟩
    ⟨f (dyadicGridPt M (m + 1) j), dyadicGridPt M (m + 1) j,
      ⟨le_rfl, (dyadicGridPt_lt_succ M (m + 1) j).le⟩, rfl⟩
    (Set.image_mono fun _ hy ↦ ⟨hb.1.trans hy.1, hy.2.trans hb.2⟩)
private lemma dyadicLowerStep_sub (f : ℝ → ℝ) (M : ℤ) (m : ℕ) (x : ℝ) :
    dyadicLowerStep f M (m + 1) x - dyadicLowerStep f M m x =
      ∑ j ∈ Finset.range (2 ^ (m + 1)),
        Set.indicator (Set.Ioc (dyadicGridPt M (m + 1) j) (dyadicGridPt M (m + 1) (j + 1)))
          (fun _ ↦ dyadicLowerCoeff f M (m + 1) j - dyadicLowerCoeff f M m (j / 2)) x := by
  by_cases hx : x ∈ Set.Ioc (M : ℝ) ((M : ℝ) + 1)
  · obtain ⟨j, hj, hxj⟩ := exists_mem_dyadicGrid M (m + 1) hx
    have hb := dyadicGridPt_succ_bounds M m j
    rw [dyadicLowerStep_eq_coeff f hj hxj,
      dyadicLowerStep_eq_coeff f (by rw [pow_succ'] at hj; omega)
        ⟨lt_of_le_of_lt hb.1 hxj.1, hxj.2.trans hb.2⟩,
      Finset.sum_eq_single j (fun i _ hne ↦ Set.indicator_of_notMem
        (fun h ↦ Set.disjoint_left.mp (dyadicGridPt_disjoint M (m + 1) hne) h hxj) _)
        (fun h ↦ absurd (Finset.mem_range.mpr hj) h), Set.indicator_of_mem hxj]
  · rw [dyadicLowerStep_of_notMem f hx, dyadicLowerStep_of_notMem f hx, sub_zero,
      Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem
        (fun hxj ↦ hx (dyadicGridPt_biUnion_Ioc M (m + 1) ▸ Set.mem_biUnion hj hxj)) _]

/-- For nonnegative `f`, `dyadicLowerStep f M m` is everywhere nonnegative. -/
theorem dyadicLowerStep_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (M : ℤ) (m : ℕ) (x : ℝ) :
    0 ≤ dyadicLowerStep f M m x :=
  Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ dyadicLowerCoeff_nonneg hf M m k) x

/-- For nonnegative `f`, `dyadicLowerStep f M m x` increases with `m`. -/
theorem dyadicLowerStep_mono_succ {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (M : ℤ) (m : ℕ) (x : ℝ) :
    dyadicLowerStep f M m x ≤ dyadicLowerStep f M (m + 1) x := by
  rw [← sub_nonneg, dyadicLowerStep_sub]; exact Finset.sum_nonneg fun j _ ↦
    Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr (dyadicLowerCoeff_mono hf M m j)) x

/-- For nonnegative `f`, `dyadicLowerStep f M m x ≤ f x` for all `x : ℝ`. -/
theorem dyadicLowerStep_le {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (M : ℤ) (m : ℕ) (x : ℝ) :
    dyadicLowerStep f M m x ≤ f x := by
  by_cases hx : x ∈ Set.Ioc (M : ℝ) ((M : ℝ) + 1)
  · obtain ⟨k, hk, hxk⟩ := exists_mem_dyadicGrid M m hx; rw [dyadicLowerStep_eq_coeff f hk hxk]
    exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hf y⟩ ⟨x, Set.Ioc_subset_Icc_self hxk, rfl⟩
  · rw [dyadicLowerStep_of_notMem f hx]; exact hf x

private lemma measurable_dyadicLowerStep (f : ℝ → ℝ) (M : ℤ) (m : ℕ) :
    Measurable (dyadicLowerStep f M m) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc
private lemma integrable_dyadicLowerStep (f : ℝ → ℝ) (M : ℤ) (m : ℕ) :
    Integrable (dyadicLowerStep f M m) volume :=
  integrable_finsetSum _ fun k _ ↦ by
    have hfin : volume (Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1))) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (hs := hfin.ne)).integrable_indicator measurableSet_Ioc
private lemma integral_dyadicLowerStep (f : ℝ → ℝ) (M : ℤ) (m : ℕ) :
    (∫ x in Set.Ioc (M : ℝ) ((M : ℝ) + 1), dyadicLowerStep f M m x) =
      ∑ k ∈ Finset.range (2 ^ m), (2 : ℝ) ^ (-(m : ℤ)) * dyadicLowerCoeff f M m k := by
  change (∫ x in Set.Ioc (M : ℝ) ((M : ℝ) + 1), ∑ k ∈ Finset.range (2 ^ m), Set.indicator
    (Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1)))
    (fun _ ↦ dyadicLowerCoeff f M m k) x) = _
  rw [integral_finsetSum _ fun k _ ↦ by
    have hfin : volume (Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1))) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    exact ((integrableOn_const (hs := hfin.ne)).integrable_indicator
      measurableSet_Ioc).integrableOn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub : Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1)) ⊆
      Set.Ioc (M : ℝ) ((M : ℝ) + 1) :=
    fun _ hxk ↦ dyadicGridPt_biUnion_Ioc M m ▸ Set.mem_biUnion hk hxk
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
    setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, dyadicGridPt_sub,
    ENNReal.toReal_ofReal (by positivity)]

/-- For `f` Riemann integrable on `[M, M + 1]`, `∫ x in (M, M + 1], dyadicLowerStep f M m x`
converges to `∫ x in (M, M + 1], f x` as `m → ∞`. -/
theorem tendsto_integral_dyadicLowerStep {f : ℝ → ℝ} (M : ℤ)
    (hf : IsRiemannIntegrableOn f (M : ℝ) ((M : ℝ) + 1)) :
    Tendsto (fun m : ℕ ↦ ∫ x in Set.Ioc (M : ℝ) ((M : ℝ) + 1), dyadicLowerStep f M m x)
      atTop (𝓝 (∫ x in Set.Ioc (M : ℝ) ((M : ℝ) + 1), f x)) := by
  have hMlt : (M : ℝ) < (M : ℝ) + 1 := lt_add_one (M : ℝ)
  obtain ⟨C, _, hC⟩ := hf.exists_bound_Icc hMlt
  let I : Box (Fin 1) := TauCeti.BoxIntegral.intervalBox (M : ℝ) ((M : ℝ) + 1) hMlt
  set Y : ℝ := ∫ x in Set.Ioc (M : ℝ) ((M : ℝ) + 1), f x
  have hHasInt : BoxIntegral.HasIntegral I IntegrationParams.Riemann
      (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxAdditiveMap.volume Y := by
    have hint := (hf hMlt).hasIntegral
    rwa [hf.boxIntegral_eq_intervalIntegral hMlt, intervalIntegral.integral_of_le hMlt.le] at hint
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨r, hr_cond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hHasInt (ε / 2) (half_pos hε)
  set δ : ℝ := (r 0 0 : ℝ); have hδ : 0 < δ := (r 0 0).2
  have hr_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt δ⁻¹ (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hmesh : (2 : ℝ) ^ (-(m : ℤ)) ≤ δ :=
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(m : ℤ) ≤ -(N : ℤ))).trans
      (by rw [zpow_neg, zpow_natCast]; exact (inv_lt_of_inv_lt₀ hδ hN).le)
  let subBox (k : ℕ) : Box (Fin 1) := TauCeti.BoxIntegral.intervalBox (dyadicGridPt M m k)
    (dyadicGridPt M m (k + 1)) (dyadicGridPt_lt_succ M m k)
  have hsubBox_inj : Function.Injective subBox := fun k₁ k₂ h ↦ by
    have hl : dyadicGridPt M m k₁ = dyadicGridPt M m k₂ := by
      simpa [subBox] using congrArg (fun B : Box (Fin 1) ↦ B.lower 0) h
    dsimp only [dyadicGridPt] at hl; exact Nat.cast_injective
      (mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (-(m : ℤ)) ≠ 0) (by linarith))
  classical
  let π₀ : Prepartition I :=
    { boxes := (Finset.range (2 ^ m)).image subBox
      le_of_mem' := fun J hJ ↦ by
        rcases Finset.mem_image.mp hJ with ⟨k, hk, rfl⟩
        exact (TauCeti.BoxIntegral.intervalBox_le_intervalBox_iff hMlt _).mpr
          ⟨(dyadicGridPt_zero M m).symm.trans_le (dyadicGridPt_mono M m (Nat.zero_le k)),
           (dyadicGridPt_mono M m (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans_eq
             (dyadicGridPt_two_pow M m)⟩
      pairwiseDisjoint := fun J₁ h₁ J₂ h₂ hne ↦ by
        rcases Finset.mem_image.mp h₁ with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨k₂, _, rfl⟩
        rw [Function.onFun, Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩
        exact Set.disjoint_left.mp (dyadicGridPt_disjoint M m fun hk ↦ hne (congrArg subBox hk))
          (TauCeti.BoxIntegral.mem_intervalBox.mp hx₁)
          (TauCeti.BoxIntegral.mem_intervalBox.mp hx₂) }
  have hπ₀_part : π₀.IsPartition := by
    rw [Prepartition.isPartition_iff_iUnion_eq]; ext x; dsimp only [I]
    rw [Prepartition.mem_iUnion, Box.mem_coe, TauCeti.BoxIntegral.mem_intervalBox,
      ← dyadicGridPt_biUnion_Ioc M m]; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨J, hJ, hxJ⟩ ↦ by
        rcases Finset.mem_image.mp hJ with ⟨k, hk, rfl⟩
        exact ⟨k, hk, TauCeti.BoxIntegral.mem_intervalBox.mp hxJ⟩,
      fun ⟨k, hk, hxk⟩ ↦ ⟨subBox k, Finset.mem_image_of_mem _ hk,
        TauCeti.BoxIntegral.mem_intervalBox.mpr hxk⟩⟩
  have hpick (k : ℕ) : ∃ xk ∈ Set.Icc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1)),
      f xk < dyadicLowerCoeff f M m k + ε / 2 := by
    have hne : (f '' Set.Icc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1))).Nonempty :=
      ⟨f (dyadicGridPt M m k), dyadicGridPt M m k, ⟨le_rfl, (dyadicGridPt_lt_succ M m k).le⟩, rfl⟩
    obtain ⟨_, ⟨xk, hxk, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (dyadicLowerCoeff f M m k) (half_pos hε))
    exact ⟨xk, hxk, hlt⟩
  choose xk hxk_mem hxk_lt using hpick
  let tagFn (J : Box (Fin 1)) : Fin 1 → ℝ :=
    if h : ∃ k ∈ Finset.range (2 ^ m), subBox k = J then fun _ ↦ xk h.choose else I.upper
  have htag_subBox (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) : tagFn (subBox k) = fun _ ↦ xk k := by
    have hex : ∃ j ∈ Finset.range (2 ^ m), subBox j = subBox k := ⟨k, hk, rfl⟩
    simp only [tagFn, hex, ↓reduceDIte, hsubBox_inj hex.choose_spec.2]
  have htag_Icc (J : Box (Fin 1)) : tagFn J ∈ Box.Icc I := by
    dsimp only [tagFn]; split_ifs with hex
    · rw [TauCeti.BoxIntegral.mem_Icc_intervalBox]
      exact ⟨((dyadicGridPt_zero M m).symm.trans_le
          (dyadicGridPt_mono M m (Nat.zero_le _))).trans (hxk_mem hex.choose).1,
        (hxk_mem hex.choose).2.trans ((dyadicGridPt_mono M m
          (Nat.succ_le_of_lt (Finset.mem_range.mp hex.choose_spec.1))).trans_eq
          (dyadicGridPt_two_pow M m))⟩
    · exact I.upper_mem_Icc
  let π : TaggedPrepartition I := ⟨π₀, tagFn, htag_Icc⟩
  have hMemBase : IntegrationParams.Riemann.MemBaseSet I 0 (r 0) π := by
    refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
      fun h ↦ Bool.noConfusion h⟩
    · rcases Finset.mem_image.mp hJ with ⟨k, hk, rfl⟩
      rw [Metric.mem_closedBall, hr_eq]; change dist z (tagFn (subBox k)) ≤ δ
      rw [htag_subBox k hk]; have hz0 := TauCeti.BoxIntegral.mem_Icc_intervalBox.mp hz
      refine (dist_pi_le_iff hδ.le).mpr fun i ↦ Fin.eq_zero i ▸ ?_; rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [hz0.1, (hxk_mem k).2, dyadicGridPt_sub M m k],
        by linarith [hz0.2, (hxk_mem k).1, dyadicGridPt_sub M m k]⟩).trans hmesh
    · rcases Finset.mem_image.mp hJ with ⟨k, hk, rfl⟩
      change tagFn (subBox k) ∈ Box.Icc (subBox k)
      rw [htag_subBox k hk, TauCeti.BoxIntegral.mem_Icc_intervalBox]; exact hxk_mem k
  have hClose := hr 0 π hMemBase hπ₀_part
  have hSumEq : integralSum (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxAdditiveMap.volume π =
      ∑ k ∈ Finset.range (2 ^ m), (2 : ℝ) ^ (-(m : ℤ)) * f (xk k) := by
    simp only [integralSum, π, π₀, BoxAdditiveMap.volume, BoxAdditiveMap.toSMul_apply,
      Measure.toBoxAdditive_apply, smul_eq_mul]
    rw [Finset.sum_image fun _ _ _ _ h ↦ hsubBox_inj h]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [htag_subBox k hk, measureReal_def, (subBox k).volume_apply', Fin.prod_univ_one]
    simp [subBox, dyadicGridPt_sub]
  have hIntLe : (∫ x in Set.Ioc (M : ℝ) ((M : ℝ) + 1), dyadicLowerStep f M m x) ≤ Y := by
    refine setIntegral_mono_on (integrable_dyadicLowerStep f M m).integrableOn hf.integrableOn_Ioc
      measurableSet_Ioc fun x hx ↦ ?_
    obtain ⟨k, hk, hxk⟩ := exists_mem_dyadicGrid M m hx; rw [dyadicLowerStep_eq_coeff f hk hxk]
    refine csInf_le ⟨-C, ?_⟩ ⟨x, Set.Ioc_subset_Icc_self hxk, rfl⟩; rintro _ ⟨y, hy, rfl⟩
    exact (neg_abs_le (f y)).trans' (neg_le_neg (hC y
      ⟨((dyadicGridPt_zero M m).symm.trans_le (dyadicGridPt_mono M m (Nat.zero_le k))).trans hy.1,
       hy.2.trans ((dyadicGridPt_mono M m (Nat.succ_le_of_lt hk)).trans_eq
         (dyadicGridPt_two_pow M m))⟩))
  have hSumWeights : ∑ _k ∈ Finset.range (2 ^ m), (2 : ℝ) ^ (-(m : ℤ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  have hSumDiff : integralSum (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxAdditiveMap.volume π <
      (∫ x in Set.Ioc (M : ℝ) ((M : ℝ) + 1), dyadicLowerStep f M m x) + ε / 2 := by
    rw [hSumEq, integral_dyadicLowerStep]
    refine (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by positivity))
      fun k _ ↦ mul_lt_mul_of_pos_left (hxk_lt k) (by positivity)).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hSumWeights, one_mul]
  rw [Real.dist_eq] at hClose ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp hClose).1, hSumDiff], by linarith [hIntLe, hε]⟩

private lemma dyadicGrid_uniform_eq (M : ℤ) (m k : ℕ) :
    uniformMeasure (dyadicGridPt M m k) (dyadicGridPt M m (k + 1)) =
      dyadicUniformFamily ((2 : ℤ) ^ m * M + (k : ℤ), -(m : ℤ)) := by
  rw [dyadicUniformFamily_apply]
  have hp : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  have h1 : (((2 : ℤ) ^ m * M + (k : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) =
      dyadicGridPt M m k := by
    dsimp only [dyadicGridPt]; push_cast; linear_combination (M : ℝ) * hp
  have h2 : ((((2 : ℤ) ^ m * M + (k : ℤ) : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ)) =
      dyadicGridPt M m (k + 1) := by
    dsimp only [dyadicGridPt]; push_cast; linear_combination (M : ℝ) * hp
  rw [h1, h2]
private lemma ennreal_eq_of_le_of_add_eq {a b c d : ℝ≥0∞} (hab : a ≤ b) (hcd : c ≤ d)
    (hsum : a + c = b + d) (hfin : b + d ≠ ⊤) : a = b := by
  have hd : d ≠ ⊤ := fun hd ↦ hfin (by simp [hd])
  exact le_antisymm hab ((ENNReal.add_le_add_iff_right hd).mp (by rw [← hsum]; gcongr))

private lemma dyadicGrid_indicator_lintegral (M : ℤ) (m k : ℕ) {c : ℝ} (hc : 0 ≤ c) (A : Set ℝ) :
    ENNReal.ofReal (c * (2 : ℝ) ^ (-(m : ℤ))) *
      uniformMeasure (dyadicGridPt M m k) (dyadicGridPt M m (k + 1)) A =
    ∫⁻ x in A, ENNReal.ofReal (Set.indicator
      (Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1))) (fun _ ↦ c) x) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  rw [uniformMeasure_apply, dyadicGridPt_sub, ENNReal.ofReal_mul hc, mul_assoc,
    ← mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)))),
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpow).ne' ENNReal.ofReal_ne_top, one_mul]
  have hfn : (fun x ↦ ENNReal.ofReal (Set.indicator
      (Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1))) (fun _ ↦ c) x)) =
      Set.indicator (Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1)))
        (fun _ ↦ ENNReal.ofReal c) := by
    ext x; by_cases hx : x ∈ Set.Ioc (dyadicGridPt M m k) (dyadicGridPt M m (k + 1)) <;> simp [hx]
  rw [hfn, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.inter_comm]

/-- On `I_M = (M, M + 1]` with `0 < μ I_M`, `(μ I_M)⁻¹ • μ.restrict I_M` belongs to
`discreteMixtureHull dyadicUniformFamily` when `f ≥ 0` is Riemann integrable on `[M, M + 1]`. -/
theorem unitIntervalCond_mem_discreteMixtureHull_dyadicUniformFamily
    (μ : Measure ℝ) {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (M : ℤ)
    (hf_riem : IsRiemannIntegrableOn f (M : ℝ) ((M : ℝ) + 1))
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hpos : 0 < μ (Set.Ioc (M : ℝ) ((M : ℝ) + 1))) :
    (μ (Set.Ioc (M : ℝ) ((M : ℝ) + 1)))⁻¹ • μ.restrict (Set.Ioc (M : ℝ) ((M : ℝ) + 1)) ∈
      discreteMixtureHull dyadicUniformFamily := by
  let IM : Set ℝ := Set.Ioc (M : ℝ) ((M : ℝ) + 1)
  have hInt_f : IntegrableOn f IM volume := hf_riem.integrableOn_Ioc
  have hμIM_lt_top : μ IM < ⊤ := by
    rw [hμ, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hInt_f (ae_of_all _ hf_nonneg)]
    exact ENNReal.ofReal_lt_top
  let g (m : ℕ) : ℝ → ℝ := dyadicLowerStep f M m
  let h : ℝ → ℝ≥0∞ := fun x ↦ ⨆ m : ℕ, ENNReal.ofReal (g m x)
  let fM : ℝ → ℝ≥0∞ := Set.indicator IM fun x ↦ ENNReal.ofReal (f x)
  have hg_mono : Monotone fun m x ↦ ENNReal.ofReal (g m x) := monotone_nat_of_le_succ fun m x ↦
    ENNReal.ofReal_le_ofReal (dyadicLowerStep_mono_succ hf_nonneg M m x)
  have h_le_fM (x : ℝ) : h x ≤ fM x := ciSup_le fun m ↦ by
    dsimp only [fM]; by_cases hx : x ∈ IM
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (dyadicLowerStep_le hf_nonneg M m x)
    · have h0 : g m x = 0 := dyadicLowerStep_of_notMem f hx; simp [hx, h0]
  have hlInt_g (m : ℕ) : ∫⁻ x, ENNReal.ofReal (g m x) = ENNReal.ofReal (∫ x in IM, g m x) := by
    have hIndEq : g m = Set.indicator IM (g m) := by
      ext x; by_cases hx : x ∈ IM <;> [simp [hx]; simp [hx, g, dyadicLowerStep_of_notMem f hx]]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_dyadicLowerStep f M m)
      (ae_of_all _ (dyadicLowerStep_nonneg hf_nonneg M m)),
      ← integral_indicator measurableSet_Ioc, ← hIndEq]
  have hlInt_eq : ∫⁻ x, h x = ∫⁻ x, fM x := by
    rw [lintegral_iSup (fun m ↦ (measurable_dyadicLowerStep f M m).ennreal_ofReal) hg_mono]
    have htend : Tendsto (fun m ↦ ∫⁻ x, ENNReal.ofReal (g m x)) atTop (𝓝 (∫⁻ x, fM x)) := by
      simp_rw [hlInt_g]; rw [lintegral_indicator measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hInt_f (ae_of_all _ hf_nonneg)]
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_integral_dyadicLowerStep M hf_riem)
    exact tendsto_nhds_unique
      (tendsto_atTop_iSup fun _ _ hab ↦ lintegral_mono (hg_mono hab)) htend
  have hRestr_apply (A : Set ℝ) (hA : MeasurableSet A) :
      (μ.restrict IM) A = ⨆ m : ℕ, ∫⁻ x in A, ENNReal.ofReal (g m x) := by
    have h1 : (μ.restrict IM) A = ∫⁻ x in A, fM x := by
      rw [Measure.restrict_apply hA, hμ, withDensity_apply _ (hA.inter measurableSet_Ioc)]
      dsimp only [fM]; rw [lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm]
    rw [h1, ← lintegral_iSup (fun m ↦ (measurable_dyadicLowerStep f M m).ennreal_ofReal) hg_mono]
    exact (ennreal_eq_of_le_of_add_eq (c := ∫⁻ x in Aᶜ, h x) (d := ∫⁻ x in Aᶜ, fM x)
      (lintegral_mono h_le_fM) (lintegral_mono h_le_fM)
      (by rw [lintegral_add_compl _ hA, lintegral_add_compl _ hA, hlInt_eq])
      (by rw [lintegral_add_compl _ hA, lintegral_indicator measurableSet_Ioc,
            ← withDensity_apply _ measurableSet_Ioc, ← hμ]; exact hμIM_lt_top.ne)).symm
  let Idx := Σ n : ℕ, Fin (2 ^ n)
  let u : Idx → ℝ := fun p ↦ match p with
    | ⟨0, j⟩ => dyadicLowerCoeff f M 0 j.1
    | ⟨m + 1, j⟩ => (dyadicLowerCoeff f M (m + 1) j.1 - dyadicLowerCoeff f M m (j.1 / 2)) *
        (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))
  let gen : Idx → Measure ℝ := fun p ↦
    dyadicUniformFamily ((2 : ℤ) ^ p.1 * M + (p.2.1 : ℤ), -(p.1 : ℤ))
  have hu_nonneg (p : Idx) : 0 ≤ u p := by
    rcases p with ⟨_ | m, j⟩
    · exact dyadicLowerCoeff_nonneg hf_nonneg M 0 j.1
    · exact mul_nonneg (sub_nonneg.mpr (dyadicLowerCoeff_mono hf_nonneg M m j.1)) (by positivity)
  have hDiffStep (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
      (∑ j : Fin (2 ^ n), ENNReal.ofReal (u ⟨n, j⟩) * gen ⟨n, j⟩ A) =
        ∫⁻ x in A, ENNReal.ofReal (match n with | 0 => g 0 x | m + 1 => g (m + 1) x - g m x) := by
    rcases n with _ | m
    · change (∑ j : Fin 1, ENNReal.ofReal (u ⟨0, j⟩) * gen ⟨0, j⟩ A) =
        ∫⁻ x in A, ENNReal.ofReal (g 0 x)
      rw [Fin.sum_univ_one]
      have h0eq : g 0 = Set.indicator (Set.Ioc (dyadicGridPt M 0 0) (dyadicGridPt M 0 1))
          (fun _ ↦ dyadicLowerCoeff f M 0 0) := by
        ext x; simp [g, dyadicLowerStep, dyadicGridPt, dyadicLowerCoeff]
      have h0 := dyadicGrid_indicator_lintegral M 0 0 (dyadicLowerCoeff_nonneg hf_nonneg M 0 0) A
      rw [dyadicGrid_uniform_eq M 0 0] at h0; simpa [u, gen, h0eq] using h0
    · simp only [u, gen]
      have hsub_eq (x : ℝ) : ENNReal.ofReal (g (m + 1) x - g m x) =
          ∑ j : Fin (2 ^ (m + 1)), ENNReal.ofReal (Set.indicator
            (Set.Ioc (dyadicGridPt M (m + 1) j.1) (dyadicGridPt M (m + 1) (j.1 + 1)))
            (fun _ ↦ dyadicLowerCoeff f M (m + 1) j.1 - dyadicLowerCoeff f M m (j.1 / 2)) x) := by
        rw [dyadicLowerStep_sub, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Set.indicator_nonneg
          (fun _ _ ↦ sub_nonneg.mpr (dyadicLowerCoeff_mono hf_nonneg M m j)) x,
          ← Fin.sum_univ_eq_sum_range]
      simp_rw [hsub_eq]; rw [lintegral_finsetSum Finset.univ fun j _ ↦
        (measurable_const.indicator measurableSet_Ioc).ennreal_ofReal]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← dyadicGrid_indicator_lintegral M (m + 1) j.1
            (sub_nonneg.mpr (dyadicLowerCoeff_mono hf_nonneg M m j.1)) A,
          dyadicGrid_uniform_eq M (m + 1) j.1]
  have hRestr_sum : μ.restrict IM = Measure.sum fun p : Idx ↦ ENNReal.ofReal (u p) • gen p := by
    ext A hA; rw [hRestr_apply A hA, measure_sum_ofReal_smul_apply _ _ hA, tsum_sigma']
    simp_rw [tsum_fintype, hDiffStep _ A hA]; rw [ENNReal.tsum_eq_iSup_nat]
    have hpart (K : ℕ) : (∑ n ∈ Finset.range (K + 1),
        ∫⁻ x in A, ENNReal.ofReal (match n with | 0 => g 0 x | m + 1 => g (m + 1) x - g m x)) =
        ∫⁻ x in A, ENNReal.ofReal (g K x) := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih,
          ← lintegral_add_left (measurable_dyadicLowerStep f M K).ennreal_ofReal]
        exact lintegral_congr fun x ↦ by
          rw [← ENNReal.ofReal_add (dyadicLowerStep_nonneg hf_nonneg M K x)
            (sub_nonneg.mpr (dyadicLowerStep_mono_succ hf_nonneg M K x)), add_sub_cancel]
    refine le_antisymm (iSup_le fun m ↦ (le_iSup (fun K ↦ ∑ n ∈ Finset.range K, _) (m + 1)).trans'
      (by rw [hpart m])) (iSup_le fun K ↦ ?_)
    rcases K with _ | K
    · simp
    · rw [hpart K]; exact le_iSup (fun m ↦ ∫⁻ x in A, ENNReal.ofReal (g m x)) K
  have hMass : ∑' p : Idx, ENNReal.ofReal (u p) = ENNReal.ofReal ((μ IM).toReal) := by
    have hev := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hRestr_sum
    have hgu (p : Idx) : gen p Set.univ = 1 :=
      (isProbabilityMeasure_dyadicUniformFamily _).measure_univ
    rw [Measure.restrict_apply_univ, measure_sum_ofReal_smul_apply _ _ MeasurableSet.univ] at hev
    simp_rw [hgu, mul_one] at hev; rw [← hev, ENNReal.ofReal_toReal hμIM_lt_top.ne]
  have hc_pos : 0 < (μ IM).toReal := ENNReal.toReal_pos hpos.ne' hμIM_lt_top.ne
  let v : Idx → ℝ := fun p ↦ u p / (μ IM).toReal
  have hv_sum : HasSum v 1 := by
    simpa [v, div_self hc_pos.ne'] using
      (hasSum_of_tsum_ofReal_unif hu_nonneg hc_pos.le hMass).div_const (μ IM).toReal
  have hNorm_eq : (μ IM)⁻¹ • μ.restrict IM =
      Measure.sum fun p : Idx ↦ ENNReal.ofReal (v p) • gen p := by
    ext A hA; rw [_root_.smul_apply, smul_eq_mul, hRestr_sum,
      measure_sum_ofReal_smul_apply _ _ hA, measure_sum_ofReal_smul_apply _ _ hA,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [show (μ IM)⁻¹ = ENNReal.ofReal (((μ IM).toReal)⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_toReal hμIM_lt_top.ne],
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
      show ((μ IM).toReal)⁻¹ * u p = v p by dsimp only [v]; ring]
  rw [hNorm_eq]
  exact sum_mem_discreteMixtureHull dyadicUniformFamily
    (fun _ ↦ dyadicUniformFamily_mem_discreteMixtureHull _)
    (fun p ↦ div_nonneg (hu_nonneg p) hc_pos.le) hv_sum

/-- Every probability measure `μ` on `ℝ` with a nonnegative density `f` that is Riemann integrable
on all compact intervals belongs to `discreteMixtureHull dyadicUniformFamily`. -/
theorem mem_discreteMixtureHull_dyadicUniformFamily_of_riemannIntegrable_density
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_riem : ∀ a b : ℝ, IsRiemannIntegrableOn f a b)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    μ ∈ discreteMixtureHull dyadicUniformFamily := by
  let IM (M : ℤ) : Set ℝ := Set.Ioc (M : ℝ) ((M : ℝ) + 1)
  have hIM_disj : Pairwise fun M₁ M₂ : ℤ ↦ Disjoint (IM M₁) (IM M₂) := by
    intro M₁ M₂ hne; rw [Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (M₁ : ℝ) + 1 ≤ (M₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hx₁.2, hx₂.1]
    · have : (M₂ : ℝ) + 1 ≤ (M₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hx₂.2, hx₁.1]
  have hIM_union : (⋃ M : ℤ, IM M) = Set.univ := by
    ext x; simp only [IM, Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    exact ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x],
      by push_cast; linarith [Int.le_ceil x]⟩
  let PosM := {M : ℤ // 0 < μ (IM M)}; let a : PosM → ℝ := fun M ↦ (μ (IM M.1)).toReal
  let P : PosM → Measure ℝ := fun M ↦ (μ (IM M.1))⁻¹ • μ.restrict (IM M.1)
  have hP_mem (M : PosM) : P M ∈ discreteMixtureHull dyadicUniformFamily :=
    unitIntervalCond_mem_discreteMixtureHull_dyadicUniformFamily μ hf_nonneg M.1
      (hf_riem (M.1 : ℝ) ((M.1 : ℝ) + 1)) hμ M.2
  have hμ_eq : μ = Measure.sum fun M : PosM ↦ ENNReal.ofReal (a M) • P M := by
    ext A hA
    have hA_union : A = ⋃ M : ℤ, A ∩ IM M := by rw [← Set.inter_iUnion, hIM_union, Set.inter_univ]
    have hA_sum : μ A = ∑' M : ℤ, μ (A ∩ IM M) := by
      conv_lhs => rw [hA_union]
      exact measure_iUnion (fun M₁ M₂ hne ↦ (hIM_disj hne).mono
        Set.inter_subset_right Set.inter_subset_right) fun _ ↦ hA.inter measurableSet_Ioc
    rw [hA_sum, measure_sum_ofReal_smul_apply _ _ hA,
      ← tsum_subtype_eq_of_support_subset (s := {M : ℤ | 0 < μ (IM M)}) (fun M hM ↦ by
        simp only [Set.mem_ofPred_eq]; refine pos_iff_ne_zero.mpr fun h0 ↦ hM ?_
        exact measure_mono_null Set.inter_subset_right h0)]
    refine tsum_congr fun M ↦ ?_; dsimp only [a, P]
    rw [ENNReal.ofReal_toReal (measure_ne_top μ _), _root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply hA, ← mul_assoc, ENNReal.mul_inv_cancel M.2.ne' (measure_ne_top μ _),
      one_mul]
  have hMass : ∑' M : PosM, ENNReal.ofReal (a M) = ENNReal.ofReal 1 := by
    have hev := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hμ_eq
    rw [measure_univ, measure_sum_ofReal_smul_apply _ _ MeasurableSet.univ] at hev
    have hP_univ (M : PosM) : P M Set.univ = 1 := by
      dsimp only [P]; rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel M.2.ne' (measure_ne_top μ _)
    simp_rw [hP_univ, mul_one] at hev; rw [← hev, ENNReal.ofReal_one]
  rw [hμ_eq]
  exact sum_mem_discreteMixtureHull dyadicUniformFamily hP_mem (fun _ ↦ ENNReal.toReal_nonneg)
    (hasSum_of_tsum_ofReal_unif (fun _ ↦ ENNReal.toReal_nonneg) zero_le_one hMass)

/-- Every probability measure `μ` on `ℝ` with a nonnegative density `f` that is Riemann integrable
on all compact intervals belongs to `mixtureHull dyadicUniformFamily`. -/
theorem mem_dyadicUniformMixtureHull_of_riemannIntegrable_density
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_riem : ∀ a b : ℝ, IsRiemannIntegrableOn f a b)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    μ ∈ mixtureHull dyadicUniformFamily :=
  discreteMixtureHull_dyadicUniformFamily_eq_mixtureHull ▸
    mem_discreteMixtureHull_dyadicUniformFamily_of_riemannIntegrable_density
      μ hf_nonneg hf_riem hμ

/-- Existential density formulation: if `μ` is a probability measure on `ℝ` admitting a
nonnegative density that is Riemann integrable on all compact intervals, then `μ` belongs to
`mixtureHull dyadicUniformOnSet` and `mixtureHull dyadicUniformFamily`. -/
theorem mem_dyadicUniformMixtureHull_of_exists_riemannIntegrable_density
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ a b : ℝ, IsRiemannIntegrableOn f a b) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    μ ∈ mixtureHull dyadicUniformOnSet ∧ μ ∈ mixtureHull dyadicUniformFamily := by
  rcases h with ⟨f, hf0, hfr, hμ⟩
  have hmem := mem_dyadicUniformMixtureHull_of_riemannIntegrable_density μ hf0 hfr hμ
  exact ⟨mixtureHull_dyadicUniformOnSet_eq.symm ▸ hmem, hmem⟩

/-! ### Absolutely continuous probability measure outside the dyadic uniform mixture hull -/

private abbrev RatIoo : Type := {q : ℚ // (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1}
private def ratIooIndex : RatIoo → ℕ := (Countable.exists_injective_nat RatIoo).choose
private lemma ratIooIndex_injective : Function.Injective ratIooIndex :=
  (Countable.exists_injective_nat RatIoo).choose_spec
private def ratIooRadiusExp (q : RatIoo) : ℕ := max (ratIooIndex q + 3)
  (pow_unbounded_of_one_lt (min (q.1 : ℝ) (1 - (q.1 : ℝ)))⁻¹ (by norm_num : (1 : ℝ) < 2)).choose
private def ratOpenInterval (q : RatIoo) : Set ℝ :=
  Set.Ioo ((q.1 : ℝ) - (2⁻¹ : ℝ) ^ ratIooRadiusExp q) ((q.1 : ℝ) + (2⁻¹ : ℝ) ^ ratIooRadiusExp q)

/-- Countable union `A = ⋃ q ∈ ℚ ∩ (0, 1), I_q` of open intervals around rationals in `(0, 1)`. -/
def denseOpenRationalUnion : Set ℝ := ⋃ q : RatIoo, ratOpenInterval q

/-- `denseOpenRationalUnion` is open in `ℝ`. -/
theorem isOpen_denseOpenRationalUnion : IsOpen denseOpenRationalUnion :=
  isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- `denseOpenRationalUnion` is contained in `(0, 1)`. -/
theorem denseOpenRationalUnion_subset_Ioo : denseOpenRationalUnion ⊆ Set.Ioo (0 : ℝ) 1 := by
  refine Set.iUnion_subset fun q x hx ↦ ?_; set δ : ℝ := min (q.1 : ℝ) (1 - (q.1 : ℝ))
  have hδ : 0 < δ := lt_min q.2.1 (sub_pos.mpr q.2.2)
  have hm₀ := (pow_unbounded_of_one_lt δ⁻¹ (by norm_num : (1 : ℝ) < 2)).choose_spec
  have hrad_lt : (2⁻¹ : ℝ) ^ ratIooRadiusExp q < δ :=
    ((pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _)).trans_eq
      (inv_pow 2 _)).trans_lt (inv_lt_of_inv_lt₀ hδ hm₀)
  exact ⟨by linarith [hx.1, min_le_left (q.1 : ℝ) (1 - (q.1 : ℝ))],
    by linarith [hx.2, min_le_right (q.1 : ℝ) (1 - (q.1 : ℝ))]⟩

/-- `denseOpenRationalUnion` has strictly positive Lebesgue measure. -/
theorem volume_denseOpenRationalUnion_pos : 0 < volume denseOpenRationalUnion := by
  let q₀ : RatIoo := ⟨1 / 2, by norm_num, by norm_num⟩
  refine isOpen_denseOpenRationalUnion.measure_pos volume
    ⟨(q₀.1 : ℝ), Set.mem_iUnion.mpr ⟨q₀, ?_⟩⟩
  have : (0 : ℝ) < (2⁻¹ : ℝ) ^ ratIooRadiusExp q₀ := by positivity
  exact ⟨by linarith, by linarith⟩

/-- `denseOpenRationalUnion` has Lebesgue measure at most `1 / 2`. -/
theorem volume_denseOpenRationalUnion_le_half : volume denseOpenRationalUnion ≤ 1 / 2 := by
  have hterm (q : RatIoo) : volume (ratOpenInterval q) ≤ (2⁻¹ : ℝ≥0∞) ^ (ratIooIndex q + 2) := by
    dsimp only [ratOpenInterval]; rw [Real.volume_Ioo]
    have hle : (2⁻¹ : ℝ) ^ ratIooRadiusExp q ≤ (2⁻¹ : ℝ) ^ (ratIooIndex q + 3) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left _ _)
    have hp : 2 * (2⁻¹ : ℝ) ^ (ratIooIndex q + 3) = (2⁻¹ : ℝ) ^ (ratIooIndex q + 2) := by
      rw [pow_succ]; ring
    have hlen : ((q.1 : ℝ) + (2⁻¹ : ℝ) ^ ratIooRadiusExp q) -
        ((q.1 : ℝ) - (2⁻¹ : ℝ) ^ ratIooRadiusExp q) ≤
        (2⁻¹ : ℝ) ^ (ratIooIndex q + 2) := by linarith
    exact (ENNReal.ofReal_le_ofReal hlen).trans_eq (by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat])
  calc volume denseOpenRationalUnion
      ≤ ∑' q : RatIoo, (2⁻¹ : ℝ≥0∞) ^ (ratIooIndex q + 2) :=
        (measure_iUnion_le _).trans (tsum_le_tsum hterm)
    _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) := by
        rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
        rw [← Finset.sum_image (f := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 2))
          fun _ _ _ _ h ↦ ratIooIndex_injective h]
        exact sum_le_tsum (s.image ratIooIndex)
    _ = (2⁻¹ : ℝ≥0∞) ^ 2 * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
        rw [tsum_congr fun n ↦ by rw [pow_add, mul_comm], ENNReal.tsum_mul_left]
    _ = 1 / 2 := by
        rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv, sq,
          mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, one_div]

/-- Uniform probability distribution on `[0, 1] \ denseOpenRationalUnion`. -/
def denseOpenComplementMeasure : Measure ℝ :=
  (volume (Set.Icc (0 : ℝ) 1 \ denseOpenRationalUnion))⁻¹ •
    volume.restrict (Set.Icc (0 : ℝ) 1 \ denseOpenRationalUnion)

/-- Unfolding lemma for `denseOpenComplementMeasure`. -/
theorem denseOpenComplementMeasure_def : denseOpenComplementMeasure =
    (volume (Set.Icc (0 : ℝ) 1 \ denseOpenRationalUnion))⁻¹ •
      volume.restrict (Set.Icc (0 : ℝ) 1 \ denseOpenRationalUnion) := by rfl

private lemma volume_complement_pos_and_lt_top :
    0 < volume (Set.Icc (0 : ℝ) 1 \ denseOpenRationalUnion) ∧
      volume (Set.Icc (0 : ℝ) 1 \ denseOpenRationalUnion) < ⊤ := by
  let K := Set.Icc (0 : ℝ) 1 \ denseOpenRationalUnion
  have hle1 : volume K ≤ 1 :=
    (measure_mono Set.sdiff_subset).trans_eq (by rw [Real.volume_Icc]; norm_num)
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ K ∪ denseOpenRationalUnion := fun x hx ↦ by
    by_cases hA : x ∈ denseOpenRationalUnion <;> [exact Or.inr hA; exact Or.inl ⟨hx, hA⟩]
  have h2 : (1 / 2 : ℝ≥0∞) + 1 / 2 ≤ volume K + 1 / 2 :=
    (ENNReal.add_halves 1).trans_le (((by rw [Real.volume_Icc]; norm_num :
      (1 : ℝ≥0∞) ≤ volume (Set.Icc (0 : ℝ) 1)).trans
      ((measure_mono hcov).trans (measure_union_le _ _))).trans
      (add_le_add_right volume_denseOpenRationalUnion_le_half _))
  exact ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2)
      ((ENNReal.add_le_add_iff_right (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)).mp h2),
    lt_of_le_of_lt hle1 ENNReal.one_lt_top⟩

/-- `denseOpenComplementMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_denseOpenComplementMeasure :
    IsProbabilityMeasure denseOpenComplementMeasure := ⟨by
  rw [denseOpenComplementMeasure_def, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel volume_complement_pos_and_lt_top.1.ne'
    volume_complement_pos_and_lt_top.2.ne⟩

/-- `denseOpenComplementMeasure` is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_denseOpenComplementMeasure :
    denseOpenComplementMeasure ≪ volume := fun _ hs0 ↦ by
  rw [denseOpenComplementMeasure_def, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (isClosed_Icc.sdiff isOpen_denseOpenRationalUnion).measurableSet,
    measure_mono_null Set.inter_subset_left hs0, mul_zero]

/-- The topological support of every measure in `discreteMixtureHull dyadicUniformFamily` contains
a nonempty open interval `(p, q)` (`p < q`). -/
theorem exists_Ioo_subset_support_of_mem_dyadicUniformMixtureHull {P : Measure ℝ}
    (hP : P ∈ discreteMixtureHull dyadicUniformFamily) :
    ∃ p q : ℝ, p < q ∧ Set.Ioo p q ⊆ P.support := by
  rcases hP with ⟨w, hw, hsum, rfl⟩
  have hex : ∃ km₀ : ℤ × ℤ, 0 < w km₀ := by
    by_contra hall; push Not at hall
    have hts := hsum.tsum_eq; simp [fun km ↦ le_antisymm (hall km) (hw km)] at hts
  obtain ⟨km₀, hkm₀⟩ := hex
  let p : ℝ := (km₀.1 : ℝ) * (2 : ℝ) ^ km₀.2; let q : ℝ := ((km₀.1 : ℝ) + 1) * (2 : ℝ) ^ km₀.2
  have hpq : p < q := by
    have : (0 : ℝ) < (2 : ℝ) ^ km₀.2 := by positivity
    dsimp only [p, q]; linarith
  refine ⟨p, q, hpq, fun x hx ↦ ?_⟩; rw [Measure.support_eq_forall_isOpen]; intro u hxu hu
  rw [measure_sum_ofReal_smul_apply _ _ hu.measurableSet]
  refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hkm₀).ne' ?_).trans_le
    (le_tsum (fun km ↦ ENNReal.ofReal (w km) * dyadicUniformFamily km u) km₀)
  rw [dyadicUniformFamily_apply, uniformMeasure_apply]
  exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (((hu.inter isOpen_Ioo).measure_pos volume ⟨x, hxu, hx⟩).trans_le
      (measure_mono (Set.inter_subset_inter_right u Set.Ioo_subset_Ioc_self))).ne').ne'

/-- The topological support of `denseOpenComplementMeasure` contains no nonempty open interval. -/
theorem not_Ioo_subset_support_denseOpenComplementMeasure {p q : ℝ} (hpq : p < q) :
    ¬ (Set.Ioo p q ⊆ denseOpenComplementMeasure.support) := by
  intro hsub; let K : Set ℝ := Set.Icc (0 : ℝ) 1 \ denseOpenRationalUnion
  let U : Set ℝ := Set.Ioo p q \ K
  have hU_open : IsOpen U := isOpen_Ioo.sdiff (isClosed_Icc.sdiff isOpen_denseOpenRationalUnion)
  have hU_ne : U.Nonempty := by
    by_contra hmt; have hIK : Set.Ioo p q ⊆ K := fun x hx ↦ by_contra fun hxK ↦ hmt ⟨x, hx, hxK⟩
    have hIcc : Set.Icc p q ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [← closure_Ioo hpq.ne]
      exact isClosed_Icc.closure_subset_iff.mpr (hIK.trans Set.sdiff_subset)
    obtain ⟨r, hrp, hrq⟩ := exists_rat_btwn hpq
    let qr : RatIoo := ⟨r, lt_of_le_of_lt (hIcc ⟨le_rfl, hpq.le⟩).1 hrp,
      lt_of_lt_of_le hrq (hIcc ⟨hpq.le, le_rfl⟩).2⟩
    exact (hIK ⟨hrp, hrq⟩).2 (Set.mem_iUnion.mpr ⟨qr, by
      have : (0 : ℝ) < (2⁻¹ : ℝ) ^ ratIooRadiusExp qr := by positivity
      exact ⟨by change (r : ℝ) - _ < (r : ℝ); linarith,
        by change (r : ℝ) < (r : ℝ) + _; linarith⟩⟩)
  obtain ⟨y, hyU⟩ := hU_ne; have hy_supp := hsub hyU.1
  rw [Measure.support_eq_forall_isOpen] at hy_supp; refine (hy_supp U hyU hU_open).ne' ?_
  rw [denseOpenComplementMeasure_def, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply hU_open.measurableSet,
    show U ∩ K = ∅ by ext x; simp [U], measure_empty, mul_zero]

/-- `denseOpenComplementMeasure` belongs neither to `discreteMixtureHull dyadicUniformFamily` nor
to `mixtureHull dyadicUniformFamily`. -/
theorem denseOpenComplementMeasure_notMem_dyadicUniformMixtureHull :
    denseOpenComplementMeasure ∉ discreteMixtureHull dyadicUniformFamily ∧
      denseOpenComplementMeasure ∉ mixtureHull dyadicUniformFamily := by
  have hnot : denseOpenComplementMeasure ∉ discreteMixtureHull dyadicUniformFamily := fun hmem ↦
    let ⟨_, _, hpq, hsub⟩ := exists_Ioo_subset_support_of_mem_dyadicUniformMixtureHull hmem
    not_Ioo_subset_support_denseOpenComplementMeasure hpq hsub
  exact ⟨hnot, discreteMixtureHull_dyadicUniformFamily_eq_mixtureHull ▸ hnot⟩

/-- There exists an absolutely continuous probability measure on `(ℝ, ℬ(ℝ))` outside
`discreteMixtureHull dyadicUniformFamily`, `mixtureHull dyadicUniformFamily`, and
`mixtureHull dyadicUniformOnSet`. -/
theorem exists_ac_prob_notMem_dyadicUniformMixtureHull :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ ≪ volume ∧
      μ ∉ discreteMixtureHull dyadicUniformFamily ∧
      μ ∉ mixtureHull dyadicUniformFamily ∧ μ ∉ mixtureHull dyadicUniformOnSet :=
  ⟨denseOpenComplementMeasure, isProbabilityMeasure_denseOpenComplementMeasure,
    absolutelyContinuous_denseOpenComplementMeasure,
    denseOpenComplementMeasure_notMem_dyadicUniformMixtureHull.1,
    denseOpenComplementMeasure_notMem_dyadicUniformMixtureHull.2,
    mixtureHull_dyadicUniformOnSet_eq.symm ▸
      denseOpenComplementMeasure_notMem_dyadicUniformMixtureHull.2⟩

end Papers.arxiv_2206_11094

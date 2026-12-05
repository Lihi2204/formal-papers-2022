module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Il'inskaya, "Description of the class
   of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence
   class", arXiv:2212.05325, https://arxiv.org/abs/2212.05325. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.UniformOn
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Compact.Finite
public import Papers.arxiv_2212_05325.Defs
public import Papers.arxiv_2212_05325.GeneralizedPoisson3Gen

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_05325.WalshFourier

/-!
# Theorems 1–3 on Trivial Equivalence Classes ($\mathbb{Z}_2^l$, $\mathbb{Z}_2^3$, $\mathbb{Z}_2^2$)

This module formalizes the normalized Haar measure on $\mathbb{Z}_2^l$ (and links it to
`TauCeti.haarProb`, `ProbabilityTheory.uniformOn`, and `Measure.IsAddHaarMeasure`), Theorem 1
(Carnal–Fel'dman) for all $l \ge 2$ and $\lambda > 0$, and Theorem 3 characterizing
$TEC(\mathbb{Z}_2^2)$, and publicly re-exports `GeneralizedPoisson3Gen` for Theorem 2.

## Main declarations

* `haarZ2Pow`, `haarZ2Pow_def`, `haarZ2Pow_isProbabilityMeasure`,
  `instIsProbabilityMeasureHaarZ2Pow`, `haarZ2Pow_real_singleton`, `haarZ2Pow_shiftMeasure`,
  `haarZ2Pow_eq_uniformOn`, `haarZ2Pow_isAddHaarMeasure`,
  `haarProb_map_multiplicative_eq_haarZ2Pow`: normalized Haar measure on $\mathbb{Z}_2^l$.
* `theorem1`: Carnal–Fel'dman criterion for generalized Poisson measures $\Pi_{\lambda m}$ on
  $\mathbb{Z}_2^l$ ($l \ge 2$).
* `support2`, `support2_def`, `mem_support2_iff`, `maxMass2`, `maxMass2_def`, `theorem3`,
  `theorem3_boundary`: complete characterization of $TEC(\mathbb{Z}_2^2)$ and boundary exclusion.

## Source correspondence

* `main.tex`, Section 1 (lines 104–160) and Section 4 (lines
  801–808).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory
open scoped ENNReal

section HaarAndWeights

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ρ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, ρ i) E = ∑ i ∈ s, ρ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma exists_z2Pow_measure_of_weights {l : ℕ} (b : Z2Pow l → ℝ) (hb0 : ∀ x, 0 ≤ b x)
    (hbsum : ∑ x : Z2Pow l, b x = 1) :
    ∃ ν : Measure (Z2Pow l), IsProbabilityMeasure ν ∧ ∀ x, ν.real {x} = b x := by
  refine ⟨∑ x : Z2Pow l, ENNReal.ofReal (b x) • Measure.dirac x, ⟨?_⟩, fun y ↦ ?_⟩
  · rw [measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hb0 x), hbsum, ENNReal.ofReal_one]
  · rw [Measure.real_def, measure_finset_sum_apply, Finset.sum_eq_single y]
    · rw [smul_apply, Measure.dirac_apply' y (measurableSet_singleton y),
        Set.indicator_of_mem (Set.mem_singleton y), Pi.one_apply, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal (hb0 y)]
    · intro x _ hxy
      rw [smul_apply, Measure.dirac_apply' x (measurableSet_singleton y),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy), smul_eq_mul, mul_zero]
    · intro hy; exact absurd (Finset.mem_univ y) hy

private lemma card_z2Pow (l : ℕ) : Fintype.card (Z2Pow l) = 2 ^ l := by
  simp [Fintype.card_pi, ZMod.card]

/-- Normalized Haar measure $m$ on $\mathbb{Z}_2^l$, assigning mass $2^{-l}$ to each point. -/
noncomputable def haarZ2Pow (l : ℕ) : Measure (Z2Pow l) :=
  ENNReal.ofReal (((2 : ℝ) ^ l)⁻¹) • ∑ x : Z2Pow l, Measure.dirac x

/-- Definitional expansion of `haarZ2Pow`. -/
lemma haarZ2Pow_def (l : ℕ) :
    haarZ2Pow l = ENNReal.ofReal (((2 : ℝ) ^ l)⁻¹) • ∑ x : Z2Pow l, Measure.dirac x := by
  rw [haarZ2Pow]

/-- The normalized Haar measure `haarZ2Pow l` is a probability measure. -/
lemma haarZ2Pow_isProbabilityMeasure (l : ℕ) : IsProbabilityMeasure (haarZ2Pow l) where
  measure_univ := by
    rw [haarZ2Pow_def, smul_apply, measure_finset_sum_apply, smul_eq_mul]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const,
      Finset.card_univ, card_z2Pow, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ENNReal) ^ l = ENNReal.ofReal ((2 : ℝ) ^ l) by simp,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (pow_ne_zero l (by norm_num)),
      ENNReal.ofReal_one]

instance instIsProbabilityMeasureHaarZ2Pow (l : ℕ) : IsProbabilityMeasure (haarZ2Pow l) :=
  haarZ2Pow_isProbabilityMeasure l

/-- Point mass of `haarZ2Pow l` at any $x \in \mathbb{Z}_2^l$ is $2^{-l}$. -/
lemma haarZ2Pow_real_singleton (l : ℕ) (x : Z2Pow l) :
    (haarZ2Pow l).real {x} = ((2 : ℝ) ^ l)⁻¹ := by
  rw [Measure.real_def, haarZ2Pow_def, smul_apply, measure_finset_sum_apply, smul_eq_mul,
    Finset.sum_eq_single x]
  · simp
  · intro z _ hzx
    rw [Measure.dirac_apply' z (measurableSet_singleton x),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hzx)]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Translation invariance of `haarZ2Pow l`. -/
theorem haarZ2Pow_shiftMeasure (l : ℕ) (x : Z2Pow l) :
    shiftMeasure (haarZ2Pow l) x = haarZ2Pow l := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [shiftMeasure_z2Pow_singleton]
  have h1 := haarZ2Pow_real_singleton l (z + x)
  have h2 := haarZ2Pow_real_singleton l z
  rw [Measure.real_def] at h1 h2
  exact (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ _) (measure_ne_top _ _)).mp (h1.trans h2.symm)

/-- `haarZ2Pow l` coincides with `ProbabilityTheory.uniformOn Set.univ` on $\mathbb{Z}_2^l$. -/
theorem haarZ2Pow_eq_uniformOn (l : ℕ) :
    haarZ2Pow l = ProbabilityTheory.uniformOn (Set.univ : Set (Z2Pow l)) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have h1 := haarZ2Pow_real_singleton l x
  have h2 : (ProbabilityTheory.uniformOn (Set.univ : Set (Z2Pow l))).real {x} =
      ((2 : ℝ) ^ l)⁻¹ := by
    rw [Measure.real_def, ProbabilityTheory.uniformOn_univ,
      Measure.count_singleton' (measurableSet_singleton x), card_z2Pow, Nat.cast_pow,
      Nat.cast_ofNat, one_div, ENNReal.toReal_inv]
    simp
  rw [Measure.real_def] at h1 h2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (h1.trans h2.symm)

/-- `haarZ2Pow l` is an additive Haar measure on $\mathbb{Z}_2^l$ for any topology. -/
lemma haarZ2Pow_isAddHaarMeasure (l : ℕ) [TopologicalSpace (Z2Pow l)] :
    (haarZ2Pow l).IsAddHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  map_add_left_eq_self g := by
    refine Measure.ext_of_singleton fun z ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
    have hpre : (fun x : Z2Pow l ↦ g + x) ⁻¹' {z} = {-g + z} := by
      ext x; exact eq_neg_add_iff_add_eq.symm
    rw [hpre]
    have h1 := haarZ2Pow_real_singleton l (-g + z)
    have h2 := haarZ2Pow_real_singleton l z
    rw [Measure.real_def] at h1 h2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h1.trans h2.symm)
  open_pos U _ hUne := by
    obtain ⟨x, hx⟩ := hUne
    have hx0 : haarZ2Pow l {x} ≠ 0 := by
      intro h0
      have h1 := haarZ2Pow_real_singleton l x
      rw [Measure.real_def, h0, ENNReal.toReal_zero] at h1
      exact (inv_ne_zero (pow_ne_zero l (by norm_num))) h1.symm
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hx0)
      (measure_mono (Set.singleton_subset_iff.mpr hx)))

/-- Pushing forward `TauCeti.haarProb` from `Multiplicative (Z2Pow l)` along
`Multiplicative.toAdd` recovers `haarZ2Pow l`. -/
theorem haarProb_map_multiplicative_eq_haarZ2Pow (l : ℕ)
    [TopologicalSpace (Multiplicative (Z2Pow l))]
    [DiscreteTopology (Multiplicative (Z2Pow l))]
    [MeasurableSpace (Multiplicative (Z2Pow l))]
    [BorelSpace (Multiplicative (Z2Pow l))] :
    (TauCeti.haarProb (Multiplicative (Z2Pow l))).map Multiplicative.toAdd = haarZ2Pow l := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hreal : ((TauCeti.haarProb (Multiplicative (Z2Pow l))).map Multiplicative.toAdd).real {x} =
      (haarZ2Pow l).real {x} := by
    rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x)]
    have hpre : (Multiplicative.toAdd : Multiplicative (Z2Pow l) → Z2Pow l) ⁻¹' {x} =
        {Multiplicative.ofAdd x} := by
      ext y; exact ⟨fun h ↦ h ▸ rfl, fun h ↦ h ▸ rfl⟩
    rw [hpre, ← Measure.real_def, TauCeti.haarProb_real_singleton, haarZ2Pow_real_singleton]
    have hcard : Nat.card (Multiplicative (Z2Pow l)) = 2 ^ l := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, card_z2Pow]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  rw [Measure.real_def, Measure.real_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

end HaarAndWeights

private lemma walshCharFun_zero_eq_one {l : ℕ} (μ : Measure (Z2Pow l))
    [IsProbabilityMeasure μ] : walshCharFun μ 0 = 1 := by
  rw [walshCharFun_def]
  simp_rw [z2Sign_zero_right, mul_one, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

section Theorem1

private lemma eq_neg_mul_of_pm {a b c : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hne : c ≠ a * b) : c = -(a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all

private lemma walshCharFun_haarPoisson (l : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (y : Z2Pow l) :
    walshCharFun (generalizedPoisson (ENNReal.ofReal lam • haarZ2Pow l)) y =
      if y = 0 then 1 else Real.exp (-lam) := by
  have : IsProbabilityMeasure (haarZ2Pow l) := haarZ2Pow_isProbabilityMeasure l
  let ρ := ENNReal.ofReal lam • haarZ2Pow l
  have : IsFiniteMeasure ρ := ⟨by simp [ρ]⟩
  rw [walshCharFun_generalizedPoisson ρ y]
  have hρ_real : ∀ x : Z2Pow l, ρ.real {x} = lam * ((2 : ℝ) ^ l)⁻¹ := fun x ↦ by
    rw [Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hlam, ← Measure.real_def, haarZ2Pow_real_singleton]
  have hexp : ∑ x : Z2Pow l, ρ.real {x} * (z2Sign x y - 1) =
      if y = 0 then 0 else -lam := by
    simp_rw [hρ_real, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, card_z2Pow, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    have hsum : ∑ x : Z2Pow l, z2Sign x y = if y = 0 then (2 : ℝ) ^ l else 0 := by
      simp_rw [z2Sign_comm _ y]
      exact sum_z2Sign_eq y
    rw [hsum]
    split_ifs with hy
    · simp
    · rw [zero_sub, mul_neg, mul_assoc, inv_mul_cancel₀ (pow_ne_zero l (by norm_num)), mul_one]
  rw [hexp]; split_ifs <;> simp

private lemma single_ne_zero {l : ℕ} (i : Fin l) :
    Pi.single (M := fun _ : Fin l ↦ ZMod 2) i (1 : ZMod 2) ≠ 0 :=
  fun h ↦ by have hi := congrFun h i; simp at hi

private lemma single_add_single_ne_zero {l : ℕ} {i j : Fin l} (hij : i ≠ j) :
    Pi.single (M := fun _ : Fin l ↦ ZMod 2) i (1 : ZMod 2) +
      Pi.single (M := fun _ : Fin l ↦ ZMod 2) j (1 : ZMod 2) ≠ 0 :=
  fun h ↦ by have hi := congrFun h i; simp [hij] at hi

private lemma single_add_single_ne_left {l : ℕ} {i j : Fin l} :
    Pi.single (M := fun _ : Fin l ↦ ZMod 2) i (1 : ZMod 2) +
      Pi.single (M := fun _ : Fin l ↦ ZMod 2) j (1 : ZMod 2) ≠
        Pi.single (M := fun _ : Fin l ↦ ZMod 2) i (1 : ZMod 2) :=
  fun h ↦ by have hj := congrFun h j; simp at hj

private lemma z2Sign_eq_of_mul_add {l : ℕ} (ε : Z2Pow l → ℝ)
    (h0 : ε 0 = 1) (hadd : ∀ y₁ y₂ : Z2Pow l, ε (y₁ + y₂) = ε y₁ * ε y₂)
    (hpm : ∀ y : Z2Pow l, ε y = 1 ∨ ε y = -1) :
    ∃ g : Z2Pow l, ∀ y : Z2Pow l, ε y = z2Sign g y := by
  classical
  let e : Fin l → Z2Pow l := fun i ↦ Pi.single (M := fun _ : Fin l ↦ ZMod 2) i 1
  let g : Z2Pow l := fun i ↦ if ε (e i) = 1 then 0 else 1
  refine ⟨g, fun y ↦ ?_⟩
  have hε_prod : ∀ (s : Finset (Fin l)) (f : Fin l → Z2Pow l),
      ε (∑ i ∈ s, f i) = ∏ i ∈ s, ε (f i) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih]
  have hz_prod : ∀ (s : Finset (Fin l)) (f : Fin l → Z2Pow l),
      z2Sign g (∑ i ∈ s, f i) = ∏ i ∈ s, z2Sign g (f i) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, z2Sign_add_right, ih]
  have hy : y = ∑ i : Fin l, Pi.single (M := fun _ : Fin l ↦ ZMod 2) i (y i) := by
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hy, hε_prod]
  conv_rhs => rw [hy, hz_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hyi : y i = 0
  · have hpi : Pi.single (M := fun _ : Fin l ↦ ZMod 2) i (y i) = 0 := by
      funext j; simp [Pi.single_apply, hyi]
    rw [hpi, h0, z2Sign_zero_right]
  · have hy1 : y i = 1 := by
      generalize h : y i = b at hyi ⊢
      fin_cases b
      · exact absurd rfl hyi
      · rfl
    rw [hy1]
    change ε (e i) = z2Sign g (e i)
    have hsum : ∑ j : Fin l, g j * e i j = g i := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [z2Sign_def, hsum]; dsimp only [g]
    rcases hpm (e i) with h1 | h2
    · simp [h1]
    · simp [h2, show (-1 : ℝ) ≠ 1 by norm_num]

/-- **Theorem 1** (`main.tex:119`, Carnal–Fel'dman 1995): for every $l \ge 2$ and $\lambda > 0$,
the generalized Poisson distribution $\Pi_{\lambda m}$ on $\mathbb{Z}_2^l$ has a trivial
equivalence class if and only if $\lambda < \ln 3$. -/
theorem theorem1 {l : ℕ} [TopologicalSpace (Z2Pow l)] [DiscreteTopology (Z2Pow l)]
    (hl : 2 ≤ l) {lam : ℝ} (hlam : 0 < lam) :
    HasTrivialEquivalenceClass (generalizedPoisson (ENNReal.ofReal lam • haarZ2Pow l)) ↔
      lam < Real.log 3 := by
  have : IsProbabilityMeasure (haarZ2Pow l) := haarZ2Pow_isProbabilityMeasure l
  let ρ := ENNReal.ofReal lam • haarZ2Pow l
  have : IsFiniteMeasure ρ := ⟨by simp [ρ]⟩
  let μ := generalizedPoisson ρ
  have : IsProbabilityMeasure μ := generalizedPoisson_isProbabilityMeasure ρ
  have hchar : ∀ y : Z2Pow l, walshCharFun μ y = if y = 0 then 1 else Real.exp (-lam) :=
    walshCharFun_haarPoisson l lam hlam.le
  have hexp_lt : lam < Real.log 3 ↔ 1 / 3 < Real.exp (-lam) := by
    have hlog : Real.exp (-Real.log 3) = 1 / 3 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [← neg_lt_neg_iff]; constructor
    · intro h; simpa [hlog] using Real.exp_lt_exp.mpr h
    · intro h; rw [← hlog] at h; exact Real.exp_lt_exp.mp h
  rw [hasTrivialEquivalenceClass_z2Pow_iff]
  constructor
  · rintro ⟨_, htriv⟩
    by_contra hnot
    have hle : Real.exp (-lam) ≤ 1 / 3 := by have := hexp_lt.not.mp hnot; linarith
    let i₀ : Fin l := ⟨0, by omega⟩
    let i₁ : Fin l := ⟨1, by omega⟩
    let y₀ : Z2Pow l := Pi.single i₀ 1
    let y₁ : Z2Pow l := Pi.single i₁ 1
    have hy₀0 : y₀ ≠ 0 := single_ne_zero i₀
    have hy₁0 : y₁ ≠ 0 := single_ne_zero i₁
    have hi₀₁ : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
    have hy₁_ne : y₁ ≠ y₀ := by intro h; have := congrFun h i₀; simp [y₀, y₁, hi₀₁] at this
    have hy₀₁0 : y₀ + y₁ ≠ 0 := single_add_single_ne_zero hi₀₁
    have hy₀₁_ne : y₀ + y₁ ≠ y₀ := single_add_single_ne_left
    let b : Z2Pow l → ℝ := fun x ↦
      ((2 : ℝ) ^ l)⁻¹ *
        (1 + Real.exp (-lam) * ((∑ y ∈ Finset.univ.erase 0, z2Sign x y) - 2 * z2Sign x y₀))
    have hsum_erase : ∀ x : Z2Pow l,
        ∑ y ∈ Finset.univ.erase 0, z2Sign x y = (if x = 0 then (2 : ℝ) ^ l else 0) - 1 := by
      intro x
      have htot := Finset.add_sum_erase (Finset.univ : Finset (Z2Pow l))
        (fun y ↦ z2Sign x y) (Finset.mem_univ 0)
      rw [z2Sign_zero_right, sum_z2Sign_eq] at htot; linarith
    have hb0 : ∀ x : Z2Pow l, 0 ≤ b x := by
      intro x; refine mul_nonneg (by positivity) ?_; rw [hsum_erase x]
      by_cases hx : x = 0
      · subst hx
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, z2Sign_zero_left]
        have h2l : (4 : ℝ) ≤ (2 : ℝ) ^ l := by
          exact_mod_cast (show 2 ^ 2 ≤ 2 ^ l from Nat.pow_le_pow_right (by norm_num) hl)
        nlinarith [Real.exp_pos (-lam)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        rcases z2Sign_eq_one_or_neg_one x y₀ with h | h <;> rw [h] <;>
          nlinarith [Real.exp_pos (-lam)]
    have hbsum : ∑ x : Z2Pow l, b x = 1 := by
      simp_rw [b, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, card_z2Pow, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hs1 : ∑ x : Z2Pow l, ∑ y ∈ Finset.univ.erase 0, z2Sign x y = 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun y hy ↦ ?_
        simp_rw [z2Sign_comm _ y, sum_z2Sign_eq]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hy).1
      have hs2 : ∑ x : Z2Pow l, 2 * z2Sign x y₀ = 0 := by
        rw [← Finset.mul_sum]
        simp_rw [z2Sign_comm _ y₀, sum_z2Sign_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hy₀0]
        ring
      rw [hs1, hs2]; simp
    obtain ⟨ν, hν, hν_eq⟩ := exists_z2Pow_measure_of_weights b hb0 hbsum
    have hν_char : ∀ z : Z2Pow l, walshCharFun ν z =
        if z = 0 then 1 else if z = y₀ then -Real.exp (-lam) else Real.exp (-lam) := by
      intro z; rw [walshCharFun_def]
      simp_rw [hν_eq, b, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
      have horth : ∀ u z : Z2Pow l,
          ∑ x : Z2Pow l, z2Sign x u * z2Sign x z = if u = z then (2 : ℝ) ^ l else 0 := by
        intro u z; simp_rw [← z2Sign_add_right, z2Sign_comm _ (u + z), sum_z2Sign_eq]
        have huz : u + z = 0 ↔ u = z :=
          ⟨fun h ↦ by simpa using congrArg (fun w ↦ w + z) h, fun h ↦ h ▸ z2Pow_add_self z⟩
        by_cases he : u = z
        · subst he; simp [z2Pow_add_self]
        · simp [he, mt huz.mp he]
      have hsum_er : ∑ x : Z2Pow l, (∑ y ∈ Finset.univ.erase 0, z2Sign x y) * z2Sign x z =
          if z = 0 then 0 else (2 : ℝ) ^ l := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun y _ ↦ horth y z]
        by_cases hz : z = 0
        · subst hz; simp only [↓reduceIte]
          exact Finset.sum_eq_zero fun y hy ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hy).1
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, Finset.sum_eq_single z]
          · simp
          · intro y _ hyz; simp [hyz]
          · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩) hmem
      have hsum_y₀ : ∑ x : Z2Pow l, 2 * z2Sign x y₀ * z2Sign x z =
          if y₀ = z then 2 * (2 : ℝ) ^ l else 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, horth y₀ z]; split_ifs <;> ring
      have hsum_1 : ∑ x : Z2Pow l, z2Sign x z = if z = 0 then (2 : ℝ) ^ l else 0 := by
        simp_rw [z2Sign_comm _ z]; exact sum_z2Sign_eq z
      rw [hsum_1, hsum_er, hsum_y₀]
      have h2ne : (2 : ℝ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
      by_cases hz0 : z = 0
      · subst hz0; simp [hy₀0, h2ne]
      · by_cases hzy : z = y₀
        · subst hzy
          have h : ((2 : ℝ) ^ l)⁻¹ * (Real.exp (-lam) * ((2 : ℝ) ^ l - 2 * (2 : ℝ) ^ l)) =
              -Real.exp (-lam) := by rw [inv_mul_eq_div, div_eq_iff h2ne]; ring
          simpa [hy₀0] using h
        · have h : ((2 : ℝ) ^ l)⁻¹ * (Real.exp (-lam) * (2 : ℝ) ^ l) = Real.exp (-lam) := by
            rw [mul_left_comm, inv_mul_cancel₀ h2ne, mul_one]
          simpa [hz0, hzy, Ne.symm hzy] using h
    have heq_abs : ∀ z : Z2Pow l, |walshCharFun ν z| = |walshCharFun μ z| := fun z ↦ by
      rw [hν_char z, hchar z]; split_ifs <;> simp [abs_of_pos (Real.exp_pos (-lam))]
    obtain ⟨g, hg⟩ := htriv ν hν heq_abs
    have hz_eq : ∀ z : Z2Pow l, z ≠ 0 → z2Sign g z = if z = y₀ then -1 else 1 := by
      intro z hz0
      have h1 := congrArg (fun ρ ↦ walshCharFun ρ z) hg
      rw [walshCharFun_shiftMeasure, hν_char z, hchar z,
        ite_eq_right_iff.mpr fun h ↦ absurd h hz0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hz0] at h1
      have hpos : Real.exp (-lam) ≠ 0 := (Real.exp_pos (-lam)).ne'
      split_ifs at h1 ⊢ <;> exact mul_right_cancel₀ hpos (by linarith)
    have h1 := hz_eq y₀ hy₀0
    have h2 := hz_eq y₁ hy₁0
    have h3 := hz_eq (y₀ + y₁) hy₀₁0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy₁_ne] at h2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy₀₁_ne] at h3
    rw [z2Sign_add_right, h1, h2] at h3; norm_num at h3
  · intro hlt
    have hexp_gt : 1 / 3 < Real.exp (-lam) := hexp_lt.mp hlt
    refine ⟨inferInstance, fun ν hν heq ↦ ?_⟩
    let ε : Z2Pow l → ℝ := fun y ↦ if walshCharFun ν y = walshCharFun μ y then 1 else -1
    have hν0 : walshCharFun ν 0 = 1 := walshCharFun_zero_eq_one ν
    have hε0 : ε 0 = 1 := by
      have hμ0 := hchar 0; simp only [↓reduceIte] at hμ0; simp [ε, hν0, hμ0]
    have hε_pm : ∀ y : Z2Pow l, ε y = 1 ∨ ε y = -1 := fun y ↦ by
      dsimp only [ε]; split_ifs <;> simp
    have hν_eq : ∀ y : Z2Pow l, walshCharFun ν y = ε y * walshCharFun μ y := by
      intro y; dsimp only [ε]
      rcases abs_eq_abs.mp (heq y) with hpos | hneg
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, one_mul, hpos]
      · split_ifs with hpos
        · rw [one_mul, hpos]
        · rw [neg_one_mul, hneg]
    have hε_add : ∀ y₁ y₂ : Z2Pow l, ε (y₁ + y₂) = ε y₁ * ε y₂ := by
      intro y₁ y₂; by_contra hne
      have hε_neg : ε (y₁ + y₂) = -(ε y₁ * ε y₂) :=
        eq_neg_mul_of_pm (hε_pm y₁) (hε_pm y₂) (hε_pm (y₁ + y₂)) hne
      have hy₁ : y₁ ≠ 0 := by rintro rfl; rw [zero_add, hε0, one_mul] at hne; exact hne rfl
      have hy₂ : y₂ ≠ 0 := by rintro rfl; rw [add_zero, hε0, mul_one] at hne; exact hne rfl
      have hy₁₂ : y₁ + y₂ ≠ 0 := by
        intro h0
        have heq_y : y₁ = y₂ := by simpa using congrArg (fun w ↦ w + y₂) h0
        subst heq_y; rw [z2Pow_add_self, hε0] at hne
        rcases hε_pm y₁ with h1 | h1 <;> rw [h1] at hne <;> norm_num at hne
      have hnonneg : ∀ x : Z2Pow l, 0 ≤ ν.real {x} *
          ((1 - ε y₁ * z2Sign x y₁) * (1 - ε y₂ * z2Sign x y₂) *
            (1 - ε (y₁ + y₂) * z2Sign x (y₁ + y₂))) := by
        intro x; refine mul_nonneg measureReal_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_)
        · rcases hε_pm y₁ with h1 | h1 <;> rcases z2Sign_eq_one_or_neg_one x y₁ with h2 | h2 <;>
            rw [h1, h2] <;> norm_num
        · rcases hε_pm y₂ with h1 | h1 <;> rcases z2Sign_eq_one_or_neg_one x y₂ with h2 | h2 <;>
            rw [h1, h2] <;> norm_num
        · rcases hε_pm (y₁ + y₂) with h1 | h1 <;>
            rcases z2Sign_eq_one_or_neg_one x (y₁ + y₂) with h2 | h2 <;> rw [h1, h2] <;> norm_num
      have hsum_nonneg : 0 ≤ ∑ x : Z2Pow l, ν.real {x} *
          ((1 - ε y₁ * z2Sign x y₁) * (1 - ε y₂ * z2Sign x y₂) *
            (1 - ε (y₁ + y₂) * z2Sign x (y₁ + y₂))) :=
        Finset.sum_nonneg fun x _ ↦ hnonneg x
      have hid : ∀ x : Z2Pow l,
          (1 - ε y₁ * z2Sign x y₁) * (1 - ε y₂ * z2Sign x y₂) *
            (1 - ε (y₁ + y₂) * z2Sign x (y₁ + y₂)) =
          2 * (1 - ε y₁ * z2Sign x y₁ - ε y₂ * z2Sign x y₂ -
            ε (y₁ + y₂) * z2Sign x (y₁ + y₂)) := by
        intro x; rw [hε_neg, z2Sign_add_right]
        rcases hε_pm y₁ with h1 | h1 <;> rcases hε_pm y₂ with h2 | h2 <;>
          rcases z2Sign_eq_one_or_neg_one x y₁ with s1 | s1 <;>
          rcases z2Sign_eq_one_or_neg_one x y₂ with s2 | s2 <;>
          rw [h1, h2, s1, s2] <;> norm_num
      have hpt : ∀ x : Z2Pow l, ν.real {x} *
          ((1 - ε y₁ * z2Sign x y₁) * (1 - ε y₂ * z2Sign x y₂) *
            (1 - ε (y₁ + y₂) * z2Sign x (y₁ + y₂))) =
          2 * (ν.real {x} - ε y₁ * (ν.real {x} * z2Sign x y₁) -
            ε y₂ * (ν.real {x} * z2Sign x y₂) -
            ε (y₁ + y₂) * (ν.real {x} * z2Sign x (y₁ + y₂))) := by
        intro x; rw [hid x]; ring
      simp_rw [hpt, ← Finset.mul_sum, sub_eq_add_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum, ← walshCharFun_def, sum_measureReal_singleton,
        Finset.coe_univ, probReal_univ] at hsum_nonneg
      have hsq : ∀ y : Z2Pow l, y ≠ 0 → ε y * walshCharFun ν y = Real.exp (-lam) := by
        intro y hy
        rw [hν_eq y, hchar y, ite_eq_right_iff.mpr fun h ↦ absurd h hy, ← mul_assoc]
        rcases hε_pm y with h | h <;> rw [h] <;> ring
      rw [hsq y₁ hy₁, hsq y₂ hy₂, hsq (y₁ + y₂) hy₁₂] at hsum_nonneg
      linarith
    obtain ⟨g, hg⟩ := z2Sign_eq_of_mul_add ε hε0 hε_add hε_pm
    refine ⟨g, measure_eq_of_walshCharFun_eq fun y ↦ ?_⟩
    rw [walshCharFun_shiftMeasure, hν_eq y, hg y]

end Theorem1

section Theorem3

/-- Support of a measure $\mu$ on $\mathbb{Z}_2^2$, consisting of points with nonzero mass. -/
noncomputable def support2 (μ : Measure (Z2Pow 2)) : Finset (Z2Pow 2) := by
  classical exact Finset.univ.filter fun x ↦ μ.real {x} ≠ 0

/-- Definitional expansion of `support2`. -/
lemma support2_def (μ : Measure (Z2Pow 2)) :
    support2 μ =
      @Finset.filter (Z2Pow 2) (fun x ↦ μ.real {x} ≠ 0) (fun _ ↦ Classical.propDecidable _)
        Finset.univ := by
  ext x; simp [support2]

/-- Membership criterion for `support2 μ`. -/
@[simp]
lemma mem_support2_iff (μ : Measure (Z2Pow 2)) (x : Z2Pow 2) :
    x ∈ support2 μ ↔ μ.real {x} ≠ 0 := by
  simp [support2]

/-- Maximum point mass $a_{\max} = \max\{\mu(\{x\}) : x \in \mathbb{Z}_2^2\}$ of a measure $\mu$
on $\mathbb{Z}_2^2$. -/
noncomputable def maxMass2 (μ : Measure (Z2Pow 2)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : Z2Pow 2 ↦ μ.real {x})

/-- Definitional expansion of `maxMass2`. -/
lemma maxMass2_def (μ : Measure (Z2Pow 2)) :
    maxMass2 μ = Finset.univ.sup' Finset.univ_nonempty (fun x : Z2Pow 2 ↦ μ.real {x}) := by
  rw [maxMass2]

private lemma z2Pow2_cases (x : Z2Pow 2) :
    x = 0 ∨ x = ![1, 0] ∨ x = ![0, 1] ∨ x = ![1, 1] := by
  have h2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := fun b ↦ by fin_cases b <;> [left; right] <;> rfl
  rcases h2 (x 0) with h0 | h0 <;> rcases h2 (x 1) with h1 | h1
  · left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; funext i; fin_cases i <;> simp [h0, h1]

private lemma z2Pow2_mul_add_of_triple (ε : Z2Pow 2 → ℝ) (h0 : ε 0 = 1)
    (htriple : ε ![1, 1] = ε ![1, 0] * ε ![0, 1])
    (hpm : ∀ y : Z2Pow 2, ε y = 1 ∨ ε y = -1) :
    ∀ y₁ y₂ : Z2Pow 2, ε (y₁ + y₂) = ε y₁ * ε y₂ := by
  have h12 : (![1, 0] : Z2Pow 2) + ![0, 1] = ![1, 1] := by decide
  have h21 : (![0, 1] : Z2Pow 2) + ![1, 0] = ![1, 1] := by decide
  have h13 : (![1, 0] : Z2Pow 2) + ![1, 1] = ![0, 1] := by decide
  have h31 : (![1, 1] : Z2Pow 2) + ![1, 0] = ![0, 1] := by decide
  have h23 : (![0, 1] : Z2Pow 2) + ![1, 1] = ![1, 0] := by decide
  have h32 : (![1, 1] : Z2Pow 2) + ![0, 1] = ![1, 0] := by decide
  have ha : ε ![1, 0] ^ 2 = 1 := by rcases hpm ![1, 0] with h | h <;> rw [h] <;> norm_num
  have hb : ε ![0, 1] ^ 2 = 1 := by rcases hpm ![0, 1] with h | h <;> rw [h] <;> norm_num
  intro y₁ y₂
  rcases z2Pow2_cases y₁ with rfl | rfl | rfl | rfl <;>
    rcases z2Pow2_cases y₂ with rfl | rfl | rfl | rfl
  all_goals
    simp only [zero_add, add_zero, z2Pow_add_self, h12, h21, h13, h31, h23, h32, h0, htriple]
  all_goals ring_nf
  all_goals simp only [ha, hb, one_mul, mul_one]

private lemma z2Pow2_equiv_dichotomy (μ ν : Measure (Z2Pow 2))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (heq : ∀ y : Z2Pow 2, |walshCharFun ν y| = |walshCharFun μ y|) :
    (∃ h : Z2Pow 2, ν = shiftMeasure μ h) ∨
      (∃ h : Z2Pow 2, ∀ x : Z2Pow 2, ν.real {x} = 1 / 2 - μ.real {x + h}) := by
  classical
  let ε : Z2Pow 2 → ℝ := fun y ↦ if walshCharFun ν y = walshCharFun μ y then 1 else -1
  have hμ0 : walshCharFun μ 0 = 1 := walshCharFun_zero_eq_one μ
  have hν0 : walshCharFun ν 0 = 1 := walshCharFun_zero_eq_one ν
  have hε0 : ε 0 = 1 := by simp [ε, hμ0, hν0]
  have hε_pm : ∀ y : Z2Pow 2, ε y = 1 ∨ ε y = -1 := fun y ↦ by dsimp [ε]; split_ifs <;> simp
  have hν_eq : ∀ y : Z2Pow 2, walshCharFun ν y = ε y * walshCharFun μ y := by
    intro y; dsimp [ε]
    rcases abs_eq_abs.mp (heq y) with hpos | hneg
    · simp [hpos]
    · split_ifs with hpos <;> [rw [one_mul, hpos]; rw [neg_one_mul, hneg]]
  by_cases htriple : ε ![1, 1] = ε ![1, 0] * ε ![0, 1]
  · left
    obtain ⟨h, hh⟩ := z2Sign_eq_of_mul_add ε hε0
      (z2Pow2_mul_add_of_triple ε hε0 htriple hε_pm) hε_pm
    exact ⟨h, measure_eq_of_walshCharFun_eq fun y ↦ by
      rw [walshCharFun_shiftMeasure, hν_eq y, hh y]⟩
  · right
    let ε' : Z2Pow 2 → ℝ := fun y ↦ if y = 0 then 1 else -ε y
    have hε'0 : ε' 0 = 1 := by simp [ε']
    have hε'_pm : ∀ y : Z2Pow 2, ε' y = 1 ∨ ε' y = -1 := fun y ↦ by
      dsimp [ε']; split_ifs
      · left; rfl
      · rcases hε_pm y with h | h <;> [right; left] <;> linarith
    have htriple' : ε' ![1, 1] = ε' ![1, 0] * ε' ![0, 1] := by
      have h3 := eq_neg_mul_of_pm (hε_pm ![1, 0]) (hε_pm ![0, 1]) (hε_pm ![1, 1]) htriple
      have hne : ∀ y : Z2Pow 2, y ≠ 0 → ε' y = -ε y := fun y hy ↦ by simp [ε', hy]
      rw [hne ![1, 1] (by decide), hne ![1, 0] (by decide), hne ![0, 1] (by decide), h3]; ring
    obtain ⟨h, hh⟩ := z2Sign_eq_of_mul_add ε' hε'0
      (z2Pow2_mul_add_of_triple ε' hε'0 htriple' hε'_pm) hε'_pm
    refine ⟨h, fun x ↦ ?_⟩
    have hchar_eq : ∀ y : Z2Pow 2,
        walshCharFun ν y = (if y = 0 then 2 else 0) - z2Sign h y * walshCharFun μ y := by
      intro y
      by_cases hy : y = 0
      · subst hy; simp [hμ0, hν0]; norm_num
      · have hεy : ε y = -z2Sign h y := by
          have := hh y; dsimp [ε'] at this
          rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy] at this; linarith
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy, zero_sub, hν_eq y, hεy]; ring
    have hinv_ν := walsh_inversion_z2Pow ν x
    have hinv_μ := walsh_inversion_z2Pow μ (x + h)
    have hsum_id : ∑ y : Z2Pow 2, walshCharFun ν y * z2Sign x y =
        2 - ∑ y : Z2Pow 2, walshCharFun μ y * z2Sign (x + h) y := by
      have hpt : ∀ y : Z2Pow 2, walshCharFun ν y * z2Sign x y =
          (if y = 0 then 2 else 0) - walshCharFun μ y * z2Sign (x + h) y := by
        intro y; rw [hchar_eq y, sub_mul, z2Sign_add_left]
        by_cases hy : y = 0
        · subst hy; simp
        · simp [hy]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum_id, hinv_μ] at hinv_ν; norm_num at hinv_ν; linarith

private lemma shift_of_half_pair (μ : Measure (Z2Pow 2)) [IsProbabilityMeasure μ]
    {E : Finset (Z2Pow 2)} (hE : E.card = 2) (hhalf : μ.real (E : Set (Z2Pow 2)) = 1 / 2) :
    ∃ d : Z2Pow 2, ∀ x : Z2Pow 2, 1 / 2 - μ.real {x} = μ.real {x + d} := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hE
  have huv_sum : μ.real {u} + μ.real {v} = 1 / 2 := by
    rwa [← sum_measureReal_singleton, Finset.sum_pair huv] at hhalf
  let d : Z2Pow 2 := u + v
  refine ⟨d, fun x ↦ ?_⟩
  by_cases hxu : x = u
  · have hxd : x + d = v := by rw [hxu]; simp [d]
    rw [hxd, hxu]; linarith
  · by_cases hxv : x = v
    · have hxd : x + d = u := by
        rw [hxv]; dsimp [d]; rw [add_comm u v, z2Pow_add_cancel_left]
      rw [hxd, hxv]; linarith
    · have hd0 : d ≠ 0 := fun h0 ↦
        huv (by simpa [d] using congrArg (fun w ↦ w + v) h0)
      have hxd_ne_x : x ≠ x + d := fun h ↦ hd0 (by
        have h' := congrArg (fun w ↦ w + x) h.symm
        rwa [add_comm x d, z2Pow_add_cancel_right, z2Pow_add_self] at h')
      have hxd_ne_u : u ≠ x + d := fun h ↦ hxv (by
        have h' := congrArg (fun w ↦ w + d) h
        rw [z2Pow_add_cancel_right] at h'; dsimp [d] at h'; simpa using h'.symm)
      have hxd_ne_v : v ≠ x + d := fun h ↦ hxu (by
        have h' := congrArg (fun w ↦ w + d) h
        rw [z2Pow_add_cancel_right] at h'; dsimp [d] at h'
        rw [add_comm u v, z2Pow_add_cancel_left] at h'; exact h'.symm)
      have hu_mem : u ∉ ({v, x, x + d} : Finset (Z2Pow 2)) := by
        simp [huv, Ne.symm hxu, hxd_ne_u]
      have hv_mem : v ∉ ({x, x + d} : Finset (Z2Pow 2)) := by
        simp [Ne.symm hxv, hxd_ne_v]
      have huniv : ({u, v, x, x + d} : Finset (Z2Pow 2)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp [hu_mem, hv_mem, hxd_ne_x])
      have htot : μ.real (({u, v, x, x + d} : Finset (Z2Pow 2)) : Set (Z2Pow 2)) = 1 := by
        rw [huniv, Finset.coe_univ, probReal_univ]
      rw [← sum_measureReal_singleton, Finset.sum_insert hu_mem, Finset.sum_insert hv_mem,
        Finset.sum_pair hxd_ne_x] at htot
      linarith

private lemma exists_half_pair_of_cond (μ : Measure (Z2Pow 2)) [IsProbabilityMeasure μ]
    (hle : ∀ x : Z2Pow 2, μ.real {x} ≤ 1 / 2)
    (hrhs : (support2 μ).card ≤ 2 ∨ ((support2 μ).card = 3 ∧ 1 / 2 ≤ maxMass2 μ) ∨
      ((support2 μ).card = 4 ∧ (1 / 2 < maxMass2 μ ∨
        (maxMass2 μ < 1 / 2 ∧ ∃ E : Finset (Z2Pow 2), E.card = 2 ∧
          μ.real (E : Set (Z2Pow 2)) =
            μ.real ((Finset.univ \ E : Finset (Z2Pow 2)) : Set (Z2Pow 2)))))) :
    ∃ E : Finset (Z2Pow 2), E.card = 2 ∧ μ.real (E : Set (Z2Pow 2)) = 1 / 2 := by
  have hmax_le : maxMass2 μ ≤ 1 / 2 := Finset.sup'_le _ _ fun x _ ↦ hle x
  have hcard_univ : (Finset.univ : Finset (Z2Pow 2)).card = 4 := by simp
  have hmk : ∀ u, μ.real {u} = 1 / 2 → (support2 μ).card < 4 →
      ∃ E : Finset (Z2Pow 2), E.card = 2 ∧ μ.real (E : Set (Z2Pow 2)) = 1 / 2 := by
    intro u hu hlt
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (hlt.trans_eq hcard_univ.symm)
    have hz0 : μ.real {z} = 0 := by simpa only [mem_support2_iff, not_not] using hz
    have huz : u ≠ z := fun h ↦ by rw [h, hz0] at hu; norm_num at hu
    refine ⟨{u, z}, Finset.card_pair huz, ?_⟩
    rw [← sum_measureReal_singleton, Finset.sum_pair huz, hu, hz0]; norm_num
  rcases hrhs with hcard2 | ⟨hcard3, hhalf⟩ | ⟨_, hgt | ⟨_, E, hE, heq⟩⟩
  · have hsum_sup : ∑ x ∈ support2 μ, μ.real {x} = 1 := by
      have htot : ∑ x : Z2Pow 2, μ.real {x} = 1 := by
        rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
      rw [← htot]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      simpa only [mem_support2_iff, not_not] using hx
    have hsum_le : ∑ x ∈ support2 μ, μ.real {x} ≤ ((support2 μ).card : ℝ) * (1 / 2) := by
      simpa using Finset.sum_le_sum fun x (_ : x ∈ support2 μ) ↦ hle x
    have hcard_eq : (support2 μ).card = 2 := by
      have hge : 2 ≤ (support2 μ).card := by
        exact_mod_cast (by linarith : (2 : ℝ) ≤ (support2 μ).card)
      omega
    obtain ⟨u, v, huv, hsup⟩ := Finset.card_eq_two.mp hcard_eq
    rw [hsup, Finset.sum_pair huv] at hsum_sup
    exact hmk u (by linarith [hle u, hle v]) (by omega)
  · have hmax_eq : maxMass2 μ = 1 / 2 := le_antisymm hmax_le hhalf
    rw [maxMass2_def] at hmax_eq
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x : Z2Pow 2 ↦ μ.real {x})
    exact hmk u (by rw [← hu, hmax_eq]) (by omega)
  · linarith
  · have htot := Finset.sum_sdiff (Finset.subset_univ E) (f := fun x : Z2Pow 2 ↦ μ.real {x})
    rw [sum_measureReal_singleton, sum_measureReal_singleton, sum_measureReal_singleton,
      Finset.coe_univ, probReal_univ] at htot
    exact ⟨E, hE, by linarith⟩

/-- **Theorem 3** (`main.tex:144-155`): complete characterization of $TEC(\mathbb{Z}_2^2)$ in
terms of the support size $|S(\mu)|$, maximum point mass $a_{\max}$, and balanced $2$-element
partitions. -/
theorem theorem3 (μ : Measure (Z2Pow 2)) [IsProbabilityMeasure μ] :
    HasTrivialEquivalenceClass μ ↔
      (support2 μ).card ≤ 2 ∨
      ((support2 μ).card = 3 ∧ 1 / 2 ≤ maxMass2 μ) ∨
      ((support2 μ).card = 4 ∧
        (1 / 2 < maxMass2 μ ∨
          (maxMass2 μ < 1 / 2 ∧
            ∃ E : Finset (Z2Pow 2), E.card = 2 ∧
              μ.real (E : Set (Z2Pow 2)) =
                μ.real ((Finset.univ \ E : Finset (Z2Pow 2)) : Set (Z2Pow 2))))) := by
  have hcard_univ : (Finset.univ : Finset (Z2Pow 2)).card = 4 := by simp
  have hle4 : (support2 μ).card ≤ 4 := (Finset.card_le_univ _).trans_eq hcard_univ
  constructor
  · intro htriv
    by_contra hnot
    have hgt2 : 2 < (support2 μ).card := by
      by_contra hle2; exact hnot (Or.inl (not_lt.mp hle2))
    have hmax_le : maxMass2 μ ≤ 1 / 2 := by
      rcases (show (support2 μ).card = 3 ∨ (support2 μ).card = 4 by omega) with hc3 | hc4
      · by_contra hgt; apply hnot; right; left; exact ⟨hc3, (not_le.mp hgt).le⟩
      · by_contra hgt; apply hnot; right; right; exact ⟨hc4, Or.inl (not_le.mp hgt)⟩
    have hpt_le : ∀ x : Z2Pow 2, μ.real {x} ≤ 1 / 2 := fun x ↦
      (Finset.le_sup' (fun z : Z2Pow 2 ↦ μ.real {z}) (Finset.mem_univ x)).trans hmax_le
    let b : Z2Pow 2 → ℝ := fun x ↦ 1 / 2 - μ.real {x}
    have hb0 : ∀ x : Z2Pow 2, 0 ≤ b x := fun x ↦ sub_nonneg.mpr (hpt_le x)
    have hbsum : ∑ x : Z2Pow 2, b x = 1 := by
      simp_rw [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_z2Pow,
        nsmul_eq_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
      norm_num
    obtain ⟨ν, hν, hν_eq⟩ := exists_z2Pow_measure_of_weights b hb0 hbsum
    have hν_char : ∀ y : Z2Pow 2, walshCharFun ν y =
        if y = 0 then walshCharFun μ y else -walshCharFun μ y := by
      intro y; rw [walshCharFun_def]
      have h1 : ∑ x : Z2Pow 2, (1 / 2 : ℝ) * z2Sign x y = if y = 0 then 2 else 0 := by
        rw [← Finset.mul_sum]; simp_rw [z2Sign_comm _ y, sum_z2Sign_eq]
        split_ifs <;> norm_num
      simp_rw [hν_eq, b, sub_mul, Finset.sum_sub_distrib, h1, ← walshCharFun_def]
      have hμ0 : walshCharFun μ 0 = 1 := walshCharFun_zero_eq_one μ
      split_ifs with hy
      · subst hy; rw [hμ0]; norm_num
      · simp
    have heq_abs : ∀ y : Z2Pow 2, |walshCharFun ν y| = |walshCharFun μ y| := fun y ↦ by
      rw [hν_char y]; split_ifs <;> simp
    rw [hasTrivialEquivalenceClass_z2Pow_iff] at htriv
    obtain ⟨g, hg⟩ := htriv.2 ν hν heq_abs
    have hshift : ∀ x : Z2Pow 2, 1 / 2 - μ.real {x} = μ.real {x + g} := fun x ↦ by
      have hx := congrArg (fun ρ : Measure (Z2Pow 2) ↦ ρ.real {x}) hg
      rwa [hν_eq x, shiftMeasure_z2Pow_real_singleton] at hx
    rcases (show (support2 μ).card = 3 ∨ (support2 μ).card = 4 by omega) with hc3 | hc4
    · have hmax_lt : maxMass2 μ < 1 / 2 := by
        by_contra hge; exact hnot (Or.inr (Or.inl ⟨hc3, not_lt.mp hge⟩))
      obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
        ((by omega : (support2 μ).card < 4).trans_eq hcard_univ.symm)
      have hz0 : μ.real {z₀} = 0 := by simpa only [mem_support2_iff, not_not] using hz₀
      have hg_val : μ.real {z₀ + g} = 1 / 2 := by linarith [hshift z₀]
      have hle_max : μ.real {z₀ + g} ≤ maxMass2 μ :=
        Finset.le_sup' (fun x : Z2Pow 2 ↦ μ.real {x}) (Finset.mem_univ (z₀ + g))
      linarith
    · rcases eq_or_lt_of_le hmax_le with hmax_eq | hmax_lt
      · rw [maxMass2_def] at hmax_eq
        obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun x : Z2Pow 2 ↦ μ.real {x})
        have hx0_eq : μ.real {x₀} = 1 / 2 := by rw [← hx₀, hmax_eq]
        have hzero : μ.real {x₀ + g} = 0 := by linarith [hshift x₀]
        have hnot_mem : x₀ + g ∉ support2 μ := by simp [hzero]
        have hsup_eq : support2 μ = Finset.univ :=
          Finset.eq_univ_of_card _ (hc4.trans hcard_univ.symm)
        exact hnot_mem (hsup_eq ▸ Finset.mem_univ _)
      · have hex : ∃ E : Finset (Z2Pow 2), E.card = 2 ∧
            μ.real (E : Set (Z2Pow 2)) =
              μ.real ((Finset.univ \ E : Finset (Z2Pow 2)) : Set (Z2Pow 2)) := by
          have hpair :
              ∃ E : Finset (Z2Pow 2), E.card = 2 ∧ μ.real (E : Set (Z2Pow 2)) = 1 / 2 := by
            by_cases hg0 : g = 0
            · have hquart : ∀ x : Z2Pow 2, μ.real {x} = 1 / 4 := fun x ↦ by
                have hx := hshift x; rw [hg0, add_zero] at hx; linarith
              have h01 : (0 : Z2Pow 2) ≠ ![1, 0] := by decide
              refine ⟨{0, ![1, 0]}, Finset.card_pair h01, ?_⟩
              rw [← sum_measureReal_singleton, Finset.sum_pair h01, hquart, hquart]; norm_num
            · refine ⟨{0, g}, Finset.card_pair (Ne.symm hg0), ?_⟩
              have h0 := hshift 0; rw [zero_add] at h0
              rw [← sum_measureReal_singleton, Finset.sum_pair (Ne.symm hg0)]; linarith
          obtain ⟨E, hE, hhalf⟩ := hpair
          have htot := Finset.sum_sdiff (Finset.subset_univ E)
            (f := fun x : Z2Pow 2 ↦ μ.real {x})
          rw [sum_measureReal_singleton, sum_measureReal_singleton, sum_measureReal_singleton,
            Finset.coe_univ, probReal_univ] at htot
          exact ⟨E, hE, by linarith⟩
        exact hnot (Or.inr (Or.inr ⟨hc4, Or.inr ⟨hmax_lt, hex⟩⟩))
  · intro hrhs
    rw [hasTrivialEquivalenceClass_z2Pow_iff]
    refine ⟨inferInstance, fun ν hν heq ↦ ?_⟩
    rcases z2Pow2_equiv_dichotomy μ ν heq with ⟨h, hh⟩ | ⟨h, hh⟩
    · exact ⟨h, hh⟩
    · have hpt_le : ∀ x : Z2Pow 2, μ.real {x} ≤ 1 / 2 := fun x ↦ by
        have h0 : 0 ≤ ν.real {x + h} := measureReal_nonneg
        have h1 := hh (x + h); rw [z2Pow_add_cancel_right] at h1; linarith
      obtain ⟨E, hE, hhalf⟩ := exists_half_pair_of_cond μ hpt_le hrhs
      obtain ⟨d, hd⟩ := shift_of_half_pair μ hE hhalf
      refine ⟨h + d, Measure.ext_of_singleton fun x ↦ ?_⟩
      have hreal : ν.real {x} = (shiftMeasure μ (h + d)).real {x} := by
        rw [hh x, hd (x + h), shiftMeasure_z2Pow_real_singleton, add_assoc]
      rw [Measure.real_def, Measure.real_def] at hreal
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- Boundary exclusion in Theorem 3 (`main.tex:158`): if $|S(\mu)| = 4$ and
$a_{\max} = 1/2$, then $\mu \notin TEC(\mathbb{Z}_2^2)$. -/
theorem theorem3_boundary (μ : Measure (Z2Pow 2)) [IsProbabilityMeasure μ]
    (hcard : (support2 μ).card = 4) (hmax : maxMass2 μ = 1 / 2) :
    ¬ HasTrivialEquivalenceClass μ := by
  rw [theorem3]
  rintro (h | ⟨h, _⟩ | ⟨_, h | ⟨h, _⟩⟩) <;> first | omega | linarith

end Theorem3

end Papers.arxiv_2212_05325

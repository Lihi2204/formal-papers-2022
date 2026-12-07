module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2202_11223.OrnsteinUhlenbeckLimit
public import Papers.arxiv_2202_11223.WhiteNoiseLimit

import PaperLib.Data.Nat.DoubleFactorial
import PaperLib.Order.Partition.Pairing
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Picard–Dyson White-Noise Propagator Limit and Non-Adjacent Correlation Witness

This module completes Section 5 of `arXiv:2202.11223v1`
(`MomentClosure.tex`, lines 348–461) in Lean with standard Lean
axioms, building on `Papers.arxiv_2202_11223.WhiteNoiseLimit`:

1. **Combinatorial adjacent-contraction bijection & all-order Dyson term white-noise limit**
   (`averagedDysonHomogeneousTerm`, `adjacentContractionSum`,
   `adjacentContractionSum_eq_averagedDysonHomogeneousTerm`,
   `hasSum_averagedDysonHomogeneousTerm`,
   `tendsto_integral_dysonTermLeft_multiplicativeNoiseOp`,
   `tendsto_integral_dysonTermLeft_stationaryOU`).
2. **Full summed Picard–Dyson propagator white-noise limit**
   (`tendsto_integral_dysonSeriesLeft_multiplicativeNoiseOp`,
   `tendsto_integral_dysonSeriesLeft_stationaryOU`, `hasDerivAt_averagedPropagator`).
3. **Finite-correlation non-adjacent $2 \times 2$ matrix witness**
   (`nonadjacentThirdOrderTerm`, `witnessDetMatrix`, `witnessAdvMatrix`,
   `nonadjacentThirdOrderTerm_ou_ne_zero`, `tendsto_nonadjacentThirdOrderTerm_ou_zero`).

## Source correspondence

- `MomentClosure.tex`, Section 5 (lines 348–461), Equations (24)–(31):
  `averagedDysonHomogeneousTerm`, `adjacentContractionSum`,
  `adjacentContractionSum_eq_averagedDysonHomogeneousTerm`, `hasSum_averagedDysonHomogeneousTerm`,
  `tendsto_integral_dysonTermLeft_multiplicativeNoiseOp`, `tendsto_integral_dysonTermLeft_first`,
  `tendsto_integral_dysonTermLeft_second`, `tendsto_integral_dysonTermLeft_third`,
  `tendsto_integral_dysonSeriesLeft_multiplicativeNoiseOp`,
  `tendsto_integral_dysonSeriesLeft_stationaryOU`, `hasDerivAt_averagedPropagator`,
  `nonadjacentThirdOrderTerm`, `witnessDetMatrix`, `witnessAdvMatrix`,
  `nonadjacentThirdOrderTerm_ou_ne_zero`, `tendsto_nonadjacentThirdOrderTerm_ou_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Interval Nat NNReal Topology

namespace Papers.arxiv_2202_11223

/-! ### 1. Combinatorial Adjacent-Contraction Bijection & All-Order Dyson Term Limit -/

section DysonTermWhiteNoiseLimit

/-- Homogeneous degree-`n` component of the averaged Picard–Dyson expansion, summing all simplex
integrals over `Ω_m(t)` of operator words `opClusterWord C ((g^2 / 2) • V^2) m K` with
`m + K.card = n` (degree `1` for `C` and degree `2` for `(g^2 / 2) • V^2`). -/
@[expose] def averagedDysonHomogeneousTerm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (g : ℝ) (n : ℕ) (t : ℝ) : B :=
  ∑ m ∈ Finset.range (n + 1),
    ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin m) ↦ m + K.card = n),
      ∫ z in orderedTimeSimplex m t, opClusterWord C (fun u ↦ (g ^ 2 / 2) • (V u * V u)) m K z

theorem averagedDysonHomogeneousTerm_def {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (g : ℝ) : averagedDysonHomogeneousTerm C V g = fun n t ↦
      ∑ m ∈ Finset.range (n + 1),
        ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin m) ↦ m + K.card = n),
          ∫ z in orderedTimeSimplex m t,
            opClusterWord C (fun u ↦ (g ^ 2 / 2) • (V u * V u)) m K z := rfl

@[simp, grind =]
theorem averagedDysonHomogeneousTerm_apply {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (g : ℝ) (n : ℕ) (t : ℝ) : averagedDysonHomogeneousTerm C V g n t =
      ∑ m ∈ Finset.range (n + 1),
        ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin m) ↦ m + K.card = n),
          ∫ z in orderedTimeSimplex m t,
            opClusterWord C (fun u ↦ (g ^ 2 / 2) • (V u * V u)) m K z := rfl

theorem averagedDysonHomogeneousTerm_zero {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (C V : ℝ → B) (g t : ℝ) :
    averagedDysonHomogeneousTerm C V g 0 t = 1 := by
  rw [averagedDysonHomogeneousTerm_apply, Finset.sum_range_one,
    show (Finset.univ.filter fun K : Finset (Fin 0) ↦ 0 + K.card = 0) = {∅} by decide,
    Finset.sum_singleton, orderedTimeSimplex_zero, Measure.restrict_univ,
    Measure.volume_pi_eq_dirac Fin.elim0, integral_dirac, opClusterWord_zero]

theorem averagedDysonHomogeneousTerm_one {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {C : ℝ → B} (hC : Continuous C) (V : ℝ → B) (g : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    averagedDysonHomogeneousTerm C V g 1 t = ∫ s in (0 : ℝ)..t, C s := by
  rw [averagedDysonHomogeneousTerm_apply, Finset.sum_range_succ, Finset.sum_range_one,
    show (Finset.univ.filter fun K : Finset (Fin 0) ↦ 0 + K.card = 1) = ∅ by decide,
    show (Finset.univ.filter fun K : Finset (Fin 1) ↦ 1 + K.card = 1) = {∅} by decide,
    Finset.sum_empty, zero_add, Finset.sum_singleton,
    show (fun z : Fin 1 → ℝ ↦ opClusterWord C (fun u ↦ (g ^ 2 / 2) • (V u * V u)) 1 ∅ z) =
      C ∘ fun z : Fin 1 → ℝ ↦ z 0 from funext fun z ↦ by simp [opClusterWord_empty],
    setIntegral_orderedTimeSimplex_eq_simplexIteratedIntegral 1 ht (hC.comp (continuous_apply 0))]
  simp [simplexIteratedIntegral_succ, Fin.snoc_zero]

/-- Explicit second-order white-noise limit formula matching the two-term simplex expression. -/
theorem averagedDysonHomogeneousTerm_two {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {C V : ℝ → B} (_hC : Continuous C) (hV : Continuous V) {t : ℝ} (ht : 0 ≤ t)
    (g : ℝ) :
    averagedDysonHomogeneousTerm C V g 2 t =
      (∫ s in orderedTimeSimplex 2 t, C (s 1) * C (s 0)) +
        ∫ s in (0 : ℝ)..t, (g ^ 2 / 2) • (V s * V s) := by
  rw [averagedDysonHomogeneousTerm_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one,
    show (Finset.univ.filter fun K : Finset (Fin 0) ↦ 0 + K.card = 2) = ∅ by decide,
    show (Finset.univ.filter fun K : Finset (Fin 1) ↦ 1 + K.card = 2) = {{0}} by decide,
    show (Finset.univ.filter fun K : Finset (Fin 2) ↦ 2 + K.card = 2) = {∅} by decide,
    Finset.sum_empty, zero_add, Finset.sum_singleton, Finset.sum_singleton, add_comm]
  congr 1
  · exact setIntegral_congr_fun (measurableSet_orderedTimeSimplex 2 t) fun s _ ↦ by
      simp [opClusterWord_empty, Fin.init]
  · have hW : Continuous fun u ↦ (g ^ 2 / 2) • (V u * V u) := continuous_const.smul (hV.mul hV)
    rw [show (fun z : Fin 1 → ℝ ↦
        opClusterWord C (fun u ↦ (g ^ 2 / 2) • (V u * V u)) 1 {0} z) =
        (fun u ↦ (g ^ 2 / 2) • (V u * V u)) ∘ fun z : Fin 1 → ℝ ↦ z 0 from
      funext fun z ↦ by simp [opClusterWord_succ],
      setIntegral_orderedTimeSimplex_eq_simplexIteratedIntegral 1 ht
        (hW.comp (continuous_apply 0))]
    simp [simplexIteratedIntegral_succ, Fin.snoc_zero]

/-- Explicit third-order white-noise limit formula matching the three-term simplex expression. -/
theorem averagedDysonHomogeneousTerm_three {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (g t : ℝ) :
    averagedDysonHomogeneousTerm C V g 3 t =
      (∫ s in orderedTimeSimplex 3 t, C (s 2) * C (s 1) * C (s 0)) +
        (g ^ 2 / 2) • (∫ s in orderedTimeSimplex 2 t, C (s 1) * (V (s 0) * V (s 0))) +
        (g ^ 2 / 2) • ∫ s in orderedTimeSimplex 2 t, (V (s 1) * V (s 1)) * C (s 0) := by
  rw [averagedDysonHomogeneousTerm_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one,
    show (Finset.univ.filter fun K : Finset (Fin 0) ↦ 0 + K.card = 3) = ∅ by decide,
    show (Finset.univ.filter fun K : Finset (Fin 1) ↦ 1 + K.card = 3) = ∅ by decide,
    show (Finset.univ.filter fun K : Finset (Fin 2) ↦ 2 + K.card = 3) = {{0}, {1}} by decide,
    show (Finset.univ.filter fun K : Finset (Fin 3) ↦ 3 + K.card = 3) = {∅} by decide,
    Finset.sum_empty, Finset.sum_empty, zero_add, zero_add,
    Finset.sum_pair (by decide), Finset.sum_singleton]
  have hw (K : Finset (Fin 2)) (f : (Fin 2 → ℝ) → B)
      (hf : ∀ s, opClusterWord C (fun u ↦ (g ^ 2 / 2) • (V u * V u)) 2 K s = (g ^ 2 / 2) • f s) :
      (∫ z in orderedTimeSimplex 2 t,
        opClusterWord C (fun u ↦ (g ^ 2 / 2) • (V u * V u)) 2 K z) =
        (g ^ 2 / 2) • ∫ s in orderedTimeSimplex 2 t, f s :=
    (setIntegral_congr_fun (measurableSet_orderedTimeSimplex 2 t) fun s _ ↦ hf s).trans
      (MeasureTheory.integral_smul _ _)
  rw [hw {0} (fun s ↦ C (s 1) * (V (s 0) * V (s 0)))
      (fun _ ↦ by simp [opClusterWord_succ, Fin.init]),
    hw {1} (fun s ↦ V (s 1) * V (s 1) * C (s 0))
      (fun _ ↦ by simp [opClusterWord_succ, Fin.init]),
    setIntegral_congr_fun (measurableSet_orderedTimeSimplex 3 t) fun s _ ↦
      (show _ = C (s 2) * C (s 1) * C (s 0) from by
        simp [opClusterWord_empty, Fin.init, mul_assoc])]
  abel

/-- Total `n`-th order white-noise contraction sum obtained by summing the cluster-contracted
simplex integrals of `tendsto_wickPairingWeight_setIntegral` over all subsets `S : Finset (Fin n)`
and all adjacent pairings `P'` of `S`. -/
@[expose] def adjacentContractionSum {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (g : ℝ) (n : ℕ) (t : ℝ) : B :=
  ∑ S : Finset (Fin n),
    ∑ P' ∈ (Finset.univ.filter fun P' : Finpartition S ↦ P'.IsPairing).attach,
      if isAdjacentPairing P'.1 then ((g ^ 2 / 2) ^ P'.1.parts.card) •
        ∫ y in {y : {j : Fin n // j ∉ pairingLowerSet S P'.1 (Finset.mem_filter.mp P'.2).2} →
            ℝ | (∀ j, y j ∈ Icc 0 t) ∧ Monotone y},
          opClusterWord C V n S (adjacentCollapseMap S P'.1 (Finset.mem_filter.mp P'.2).2 y)
      else 0

theorem adjacentContractionSum_def {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (g : ℝ) : adjacentContractionSum C V g = fun n t ↦
      ∑ S : Finset (Fin n),
        ∑ P' ∈ (Finset.univ.filter fun P' : Finpartition S ↦ P'.IsPairing).attach,
          if isAdjacentPairing P'.1 then ((g ^ 2 / 2) ^ P'.1.parts.card) •
            ∫ y in {y : {j : Fin n // j ∉ pairingLowerSet S P'.1 (Finset.mem_filter.mp P'.2).2} →
                ℝ | (∀ j, y j ∈ Icc 0 t) ∧ Monotone y},
              opClusterWord C V n S
                (adjacentCollapseMap S P'.1 (Finset.mem_filter.mp P'.2).2 y) else 0 := rfl

@[simp, grind =]
theorem adjacentContractionSum_apply {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (g : ℝ) (n : ℕ) (t : ℝ) : adjacentContractionSum C V g n t =
      ∑ S : Finset (Fin n),
        ∑ P' ∈ (Finset.univ.filter fun P' : Finpartition S ↦ P'.IsPairing).attach,
          if isAdjacentPairing P'.1 then ((g ^ 2 / 2) ^ P'.1.parts.card) •
            ∫ y in {y : {j : Fin n // j ∉ pairingLowerSet S P'.1 (Finset.mem_filter.mp P'.2).2} →
                ℝ | (∀ j, y j ∈ Icc 0 t) ∧ Monotone y},
              opClusterWord C V n S
                (adjacentCollapseMap S P'.1 (Finset.mem_filter.mp P'.2).2 y) else 0 := rfl

/-! #### Explicit Index-Shift Bijection `(m, K) ↔ (S, P')` -/

private def ltCard {m : ℕ} (K : Finset (Fin m)) (r : Fin m) : ℕ := (K.filter (· < r)).card
private def leCard {m : ℕ} (K : Finset (Fin m)) (r : Fin m) : ℕ := (K.filter (· ≤ r)).card

private lemma leCard_eq_ltCard_add_one {m : ℕ} {K : Finset (Fin m)} {r : Fin m} (hr : r ∈ K) :
    leCard K r = ltCard K r + 1 := by
  rw [leCard, ltCard, show K.filter (· ≤ r) = insert r (K.filter (· < r)) by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hle⟩ ↦ (eq_or_lt_of_le hle).elim Or.inl fun h ↦ Or.inr ⟨hx, h⟩,
        fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hr, h1.le⟩) fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩⟩,
    Finset.card_insert_of_notMem (by simp)]

private lemma leCard_eq_ltCard_of_notMem {m : ℕ} {K : Finset (Fin m)} {r : Fin m} (hr : r ∉ K) :
    leCard K r = ltCard K r := by
  dsimp only [leCard, ltCard]; congr 1; ext x; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, lt_of_le_of_ne hle fun h ↦ hr (h ▸ hx)⟩,
    fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩⟩

private lemma ltCard_le_leCard {m : ℕ} (K : Finset (Fin m)) (r : Fin m) :
    ltCard K r ≤ leCard K r := Finset.card_le_card fun _ hx ↦
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.le⟩

private lemma leCard_le_ltCard_of_lt {m : ℕ} (K : Finset (Fin m)) {r₁ r₂ : Fin m}
    (hr : r₁ < r₂) : leCard K r₁ ≤ ltCard K r₂ := Finset.card_le_card fun _ hx ↦
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans_lt hr⟩

private def posUpper {m n : ℕ} (K : Finset (Fin m)) (_ : m + K.card = n) (r : Fin m) : Fin n :=
  ⟨r.1 + leCard K r, by
    have := r.2; have : leCard K r ≤ K.card := Finset.card_filter_le K _; omega⟩

private def posLower {m n : ℕ} (K : Finset (Fin m)) (_ : m + K.card = n) (r : Fin m)
    (_ : r ∈ K) : Fin n :=
  ⟨r.1 + ltCard K r, by
    have := r.2; have := (ltCard_le_leCard K r).trans (Finset.card_filter_le K (· ≤ r))
    change _ < n; omega⟩

private lemma posUpper_strictMono {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n) :
    StrictMono (posUpper K hd) := fun r₁ r₂ hr ↦ by
  rw [Fin.lt_def]; dsimp only [posUpper]; have hlt : r₁.1 < r₂.1 := hr
  have := (leCard_le_ltCard_of_lt K hr).trans (ltCard_le_leCard K r₂); omega

private lemma posUpper_ne_posLower {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n)
    (r : Fin m) {r' : Fin m} (hr' : r' ∈ K) : posUpper K hd r ≠ posLower K hd r' hr' := by
  intro heq; have hval : r.1 + leCard K r = r'.1 + ltCard K r' := congrArg Fin.val heq
  have := leCard_eq_ltCard_add_one hr'
  rcases lt_trichotomy r r' with hlt | rfl | hgt
  · have := leCard_le_ltCard_of_lt K hlt; have : r.1 < r'.1 := hlt; omega
  · omega
  · have := (leCard_le_ltCard_of_lt K hgt).trans (ltCard_le_leCard K r); have : r'.1 < r.1 := hgt
    omega

private lemma posLower_injective {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n) :
    Function.Injective (fun r : K ↦ posLower K hd r.1 r.2) := by
  rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
  have hval : r₁.1 + ltCard K r₁ = r₂.1 + ltCard K r₂ := congrArg Fin.val heq
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have := leCard_le_ltCard_of_lt K hlt; have := leCard_eq_ltCard_add_one hr₁
    have : r₁.1 < r₂.1 := hlt; omega
  · rfl
  · have := leCard_le_ltCard_of_lt K hgt; have := leCard_eq_ltCard_add_one hr₂
    have : r₂.1 < r₁.1 := hgt; omega

private def wordLowerSet {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n) : Finset (Fin n) :=
  K.attach.image fun r ↦ posLower K hd r.1 r.2

private def wordNoiseSet {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n) : Finset (Fin n) :=
  wordLowerSet K hd ∪ K.attach.image fun r ↦ posUpper K hd r.1

private def wordPairing {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n) :
    Finpartition (wordNoiseSet K hd) where
  parts := K.attach.image fun r ↦ ({posLower K hd r.1 r.2, posUpper K hd r.1} : Finset (Fin n))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and] at hB₁ hB₂
    obtain ⟨r₁, rfl⟩ := hB₁; obtain ⟨r₂, rfl⟩ := hB₂
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (congrArg
      (fun r : K ↦ ({posLower K hd r.1 r.2, posUpper K hd r.1} : Finset (Fin n))) h)
    rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_insert.mp hx₁ with rfl | hx₁ <;>
      rcases Finset.mem_insert.mp hx₂ with h2 | h2
    · exact hr_ne (posLower_injective K hd h2)
    · exact posUpper_ne_posLower K hd r₂.1 r₁.2 (Finset.mem_singleton.mp h2).symm
    · exact posUpper_ne_posLower K hd r₁.1 r₂.2 ((Finset.mem_singleton.mp hx₁).symm.trans h2)
    · exact hr_ne (Subtype.ext ((posUpper_strictMono K hd).injective
        ((Finset.mem_singleton.mp hx₁).symm.trans (Finset.mem_singleton.mp h2))))
  sup_parts := by
    ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_attach, true_and,
      wordNoiseSet, wordLowerSet, Finset.mem_union]
    exact ⟨fun ⟨_, ⟨r, rfl⟩, hx⟩ ↦ (Finset.mem_insert.mp hx).elim
        (fun h ↦ Or.inl ⟨r, h.symm⟩) fun h ↦ Or.inr ⟨r, (Finset.mem_singleton.mp h).symm⟩,
      fun h ↦ h.elim (fun ⟨r, h1⟩ ↦ ⟨_, ⟨r, rfl⟩, h1 ▸ Finset.mem_insert_self _ _⟩)
        fun ⟨r, h1⟩ ↦ ⟨_, ⟨r, rfl⟩, h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_attach, true_and, not_exists]
    exact fun r h ↦ Finset.insert_ne_empty _ _ h

private lemma isAdjacentPairing_wordPairing {m n : ℕ} (K : Finset (Fin m))
    (hd : m + K.card = n) : isAdjacentPairing (wordPairing K hd) := by
  refine ⟨Finpartition.isPairing_iff.mpr fun B hB ↦ ?_, fun B hB a ha b hb hab ↦ ?_⟩ <;>
    change B ∈ K.attach.image _ at hB <;> obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
  · exact Finset.card_pair (posUpper_ne_posLower K hd r.1 r.2).symm
  · have hlt : a.1 < b.1 := hab
    have hstep : (posUpper K hd r.1).1 = (posLower K hd r.1 r.2).1 + 1 := by
      dsimp only [posUpper, posLower]; rw [leCard_eq_ltCard_add_one r.2]; omega
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · exact absurd hlt (lt_irrefl _)
    · rw [Finset.mem_singleton.mp hb]; exact hstep
    · rw [Finset.mem_singleton.mp ha] at hlt; omega
    · rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hlt
      exact absurd hlt (lt_irrefl _)

private lemma card_parts_wordPairing {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n) :
    (wordPairing K hd).parts.card = K.card := by
  change (K.attach.image _).card = K.card
  rw [Finset.card_image_of_injective K.attach, Finset.card_attach]
  intro r₁ r₂ heq; dsimp only at heq
  have hmem : posLower K hd r₁.1 r₁.2 ∈
      ({posLower K hd r₂.1 r₂.2, posUpper K hd r₂.1} : Finset (Fin n)) :=
    heq ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp hmem).elim (fun h ↦ posLower_injective K hd h) fun h ↦
    absurd (Finset.mem_singleton.mp h).symm (posUpper_ne_posLower K hd r₂.1 r₁.2)

private lemma min'_pair_of_le {α : Type*} [LinearOrder α] {a b : α} (h : a ≤ b) (hne) :
    ({a, b} : Finset α).min' hne = a :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
    (Finset.le_min' _ _ _ fun _ hz ↦ (Finset.mem_insert.mp hz).elim ge_of_eq
      fun hz' ↦ (Finset.mem_singleton.mp hz') ▸ h)

private lemma max'_pair_of_le {α : Type*} [LinearOrder α] {a b : α} (h : a ≤ b) (hne) :
    ({a, b} : Finset α).max' hne = b :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hz ↦ (Finset.mem_insert.mp hz).elim (fun h1 ↦ h1 ▸ h)
      fun hz' ↦ (Finset.mem_singleton.mp hz').le)
    (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

private lemma posLower_lt_posUpper {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n)
    (r : Fin m) (hr : r ∈ K) : posLower K hd r hr < posUpper K hd r := by
  rw [Fin.lt_def]; dsimp only [posLower, posUpper]; rw [leCard_eq_ltCard_add_one hr]; omega

private lemma pairingLowerSet_wordPairing {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n) :
    pairingLowerSet (wordNoiseSet K hd) (wordPairing K hd)
      (isAdjacentPairing_wordPairing K hd).1 = wordLowerSet K hd := by
  ext x
  simp only [pairingLowerSet_def, wordLowerSet, Finset.mem_image, Finset.mem_attach, true_and]
  refine ⟨fun ⟨⟨B, hB⟩, hmin⟩ ↦ ?_, fun ⟨r, h⟩ ↦ ⟨⟨_, Finset.mem_image_of_mem _
      (Finset.mem_attach _ r)⟩, (min'_pair_of_le (posLower_lt_posUpper K hd r.1 r.2).le _).trans
      h⟩⟩
  change B ∈ K.attach.image _ at hB; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
  exact ⟨r, (min'_pair_of_le (posLower_lt_posUpper K hd r.1 r.2).le _).symm.trans hmin⟩

private lemma posUpper_notMem_wordLowerSet {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n)
    (r : Fin m) : posUpper K hd r ∉ wordLowerSet K hd := by
  simp only [wordLowerSet, Finset.mem_image, Finset.mem_attach, true_and, not_exists]
  exact fun r' h ↦ posUpper_ne_posLower K hd r r'.2 h.symm

private lemma posUpper_mem_wordNoiseSet_iff {m n : ℕ} (K : Finset (Fin m))
    (hd : m + K.card = n) (r : Fin m) : posUpper K hd r ∈ wordNoiseSet K hd ↔ r ∈ K := by
  simp only [wordNoiseSet, wordLowerSet, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨r', heq⟩ ↦ absurd heq.symm (posUpper_ne_posLower K hd r r'.2))
      fun ⟨r', heq⟩ ↦ (posUpper_strictMono K hd).injective heq ▸ r'.2,
    fun hr ↦ Or.inr ⟨⟨r, hr⟩, rfl⟩⟩

private def wordUpperOrderIso {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n) :
    Fin m ≃o {j : Fin n // j ∉ wordLowerSet K hd} where
  toEquiv := Equiv.ofBijective (fun r ↦ ⟨posUpper K hd r, posUpper_notMem_wordLowerSet K hd r⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ (posUpper_strictMono K hd).injective (congrArg Subtype.val h), by
        have hU : (wordLowerSet K hd).card = K.card := by
          rw [wordLowerSet, Finset.card_image_of_injective K.attach (posLower_injective K hd),
            Finset.card_attach]
        rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hU]
        omega⟩)
  map_rel_iff' := (posUpper_strictMono K hd).le_iff_le

private lemma wordNoiseSet_preimage_cast {m n' n : ℕ} (K : Finset (Fin (m + 1)))
    (hd : (m + 1) + K.card = n) (f : Fin n' → Fin n) (hf_val : ∀ y : Fin n', (f y).1 = y.1)
    (hlt_cast : ∀ j : Fin m,
      ltCard K j.castSucc = ltCard (K.preimage Fin.castSucc (Fin.castSucc_injective m).injOn) j)
    (hle_cast : ∀ j : Fin m,
      leCard K j.castSucc = leCard (K.preimage Fin.castSucc (Fin.castSucc_injective m).injOn) j)
    (hd' : m + (K.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).card = n')
    (hlo_ne : ∀ (hl : Fin.last m ∈ K) (x : Fin n'), posLower K hd (Fin.last m) hl ≠ f x)
    (hup_ne : ∀ x : Fin n', posUpper K hd (Fin.last m) ≠ f x) :
    (wordNoiseSet K hd).preimage f (fun _ _ _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; rw [hf_val, hf_val] at this; exact this)) =
      wordNoiseSet (K.preimage Fin.castSucc (Fin.castSucc_injective m).injOn) hd' := by
  ext x; simp only [Finset.mem_preimage, wordNoiseSet, wordLowerSet, Finset.mem_union,
    Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨?_, ?_⟩
  · rintro (⟨r, hr, heq⟩ | ⟨r, hr, heq⟩)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr fun h ↦ hlo_ne (h ▸ hr) x (h ▸ heq)
      exact Or.inl ⟨j, hr, Fin.ext (by
        have := congrArg Fin.val heq; rw [hf_val] at this
        dsimp [posLower] at this ⊢; rwa [← hlt_cast])⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr fun h ↦ hup_ne x (h ▸ heq)
      exact Or.inr ⟨j, hr, Fin.ext (by
        have := congrArg Fin.val heq; rw [hf_val] at this
        dsimp [posUpper] at this ⊢; rwa [← hle_cast])⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨j.castSucc, hj, Fin.ext (by
        rw [hf_val]; change j.1 + ltCard K j.castSucc = j.1 + ltCard _ j; rw [hlt_cast])⟩
    · exact Or.inr ⟨j.castSucc, hj, Fin.ext (by
        rw [hf_val]; change j.1 + leCard K j.castSucc = j.1 + leCard _ j; rw [hle_cast])⟩

private lemma ltCard_castSucc {m : ℕ} (K : Finset (Fin (m + 1))) (j : Fin m) :
    ltCard K j.castSucc =
      ltCard (K.preimage Fin.castSucc (Fin.castSucc_injective m).injOn) j := by
  dsimp only [ltCard]; refine (Finset.card_bij (fun a _ ↦ a.castSucc) ?_ ?_ ?_).symm
  · exact fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp (Finset.mem_filter.mp ha).1,
      Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ h ↦ Fin.castSucc_injective m h
  · intro b hb; obtain ⟨hbK, hblt⟩ := Finset.mem_filter.mp hb
    have heq_b : (⟨b.1, lt_trans hblt j.2⟩ : Fin m).castSucc = b := Fin.ext rfl
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr (by rwa [heq_b]), hblt⟩, heq_b⟩

private lemma leCard_castSucc {m : ℕ} (K : Finset (Fin (m + 1))) (j : Fin m) :
    leCard K j.castSucc =
      leCard (K.preimage Fin.castSucc (Fin.castSucc_injective m).injOn) j := by
  by_cases hj : j ∈ K.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
  · rw [leCard_eq_ltCard_add_one (Finset.mem_preimage.mp hj), leCard_eq_ltCard_add_one hj,
      ltCard_castSucc]
  · rw [leCard_eq_ltCard_of_notMem fun h ↦ hj (Finset.mem_preimage.mpr h),
      leCard_eq_ltCard_of_notMem hj, ltCard_castSucc]

private lemma wordCollapse_algebraic {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (g : ℝ) :
    ∀ (m : ℕ) (K : Finset (Fin m)) {n : ℕ} (hd : m + K.card = n) (z : Fin m → ℝ)
      (s : Fin n → ℝ), (∀ r : Fin m, s (posUpper K hd r) = z r) →
      (∀ (r : Fin m) (hr : r ∈ K), s (posLower K hd r hr) = z r) →
      ((g ^ 2 / 2) ^ K.card) • opClusterWord C V n (wordNoiseSet K hd) s =
        opClusterWord C (fun u ↦ (g ^ 2 / 2) • (V u * V u)) m K z
  | 0, K, n, hd, _, _, _, _ => by
    obtain rfl : K = ∅ := Finset.eq_empty_of_isEmpty K
    have hn : n = 0 := by simp at hd; omega
    subst hn; simp
  | m + 1, K, n, hd, z, s, hup, hlo => by
    let K' : Finset (Fin m) := K.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
    have himg_K' : K'.image Fin.castSucc = K.erase (Fin.last m) := by
      ext x; simp only [K', Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
      refine x.lastCases
        ⟨fun ⟨a, _, ha⟩ ↦ absurd ha (Fin.castSucc_lt_last a).ne, fun h ↦ absurd rfl h.1⟩
        fun j ↦ ⟨fun ⟨a, ha, heq⟩ ↦ ⟨(Fin.castSucc_lt_last j).ne,
          (Fin.castSucc_injective m heq) ▸ ha⟩, fun h ↦ ⟨j, h.2, rfl⟩⟩
    have hlt_last : ltCard K (Fin.last m) = K'.card := by
      rw [ltCard, show K.filter (· < Fin.last m) = K.erase (Fin.last m) by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hlt.ne, hx⟩, fun ⟨h, hx⟩ ↦ ⟨hx, (Fin.le_last x).lt_of_ne h⟩⟩,
        ← himg_K', Finset.card_image_of_injective K' (Fin.castSucc_injective m)]
    let ih_of (s' : Fin (m + K'.card) → ℝ)
        (hs_up : ∀ j : Fin m, s' (posUpper K' rfl j) = s (posUpper K hd j.castSucc))
        (hs_lo : ∀ (j : Fin m) (hj : j ∈ K'),
          s' (posLower K' rfl j hj) = s (posLower K hd j.castSucc (Finset.mem_preimage.mp hj))) :=
      wordCollapse_algebraic C V g m K' (rfl : m + K'.card = m + K'.card) (Fin.init z) s'
        (fun j ↦ (hs_up j).trans (hup j.castSucc))
        (fun j hj ↦ (hs_lo j hj).trans (hlo j.castSucc (Finset.mem_preimage.mp hj)))
    by_cases hlast : Fin.last m ∈ K
    · have hcard_K : K.card = K'.card + 1 := by
        rw [← Finset.card_erase_add_one hlast, ← himg_K',
          Finset.card_image_of_injective K' (Fin.castSucc_injective m)]
      let n' := m + K'.card; have hn_eq : n = n' + 2 := by omega
      subst hn_eq
      have hup_last : posUpper K hd (Fin.last m) = Fin.last (n' + 1) := by
        apply Fin.ext; dsimp only [posUpper]
        rw [leCard_eq_ltCard_add_one hlast, hlt_last]; simp [n']; omega
      have hlo_last : posLower K hd (Fin.last m) hlast = (Fin.last n').castSucc :=
        Fin.ext (by dsimp only [posLower]; rw [hlt_last]; simp [n'])
      have hmem_top : Fin.last (n' + 1) ∈ wordNoiseSet K hd := hup_last ▸
        Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨Fin.last m, hlast⟩))
      let pre1 :=
        (wordNoiseSet K hd).preimage Fin.castSucc (Fin.castSucc_injective (n' + 1)).injOn
      have hmem_pen : Fin.last n' ∈ pre1 := Finset.mem_preimage.mpr (hlo_last ▸
        Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨Fin.last m, hlast⟩)))
      have hpre2_eq : pre1.preimage Fin.castSucc (Fin.castSucc_injective n').injOn =
          (wordNoiseSet K hd).preimage (fun y : Fin n' ↦ y.castSucc.castSucc)
            ((Fin.castSucc_injective (n' + 1)).comp (Fin.castSucc_injective n')).injOn := by
        ext x; dsimp only [pre1]; rw [Finset.mem_preimage, Finset.mem_preimage]
        exact (Finset.mem_preimage (f := fun y : Fin n' ↦ y.castSucc.castSucc)).symm
      have hpre2 : pre1.preimage Fin.castSucc (Fin.castSucc_injective n').injOn =
          wordNoiseSet K' rfl :=
        hpre2_eq.trans (wordNoiseSet_preimage_cast K hd (fun y ↦ y.castSucc.castSucc)
          (fun _ ↦ rfl) (ltCard_castSucc K) (leCard_castSucc K) rfl
          (fun _ x h ↦ by have := congrArg Fin.val h; rw [hlo_last] at this; simp at this; omega)
          (fun x h ↦ by have := congrArg Fin.val h; rw [hup_last] at this; simp at this; omega))
      have ih := ih_of (Fin.init (Fin.init s))
        (fun j ↦ congrArg s (Fin.ext (by dsimp [posUpper, K']; simp [leCard_castSucc])))
        (fun j _ ↦ congrArg s (Fin.ext (by dsimp [posLower, K']; simp [ltCard_castSucc])))
      have hs_pen : Fin.init s (Fin.last n') = z (Fin.last m) :=
        (congrArg s hlo_last.symm).trans (hlo (Fin.last m) hlast)
      have hup_val : s (Fin.last (n' + 1)) = z (Fin.last m) := hup_last ▸ hup (Fin.last m)
      rw [opClusterWord_succ, ite_eq_left_iff.mpr fun h ↦ absurd hmem_top h]
      change ((g ^ 2 / 2) ^ K.card) • (V (s (Fin.last (n' + 1))) *
          opClusterWord C V (n' + 1) pre1 (Fin.init s)) = _
      rw [opClusterWord_succ, ite_eq_left_iff.mpr fun h ↦ absurd hmem_pen h, hpre2, hup_val,
        hs_pen, hcard_K, pow_succ', mul_smul, ← mul_assoc, ← mul_smul_comm, ← smul_mul_assoc, ih,
        opClusterWord_succ, ite_eq_left_iff.mpr fun h ↦ absurd hlast h]
    · have hcard_K : K.card = K'.card := by
        rw [← Finset.erase_eq_of_notMem hlast, ← himg_K',
          Finset.card_image_of_injective K' (Fin.castSucc_injective m)]
      let n' := m + K'.card; have hn_eq : n = n' + 1 := by omega
      subst hn_eq
      have hup_last : posUpper K hd (Fin.last m) = Fin.last n' := by
        apply Fin.ext; dsimp only [posUpper]
        rw [leCard_eq_ltCard_of_notMem hlast, hlt_last]; simp [n']
      have hnmem_top : Fin.last n' ∉ wordNoiseSet K hd :=
        hup_last ▸ fun h ↦ hlast ((posUpper_mem_wordNoiseSet_iff K hd (Fin.last m)).mp h)
      have hpre1 : (wordNoiseSet K hd).preimage Fin.castSucc (Fin.castSucc_injective n').injOn =
          wordNoiseSet K' rfl :=
        wordNoiseSet_preimage_cast K hd Fin.castSucc (fun _ ↦ rfl) (ltCard_castSucc K)
          (leCard_castSucc K) rfl (fun hl _ _ ↦ hlast hl)
          (fun x h ↦ by rw [hup_last] at h; exact absurd h.symm (Fin.castSucc_lt_last x).ne)
      have ih := ih_of (Fin.init s)
        (fun j ↦ congrArg s (Fin.ext (by dsimp [posUpper, K']; simp [leCard_castSucc])))
        (fun j _ ↦ congrArg s (Fin.ext (by dsimp [posLower, K']; simp [ltCard_castSucc])))
      have hup_val : s (Fin.last n') = z (Fin.last m) := hup_last ▸ hup (Fin.last m)
      rw [opClusterWord_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hnmem_top, hpre1, hup_val,
        hcard_K, ← mul_smul_comm, ih, opClusterWord_succ,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlast]

private lemma preimage_simplex_arrowCongr' {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    (t : ℝ) :
    MeasurableEquiv.arrowCongr' e.toEquiv (MeasurableEquiv.refl ℝ) ⁻¹'
      {y : β → ℝ | (∀ j, y j ∈ Icc 0 t) ∧ Monotone y} =
      {z : α → ℝ | (∀ r, z r ∈ Icc 0 t) ∧ Monotone z} := by
  ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  change ((∀ j, z (e.symm j) ∈ Icc 0 t) ∧ Monotone (fun j ↦ z (e.symm j))) ↔ _
  exact ⟨fun ⟨hb, hm⟩ ↦ ⟨fun r ↦ by simpa using hb (e r), fun _ _ hr ↦ by
      simpa using hm (e.monotone hr)⟩,
    fun ⟨hzb, hzm⟩ ↦ ⟨fun j ↦ hzb (e.symm j), fun _ _ hj ↦ hzm (e.symm.monotone hj)⟩⟩

private lemma wordContraction_integral_eq {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (g : ℝ) {m n : ℕ} (K : Finset (Fin m)) (hd : m + K.card = n) (t : ℝ) :
    ((g ^ 2 / 2) ^ (wordPairing K hd).parts.card) •
      (∫ y in {y : {j : Fin n // j ∉ wordLowerSet K hd} → ℝ |
          (∀ j, y j ∈ Icc 0 t) ∧ Monotone y},
        opClusterWord C V n (wordNoiseSet K hd)
          (adjacentCollapseMap (wordNoiseSet K hd) (wordPairing K hd)
            (isAdjacentPairing_wordPairing K hd).1
            (fun j ↦ y ⟨j.1, (pairingLowerSet_wordPairing K hd) ▸ j.2⟩))) =
      ∫ z in orderedTimeSimplex m t,
        opClusterWord C (fun u ↦ (g ^ 2 / 2) • (V u * V u)) m K z := by
  let β := wordUpperOrderIso K hd
  let Φ : (Fin m → ℝ) ≃ᵐ ({j : Fin n // j ∉ wordLowerSet K hd} → ℝ) :=
    MeasurableEquiv.arrowCongr' β.toEquiv (MeasurableEquiv.refl ℝ)
  rw [← (MeasureTheory.volume_preserving_arrowCongr' β.toEquiv (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)).setIntegral_preimage_emb Φ.measurableEmbedding _ _,
    preimage_simplex_arrowCongr' β t,
    show {z : Fin m → ℝ | (∀ r, z r ∈ Icc 0 t) ∧ Monotone z} = orderedTimeSimplex m t from rfl,
    card_parts_wordPairing K hd, ← MeasureTheory.integral_smul]
  refine setIntegral_congr_fun (measurableSet_orderedTimeSimplex m t) fun z _ ↦
    wordCollapse_algebraic C V g m K hd z _ (fun r ↦ ?_) (fun r hr ↦ ?_)
  · have hnmem : posUpper K hd r ∉ pairingLowerSet (wordNoiseSet K hd) (wordPairing K hd)
        (isAdjacentPairing_wordPairing K hd).1 :=
      (pairingLowerSet_wordPairing K hd).symm ▸ posUpper_notMem_wordLowerSet K hd r
    rw [adjacentCollapseMap_apply, adjacentCollapseProj_of_notMem _ _ _ hnmem]
    have hβ : (⟨posUpper K hd r, posUpper_notMem_wordLowerSet K hd r⟩ :
        {j : Fin n // j ∉ wordLowerSet K hd}) = β r := rfl
    change z (β.symm ⟨posUpper K hd r, _⟩) = z r; rw [hβ, β.symm_apply_apply]
  · let B_r : Finset (Fin n) := {posLower K hd r hr, posUpper K hd r}
    have hBr : B_r ∈ (wordPairing K hd).parts :=
      Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨r, hr⟩)
    let hb := Finpartition.isPairing_iff.mp (isAdjacentPairing_wordPairing K hd).1 _ hBr
    have hle := (posLower_lt_posUpper K hd r hr).le
    rw [adjacentCollapseMap_apply,
      show posLower K hd r hr = pairMin B_r hb from (min'_pair_of_le hle _).symm,
      adjacentCollapseProj_pairMin (wordNoiseSet K hd) (wordPairing K hd)
        (isAdjacentPairing_wordPairing K hd).1 ⟨B_r, hBr⟩]
    have hmax_r : pairMax B_r hb = posUpper K hd r := max'_pair_of_le hle _
    have hβ : ∀ hnm, (⟨pairMax B_r hb, hnm⟩ : {j : Fin n // j ∉ wordLowerSet K hd}) = β r :=
      fun _ ↦ Subtype.ext hmax_r
    change z (β.symm ⟨pairMax B_r hb, _⟩) = z r; rw [hβ _, β.symm_apply_apply]

private lemma sigma_finpartition_ext {n : ℕ} {q : ∀ S : Finset (Fin n), Finset (Finpartition S)}
    {S₁ S₂ : Finset (Fin n)} {P₁ : Finpartition S₁} {P₂ : Finpartition S₂}
    {h₁ : P₁ ∈ q S₁} {h₂ : P₂ ∈ q S₂} (hS : S₁ = S₂) (hparts : P₁.parts = P₂.parts) :
    (⟨S₁, ⟨P₁, h₁⟩⟩ : Σ S : Finset (Fin n), {P' : Finpartition S // P' ∈ q S}) =
      ⟨S₂, ⟨P₂, h₂⟩⟩ := by subst hS; cases Finpartition.ext hparts; rfl

private lemma exists_word_of_isAdjacentPairing {n : ℕ} (S : Finset (Fin n))
    (P' : Finpartition S) (hadj : isAdjacentPairing P') :
    ∃ (m : ℕ) (K : Finset (Fin m)) (hd : m + K.card = n),
      wordNoiseSet K hd = S ∧ (wordPairing K hd).parts = P'.parts := by
  have hP := hadj.1; let U := pairingLowerSet S P' hP; let k := P'.parts.card
  have hU_card : U.card = k := card_pairingLowerSet S P' hP
  have hU_sub_S : U ⊆ S := fun u hu ↦ by
    dsimp only [U] at hu; rw [pairingLowerSet_def] at hu
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hu; exact P'.le B.2 (pairMin_mem _)
  have hS_card : S.card = 2 * k := by
    have := Finpartition.sum_card_parts P'
    rw [Finset.sum_congr rfl fun B hB ↦ Finpartition.isPairing_iff.mp hP _ hB,
      Finset.sum_const, smul_eq_mul] at this; omega
  have hk_le_n : k ≤ n := by have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n); omega
  let m : ℕ := n - k
  let α : Fin m ≃o ↥(Uᶜ) :=
    Uᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hU_card])
  let K : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ (α r).1 ∈ S
  have hK_card : K.card = k := by
    have hbij_K : K.card = (S \ U).card := by
      refine Finset.card_bij (fun r _ ↦ (α r).1) (fun r hr ↦ Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp hr).2, Finset.mem_compl.mp (α r).2⟩)
        (fun _ _ _ _ h ↦ α.injective (Subtype.ext h)) fun x hx ↦ ?_
      obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hx
      have hαq : (α (α.symm ⟨x, Finset.mem_compl.mpr hxU⟩)).1 = x :=
        congrArg Subtype.val (α.apply_symm_apply _)
      exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαq.symm ▸ hxS⟩, hαq⟩
    rw [hbij_K, Finset.card_sdiff_of_subset hU_sub_S, hS_card, hU_card]; omega
  have hd : m + K.card = n := by omega
  have hmin_U (B : Finset (Fin n)) (hB : B ∈ P'.parts) :
      pairMin B (Finpartition.isPairing_iff.mp hP _ hB) ∈ U :=
    Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨B, hB⟩)
  have hmax_of_notMem {x : Fin n} (hxS : x ∈ S) (hxnU : x ∉ U) :
      ∃ B, ∃ hB : B ∈ P'.parts, x = pairMax B (Finpartition.isPairing_iff.mp hP _ hB) ∧
        x.1 = (pairMin B (Finpartition.isPairing_iff.mp hP _ hB)).1 + 1 := by
    obtain ⟨B, hB, hxB⟩ := P'.exists_mem hxS
    let hb := Finpartition.isPairing_iff.mp hP _ hB; rw [pair_eq_pairMin_pairMax hb] at hxB
    exact (Finset.mem_insert.mp hxB).elim (fun h ↦ absurd (h ▸ hmin_U B hB) hxnU) fun h ↦
      ⟨B, hB, Finset.mem_singleton.mp h, (Finset.mem_singleton.mp h) ▸ hadj.2 B hB _
        (pairMin_mem hb) _ (pairMax_mem hb) (pairMin_lt_pairMax hb)⟩
  have hα_eq (r : Fin m) : (α r).1 = posUpper K hd r := by
    apply Fin.ext
    have htot : (Finset.Iic (α r).1).card = (α r).1.1 + 1 := Fin.card_Iic (α r).1
    have hpart := @Finset.card_filter_add_card_filter_not _ (Finset.Iic (α r).1) (· ∈ Uᶜ) _ _
    have hc1 : ((Finset.Iic (α r).1).filter (· ∈ Uᶜ)).card = r.1 + 1 := by
      rw [← Fin.card_Iic r]
      refine (Finset.card_bij (fun q _ ↦ (α q).1)
        (fun q hq ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr (α.monotone (Finset.mem_Iic.mp hq)), (α q).2⟩)
        (fun _ _ _ _ h ↦ α.injective (Subtype.ext h)) fun x hx ↦ ?_).symm
      obtain ⟨hx_le, hx_uc⟩ := Finset.mem_filter.mp hx
      have hαq : α (α.symm ⟨x, hx_uc⟩) = ⟨x, hx_uc⟩ := α.apply_symm_apply _
      exact ⟨_, Finset.mem_Iic.mpr (α.le_iff_le.mp
        (by change (α _).1 ≤ (α r).1; rw [hαq]; exact Finset.mem_Iic.mp hx_le)),
        congrArg Subtype.val hαq⟩
    have hc2 : ((Finset.Iic (α r).1).filter (fun x ↦ x ∉ Uᶜ)).card = leCard K r := by
      dsimp only [leCard]
      have hq_pos (q : Fin m) (hqK : q ∈ K) : 0 < (α q).1.1 := by
        obtain ⟨_, _, hq_max, _⟩ :=
          hmax_of_notMem (Finset.mem_filter.mp hqK).2 (Finset.mem_compl.mp (α q).2)
        have hq_val := congrArg Fin.val hq_max; omega
      refine (Finset.card_bij (fun q _ ↦ (⟨(α q).1.1 - 1, by have := (α q).1.2; omega⟩ : Fin n))
        (fun q hq ↦ by
          obtain ⟨hqK, hqr⟩ := Finset.mem_filter.mp hq
          obtain ⟨B, hB, hq_max, _⟩ :=
            hmax_of_notMem (Finset.mem_filter.mp hqK).2 (Finset.mem_compl.mp (α q).2)
          let hb := Finpartition.isPairing_iff.mp hP _ hB
          rw [show (⟨(α q).1.1 - 1, by have := (α q).1.2; omega⟩ : Fin n) = pairMin B hb from
            Fin.ext (by dsimp; omega)]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Iic.mpr ((pairMin_lt_pairMax hb).le.trans (hq_max ▸ α.monotone hqr)),
              fun hc ↦ Finset.mem_compl.mp hc (hmin_U B hB)⟩)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ α.injective (Subtype.ext (Fin.ext (by
          have := hq_pos q₁ (Finset.mem_filter.mp hq₁).1
          have := hq_pos q₂ (Finset.mem_filter.mp hq₂).1
          have hv : (α q₁).1.1 - 1 = (α q₂).1.1 - 1 := congrArg Fin.val heq; omega))))
        fun u hu ↦ ?_).symm
      obtain ⟨hu_le, hunUc⟩ := Finset.mem_filter.mp hu
      have huU : u ∈ U := by simpa using hunUc
      dsimp only [U] at huU; rw [pairingLowerSet_def] at huU
      obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp huU
      let hb := Finpartition.isPairing_iff.mp hP _ hB; let v := pairMax B hb
      have hadj_B : v.1 = (pairMin B hb).1 + 1 :=
        hadj.2 B hB _ (pairMin_mem hb) _ (pairMax_mem hb) (pairMin_lt_pairMax hb)
      have hv_le : v ≤ (α r).1 := by
        have hlt_r : pairMin B hb < (α r).1 := lt_of_le_of_ne (Finset.mem_Iic.mp hu_le)
          fun h ↦ Finset.mem_compl.mp (α r).2 (h ▸ hmin_U B hB)
        rw [Fin.le_def, hadj_B]; have : (pairMin B hb).1 < (α r).1.1 := hlt_r; omega
      have hαq : α (α.symm ⟨v, Finset.mem_compl.mpr
          (pairMax_notMem_pairingLowerSet S P' hP ⟨B, hB⟩)⟩) = _ := α.apply_symm_apply _
      refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [congrArg Subtype.val hαq]; exact P'.le hB (pairMax_mem hb)⟩,
          α.le_iff_le.mp (by change (α _).1 ≤ (α r).1; rwa [hαq])⟩, Fin.ext (by
        change (α _).1.1 - 1 = (pairMin B hb).1; rw [congrArg Subtype.val hαq, hadj_B]; omega)⟩
    dsimp only [posUpper]; omega
  have hparts_eq : (wordPairing K hd).parts = P'.parts := by
    refine Finset.eq_of_subset_of_card_le (fun B hB ↦ ?_)
      (by rw [card_parts_wordPairing K hd, hK_card])
    change B ∈ K.attach.image _ at hB; obtain ⟨⟨r, hr⟩, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨B', hB', hmax_eq, _⟩ :=
      hmax_of_notMem (Finset.mem_filter.mp hr).2 (Finset.mem_compl.mp (α r).2)
    let hb' := Finpartition.isPairing_iff.mp hP _ hB'
    have hmin_eq : pairMin B' hb' = posLower K hd r hr := Fin.ext (by
      have hstep : (posUpper K hd r).1 = (posLower K hd r hr).1 + 1 := by
        dsimp only [posUpper, posLower]; rw [leCard_eq_ltCard_add_one hr]; omega
      have hαr : (α r).1.1 = (posUpper K hd r).1 := congrArg Fin.val (hα_eq r); omega)
    rwa [show ({posLower K hd r hr, posUpper K hd r} : Finset (Fin n)) = B' from
      (pair_eq_pairMin_pairMax hb').symm ▸ hmin_eq ▸ hmax_eq ▸ hα_eq r ▸ rfl]
  exact ⟨m, K, hd, by rw [← (wordPairing K hd).sup_parts, hparts_eq, P'.sup_parts], hparts_eq⟩

/-- **Combinatorial Adjacent-Contraction Matching Theorem**: for every order `n : ℕ` and `t : ℝ`,
the sum of adjacent Wick pairing contractions `adjacentContractionSum C V g n t` equals
`averagedDysonHomogeneousTerm C V g n t`. -/
theorem adjacentContractionSum_eq_averagedDysonHomogeneousTerm {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] (C V : ℝ → B) (g : ℝ) (n : ℕ) (t : ℝ) :
    adjacentContractionSum C V g n t = averagedDysonHomogeneousTerm C V g n t := by
  rw [adjacentContractionSum_apply, averagedDysonHomogeneousTerm_apply,
    Finset.sum_sigma' (Finset.univ : Finset (Finset (Fin n))), ← Finset.sum_filter,
    Finset.sum_sigma' (Finset.range (n + 1))]
  symm
  refine Finset.sum_bij (fun q hq ↦
      let hd : q.1 + q.2.card = n := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
      ⟨wordNoiseSet q.2 hd, ⟨wordPairing q.2 hd,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isAdjacentPairing_wordPairing q.2 hd).1⟩⟩⟩)
    (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_attach _ _⟩, isAdjacentPairing_wordPairing q.2 _⟩)
    (fun ⟨m₁, K₁⟩ hq₁ ⟨m₂, K₂⟩ hq₂ heq ↦ ?_) (fun ⟨S, ⟨P', _⟩⟩ hp ↦ ?_) (fun ⟨m, K⟩ hq ↦ ?_)
  · have hd₁ : m₁ + K₁.card = n := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₁).2).2
    have hd₂ : m₂ + K₂.card = n := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₂).2).2
    have hS_eq : wordNoiseSet K₁ hd₁ = wordNoiseSet K₂ hd₂ := congrArg Sigma.fst heq
    have hparts_eq : (wordPairing K₁ hd₁).parts = (wordPairing K₂ hd₂).parts :=
      congrArg (fun p : Σ S : Finset (Fin n),
        {P' : Finpartition S // P' ∈ Finset.univ.filter (·.IsPairing)} ↦ p.2.1.parts) heq
    have hm_eq : m₁ = m₂ := by
      have := (card_parts_wordPairing K₁ hd₁).symm.trans
        (hparts_eq ▸ card_parts_wordPairing K₂ hd₂); omega
    subst hm_eq
    have hU_mem (m' : ℕ) (K : Finset (Fin m')) (hd : m' + K.card = n) (x : Fin n) :
        x ∈ wordLowerSet K hd ↔ ∃ B ∈ (wordPairing K hd).parts, x ∈ B ∧ ∀ y ∈ B, x ≤ y := by
      rw [← pairingLowerSet_wordPairing K hd, pairingLowerSet_def]
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨B, hB, hmin⟩ ↦ hmin ▸ ⟨B, hB, pairMin_mem _, fun y hy ↦ Finset.min'_le B y hy⟩,
        fun ⟨B, hB, hxB, hmin⟩ ↦ ⟨B, hB, le_antisymm (Finset.min'_le B x hxB)
          (hmin _ (pairMin_mem _))⟩⟩
    have hU_eq : wordLowerSet K₁ hd₁ = wordLowerSet K₂ hd₂ := by
      ext x; rw [hU_mem, hU_mem, hparts_eq]
    let e₂ : Fin m₁ ≃o {j : Fin n // j ∉ wordLowerSet K₁ hd₁} :=
      { toEquiv := (wordUpperOrderIso K₂ hd₂).toEquiv.trans
          (Equiv.subtypeEquivRight fun j ↦ by rw [hU_eq])
        map_rel_iff' := fun {a b} ↦ (wordUpperOrderIso K₂ hd₂).map_rel_iff' }
    have hK_eq : K₁ = K₂ := by
      ext r
      have hpos : posUpper K₁ hd₁ r = posUpper K₂ hd₂ r := congrArg Subtype.val
        (DFunLike.congr_fun (Subsingleton.elim (wordUpperOrderIso K₁ hd₁) e₂) r)
      rw [← posUpper_mem_wordNoiseSet_iff K₁ hd₁ r, hpos, hS_eq,
        posUpper_mem_wordNoiseSet_iff K₂ hd₂ r]
    subst hK_eq; rfl
  · obtain ⟨m, K, hd, hS_eq, hparts_eq⟩ :=
      exists_word_of_isAdjacentPairing S P' (Finset.mem_filter.mp hp).2
    refine ⟨⟨m, K⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, sigma_finpartition_ext
        (q := fun S ↦ Finset.univ.filter fun P' : Finpartition S ↦ P'.IsPairing) hS_eq hparts_eq⟩
    dsimp only; have := (Finset.card_le_univ K).trans_eq (Fintype.card_fin m); omega
  · let hd : m + K.card = n := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
    let e_sub : {j : Fin n // j ∉ wordLowerSet K hd} ≃o
        {j : Fin n // j ∉ pairingLowerSet (wordNoiseSet K hd) (wordPairing K hd)
          (isAdjacentPairing_wordPairing K hd).1} :=
      { toEquiv := Equiv.subtypeEquivRight fun j ↦ by rw [pairingLowerSet_wordPairing K hd]
        map_rel_iff' := Iff.rfl }
    rw [← (MeasureTheory.volume_preserving_arrowCongr' e_sub.toEquiv (MeasurableEquiv.refl ℝ)
        (MeasurePreserving.id volume)).setIntegral_preimage_emb
        (MeasurableEquiv.arrowCongr' e_sub.toEquiv (MeasurableEquiv.refl ℝ)).measurableEmbedding
        _ _, preimage_simplex_arrowCongr' e_sub t]
    exact (wordContraction_integral_eq C V g K hd t).symm

/-! #### Re-Summation of `averagedDysonHomogeneousTerm` and Dyson Term White-Noise Limit -/

private lemma exists_bound_compact_norm {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (t : ℝ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ u ∈ Icc 0 t, ‖f u‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image (continuous_norm.comp hf)).isBounded.exists_norm_le
  refine ⟨max M₀ 0 + 1, by linarith [le_max_right M₀ 0], fun u hu ↦ ?_⟩
  have h := hM₀ ‖f u‖ ⟨u, hu, rfl⟩
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h; linarith [le_max_left M₀ 0]

/-- Expansion of `dysonTermLeft (averagedEvolutionOp C V g) m t` into `2^m` operator-word
integrals over `Ω_m(t)`. -/
theorem dysonTermLeft_averagedEvolutionOp_eq_sum {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) (g : ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    dysonTermLeft (averagedEvolutionOp C V g) m t =
      ∑ K : Finset (Fin m), ∫ z in orderedTimeSimplex m t,
        opClusterWord C (fun u ↦ (g ^ 2 / 2) • (V u * V u)) m K z := by
  let W : ℝ → B := fun u ↦ (g ^ 2 / 2) • (V u * V u)
  have hW : Continuous W := continuous_const.smul (hV.mul hV)
  rw [dysonTermLeft_eq_setIntegral_orderedTimeSimplex
    (continuous_averagedEvolutionOp hC hV g) m ht]
  simp_rw [show ∀ z : Fin m → ℝ, timeOrderedProduct (averagedEvolutionOp C V g) m z =
      ∑ K : Finset (Fin m), opClusterWord C W m K z from fun z ↦ by
    rw [show averagedEvolutionOp C V g = multiplicativeNoiseOp C W (fun _ ↦ 1) from
      funext fun u ↦ by simp [W, averagedEvolutionOp_apply, multiplicativeNoiseOp_apply],
      timeOrderedProduct_multiplicativeNoiseOp_eq_sum]; simp]
  exact integral_finsetSum _ fun K _ ↦
    (continuous_opClusterWord hC hW m K).continuousOn.integrableOn_compact
      (isCompact_orderedTimeSimplex m t)

/-- **Norm-Convergent Re-Summation of Homogeneous White-Noise Limit Terms**: for continuous
`C, V : ℝ → B` and `0 ≤ t`, the homogeneous degree-`n` white-noise limit terms
`averagedDysonHomogeneousTerm C V g n t` sum unconditionally in norm to the effective time-ordered
propagator `TauCeti.dysonSeriesLeft (averagedEvolutionOp C V g) t`. -/
theorem hasSum_averagedDysonHomogeneousTerm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) (g : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    HasSum (fun n ↦ averagedDysonHomogeneousTerm C V g n t)
      (TauCeti.dysonSeriesLeft (averagedEvolutionOp C V g) t) := by
  classical
  let W : ℝ → B := fun u ↦ (g ^ 2 / 2) • (V u * V u)
  have hW : Continuous W := continuous_const.smul (hV.mul hV)
  let wordInt : (Σ m : ℕ, Finset (Fin m)) → B :=
    fun p ↦ ∫ z in orderedTimeSimplex p.1 t, opClusterWord C W p.1 p.2 z
  obtain ⟨MC, _, hC_bd⟩ := exists_bound_compact_norm hC t
  obtain ⟨MW, _, hW_bd⟩ := exists_bound_compact_norm hW t
  let c1 : ℝ := max ‖(1 : B)‖ 1; let M : ℝ := max MC MW
  have hsum_wordInt : Summable wordInt := Summable.of_norm ((summable_sigma_of_nonneg fun _ ↦
      norm_nonneg _).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [tsum_fintype]
        calc ∑ K : Finset (Fin m), ‖wordInt ⟨m, K⟩‖
            ≤ ∑ _K : Finset (Fin m), (c1 * M ^ m * t ^ m / (m ! : ℝ)) :=
              Finset.sum_le_sum fun K _ ↦ by
                dsimp only [wordInt]
                rw [setIntegral_orderedTimeSimplex_eq_simplexIteratedIntegral m ht
                  (continuous_opClusterWord hC hW m K)]
                exact norm_simplexIteratedIntegral_le m ht (continuous_opClusterWord hC hW m K)
                  fun z hz ↦ norm_opClusterWord_le_const (by linarith) (by linarith) m K z
                    (fun i ↦ hC_bd (z i) (hz.1 i)) (fun i ↦ hW_bd (z i) (hz.1 i))
          _ = c1 * ((2 * M * t) ^ m / (m ! : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring)
      ((Real.summable_pow_div_factorial (2 * M * t)).mul_left c1)⟩)
  have hhasSum_sigma := HasSum.sigma_of_hasSum (by
    simpa [← dysonTermLeft_eq_setIntegral_orderedTimeSimplex
      (continuous_averagedEvolutionOp hC hV g) _ ht] using
      hasSum_dysonSeriesLeft_orderedTimeSimplex (continuous_averagedEvolutionOp hC hV g) ht)
    (fun m ↦ by
      rw [dysonTermLeft_averagedEvolutionOp_eq_sum hC hV g m ht]; exact hasSum_fintype _)
    hsum_wordInt
  let DegFiber (n : ℕ) : Finset (Σ m : ℕ, Finset (Fin m)) :=
    (Finset.range (n + 1)).sigma fun m ↦
      Finset.univ.filter (fun K : Finset (Fin m) ↦ m + K.card = n)
  let e_deg : (Σ n : ℕ, DegFiber n) ≃ (Σ m : ℕ, Finset (Fin m)) :=
    { toFun x := x.2.1
      invFun p := ⟨p.1 + p.2.card, ⟨p, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
      left_inv := fun ⟨n, ⟨⟨m, K⟩, hq⟩⟩ ↦ by
        have hd : m + K.card = n := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
        subst hd; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ((Equiv.hasSum_iff e_deg).mpr hhasSum_sigma).sigma fun n ↦ ?_
  rw [show averagedDysonHomogeneousTerm C V g n t = ∑ q ∈ (DegFiber n).attach, wordInt q.1 from by
    rw [Finset.sum_attach (DegFiber n), averagedDysonHomogeneousTerm_apply]
    exact (Finset.sum_sigma (Finset.range (n + 1)) _ wordInt).symm]
  exact hasSum_fintype _

/-- **All-Order Picard–Dyson Term White-Noise Limit**: for every Dyson order `n : ℕ`, `0 ≤ t`,
continuous `C, V : ℝ → B`, symmetric kernel `ρ`, and regularized white-noise family `ξ`, the
ensemble-averaged `n`-th order Picard–Dyson term converges as `ε → 0⁺` to
`averagedDysonHomogeneousTerm C V g n t`. -/
theorem tendsto_integral_dysonTermLeft_multiplicativeNoiseOp {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) {g : ℝ} {ξ : ℝ → ℝ → Ω → ℝ}
    (hξ : IsRegularizedWhiteNoise P ρ g ξ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ε ↦ ∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ ε · ω)) n t ∂P)
      (𝓝[>] 0) (𝓝 (averagedDysonHomogeneousTerm C V g n t)) := by
  have hev : (fun ε ↦ ∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ ε · ω)) n t ∂P) =ᶠ[𝓝[>] 0]
      fun ε ↦ ∑ S : Finset (Fin n), ∫ s in orderedTimeSimplex n t,
        wickPairingWeight (fun u v ↦ g ^ 2 * rescaledKernel ρ ε (u - v)) S s •
          opClusterWord C V n S s := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [integral_dysonTermLeft_multiplicativeNoiseOp_eq_sum hC hV (hξ.isGaussianProcess hε)
      (hξ.integral_eq_zero hε) (hξ.continuous_sample hε) (hξ.measurable_uncurry hε)
      (hξ.continuous_cov hε) n ht]
    refine Finset.sum_congr rfl fun S _ ↦
      setIntegral_congr_fun (measurableSet_orderedTimeSimplex n t) fun s hs ↦ ?_
    congr 1; rw [wickPairingWeight_def, wickPairingWeight_def]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦
      pairBlockWeight_congr fun u _ v _ _ ↦ hξ.covariance_eq_nonneg hε (hs.1 u).1 (hs.1 v).1
  rw [tendsto_congr' hev, ← adjacentContractionSum_eq_averagedDysonHomogeneousTerm C V g n t,
    adjacentContractionSum_apply]
  exact tendsto_finsetSum _ fun S _ ↦
    tendsto_wickPairingWeight_setIntegral hρ n S t g (continuous_opClusterWord hC hV n S)

/-- Unconditional specialization of `tendsto_integral_dysonTermLeft_multiplicativeNoiseOp` to the
stationary Ornstein–Uhlenbeck white-noise family `stationaryOUWhiteNoise g`. -/
theorem tendsto_integral_dysonTermLeft_stationaryOU {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V)
    (g : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ε ↦ ∫ ω, dysonTermLeft
        (multiplicativeNoiseOp C V (stationaryOUWhiteNoise g ε · ω)) n t
        ∂(stationaryOU2DMeasure 1 1 1 1)) (𝓝[>] 0) (𝓝 (averagedDysonHomogeneousTerm C V g n t)) :=
  tendsto_integral_dysonTermLeft_multiplicativeNoiseOp hC hV
    isSymmetricCorrelationKernel_ouBaseKernel (isRegularizedWhiteNoise_stationaryOU g) n ht

/-- Explicit first-order white-noise limit matching `∫_0^t C(s) ds`. -/
theorem tendsto_integral_dysonTermLeft_first {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) {g : ℝ} {ξ : ℝ → ℝ → Ω → ℝ}
    (hξ : IsRegularizedWhiteNoise P ρ g ξ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ε ↦ ∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ ε · ω)) 1 t ∂P)
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, C s)) :=
  averagedDysonHomogeneousTerm_one hC V g ht ▸
    tendsto_integral_dysonTermLeft_multiplicativeNoiseOp hC hV hρ hξ 1 ht

/-- Explicit second-order white-noise limit matching
`∫_{Ω_2(t)} C(s_1) C(s_0) ds + ∫_0^t (g^2 / 2) • V(s)^2 ds`. -/
theorem tendsto_integral_dysonTermLeft_second {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) {g : ℝ} {ξ : ℝ → ℝ → Ω → ℝ}
    (hξ : IsRegularizedWhiteNoise P ρ g ξ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ε ↦ ∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ ε · ω)) 2 t ∂P)
      (𝓝[>] 0) (𝓝 ((∫ s in orderedTimeSimplex 2 t, C (s 1) * C (s 0)) +
        ∫ s in (0 : ℝ)..t, (g ^ 2 / 2) • (V s * V s))) :=
  averagedDysonHomogeneousTerm_two hC hV ht g ▸
    tendsto_integral_dysonTermLeft_multiplicativeNoiseOp hC hV hρ hξ 2 ht

/-- Explicit third-order white-noise limit matching the deterministic `C^3` term and the
two adjacent contractions `C * V^2` and `V^2 * C` on `Ω_2(t)`. -/
theorem tendsto_integral_dysonTermLeft_third {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) {g : ℝ} {ξ : ℝ → ℝ → Ω → ℝ}
    (hξ : IsRegularizedWhiteNoise P ρ g ξ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ε ↦ ∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ ε · ω)) 3 t ∂P)
      (𝓝[>] 0) (𝓝 ((∫ s in orderedTimeSimplex 3 t, C (s 2) * C (s 1) * C (s 0)) +
        (g ^ 2 / 2) • (∫ s in orderedTimeSimplex 2 t, C (s 1) * (V (s 0) * V (s 0))) +
        (g ^ 2 / 2) • ∫ s in orderedTimeSimplex 2 t, (V (s 1) * V (s 1)) * C (s 0))) :=
  averagedDysonHomogeneousTerm_three C V g t ▸
    tendsto_integral_dysonTermLeft_multiplicativeNoiseOp hC hV hρ hξ 3 ht

end DysonTermWhiteNoiseLimit

/-! ### 2. Full Summed Picard–Dyson Propagator White-Noise Limit -/

section DysonPropagatorWhiteNoiseLimit

private lemma dysonTermLeft_real_eq_pow_div_factorial {a : ℝ → ℝ} (ha : Continuous a) :
    ∀ (n : ℕ) (t : ℝ), dysonTermLeft a n t = (∫ u in (0 : ℝ)..t, a u) ^ n / (n ! : ℝ)
  | 0, _ => by simp
  | n + 1, t => by
    rw [dysonTermLeft_succ ha n t]
    have hfun : (fun u ↦ a u * dysonTermLeft a n u) =
        fun u ↦ a u * ((∫ r in (0 : ℝ)..u, a r) ^ n / (n ! : ℝ)) :=
      funext fun u ↦ by rw [dysonTermLeft_real_eq_pow_div_factorial ha n u]
    have hint : IntervalIntegrable (fun u ↦ a u * ((∫ r in (0 : ℝ)..u, a r) ^ n / (n ! : ℝ)))
        volume 0 t := by
      rw [← hfun]
      exact (ha.mul (MulOpposite.continuous_unop.comp (TauCeti.continuous_dysonTerm
        (MulOpposite.continuous_op.comp ha) n))).intervalIntegrable 0 t
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ by
      convert (((ha.integral_hasStrictDerivAt 0 r).hasDerivAt.pow (n + 1)).div_const
        ((n + 1)! : ℝ)) using 1
      rw [Nat.factorial_succ]; push_cast; field_simp) hint]
    simp

private lemma opClusterWord_const_one : ∀ (n : ℕ) (S : Finset (Fin n)) (s : Fin n → ℝ),
    opClusterWord (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) n S s = 1
  | 0, _, _ => rfl
  | n + 1, S, s => by
    rw [opClusterWord_succ, opClusterWord_const_one n _ (Fin.init s)]; split_ifs <;> simp

private lemma cube_f2_integral_le {ρ : ℝ → ℝ} (hρ : IsSymmetricCorrelationKernel ρ)
    {t : ℝ} (ht : 0 ≤ t) (g : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ q : ℝ × ℝ, ((Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) q.1 *
        ((Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) q.2 * (g ^ 2 * rescaledKernel ρ ε (q.1 - q.2))))
      ∂(volume.prod volume)) ≤ g ^ 2 * t := by
  let f2 : ℝ × ℝ → ℝ := fun q ↦ (Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) q.1 *
    ((Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) q.2 * (g ^ 2 * rescaledKernel ρ ε (q.1 - q.2)))
  let f2_dom : ℝ × ℝ → ℝ := fun q ↦
    (Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) q.1 * (g ^ 2 * rescaledKernel ρ ε (q.1 - q.2))
  have hf2_nn (q : ℝ × ℝ) : 0 ≤ f2 q :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (mul_nonneg (sq_nonneg g) (hρ.rescaled_nonneg hε _)))
  have hf2_le (q : ℝ × ℝ) : f2 q ≤ f2_dom q := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (mul_nonneg (sq_nonneg g) (hρ.rescaled_nonneg hε _))
      (by by_cases hq2 : q.2 ∈ Icc 0 t <;> simp [hq2]))
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  let sh : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun q := (q.1, q.1 - q.2), invFun q := (q.1, q.1 - q.2),
      left_inv q := by ext <;> simp, right_inv q := by ext <;> simp,
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hsh_mp : MeasurePreserving sh (volume.prod volume) (volume.prod volume) := by
    refine ⟨sh.measurable, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
    rw [Measure.map_apply sh.measurable (hA.prod hB),
      Measure.prod_apply (sh.measurable (hA.prod hB))]
    have hslice (x : ℝ) :
        volume ((fun y ↦ sh (x, y)) ⁻¹' (A ×ˢ B)) = A.indicator (fun _ ↦ volume B) x := by
      by_cases hx : x ∈ A
      · rw [show (fun y ↦ sh (x, y)) ⁻¹' (A ×ˢ B) = (fun y : ℝ ↦ x - y) ⁻¹' B by
            ext; simp [sh, hx], Set.indicator_of_mem hx,
          (Measure.measurePreserving_sub_left volume x).measure_preimage hB.nullMeasurableSet]
      · simp [show (fun y ↦ sh (x, y)) ⁻¹' (A ×ˢ B) = ∅ by ext; simp [sh, hx], hx]
    change (∫⁻ x, volume ((fun y ↦ sh (x, y)) ⁻¹' (A ×ˢ B)) ∂volume) = _
    simp_rw [hslice, lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ,
      mul_comm]
  have hf2_aem : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ rescaledKernel ρ ε (q.1 - q.2))
      (volume.prod volume) :=
    ((hρ.integrable_rescaled hε).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
      hsh_mp.quasiMeasurePreserving
  have hind (p : ℝ × ℝ → ℝ) (hp : Measurable p) : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ (Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) (p q)) (volume.prod volume) :=
    ((measurable_const.indicator measurableSet_Icc).comp hp).aestronglyMeasurable
  have hf2_dom_eq (u v : ℝ) : f2_dom (u, v) =
      ((Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) u * g ^ 2) * rescaledKernel ρ ε (u - v) := by
    dsimp [f2_dom]; ring
  have hf2_dom_int (u : ℝ) :
      (∫ v, f2_dom (u, v)) = g ^ 2 * (Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) u := by
    simp_rw [hf2_dom_eq u, integral_const_mul,
      integral_sub_left_eq_self (fun v ↦ rescaledKernel ρ ε v) volume u,
      hρ.integral_rescaled hε]; ring
  have hint_dom : Integrable f2_dom (volume.prod volume) := by
    refine (integrable_prod_iff (f := f2_dom) ((hind _ measurable_fst).mul
      (aestronglyMeasurable_const.mul hf2_aem))).mpr ⟨ae_of_all _ fun u ↦ by
        rw [funext (hf2_dom_eq u)]
        exact ((hρ.integrable_rescaled hε).comp_sub_left u).const_mul _, ?_⟩
    simp_rw [show ∀ u, (∫ v, ‖f2_dom (u, v)‖) = g ^ 2 * (Icc 0 t).indicator (fun _ ↦ 1) u from
      fun u ↦ by
        rw [← hf2_dom_int u]
        exact integral_congr_ae (ae_of_all _ fun v ↦ Real.norm_of_nonneg (mul_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (mul_nonneg (sq_nonneg g) (hρ.rescaled_nonneg hε _))))]
    exact ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))).const_mul (g ^ 2)
  have hf2_int : Integrable f2 (volume.prod volume) := hint_dom.mono'
    ((hind _ measurable_fst).mul ((hind _ measurable_snd).mul
      (aestronglyMeasurable_const.mul hf2_aem)))
    (ae_of_all _ fun q ↦ by rw [Real.norm_of_nonneg (hf2_nn q)]; exact hf2_le q)
  refine (integral_mono hf2_int hint_dom hf2_le).trans_eq ?_
  rw [integral_prod f2_dom hint_dom]; simp_rw [hf2_dom_int]
  rw [integral_const_mul, MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le ht, sub_zero, smul_eq_mul, mul_one]

private lemma setIntegral_cube_pairing_le {ρ : ℝ → ℝ} (hρ : IsSymmetricCorrelationKernel ρ)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (g : ℝ) {ε : ℝ} (hε : 0 < ε) {R : ℝ → ℝ → ℝ}
    (hRsym : ∀ u v, R u v = R v u)
    (hR_eq : ∀ {u v : ℝ}, u ∈ Icc 0 t → v ∈ Icc 0 t → R u v = g ^ 2 * rescaledKernel ρ ε (u - v))
    (P' : Finpartition (Finset.univ : Finset (Fin (2 * k)))) (hP : P'.IsPairing) :
    (∫ s in Set.pi Set.univ (fun _ : Fin (2 * k) ↦ Icc 0 t),
      ∏ B ∈ P'.parts, pairBlockWeight (fun i j ↦ R (s i) (s j)) B) ≤ (g ^ 2 * t) ^ k := by
  classical
  have hk_parts : P'.parts.card = k := by
    have := Finpartition.sum_card_parts P'
    rw [Finset.sum_congr rfl fun B hB ↦ Finpartition.isPairing_iff.mp hP _ hB, Finset.sum_const,
      smul_eq_mul, Finset.card_univ, Fintype.card_fin] at this; omega
  let eIdx : P'.parts ⊕ P'.parts ≃ Fin (2 * k) := Equiv.ofBijective
    (Sum.elim (fun B ↦ pairMin B.1 (Finpartition.isPairing_iff.mp hP _ B.2))
      (fun B ↦ pairMax B.1 (Finpartition.isPairing_iff.mp hP _ B.2)))
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun x ↦ by
      obtain ⟨B, hB, hxB⟩ := P'.exists_mem (Finset.mem_univ x)
      rw [pair_eq_pairMin_pairMax (Finpartition.isPairing_iff.mp hP _ hB)] at hxB
      exact (Finset.mem_insert.mp hxB).elim (fun h1 ↦ ⟨.inl ⟨B, hB⟩, h1.symm⟩)
        fun hx' ↦ ⟨.inr ⟨B, hB⟩, (Finset.mem_singleton.mp hx').symm⟩,
      by rw [Fintype.card_sum, Fintype.card_coe, hk_parts, Fintype.card_fin, two_mul]⟩)
  let Θ : (P'.parts → ℝ × ℝ) ≃ᵐ (Fin (2 * k) → ℝ) :=
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ P'.parts).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : P'.parts ⊕ P'.parts ↦ ℝ)).symm.trans
        (MeasurableEquiv.arrowCongr' eIdx (MeasurableEquiv.refl ℝ)))
  have hΘ_min (p : P'.parts → ℝ × ℝ) (B : P'.parts) : Θ p (eIdx (.inl B)) = (p B).1 := by
    change (MeasurableEquiv.sumPiEquivProdPi (fun _ : P'.parts ⊕ P'.parts ↦ ℝ)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ P'.parts p) (eIdx.symm (eIdx (.inl B))) = _
    rw [eIdx.symm_apply_apply]; rfl
  have hΘ_max (p : P'.parts → ℝ × ℝ) (B : P'.parts) : Θ p (eIdx (.inr B)) = (p B).2 := by
    change (MeasurableEquiv.sumPiEquivProdPi (fun _ : P'.parts ⊕ P'.parts ↦ ℝ)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ P'.parts p) (eIdx.symm (eIdx (.inr B))) = _
    rw [eIdx.symm_apply_apply]; rfl
  let f2 : ℝ × ℝ → ℝ := fun q ↦ (Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) q.1 *
    ((Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) q.2 * (g ^ 2 * rescaledKernel ρ ε (q.1 - q.2)))
  have hf_comp (p : P'.parts → ℝ × ℝ) :
      (Set.pi Set.univ (fun _ : Fin (2 * k) ↦ Icc 0 t)).indicator
        (fun s ↦ ∏ B ∈ P'.parts, pairBlockWeight (fun i j ↦ R (s i) (s j)) B) (Θ p) =
        ∏ B : P'.parts, f2 (p B) := by
    by_cases hp_mem : Θ p ∈ Set.pi Set.univ (fun _ : Fin (2 * k) ↦ Icc 0 t)
    · rw [Set.indicator_of_mem hp_mem, ← Finset.prod_coe_sort P'.parts]
      refine Finset.prod_congr rfl fun B _ ↦ ?_
      let hb := Finpartition.isPairing_iff.mp hP _ B.2
      have h1 : (p B).1 ∈ Icc 0 t := hΘ_min p B ▸ hp_mem _ trivial
      have h2 : (p B).2 ∈ Icc 0 t := hΘ_max p B ▸ hp_mem _ trivial
      change pairBlockWeight (fun i j ↦ R (Θ p i) (Θ p j)) B.1 = f2 (p B)
      conv_lhs => rw [pair_eq_pairMin_pairMax hb]
      rw [pairBlockWeight_pair (pairMin_lt_pairMax hb).ne (hRsym (Θ p _) (Θ p _))]
      change R (Θ p (eIdx (.inl B))) (Θ p (eIdx (.inr B))) = f2 (p B)
      rw [hΘ_min, hΘ_max, hR_eq h1 h2]; simp [f2, h1, h2]
    · rw [Set.indicator_of_notMem hp_mem]
      obtain ⟨i, hi⟩ : ∃ i : Fin (2 * k), Θ p i ∉ Icc 0 t := by
        by_contra h; exact hp_mem fun i _ ↦ of_not_not fun hi ↦ h ⟨i, hi⟩
      rcases q_eq : eIdx.symm i with B₀ | B₀
      · exact (Finset.prod_eq_zero (Finset.mem_univ B₀) (by
          simp [f2, show (p B₀).1 ∉ Icc 0 t by
            rw [← hΘ_min p B₀, ← q_eq, eIdx.apply_symm_apply]; exact hi])).symm
      · exact (Finset.prod_eq_zero (Finset.mem_univ B₀) (by
          simp [f2, show (p B₀).2 ∉ Icc 0 t by
            rw [← hΘ_max p B₀, ← q_eq, eIdx.apply_symm_apply]; exact hi])).symm
  have hmp_Θ : MeasurePreserving Θ volume volume :=
    (MeasureTheory.volume_preserving_arrowCongr' eIdx (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)).comp
      ((MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
        (fun _ : P'.parts ⊕ P'.parts ↦ ℝ)).comp
        (MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ P'.parts))
  rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
    ← hmp_Θ.integral_comp Θ.measurableEmbedding, funext hf_comp,
    MeasureTheory.integral_fintype_prod_volume_eq_pow f2, Fintype.card_coe, hk_parts]
  refine pow_le_pow_left₀ (integral_nonneg fun q ↦ mul_nonneg
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (mul_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (mul_nonneg (sq_nonneg g)
        (hρ.rescaled_nonneg hε _)))) (cube_f2_integral_le hρ ht g hε) k

private lemma dom_term_bound {M g t : ℝ} (E0 : ℝ)
    (hE0 : E0 = Real.exp (3 * M * t + 9 * M ^ 2 * g ^ 2 * t / 2))
    (hM : 0 ≤ M) (ht : 0 ≤ t) {n r : ℕ} (hr_le : r ≤ n) {m_val : ℝ}
    (hm_bd : ∀ k, r = 2 * k → m_val ≤ ((2 * k - 1)‼ : ℝ) * (g ^ 2 * t) ^ k)
    (hm_zero : Odd r → m_val = 0) :
    M ^ n * (1 / (n ! : ℝ)) * ((n.choose r : ℝ) * t ^ (n - r) * m_val) ≤
      E0 * (1 / 3 : ℝ) ^ n := by
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | hodd
  · have hmom : m_val ≤ ((2 * k - 1)‼ : ℝ) * (g ^ 2 * t) ^ k := hm_bd k (two_mul k).symm
    rw [← two_mul] at hr_le ⊢
    have hn_split : n = (n - 2 * k) + 2 * k := (Nat.sub_add_cancel hr_le).symm
    calc M ^ n * (1 / (n ! : ℝ)) * ((n.choose (2 * k) : ℝ) * t ^ (n - 2 * k) * m_val)
        ≤ M ^ (n - 2 * k) * (M ^ 2) ^ k * (1 / ((n.choose (2 * k) : ℝ) *
            (((2 * k - 1)‼ : ℝ) * 2 ^ k * (k ! : ℝ)) * ((n - 2 * k)! : ℝ))) *
            ((n.choose (2 * k) : ℝ) * t ^ (n - 2 * k) *
              (((2 * k - 1)‼ : ℝ) * (g ^ 2 * t) ^ k)) := by
          rw [← Nat.cast_factorial_two_mul, ← Nat.cast_mul, ← Nat.cast_mul,
            Nat.choose_mul_factorial_mul_factorial hr_le, (show M ^ n = M ^ (n - 2 * k) *
              (M ^ 2) ^ k by conv_lhs => rw [hn_split, pow_add, pow_mul])]; gcongr
      _ = ((3 * M * t) ^ (n - 2 * k) / ((n - 2 * k)! : ℝ)) *
            ((9 * M ^ 2 * g ^ 2 * t / 2) ^ k / (k ! : ℝ)) *
            ((1 / 3 : ℝ) ^ (n - 2 * k) * (1 / 9 : ℝ) ^ k) := by
          simp only [mul_pow, div_pow, one_div, inv_pow, ← pow_mul]
          field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hr_le).ne',
            Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne',
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      _ ≤ E0 * (1 / 3 : ℝ) ^ n := by
          rw [(show (1 / 3 : ℝ) ^ n = (1 / 3 : ℝ) ^ (n - 2 * k) * (1 / 9 : ℝ) ^ k by
            conv_lhs => rw [hn_split, pow_add, pow_mul]; norm_num), hE0, Real.exp_add]
          gcongr
          · exact Real.pow_div_factorial_le_exp (3 * M * t) (by positivity) (n - 2 * k)
          · exact Real.pow_div_factorial_le_exp (9 * M ^ 2 * g ^ 2 * t / 2) (by positivity) k
  · rw [hm_zero hodd, mul_zero, mul_zero, hE0]; positivity

/-- **Full Summed Picard–Dyson Propagator White-Noise Limit** (`MomentClosure.tex`, Eq. (24)
): for `0 ≤ t`, continuous `C, V : ℝ → B`, symmetric
kernel `ρ`, and regularized white-noise family `ξ`, the ensemble-averaged random Picard–Dyson
propagator converges as `ε → 0⁺` to
`TauCeti.dysonSeriesLeft (averagedEvolutionOp C V g) t`. -/
theorem tendsto_integral_dysonSeriesLeft_multiplicativeNoiseOp {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) {g : ℝ} {ξ : ℝ → ℝ → Ω → ℝ}
    (hξ : IsRegularizedWhiteNoise P ρ g ξ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ε ↦ ∫ ω, TauCeti.dysonSeriesLeft (multiplicativeNoiseOp C V (ξ ε · ω)) t ∂P)
      (𝓝[>] 0) (𝓝 (TauCeti.dysonSeriesLeft (averagedEvolutionOp C V g) t)) := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  obtain ⟨MC, _, hC_bd⟩ := exists_bound_compact_norm hC t
  obtain ⟨MV, _, hV_bd⟩ := exists_bound_compact_norm hV t
  let M : ℝ := max MC MV; let c1 : ℝ := max ‖(1 : B)‖ 1
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left MC MV)
  let E0 : ℝ := Real.exp (3 * M * t + 9 * M ^ 2 * g ^ 2 * t / 2)
  rw [tendsto_congr' (show (fun ε ↦ ∫ ω,
        TauCeti.dysonSeriesLeft (multiplicativeNoiseOp C V (ξ ε · ω)) t ∂P) =ᶠ[𝓝[>] 0]
        fun ε ↦ ∑' n, ∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ ε · ω)) n t ∂P from by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact integral_dysonSeriesLeft_multiplicativeNoiseOp_eq_tsum hC hV (hξ.isGaussianProcess hε)
        (hξ.integral_eq_zero hε) (hξ.continuous_sample hε) (hξ.measurable_uncurry hε)
        (hξ.continuous_cov hε) ht),
    ← (hasSum_averagedDysonHomogeneousTerm hC hV g ht).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (2 / 3 : ℝ) < 1)).mul_left (c1 * E0))
    (fun n ↦ tendsto_integral_dysonTermLeft_multiplicativeNoiseOp hC hV hρ hξ n ht) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) n
  let R : ℝ → ℝ → ℝ := fun u v ↦ ∫ ω, ξ ε u ω * ξ ε v ω ∂P
  have hRsym (u v : ℝ) : R u v = R v u := by simp only [R, mul_comm]
  have hR_eq {u v : ℝ} (hu : u ∈ Icc 0 t) (hv : v ∈ Icc 0 t) :
      R u v = g ^ 2 * rescaledKernel ρ ε (u - v) := hξ.covariance_eq_nonneg hε hu.1 hv.1
  have hW_nn (S : Finset (Fin n)) {s : Fin n → ℝ} (hs : s ∈ orderedTimeSimplex n t) :
      0 ≤ wickPairingWeight R S s := by
    rw [wickPairingWeight_def]
    refine Finset.sum_nonneg fun P' hP' ↦ Finset.prod_nonneg fun B hB ↦ ?_
    let hb := Finpartition.isPairing_iff.mp (Finset.mem_filter.mp hP').2 _ hB
    rw [pair_eq_pairMin_pairMax hb, pairBlockWeight_pair (pairMin_lt_pairMax hb).ne
      (hRsym (s _) (s _)), hR_eq (hs.1 _) (hs.1 _)]
    exact mul_nonneg (sq_nonneg g) (hρ.rescaled_nonneg hε _)
  have hscalar : ∑ S : Finset (Fin n), (∫ s in orderedTimeSimplex n t, wickPairingWeight R S s) =
      (1 / (n ! : ℝ)) * ∫ ω, ((∫ u in Icc 0 t, ξ ε u ω) + t) ^ n ∂P := by
    have h1 := integral_dysonTermLeft_multiplicativeNoiseOp_eq_sum
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)) (hξ.isGaussianProcess hε)
      (hξ.integral_eq_zero hε) (hξ.continuous_sample hε) (hξ.measurable_uncurry hε)
      (hξ.continuous_cov hε) n ht
    simp_rw [opClusterWord_const_one, smul_eq_mul, mul_one] at h1; rw [← h1]
    simp_rw [show ∀ ω, dysonTermLeft (multiplicativeNoiseOp (fun _ ↦ (1 : ℝ))
        (fun _ ↦ (1 : ℝ)) (ξ ε · ω)) n t =
        (1 / (n ! : ℝ)) * ((∫ u in Icc 0 t, ξ ε u ω) + t) ^ n from fun ω ↦ by
      rw [dysonTermLeft_real_eq_pow_div_factorial (continuous_multiplicativeNoiseOp
          continuous_const continuous_const (hξ.continuous_sample hε ω)) n t,
        show multiplicativeNoiseOp (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (ξ ε · ω) =
          fun u ↦ 1 + ξ ε u ω from funext fun u ↦ by simp [multiplicativeNoiseOp_apply],
        intervalIntegral.integral_add intervalIntegrable_const
          ((hξ.continuous_sample hε ω).intervalIntegrable 0 t),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
        intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        add_comm]; ring, integral_const_mul]
  have hnorm_le : ‖∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ ε · ω)) n t ∂P‖ ≤
      c1 * M ^ n * ((1 / (n ! : ℝ)) * ∫ ω, ((∫ u in Icc 0 t, ξ ε u ω) + t) ^ n ∂P) := by
    rw [integral_dysonTermLeft_multiplicativeNoiseOp_eq_sum hC hV (hξ.isGaussianProcess hε)
      (hξ.integral_eq_zero hε) (hξ.continuous_sample hε) (hξ.measurable_uncurry hε)
      (hξ.continuous_cov hε) n ht, ← hscalar, Finset.mul_sum]
    refine (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun S _ ↦ (norm_integral_le_integral_norm _).trans ?_)
    have hint_w : IntegrableOn (wickPairingWeight R S) (orderedTimeSimplex n t) volume :=
      (continuous_wickPairingWeight (hξ.continuous_cov hε) n S).continuousOn.integrableOn_compact
        (isCompact_orderedTimeSimplex n t)
    refine (setIntegral_mono_on (((continuous_wickPairingWeight (hξ.continuous_cov hε) n S).smul
      (continuous_opClusterWord hC hV n S)).norm.continuousOn.integrableOn_compact
      (isCompact_orderedTimeSimplex n t)) (hint_w.const_mul (c1 * M ^ n))
      (measurableSet_orderedTimeSimplex n t) fun s hs ↦ ?_).trans_eq
      (MeasureTheory.integral_const_mul _ _)
    change ‖wickPairingWeight R S s • opClusterWord C V n S s‖ ≤
      c1 * M ^ n * wickPairingWeight R S s
    rw [norm_smul, Real.norm_of_nonneg (hW_nn S hs), mul_comm]
    exact mul_le_mul_of_nonneg_right (by
      simpa [c1, max_self] using norm_opClusterWord_le_const hM_nn hM_nn n S s
        (fun i ↦ (hC_bd _ (hs.1 i)).trans (le_max_left _ _))
        (fun i ↦ (hV_bd _ (hs.1 i)).trans (le_max_right _ _))) (hW_nn S hs)
  let Z : Ω → ℝ := fun ω ↦ ∫ u in Icc 0 t, ξ ε u ω
  obtain ⟨c0, _, habs_bd⟩ := exists_bound_integral_abs_prod_gaussian (hξ.isGaussianProcess hε)
    (hξ.integral_eq_zero hε) (hξ.continuous_cov hε) t
  have hZ_pow (r : ℕ) : Integrable (fun ω ↦ Z ω ^ r) P ∧ (∫ ω, Z ω ^ r ∂P) =
      ∫ s in Set.pi Set.univ (fun _ : Fin r ↦ Icc 0 t), wickPairingWeight R Finset.univ s := by
    let Cube_r : Set (Fin r → ℝ) := Set.pi Set.univ (fun _ ↦ Icc 0 t)
    have hfin_r : IsFiniteMeasure (volume.restrict Cube_r) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top⟩
    have hZr_eq (ω : Ω) : Z ω ^ r = ∫ s in Cube_r, ∏ i : Fin r, ξ ε (s i) ω := by
      have hpow := MeasureTheory.integral_fintype_prod_volume_eq_pow (ι := Fin r)
        ((Icc 0 t).indicator (ξ ε · ω))
      rw [Fintype.card_fin] at hpow; dsimp only [Z]
      rw [← MeasureTheory.integral_indicator measurableSet_Icc, ← hpow,
        ← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
      refine congrArg (integral volume) (funext fun s ↦ ?_)
      by_cases hs : s ∈ Cube_r
      · rw [Set.indicator_of_mem hs]
        exact Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (hs i trivial) _
      · obtain ⟨i, hi⟩ : ∃ i : Fin r, s i ∉ Icc 0 t := by
          by_contra h; exact hs fun i _ ↦ of_not_not fun h' ↦ h ⟨i, h'⟩
        rw [Set.indicator_of_notMem hs,
          Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]
    have hp_sm : StronglyMeasurable fun p : Ω × (Fin r → ℝ) ↦ ∏ i : Fin r, ξ ε (p.2 i) p.1 :=
      Finset.stronglyMeasurable_fun_prod Finset.univ fun i _ ↦
        ((hξ.measurable_uncurry hε).comp (Measurable.prodMk
          (f := fun p : Ω × (Fin r → ℝ) ↦ p.2 i) ((continuous_apply i).measurable.comp
          measurable_snd) measurable_fst)).stronglyMeasurable
    have hp_int : Integrable (fun p : Ω × (Fin r → ℝ) ↦ ∏ i : Fin r, ξ ε (p.2 i) p.1)
        (P.prod (volume.restrict Cube_r)) := by
      rw [integrable_prod_iff' hp_sm.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun s ↦
        integrable_prod_of_isGaussianProcess (hξ.isGaussianProcess hε) r Finset.univ s,
        Integrable.mono' (integrableOn_const (C := Real.sqrt ((2 * c0) ^ r * (r ! : ℝ)))
          (hs := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne))
          hp_sm.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
        with s hs
      change ‖∫ ω, ‖∏ i : Fin r, ξ ε (s i) ω‖ ∂P‖ ≤ _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simpa [Finset.card_univ, Fintype.card_fin] using
        habs_bd r Finset.univ s fun i _ ↦ hs i trivial
    simp_rw [hZr_eq]
    exact ⟨hp_int.integral_prod_left, (integral_integral_swap hp_int).trans
      (setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun s _ ↦
        integral_prod_of_isCenteredGaussianProcess (hξ.isGaussianProcess hε)
          (hξ.integral_eq_zero hε) r Finset.univ s)⟩
  refine hnorm_le.trans ?_
  rw [show (∫ ω, (Z ω + t) ^ n ∂P) = ∑ r ∈ Finset.range (n + 1),
      (n.choose r : ℝ) * t ^ (n - r) * ∫ ω, Z ω ^ r ∂P by
    simp_rw [add_pow]; rw [integral_finsetSum _ fun r _ ↦ ((hZ_pow r).1.mul_const _).mul_const _]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [integral_mul_const, integral_mul_const]; ring]
  calc c1 * M ^ n * ((1 / (n ! : ℝ)) *
        ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * t ^ (n - r) * ∫ ω, Z ω ^ r ∂P)
      = c1 * ∑ r ∈ Finset.range (n + 1),
          M ^ n * (1 / (n ! : ℝ)) * ((n.choose r : ℝ) * t ^ (n - r) * ∫ ω, Z ω ^ r ∂P) := by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ c1 * ∑ _r ∈ Finset.range (n + 1), E0 * (1 / 3 : ℝ) ^ n := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦
          dom_term_bound E0 rfl hM_nn ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
            (fun k hk ↦ by
              subst hk; rw [(hZ_pow (2 * k)).2]; simp_rw [wickPairingWeight_def]
              rw [integral_finsetSum _ fun P' _ ↦ (Continuous.continuousOn (by
                  refine continuous_multiset_prod P'.parts.val fun B _ ↦ ?_
                  simp_rw [pairBlockWeight_def]
                  exact continuous_const.mul (continuous_multiset_sum B.offDiag.val fun p _ ↦
                    (hξ.continuous_cov hε).comp (Continuous.prodMk
                      (continuous_apply p.1) (continuous_apply p.2))))).integrableOn_compact
                    (isCompact_univ_pi fun _ ↦ isCompact_Icc)]
              exact (Finset.sum_le_sum fun P' hP' ↦ setIntegral_cube_pairing_le hρ k ht g hε hRsym
                hR_eq P' (Finset.mem_filter.mp hP').2).trans_eq
                (by rw [Finset.sum_const, Finpartition.card_filter_isPairing]; simp))
            (fun hodd ↦ by
              rw [(hZ_pow r).2, setIntegral_congr_fun
                (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
                fun s _ ↦ wickPairingWeight_of_odd R (by simpa [Fintype.card_fin] using hodd) s]
              simp)) (by dsimp only [c1]; positivity)
    _ ≤ c1 * ((2 ^ n : ℝ) * (E0 * (1 / 3 : ℝ) ^ n)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self)
          (by dsimp only [E0]; positivity)) (by dsimp only [c1]; positivity)
    _ = c1 * E0 * (2 / 3 : ℝ) ^ n := by
        rw [show (2 / 3 : ℝ) ^ n = (2 : ℝ) ^ n * (1 / 3 : ℝ) ^ n by rw [← mul_pow]; norm_num]
        ring

/-- Unconditional specialization of `tendsto_integral_dysonSeriesLeft_multiplicativeNoiseOp` to
the stationary Ornstein–Uhlenbeck white-noise family `stationaryOUWhiteNoise g`. -/
theorem tendsto_integral_dysonSeriesLeft_stationaryOU {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V)
    (g : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ε ↦ ∫ ω, TauCeti.dysonSeriesLeft
        (multiplicativeNoiseOp C V (stationaryOUWhiteNoise g ε · ω)) t
        ∂(stationaryOU2DMeasure 1 1 1 1))
      (𝓝[>] 0) (𝓝 (TauCeti.dysonSeriesLeft (averagedEvolutionOp C V g) t)) :=
  tendsto_integral_dysonSeriesLeft_multiplicativeNoiseOp hC hV
    isSymmetricCorrelationKernel_ouBaseKernel (isRegularizedWhiteNoise_stationaryOU g) ht

/-- **Effective White-Noise Propagator Evolution Equation** (`MomentClosure.tex`, line 355):
the limiting averaged propagator `Ū(t) = TauCeti.dysonSeriesLeft (averagedEvolutionOp C V g) t`
satisfies `Ū'(t) = (C(t) + (g^2 / 2) • V(t)^2) * Ū(t)` with `Ū(0) = 1`. -/
theorem hasDerivAt_averagedPropagator {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) (g t : ℝ) :
    HasDerivAt (TauCeti.dysonSeriesLeft (averagedEvolutionOp C V g))
      ((C t + (g ^ 2 / 2) • (V t * V t)) *
        TauCeti.dysonSeriesLeft (averagedEvolutionOp C V g) t) t := by
  simpa [averagedEvolutionOp_apply] using
    TauCeti.hasDerivAt_dysonSeriesLeft (continuous_averagedEvolutionOp hC hV g) t

end DysonPropagatorWhiteNoiseLimit

/-! ### 3. Finite-Correlation Non-Adjacent $2 \times 2$ Matrix Witness -/

section NonadjacentMatrixWitness

/-- Non-adjacent third-order Ornstein–Uhlenbeck correlation integral
`∫_{Ω_3(t)} R_{OU}(s_2, s_0) • (V(s_2) * (C(s_1) * V(s_0))) ds` (`MomentClosure.tex`,
lines 452–461). -/
@[expose] def nonadjacentThirdOrderTerm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (γ σ t : ℝ) : B :=
  ∫ s in orderedTimeSimplex 3 t, ouCorrelation γ σ (s 2) (s 0) • (V (s 2) * (C (s 1) * V (s 0)))

theorem nonadjacentThirdOrderTerm_def {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) :
    nonadjacentThirdOrderTerm C V = fun γ σ t ↦
      ∫ s in orderedTimeSimplex 3 t,
        ouCorrelation γ σ (s 2) (s 0) • (V (s 2) * (C (s 1) * V (s 0))) := rfl

@[simp, grind =]
theorem nonadjacentThirdOrderTerm_apply {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (C V : ℝ → B) (γ σ t : ℝ) :
    nonadjacentThirdOrderTerm C V γ σ t =
      ∫ s in orderedTimeSimplex 3 t,
        ouCorrelation γ σ (s 2) (s 0) • (V (s 2) * (C (s 1) * V (s 0))) := rfl

/-- Under white-noise scaling `σ = g * γ`, the non-adjacent third-order Ornstein–Uhlenbeck
correlation integral converges to `0` as `γ → ∞` in any real normed algebra `B`. -/
theorem tendsto_nonadjacentThirdOrderTerm_ou_zero {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] {C V : ℝ → B} (hC : Continuous C)
    (hV : Continuous V) (g t : ℝ) :
    Tendsto (fun γ : ℝ ↦ nonadjacentThirdOrderTerm C V γ (g * γ) t) atTop (𝓝 0) := by
  have hev : (fun γ : ℝ ↦ nonadjacentThirdOrderTerm C V γ (g * γ) t) =ᶠ[atTop]
      fun γ : ℝ ↦ ∫ s in orderedTimeSimplex 3 t,
        wickPairingWeight (fun u v ↦ g ^ 2 * rescaledKernel ouBaseKernel γ⁻¹ (u - v))
          ({0, 2} : Finset (Fin 3)) s • opClusterWord C V 3 ({0, 2} : Finset (Fin 3)) s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    refine setIntegral_congr_fun (measurableSet_orderedTimeSimplex 3 t) fun s _ ↦ ?_
    have hsym (x y : ℝ) : g ^ 2 * rescaledKernel ouBaseKernel γ⁻¹ (x - y) =
        g ^ 2 * rescaledKernel ouBaseKernel γ⁻¹ (y - x) := by
      rw [← neg_sub y x, isSymmetricCorrelationKernel_ouBaseKernel.rescaled_even γ⁻¹ (y - x)]
    rw [wickPairingWeight_pair _ hsym (by decide : (0 : Fin 3) ≠ 2) s, hsym (s 0) (s 2),
      mul_rescaledKernel_ouBaseKernel g hγ (s 2 - s 0), ouCorrelationFunction_apply,
      ← ouCorrelation_whiteNoise_apply hγ g (s 2) (s 0)]
    congr 1; simp [opClusterWord_succ, Fin.init]
  have hlim := (tendsto_wickPairingWeight_setIntegral isSymmetricCorrelationKernel_ouBaseKernel
    3 ({0, 2} : Finset (Fin 3)) t g (continuous_opClusterWord hC hV 3 {0, 2})).comp
    tendsto_inv_atTop_nhdsGT_zero
  rw [Finset.sum_eq_zero fun P' _ ↦ ite_eq_right_iff.mpr fun hadj ↦ by
      obtain ⟨B₀, hB₀, h0B⟩ :=
        P'.1.exists_mem (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
      have hB_eq : B₀ = {0, 2} := Finset.eq_of_subset_of_card_le (P'.1.le hB₀)
        (by rw [Finpartition.isPairing_iff.mp hadj.1 _ hB₀]; decide)
      have hstep := hadj.2 B₀ hB₀ 0 h0B 2 (hB_eq ▸ by decide) (by decide)
      change 2 = 0 + 1 at hstep; omega] at hlim
  exact hlim.congr' hev.symm

/-- Canonical nilpotent deterministic `2 × 2` matrix witness `E_{01}`. -/
@[expose] def witnessDetMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0] ]

theorem witnessDetMatrix_def : witnessDetMatrix = Matrix.of ![![0, 1], ![0, 0] ] := rfl

/-- Canonical nilpotent fluctuation `2 × 2` matrix witness `E_{10}`. -/
@[expose] def witnessAdvMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0] ]

theorem witnessAdvMatrix_def : witnessAdvMatrix = Matrix.of ![![0, 0], ![1, 0] ] := rfl

/-- Both adjacent squares `V^2` and `C^2` vanish on `(witnessDetMatrix, witnessAdvMatrix)`, while
the non-adjacent alternating product `V * (C * V)` equals `V ≠ 0`. -/
theorem witnessAdvMatrix_mul_witnessDetMatrix_mul_witnessAdvMatrix :
    witnessAdvMatrix * witnessAdvMatrix = 0 ∧ witnessDetMatrix * witnessDetMatrix = 0 ∧
      witnessAdvMatrix * (witnessDetMatrix * witnessAdvMatrix) = witnessAdvMatrix := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessDetMatrix, witnessAdvMatrix, Matrix.mul_apply, Fin.sum_univ_two])

open scoped Matrix.Norms.Frobenius in
/-- **Finite-Correlation Non-Vanishing Theorem** (`MomentClosure.tex`, lines 452–461): for every
`t > 0`, finite damping rate `γ > 0`, and nonzero dispersion `σ ≠ 0`, the non-adjacent third-order
Ornstein–Uhlenbeck correlation integral on `(witnessDetMatrix, witnessAdvMatrix)` is strictly
nonzero despite both adjacent contractions `C V^2` and `V^2 C` vanishing identically. -/
theorem nonadjacentThirdOrderTerm_ou_ne_zero {γ σ t : ℝ} (hγ : 0 < γ) (hσ : σ ≠ 0) (ht : 0 < t) :
    nonadjacentThirdOrderTerm (fun _ ↦ witnessDetMatrix) (fun _ ↦ witnessAdvMatrix)
      γ σ t ≠ 0 := by
  rw [nonadjacentThirdOrderTerm_apply]
  simp_rw [witnessAdvMatrix_mul_witnessDetMatrix_mul_witnessAdvMatrix.2.2]
  rw [integral_smul_const]; intro hzero
  have hentry : ((∫ s in orderedTimeSimplex 3 t, ouCorrelation γ σ (s 2) (s 0)) •
      witnessAdvMatrix) 1 0 = 0 := by rw [hzero]; rfl
  simp only [Matrix.smul_apply, witnessAdvMatrix, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, smul_eq_mul, mul_one] at hentry
  let c_lo : ℝ := (σ ^ 2 / (2 * γ)) * Real.exp (-γ * t)
  have hint_ge := setIntegral_mono_on
    (integrableOn_const (μ := volume) (C := c_lo)
      (hs := (isCompact_orderedTimeSimplex 3 t).measure_lt_top.ne))
    ((by simp_rw [ouCorrelation_apply]; fun_prop : Continuous fun s : Fin 3 → ℝ ↦
      ouCorrelation γ σ (s 2) (s 0)).continuousOn.integrableOn_compact
      (isCompact_orderedTimeSimplex 3 t))
    (measurableSet_orderedTimeSimplex 3 t) fun s hs ↦ by
      rw [ouCorrelation_apply,
        abs_of_nonneg (sub_nonneg.mpr (hs.2 (by decide : (0 : Fin 3) ≤ 2)))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith [(hs.1 0).1, (hs.1 2).2])) (div_nonneg (sq_nonneg σ) (by positivity))
  rw [setIntegral_const, measureReal_orderedTimeSimplex 3 ht.le, smul_eq_mul, hentry] at hint_ge
  have hc_pos : 0 < c_lo :=
    mul_pos (div_pos (sq_pos_of_ne_zero hσ) (by positivity)) (Real.exp_pos _)
  linarith [show (0 : ℝ) < (t ^ 3 / (3 ! : ℝ)) * c_lo by positivity]

end NonadjacentMatrixWitness

end Papers.arxiv_2202_11223

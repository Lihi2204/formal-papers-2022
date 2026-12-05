module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Ascoli, Justin Cheigh, Guilherme Zeus
   Dantas e Moura, Ryan Jeong, Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod
   Ngamlamai, Matthew Phang, "Sum and Difference Sets in Generalized Dihedral Groups",
   arXiv:2210.00669, https://arxiv.org/abs/2210.00669. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.DihedralSumset
public import Papers.arxiv_2210_00669.Defs
public import Papers.arxiv_2210_00669.CollisionExpectation
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Collision Analysis and Main MSTD Theorems for Generalized Dihedral Groups

Formalization of Section 3 of *Sum and Difference Sets in Generalized Dihedral Groups*
(`arXiv:2210.00669`) on canonical carriers under standard Lean axioms:
1. Symmetric hypergeometric law and Chebyshev bounds (`map_card_genReflPart_uniformOn`,
   `card_genDihCardSubsets_filter_five_twelfths_gt_of_ge_47`).
2. Small-`m` (`6 ≤ m ≤ 46`) window lower bound via `pascalRow` (`hypergeometric_choose_ratio_ge`,
   `sum_choose_five_twelfths_ge_of_Icc`,
   `card_genDihCardSubsets_filter_five_twelfths_gt_of_le_46`).
3. `SatisfiesCollisionMSTD` and main theorems `smallm`, `largen`, and `evensmallerm`.
-/

public section

namespace Papers.arxiv_2210_00669

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Finset

/-! ### 1. Hypergeometric Law of `#(genReflPart A)` and Chebyshev Bounds -/

section HypergeometricAndChebyshev

/-- Under uniform sampling from `genDihCardSubsets G m`, the reflection count `#(genReflPart A)`
follows the symmetric hypergeometric distribution `hypergeometricMeasure (2 * |G|) |G| m`. -/
theorem map_card_genReflPart_uniformOn (G : Type*) [CommGroup G] [Fintype G] (m : ℕ) :
    (uniformOn (genDihCardSubsets G m : Set (Finset (GeneralizedDihedral G)))).map
        (fun A ↦ #(genReflPart A)) =
      hypergeometricMeasure (2 * Fintype.card G) (Fintype.card G) m := by
  classical
  let t : Finset (GeneralizedDihedral G) :=
    (Finset.univ : Finset G).image GeneralizedDihedral.refl
  have hfun : (fun A : Finset (GeneralizedDihedral G) ↦ #(genReflPart A)) =
      (fun A ↦ #(A ∩ t)) := funext fun A ↦ by
    have heq : (genReflPart A).image GeneralizedDihedral.refl = A ∩ t := by
      ext x; simp only [Finset.mem_image, mem_genReflPart_iff, Finset.mem_inter, t,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨hx ▸ ha, a, hx⟩, fun ⟨hx, a, ha⟩ ↦ ⟨a, ha ▸ hx, ha⟩⟩
    rw [← heq, Finset.card_image_of_injective _ GeneralizedDihedral.refl_injective]
  have hu : #(Finset.univ : Finset (GeneralizedDihedral G)) = 2 * Fintype.card G := by
    rw [Finset.card_univ, GeneralizedDihedral.card_eq_two_mul]
  have hut : #(Finset.univ ∩ t) = Fintype.card G := by
    rw [Finset.univ_inter, Finset.card_image_of_injective _ GeneralizedDihedral.refl_injective,
      Finset.card_univ]
  rw [hfun, genDihCardSubsets_def, Finset.map_card_inter_uniformOn_powersetCard Finset.univ t m,
    hu, hut]

/-- Mean of the real cast of `hypergeometricMeasure (2 * n) n m` for `m ≤ 2 * n`. -/
theorem integral_id_map_cast_hypergeometric_half {n m : ℕ} (hm : m ≤ 2 * n) :
    ∫ x, x ∂((hypergeometricMeasure (2 * n) n m).map (Nat.cast : ℕ → ℝ)) = (m : ℝ) / 2 := by
  rw [integral_id_map_cast_hypergeometricMeasure (by omega) hm]
  by_cases hn : n = 0
  · subst hn; obtain rfl : m = 0 := (by omega); simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    push_cast; field_simp [hn_pos.ne']

/-- Variance upper bound `(m : ℝ) / 4` for `hypergeometricMeasure (2 * n) n m` when `m ≤ 2 * n`.
-/
theorem variance_id_map_cast_hypergeometric_le {n m : ℕ} (hm : m ≤ 2 * n) :
    variance id ((hypergeometricMeasure (2 * n) n m).map (Nat.cast : ℕ → ℝ)) ≤ (m : ℝ) / 4 := by
  rw [variance_id_map_cast_hypergeometricMeasure (by omega) hm]
  by_cases hn : n = 0
  · subst hn; obtain rfl : m = 0 := (by omega); simp
  · by_cases hm0 : m = 0
    · subst hm0; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hfrac : (2 * (n : ℝ) - (m : ℝ)) / (2 * (n : ℝ) - 1) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      have hsimp : (m : ℝ) * ((n : ℝ) / (2 * (n : ℝ))) *
          (1 - (n : ℝ) / (2 * (n : ℝ))) = (m : ℝ) / 4 := by field_simp [hn_pos.ne']; ring
      push_cast; rw [hsimp]; exact mul_le_of_le_one_right (by positivity) hfrac

/-- Symmetry `k ↦ m - k` of `hypergeometricWeight (2 * n) n m`. -/
theorem hypergeometricWeight_symm {n m k : ℕ} (hk : k ≤ m) :
    hypergeometricWeight (2 * n) n m (m - k) = hypergeometricWeight (2 * n) n m k := by
  rw [hypergeometricWeight_of_le (Nat.sub_le m k), hypergeometricWeight_of_le hk,
    show 2 * n - n = n by omega, Nat.sub_sub_self hk, mul_comm (n.choose (m - k) : ℝ≥0∞)]

/-- Measure-level symmetry `k ↦ m - k` on `hypergeometricMeasure (2 * n) n m`. -/
theorem hypergeometricMeasure_real_symm {n m : ℕ} {P Q : ℕ → Prop}
    (hPQ : ∀ k ≤ m, P k ↔ Q (m - k)) :
    (hypergeometricMeasure (2 * n) n m).real {k : ℕ | P k} =
      (hypergeometricMeasure (2 * n) n m).real {k : ℕ | Q k} := by
  classical
  let μ := hypergeometricMeasure (2 * n) n m
  have hsum : ∀ s : Set ℕ, μ s = ∑ k ∈ (Finset.range (m + 1)).filter (· ∈ s),
      hypergeometricWeight (2 * n) n m k := fun s ↦ by
    rw [show μ = ∑ k ∈ Finset.range (m + 1),
          hypergeometricWeight (2 * n) n m k • Measure.dirac k from
        hypergeometricMeasure_eq_sum_dirac (by omega), _root_.sum_apply]
    have hcongr : ∀ k ∈ Finset.range (m + 1),
        (hypergeometricWeight (2 * n) n m k • Measure.dirac k) s =
          if k ∈ s then hypergeometricWeight (2 * n) n m k else 0 := fun k _ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' k MeasurableSet.of_discrete,
        Set.indicator_apply]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
  have hmeas_eq : μ {k : ℕ | P k} = μ {k : ℕ | Q k} := by
    rw [hsum _, hsum _]
    refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_ofPred_eq] at hk ⊢; exact ⟨Nat.sub_le m k, (hPQ k hk.1).mp hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_ofPred_eq] at hj ⊢
      exact ⟨m - j, ⟨by omega, (hPQ (m - j) (Nat.sub_le m j)).mpr
        (by simpa [Nat.sub_sub_self hj.1] using hj.2)⟩, Nat.sub_sub_self hj.1⟩
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hk
      exact (hypergeometricWeight_symm hk.1).symm
  rw [measureReal_def, measureReal_def, hmeas_eq]

/-- Two-sided Chebyshev inequality for `hypergeometricMeasure (2 * n) n m`:
for `m ≤ 2 * n` and `0 < t`, `P(|K - m/2| ≥ t) ≤ (m / 4) / t ^ 2`. -/
theorem hypergeometricMeasure_real_abs_sub_ge_le {n m : ℕ} (hm : m ≤ 2 * n) {t : ℝ}
    (ht : 0 < t) :
    (hypergeometricMeasure (2 * n) n m).real {k : ℕ | t ≤ |(k : ℝ) - (m : ℝ) / 2|} ≤
      ((m : ℝ) / 4) / t ^ 2 := by
  let μ := hypergeometricMeasure (2 * n) n m; let μR := μ.map (Nat.cast : ℕ → ℝ)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_hypergeometricMeasure (by omega) hm
  let _ : IsProbabilityMeasure μR :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hmem : MemLp id 2 μR := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    (integrable_map_cast_hypergeometricMeasure (fun x : ℝ ↦ x ^ 2) (2 * n) n m)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem ht
  rw [show μR[id] = (m : ℝ) / 2 by simpa using integral_id_map_cast_hypergeometric_half hm]
    at hcheb
  change μR {x : ℝ | t ≤ |x - (m : ℝ) / 2|} ≤ ENNReal.ofReal (variance id μR / t ^ 2) at hcheb
  have hmeas : MeasurableSet {x : ℝ | t ≤ |x - (m : ℝ) / 2|} :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
  rw [show μR {x : ℝ | t ≤ |x - (m : ℝ) / 2|} = μ {k : ℕ | t ≤ |(k : ℝ) - (m : ℝ) / 2|} by
    rw [Measure.map_apply Measurable.of_discrete hmeas]; rfl] at hcheb
  have hreal_le : μ.real {k : ℕ | t ≤ |(k : ℝ) - (m : ℝ) / 2|} ≤ variance id μR / t ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg id μR) (sq_nonneg t)) hcheb
  exact hreal_le.trans
    (div_le_div_of_nonneg_right (variance_id_map_cast_hypergeometric_le hm) (sq_nonneg t))

/-- One-sided lower Chebyshev inequality (`≤` form) for `hypergeometricMeasure (2 * n) n m`. -/
theorem hypergeometricMeasure_real_le_half_sub_le {n m : ℕ} (hm : m ≤ 2 * n) {t : ℝ}
    (ht : 0 < t) :
    (hypergeometricMeasure (2 * n) n m).real {k : ℕ | (k : ℝ) ≤ (m : ℝ) / 2 - t} ≤
      ((m : ℝ) / 8) / t ^ 2 := by
  let μ := hypergeometricMeasure (2 * n) n m
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_hypergeometricMeasure (by omega) hm
  let L : Set ℕ := {k : ℕ | (k : ℝ) ≤ (m : ℝ) / 2 - t}
  let R : Set ℕ := {k : ℕ | (m : ℝ) / 2 + t ≤ (k : ℝ)}
  have hsymm : μ.real L = μ.real R := hypergeometricMeasure_real_symm fun k hk ↦ by
    rw [Nat.cast_sub hk]; constructor <;> intro h <;> linarith
  have hdisj : Disjoint L R :=
    Set.disjoint_left.mpr fun k (hkL : (k : ℝ) ≤ _) (hkR : _ ≤ _) ↦ by linarith
  have hunion : L ∪ R = {k : ℕ | t ≤ |(k : ℝ) - (m : ℝ) / 2|} := by
    ext k; simp only [Set.mem_union, Set.mem_ofPred_eq, L, R, le_abs, neg_sub]
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  have htwo : 2 * μ.real L ≤ ((m : ℝ) / 4) / t ^ 2 := by
    rw [two_mul, show μ.real L + μ.real L = μ.real L + μ.real R by rw [hsymm],
      ← measureReal_union hdisj MeasurableSet.of_discrete, hunion]
    exact hypergeometricMeasure_real_abs_sub_ge_le hm ht
  have hdiv : ((m : ℝ) / 4) / t ^ 2 = 2 * (((m : ℝ) / 8) / t ^ 2) := by ring
  linarith

/-- One-sided lower Chebyshev inequality (`<` form) for `hypergeometricMeasure (2 * n) n m`. -/
theorem hypergeometricMeasure_real_lt_half_sub_le {n m : ℕ} (hm : m ≤ 2 * n) {t : ℝ}
    (ht : 0 < t) :
    (hypergeometricMeasure (2 * n) n m).real {k : ℕ | (k : ℝ) < (m : ℝ) / 2 - t} ≤
      ((m : ℝ) / 8) / t ^ 2 := by
  let _ : IsProbabilityMeasure (hypergeometricMeasure (2 * n) n m) :=
    isProbabilityMeasure_hypergeometricMeasure (by omega) hm
  exact (measureReal_mono (fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact h.le)
    (measure_ne_top _ _)).trans (hypergeometricMeasure_real_le_half_sub_le hm ht)

/-- One-sided upper Chebyshev inequality (`≥` form) for `hypergeometricMeasure (2 * n) n m`. -/
theorem hypergeometricMeasure_real_half_add_le_le {n m : ℕ} (hm : m ≤ 2 * n) {t : ℝ}
    (ht : 0 < t) :
    (hypergeometricMeasure (2 * n) n m).real {k : ℕ | (m : ℝ) / 2 + t ≤ (k : ℝ)} ≤
      ((m : ℝ) / 8) / t ^ 2 := by
  rw [← hypergeometricMeasure_real_symm (P := fun k ↦ (k : ℝ) ≤ (m : ℝ) / 2 - t)
    fun k hk ↦ by rw [Nat.cast_sub hk]; constructor <;> intro h <;> linarith]
  exact hypergeometricMeasure_real_le_half_sub_le hm ht

/-- One-sided upper Chebyshev inequality (`>` form) for `hypergeometricMeasure (2 * n) n m`. -/
theorem hypergeometricMeasure_real_half_add_lt_le {n m : ℕ} (hm : m ≤ 2 * n) {t : ℝ}
    (ht : 0 < t) :
    (hypergeometricMeasure (2 * n) n m).real {k : ℕ | (m : ℝ) / 2 + t < (k : ℝ)} ≤
      ((m : ℝ) / 8) / t ^ 2 := by
  let _ : IsProbabilityMeasure (hypergeometricMeasure (2 * n) n m) :=
    isProbabilityMeasure_hypergeometricMeasure (by omega) hm
  exact (measureReal_mono (fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact h.le)
    (measure_ne_top _ _)).trans (hypergeometricMeasure_real_half_add_le_le hm ht)

private lemma real_filter_card_div_card_eq_hypergeometric {G : Type*} [CommGroup G] [Fintype G]
    (m : ℕ) (P : ℕ → Prop)
    [DecidablePred (fun A : Finset (GeneralizedDihedral G) ↦ P #(genReflPart A))] :
    (#((genDihCardSubsets G m).filter fun A ↦ P #(genReflPart A)) : ℝ) /
        (#(genDihCardSubsets G m) : ℝ) =
      (hypergeometricMeasure (2 * Fintype.card G) (Fintype.card G) m).real {k : ℕ | P k} := by
  have hfilt : (genDihCardSubsets G m).filter (fun A ↦ P #(genReflPart A)) =
      @Finset.filter _ (fun A ↦ #(genReflPart A) ∈ ({k : ℕ | P k} : Set ℕ))
        (Classical.decPred _) (genDihCardSubsets G m) := by
    ext A; simp only [Finset.mem_filter, Set.mem_ofPred_eq]
  rw [hfilt, ← Finset.measureReal_map_uniformOn_finset_apply (genDihCardSubsets G m)
      (fun A ↦ #(genReflPart A)) MeasurableSet.of_discrete, map_card_genReflPart_uniformOn G m]

/-- For `47 ≤ m ≤ 2 * |G|`, strictly more than `3 / 5` of `genDihCardSubsets G m` have
`5 * m ≤ 12 * #(genReflPart A) ≤ 11 * m`, via one-sided Chebyshev bounds. -/
theorem card_genDihCardSubsets_filter_five_twelfths_gt_of_ge_47 (G : Type*) [CommGroup G]
    [Fintype G] {m : ℕ} (hm47 : 47 ≤ m) (hm2 : m ≤ 2 * Fintype.card G) :
    (3 / 5 : ℝ) * (#(genDihCardSubsets G m) : ℝ) <
      (#((genDihCardSubsets G m).filter fun A ↦
        5 * m ≤ 12 * #(genReflPart A) ∧ 12 * #(genReflPart A) ≤ 11 * m) : ℝ) := by
  classical
  let S := genDihCardSubsets G m
  let Good := S.filter fun A ↦ 5 * m ≤ 12 * #(genReflPart A) ∧ 12 * #(genReflPart A) ≤ 11 * m
  let Lo := S.filter fun A ↦ 12 * #(genReflPart A) < 5 * m
  let Hi := S.filter fun A ↦ 11 * m < 12 * #(genReflPart A)
  have hcov : S ⊆ Good ∪ (Lo ∪ Hi) := fun A hA ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Good, Lo, Hi]
    by_cases h1 : 5 * m ≤ 12 * #(genReflPart A)
    · by_cases h2 : 12 * #(genReflPart A) ≤ 11 * m
      · exact Or.inl ⟨hA, h1, h2⟩
      · exact Or.inr (Or.inr ⟨hA, by omega⟩)
    · exact Or.inr (Or.inl ⟨hA, by omega⟩)
  have hcard_le : (#S : ℝ) ≤ (#Good : ℝ) + (#Lo : ℝ) + (#Hi : ℝ) := by
    have := Finset.card_le_card hcov; have := Finset.card_union_le Good (Lo ∪ Hi)
    have := Finset.card_union_le Lo Hi; exact_mod_cast (by omega : #S ≤ #Good + #Lo + #Hi)
  have hS_pos : (0 : ℝ) < (#S : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (genDihCardSubsets_nonempty_of_le hm2))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm47R : (47 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm47
  have hLo_le : (#Lo : ℝ) ≤ (18 / (m : ℝ)) * (#S : ℝ) := by
    refine (div_le_iff₀ hS_pos).mp ?_
    rw [real_filter_card_div_card_eq_hypergeometric m (fun k ↦ 12 * k < 5 * m),
      show {k : ℕ | 12 * k < 5 * m} = {k : ℕ | (k : ℝ) < (m : ℝ) / 2 - (m : ℝ) / 12} by
        ext k; simp only [Set.mem_ofPred_eq]
        exact ⟨fun h ↦ by
            have h' : (12 * (k : ℝ)) < 5 * (m : ℝ) := by exact_mod_cast h
            linarith,
          fun h ↦ by exact_mod_cast (by linarith : (12 * (k : ℝ)) < 5 * (m : ℝ))⟩]
    exact (hypergeometricMeasure_real_lt_half_sub_le hm2 (t := (m : ℝ) / 12)
      (by positivity)).trans_eq (by field_simp [hm_pos.ne']; norm_num)
  have hHi_le : (#Hi : ℝ) ≤ (18 / (25 * (m : ℝ))) * (#S : ℝ) := by
    refine (div_le_iff₀ hS_pos).mp ?_
    rw [real_filter_card_div_card_eq_hypergeometric m (fun k ↦ 11 * m < 12 * k),
      show {k : ℕ | 11 * m < 12 * k} = {k : ℕ | (m : ℝ) / 2 + 5 * (m : ℝ) / 12 < (k : ℝ)} by
        ext k; simp only [Set.mem_ofPred_eq]
        exact ⟨fun h ↦ by
            have h' : (11 * (m : ℝ)) < 12 * (k : ℝ) := by exact_mod_cast h
            linarith,
          fun h ↦ by exact_mod_cast (by linarith : (11 * (m : ℝ)) < 12 * (k : ℝ))⟩]
    exact (hypergeometricMeasure_real_half_add_lt_le hm2 (t := 5 * (m : ℝ) / 12)
      (by positivity)).trans_eq (by field_simp [hm_pos.ne']; norm_num)
  have hsum_bound : 18 / (m : ℝ) + 18 / (25 * (m : ℝ)) < 2 / 5 := by
    have : 18 / (m : ℝ) ≤ 18 / 47 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm47R
    have : 18 / (25 * (m : ℝ)) ≤ 18 / (25 * 47) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have := mul_lt_mul_of_pos_right hsum_bound hS_pos; linarith

end HypergeometricAndChebyshev

/-! ### 2. Small-`m` (`6 ≤ m ≤ 46`) Hypergeometric Window Bound -/

section SmallMWindow

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have ha1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have ihs := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    have := mul_le_mul_of_nonneg_left ihs (by linarith : 0 ≤ 1 - f a)
    nlinarith

/-- Lower bound comparing hypergeometric weights to binomial weights `(m.choose k) / 2^m`. -/
theorem hypergeometric_choose_ratio_ge {k m n : ℕ} (hk : k ≤ m) (hm : m ≤ n) :
    (1 - (m : ℝ) ^ 2 / (2 * (n : ℝ))) * (m.choose k : ℝ) / (2 : ℝ) ^ m ≤
      ((n.choose k : ℝ) * (n.choose (m - k) : ℝ)) / ((2 * n).choose m : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; obtain rfl : m = 0 := (by omega); obtain rfl : k = 0 := (by omega); simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hcp : (0 : ℝ) < ((2 * n).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdesc_2n : ((2 * n).descFactorial m : ℝ) = (m.factorial : ℝ) * ((2 * n).choose m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (2 * n) m
  have hdesc_2n_pos : (0 : ℝ) < ((2 * n).descFactorial m : ℝ) := by
    rw [hdesc_2n]; exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) hcp
  have hratio_eq : ((n.choose k : ℝ) * (n.choose (m - k) : ℝ)) / ((2 * n).choose m : ℝ) =
      (m.choose k : ℝ) * ((n.descFactorial k : ℝ) * (n.descFactorial (m - k) : ℝ)) /
        ((2 * n).descFactorial m : ℝ) := by
    have h1 : (m.factorial : ℝ) =
        (k.factorial : ℝ) * ((m - k).factorial : ℝ) * (m.choose k : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm.trans (by ring)
    have h2 : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
    have h3 : (n.descFactorial (m - k) : ℝ) =
        ((m - k).factorial : ℝ) * (n.choose (m - k) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n (m - k)
    rw [h2, h3, hdesc_2n, h1]
    field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',
      (Nat.cast_pos.mpr (Nat.factorial_pos (m - k))).ne', hcp.ne',
      (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne']
  have hdesc_2n_le : ((2 * n).descFactorial m : ℝ) ≤ (2 : ℝ) ^ m * (n : ℝ) ^ m := by
    have hnat : (2 * n).descFactorial m ≤ (2 * n) ^ m := by
      rw [Nat.descFactorial_eq_prod_range]
      exact (Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _).trans_eq
        (by rw [Finset.prod_const, Finset.card_range])
    simpa [mul_pow] using (by exact_mod_cast hnat :
      ((2 * n).descFactorial m : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ m)
  have hprod_sub : ∀ r ≤ n, (n.descFactorial r : ℝ) / (n : ℝ) ^ r =
      ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ)) := fun r hr ↦ by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show (n : ℝ) ^ r = ∏ _i ∈ Finset.range r, (n : ℝ) by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hr)]; field_simp [hn_pos.ne']
  let S : Finset (ℕ ⊕ ℕ) := (Finset.range k).disjSum (Finset.range (m - k))
  let f : ℕ ⊕ ℕ → ℝ := Sum.elim (fun i ↦ (i : ℝ) / (n : ℝ)) (fun j ↦ (j : ℝ) / (n : ℝ))
  have hf0 : ∀ x ∈ S, 0 ≤ f x := by
    rintro (i | j) _ <;> simp only [f, Sum.elim_inl, Sum.elim_inr] <;> positivity
  have hf1 : ∀ x ∈ S, f x ≤ 1 := by
    rintro (i | j) hx
    · have hi : i < k := by simpa [S] using hx
      simpa [f] using (div_le_one hn_pos).mpr (by exact_mod_cast hi.le.trans (hk.trans hm))
    · have hj : j < m - k := by simpa [S] using hx
      simpa [f] using (div_le_one hn_pos).mpr
        (by exact_mod_cast hj.le.trans ((Nat.sub_le m k).trans hm))
  have hprod_eq : ∏ x ∈ S, (1 - f x) =
      ((n.descFactorial k : ℝ) * (n.descFactorial (m - k) : ℝ)) / (n : ℝ) ^ m := by
    rw [Finset.prod_disjSum]; dsimp [f]
    rw [← hprod_sub k (hk.trans hm), ← hprod_sub (m - k) ((Nat.sub_le m k).trans hm),
      div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hk]
  have hsum_le : ∑ x ∈ S, f x ≤ (m : ℝ) ^ 2 / (2 * (n : ℝ)) := by
    have h1 : 2 * ∑ i ∈ Finset.range k, i = k * (k - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two k
    have h2 : 2 * ∑ j ∈ Finset.range (m - k), j = (m - k) * (m - k - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two (m - k)
    have h3 : k * (k - 1) ≤ k ^ 2 := by nlinarith [Nat.sub_le k 1]
    have h4 : (m - k) * (m - k - 1) ≤ (m - k) ^ 2 := by nlinarith [Nat.sub_le (m - k) 1]
    have h5 : k ^ 2 + (m - k) ^ 2 ≤ m ^ 2 := by
      have : m = k + (m - k) := (Nat.add_sub_of_le hk).symm; nlinarith
    have hsumR : 2 * (((∑ i ∈ Finset.range k, i) + ∑ j ∈ Finset.range (m - k), j : ℕ) : ℝ) ≤
        (m : ℝ) ^ 2 := by exact_mod_cast (by omega : 2 * (_ + _) ≤ m ^ 2)
    rw [Finset.sum_disjSum]
    simp only [f, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_div, ← add_div]
    push_cast at hsumR ⊢; rw [div_le_div_iff₀ hn_pos (by positivity)]; nlinarith
  have hmain_prod : 1 - (m : ℝ) ^ 2 / (2 * (n : ℝ)) ≤
      ((n.descFactorial k : ℝ) * (n.descFactorial (m - k) : ℝ)) / (n : ℝ) ^ m := by
    rw [← hprod_eq]
    exact (sub_le_sub_left hsum_le 1).trans (one_sub_sum_le_prod_one_sub S f hf0 hf1)
  have h1 : (1 - (m : ℝ) ^ 2 / (2 * (n : ℝ))) * (m.choose k : ℝ) / (2 : ℝ) ^ m ≤
      (m.choose k : ℝ) * (((n.descFactorial k : ℝ) * (n.descFactorial (m - k) : ℝ)) /
        ((2 : ℝ) ^ m * (n : ℝ) ^ m)) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmain_prod (Nat.cast_nonneg _)) (by positivity)).trans_eq
      (by ring)
  have h2 : (m.choose k : ℝ) * (((n.descFactorial k : ℝ) * (n.descFactorial (m - k) : ℝ)) /
        ((2 : ℝ) ^ m * (n : ℝ) ^ m)) ≤
      (m.choose k : ℝ) * ((n.descFactorial k : ℝ) * (n.descFactorial (m - k) : ℝ)) /
        ((2 * n).descFactorial m : ℝ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hdesc_2n_pos hdesc_2n_le
  rw [hratio_eq]; exact h1.trans h2

private def pascalNextAux : ℕ → List ℕ → List ℕ
  | prev, [] => [prev]
  | prev, x :: xs => (prev + x) :: pascalNextAux x xs

private lemma pascalNextAux_getD (prev : ℕ) (r : List ℕ) (k : ℕ) :
    (pascalNextAux prev r).getD k 0 =
      (if k = 0 then prev else r.getD (k - 1) 0) + r.getD k 0 := by
  induction r generalizing prev k with
  | nil => cases k <;> simp [pascalNextAux]
  | cons x xs ih =>
    cases k with
    | zero => simp [pascalNextAux]
    | succ j =>
      simp only [pascalNextAux, List.getD_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel]
      rw [ih x j]; cases j <;> simp

/-- Fast $O(m^2)$ computation of row `m` of Pascal's triangle. -/
def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => pascalNextAux 0 (pascalRow m)

/-- Every entry `(pascalRow m).getD k 0` equals `m.choose k`. -/
theorem pascalRow_getD (m k : ℕ) : (pascalRow m).getD k 0 = m.choose k := by
  induction m generalizing k with
  | zero => cases k <;> simp [pascalRow]
  | succ m ih =>
    rw [pascalRow, pascalNextAux_getD]
    cases k with
    | zero => simpa using ih 0
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih j, ih (j + 1), Nat.choose_succ_succ']

private def pascalWindowCheck : ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | m, r, count + 1 =>
    let lo := (5 * m + 11) / 12; let hi := (11 * m) / 12
    let winSum := (List.range' lo (hi + 1 - lo)).foldl (fun acc k ↦ acc + r.getD k 0) 0
    (637 * 2 ^ m ≤ 1024 * winSum) && pascalWindowCheck (m + 1) (pascalNextAux 0 r) count

private lemma list_foldl_add_eq_sum_map {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma pascalWindowCheck_sound : ∀ count m,
    pascalWindowCheck m (pascalRow m) count = true →
      ∀ x ∈ Finset.Icc m (m + count - 1), 1 ≤ count →
        637 * 2 ^ x ≤
          1024 * ∑ k ∈ Finset.Icc ((5 * x + 11) / 12) ((11 * x) / 12), x.choose k := by
  intro count; induction count with
  | zero => intro m _ _ hm1; omega
  | succ count ih =>
    intro m hcheck x hx _
    simp only [pascalWindowCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases Finset.mem_Icc.mp hx with ⟨hm_le, hx_le⟩
    rcases eq_or_lt_of_le hm_le with hxm | hlt
    · subst x
      have hsum_eq : ∑ k ∈ Finset.Icc ((5 * m + 11) / 12) ((11 * m) / 12), m.choose k =
          (List.range' ((5 * m + 11) / 12) ((11 * m) / 12 + 1 - (5 * m + 11) / 12)).foldl
            (fun acc k ↦ acc + (pascalRow m).getD k 0) 0 := by
        rw [list_foldl_add_eq_sum_map, zero_add]
        have hIcc_eq : (Finset.Icc ((5 * m + 11) / 12) ((11 * m) / 12)).val =
            ↑(List.range' ((5 * m + 11) / 12) ((11 * m) / 12 + 1 - (5 * m + 11) / 12)) := rfl
        rw [Finset.sum_eq_multiset_sum, hIcc_eq, Multiset.map_coe, Multiset.sum_coe]
        congr 1; exact List.map_congr_left fun k _ ↦ (pascalRow_getD m k).symm
      rw [hsum_eq]; exact hcheck.1
    · exact ih (m + 1) (by simpa [pascalRow] using hcheck.2) x
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)

/-- Kernel-verified binomial lower bound for all `6 ≤ m ≤ 46`. -/
theorem sum_choose_five_twelfths_ge_of_Icc {m : ℕ} (hm : m ∈ Finset.Icc 6 46) :
    637 * 2 ^ m ≤ 1024 * ∑ k ∈ Finset.Icc ((5 * m + 11) / 12) ((11 * m) / 12), m.choose k := by
  have hdec : pascalWindowCheck 6 (pascalRow 6) 41 = true := by decide
  exact pascalWindowCheck_sound 41 6 hdec m hm (by decide)

private lemma mem_Icc_five_twelfths_iff (m k : ℕ) :
    k ∈ Finset.Icc ((5 * m + 11) / 12) ((11 * m) / 12) ↔
      5 * m ≤ 12 * k ∧ 12 * k ≤ 11 * m := by
  rw [Finset.mem_Icc, Nat.le_div_iff_mul_le (by decide)]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> omega

private lemma m_sq_and_lt_n_of_le_cj {G : Type*} [CommGroup G] [Fintype G] {m : ℕ}
    (hm6 : 6 ≤ m)
    (hm_le : (m : ℝ) ≤ cjConst (orderAtMostTwoCount G) * Real.sqrt (Fintype.card G : ℝ)) :
    (m : ℝ) ^ 2 ≤ ((1.3229 : ℝ) ^ 2 / 116) * (Fintype.card G : ℝ) ∧ m < Fintype.card G := by
  have hjR : (116 : ℝ) ≤ 111 + 5 * (orderAtMostTwoCount G : ℝ) := by
    have : (1 : ℝ) ≤ (orderAtMostTwoCount G : ℝ) := by
      exact_mod_cast one_le_orderAtMostTwoCount G
    linarith
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), cjConst_sq] at h1
  have hcj := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.3229 ^ 2) (by norm_num) hjR
  have hm_sq := h1.trans (mul_le_mul_of_nonneg_right hcj (Nat.cast_nonneg _))
  have hm6R : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
  exact ⟨hm_sq, by exact_mod_cast (by nlinarith : (m : ℝ) < (Fintype.card G : ℝ))⟩

/-- For `6 ≤ m ≤ 46` and `m ≤ cjConst (orderAtMostTwoCount G) * √|G|`, strictly more than `3 / 5`
of `genDihCardSubsets G m` have `5 * m ≤ 12 * #(genReflPart A) ≤ 11 * m`. -/
theorem card_genDihCardSubsets_filter_five_twelfths_gt_of_le_46 (G : Type*) [CommGroup G]
    [Fintype G] {m : ℕ} (hm6 : 6 ≤ m) (hm46 : m ≤ 46)
    (hm_le : (m : ℝ) ≤ cjConst (orderAtMostTwoCount G) * Real.sqrt (Fintype.card G : ℝ)) :
    (3 / 5 : ℝ) * (#(genDihCardSubsets G m) : ℝ) <
      (#((genDihCardSubsets G m).filter fun A ↦
        5 * m ≤ 12 * #(genReflPart A) ∧ 12 * #(genReflPart A) ≤ 11 * m) : ℝ) := by
  let n : ℕ := Fintype.card G; let S := genDihCardSubsets G m
  let I := Finset.Icc ((5 * m + 11) / 12) ((11 * m) / 12)
  obtain ⟨hm_sq, hm_lt_n⟩ := m_sq_and_lt_n_of_le_cj hm6 hm_le
  have hm2 : m ≤ 2 * n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < (#S : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (genDihCardSubsets_nonempty_of_le hm2))
  have hratio_ge : (1 - (1.3229 : ℝ) ^ 2 / 232) ≤ 1 - (m : ℝ) ^ 2 / (2 * (n : ℝ)) := by
    have : (m : ℝ) ^ 2 / (2 * (n : ℝ)) ≤ (1.3229 : ℝ) ^ 2 / 232 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hprob_eq : (#(S.filter fun A ↦
        5 * m ≤ 12 * #(genReflPart A) ∧ 12 * #(genReflPart A) ≤ 11 * m) : ℝ) / (#S : ℝ) =
      ∑ k ∈ I, ((n.choose k : ℝ) * (n.choose (m - k) : ℝ)) / ((2 * n).choose m : ℝ) := by
    rw [real_filter_card_div_card_eq_hypergeometric m
      (fun k ↦ 5 * m ≤ 12 * k ∧ 12 * k ≤ 11 * m)]
    have hset : {k : ℕ | 5 * m ≤ 12 * k ∧ 12 * k ≤ 11 * m} = (I : Set ℕ) := by
      ext k; rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_Icc_five_twelfths_iff]
    let _ : IsProbabilityMeasure (hypergeometricMeasure (2 * n) n m) :=
      isProbabilityMeasure_hypergeometricMeasure (by omega) hm2
    rw [hset, ← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := by have := (mem_Icc_five_twelfths_iff m k).mp hk; omega
    rw [hypergeometricMeasure_real_singleton (by omega) k,
      ite_eq_left_iff.mpr (fun h ↦ absurd hkm h)]
    dsimp [n]; rw [show 2 * Fintype.card G - Fintype.card G = Fintype.card G by omega]
  have hsum_ge : (1 - (m : ℝ) ^ 2 / (2 * (n : ℝ))) * (∑ k ∈ I, (m.choose k : ℝ)) / (2 : ℝ) ^ m ≤
      ∑ k ∈ I, ((n.choose k : ℝ) * (n.choose (m - k) : ℝ)) / ((2 * n).choose m : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ hypergeometric_choose_ratio_ge ?_ hm_lt_n.le
    have := (mem_Icc_five_twelfths_iff m k).mp hk; omega
  have hbin_ge : (637 / 1024 : ℝ) ≤ (∑ k ∈ I, (m.choose k : ℝ)) / (2 : ℝ) ^ m := by
    have : (637 : ℝ) * (2 : ℝ) ^ m ≤ 1024 * ∑ k ∈ I, (m.choose k : ℝ) := by
      exact_mod_cast sum_choose_five_twelfths_ge_of_Icc (Finset.mem_Icc.mpr ⟨hm6, hm46⟩)
    rw [le_div_iff₀ (by positivity)]; linarith
  have hcomb : (1 - (1.3229 : ℝ) ^ 2 / 232) * (637 / 1024 : ℝ) ≤
      (1 - (m : ℝ) ^ 2 / (2 * (n : ℝ))) * (∑ k ∈ I, (m.choose k : ℝ)) / (2 : ℝ) ^ m := by
    rw [mul_div_assoc]
    exact mul_le_mul hratio_ge hbin_ge (by norm_num) (by linarith)
  refine (lt_div_iff₀ hS_pos).mp ?_; rw [hprob_eq]
  exact (by norm_num : (3 / 5 : ℝ) < (1 - (1.3229 : ℝ) ^ 2 / 232) * (637 / 1024 : ℝ)).trans_le
    (hcomb.trans hsum_ge)

/-- Unified `5 * m / 12 ≤ k ≤ 11 * m / 12` window lower bound for all `6 ≤ m ≤ c_j * √|G|`. -/
theorem card_genDihCardSubsets_filter_five_twelfths_gt (G : Type*) [CommGroup G] [Fintype G]
    {m : ℕ} (hm6 : 6 ≤ m)
    (hm_le : (m : ℝ) ≤ cjConst (orderAtMostTwoCount G) * Real.sqrt (Fintype.card G : ℝ)) :
    (3 / 5 : ℝ) * (#(genDihCardSubsets G m) : ℝ) <
      (#((genDihCardSubsets G m).filter fun A ↦
        5 * m ≤ 12 * #(genReflPart A) ∧ 12 * #(genReflPart A) ≤ 11 * m) : ℝ) := by
  by_cases hm46 : m ≤ 46
  · exact card_genDihCardSubsets_filter_five_twelfths_gt_of_le_46 G hm6 hm46 hm_le
  · have hm_lt := (m_sq_and_lt_n_of_le_cj hm6 hm_le).2
    exact card_genDihCardSubsets_filter_five_twelfths_gt_of_ge_47 G (by omega) (by omega)

end SmallMWindow

/-! ### 3. Deterministic Collision Criterion Wrapper and Main Theorems -/

section MainTheorems

/-- The deterministic collision-MSTD sufficiency predicate (`withcol`) for a finite subset `A`
of `GeneralizedDihedral G`. -/
def SatisfiesCollisionMSTD {G : Type*} [CommGroup G]
    (A : Finset (GeneralizedDihedral G)) : Prop :=
  1 ≤ #(genReflPart A) ∧ #(genReflPart A) < #A ∧
    3 * (#(genReflPart A) : ℝ) ^ 2 - 4 * (#A : ℝ) * (#(genReflPart A) : ℝ) +
      (#A : ℝ) ^ 2 + 2 * collisionHalfCount A ≤ 0

/-- Definitional unfolding of `SatisfiesCollisionMSTD`. -/
theorem satisfiesCollisionMSTD_def {G : Type*} [CommGroup G]
    (A : Finset (GeneralizedDihedral G)) :
    SatisfiesCollisionMSTD A =
      (1 ≤ #(genReflPart A) ∧ #(genReflPart A) < #A ∧
        3 * (#(genReflPart A) : ℝ) ^ 2 - 4 * (#A : ℝ) * (#(genReflPart A) : ℝ) +
          (#A : ℝ) ^ 2 + 2 * collisionHalfCount A ≤ 0) := by rfl

/-- Characterization of `SatisfiesCollisionMSTD`. -/
@[simp, grind =]
theorem satisfiesCollisionMSTD_iff {G : Type*} [CommGroup G]
    (A : Finset (GeneralizedDihedral G)) :
    SatisfiesCollisionMSTD A ↔
      1 ≤ #(genReflPart A) ∧ #(genReflPart A) < #A ∧
        3 * (#(genReflPart A) : ℝ) ^ 2 - 4 * (#A : ℝ) * (#(genReflPart A) : ℝ) +
          (#A : ℝ) ^ 2 + 2 * collisionHalfCount A ≤ 0 := by rfl

/-- Every subset satisfying `SatisfiesCollisionMSTD` is product-dominant (MSTD). -/
theorem SatisfiesCollisionMSTD.isMulDominant {G : Type*} [CommGroup G] [DecidableEq G]
    {A : Finset (GeneralizedDihedral G)} (h : SatisfiesCollisionMSTD A) :
    A.IsMulDominant := by
  rw [satisfiesCollisionMSTD_iff] at h; exact isMulDominant_of_collision_bound A h.1 h.2.1 h.2.2

private lemma satisfiesCollisionMSTD_of_five_twelfths_bound {G : Type*} [CommGroup G]
    {A : Finset (GeneralizedDihedral G)} (hm : 6 ≤ #A)
    (hlo : 5 * #A ≤ 12 * #(genReflPart A)) (hhi : 12 * #(genReflPart A) ≤ 11 * #A)
    (hcol : collisionHalfCount A ≤ (7 / 96 : ℝ) * (#A : ℝ) ^ 2) :
    SatisfiesCollisionMSTD A := by
  rw [satisfiesCollisionMSTD_iff]; refine ⟨by omega, by omega, ?_⟩
  have hloR : 5 * (#A : ℝ) ≤ 12 * (#(genReflPart A) : ℝ) := by exact_mod_cast hlo
  have hhiR : 12 * (#(genReflPart A) : ℝ) ≤ 11 * (#A : ℝ) := by exact_mod_cast hhi
  have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 12 * (#(genReflPart A) : ℝ) - 5 * #A)
    (by linarith : 12 * (#(genReflPart A) : ℝ) - 11 * #A ≤ 0)
  linarith

private lemma satisfiesCollisionMSTD_of_eps_window {G : Type*} [CommGroup G]
    {A : Finset (GeneralizedDihedral G)} {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₆ : ε₁ < 1 / 6)
    (hm : 1 ≤ #A) (hlo : (1 / 2 - ε₁) * (#A : ℝ) ≤ (#(genReflPart A) : ℝ))
    (hhi : (#(genReflPart A) : ℝ) ≤ (1 / 2 + ε₁) * (#A : ℝ))
    (hcol : collisionHalfCount A ≤ (1 / 8 - ε₁ / 2 - 3 * ε₁ ^ 2 / 2) * (#A : ℝ) ^ 2) :
    SatisfiesCollisionMSTD A := by
  have hmR : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < (#(genReflPart A) : ℝ) := by nlinarith
  have hk1 : 1 ≤ #(genReflPart A) := by
    by_contra hk0
    have hk_eq : #(genReflPart A) = 0 := (by omega)
    rw [hk_eq, Nat.cast_zero] at hk_pos; exact lt_irrefl 0 hk_pos
  rw [satisfiesCollisionMSTD_iff]
  refine ⟨hk1, by exact_mod_cast (by nlinarith : (#(genReflPart A) : ℝ) < #A), ?_⟩
  have hprod : 3 * ((#(genReflPart A) : ℝ) - (1 / 2 - ε₁) * (#A : ℝ)) *
      ((#(genReflPart A) : ℝ) - (5 / 6 + ε₁) * (#A : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (by linarith)) (by nlinarith)
  linarith

private lemma card_filter_collisionHalfCount_gt_le {G : Type*} [CommGroup G] [Fintype G]
    {m : ℕ} (hm2 : m ≤ 2 * Fintype.card G) {thr : ℝ} (hthr : 0 < thr)
    [DecidablePred (fun A : Finset (GeneralizedDihedral G) ↦ thr < collisionHalfCount A)] :
    (#((genDihCardSubsets G m).filter fun A ↦ thr < collisionHalfCount A) : ℝ) ≤
      (expectationUniformFinset (genDihCardSubsets G m) collisionHalfCount / thr) *
        (#(genDihCardSubsets G m) : ℝ) := by
  classical
  let S := genDihCardSubsets G m; let μ := uniformOn (S : Set (Finset (GeneralizedDihedral G)))
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (collisionHalfCount_nonneg (G := G)))
    (Finset.integrable_uniformOn_finset S collisionHalfCount) thr
  rw [← expectationUniformFinset_eq_integral S collisionHalfCount] at hmarkov
  have hreal_eq : μ.real {A | thr ≤ collisionHalfCount A} =
      (#(S.filter fun A ↦ thr ≤ collisionHalfCount A) : ℝ) / (#S : ℝ) := by
    have hmap : μ.real {A | thr ≤ collisionHalfCount A} =
        (μ.map collisionHalfCount).real (Set.Ici thr) := by
      simp only [measureReal_def]
      rw [Measure.map_apply_of_aemeasurable (Finset.aemeasurable_uniformOn_finset S _)
        measurableSet_Ici]; rfl
    rw [hmap, Finset.measureReal_map_uniformOn_finset_apply S collisionHalfCount
      measurableSet_Ici]; rfl
  rw [hreal_eq] at hmarkov
  have hS_pos : (0 : ℝ) < (#S : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (genDihCardSubsets_nonempty_of_le hm2))
  have hcard_le : (#(S.filter fun A ↦ thr < collisionHalfCount A) : ℝ) ≤
      (#(S.filter fun A ↦ thr ≤ collisionHalfCount A) : ℝ) := by
    exact_mod_cast Finset.card_le_card fun A hA ↦ by
      simp only [Finset.mem_filter] at hA ⊢; exact ⟨hA.1, le_of_lt hA.2⟩
  exact hcard_le.trans ((div_le_iff₀ hS_pos).mp ((le_div_iff₀' hthr).mpr hmarkov))

private lemma eps_window_collision_bad_bound {G : Type*} [CommGroup G] [Fintype G]
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * Fintype.card G) {ε₁ : ℝ} (hε₀ : 0 < ε₁)
    (hε₆ : ε₁ < 1 / 6) :
    (#(genDihCardSubsets G m) : ℝ) -
        (1 / (4 * ε₁ ^ 2 * (m : ℝ)) +
          expectationUniformFinset (genDihCardSubsets G m) collisionHalfCount /
            ((1 / 8 - ε₁ / 2 - 3 * ε₁ ^ 2 / 2) * (m : ℝ) ^ 2)) *
          (#(genDihCardSubsets G m) : ℝ) ≤
      (#(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
        (genDihCardSubsets G m)) : ℝ) := by
  classical
  let S := genDihCardSubsets G m; let T₁ : ℝ := 1 / 8 - ε₁ / 2 - 3 * ε₁ ^ 2 / 2
  have hT₁_pos : 0 < T₁ := by dsimp [T₁]; nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hS_pos : (0 : ℝ) < (#S : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (genDihCardSubsets_nonempty_of_le hm2))
  let P_bad : ℕ → Prop := fun k ↦
    ¬ ((1 / 2 - ε₁) * (m : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 / 2 + ε₁) * (m : ℝ))
  let BadW := S.filter fun A ↦ P_bad #(genReflPart A)
  let BadC := S.filter fun A ↦ T₁ * (m : ℝ) ^ 2 < collisionHalfCount A
  have hBadW_le : (#BadW : ℝ) ≤ (1 / (4 * ε₁ ^ 2 * (m : ℝ))) * (#S : ℝ) := by
    refine (div_le_iff₀ hS_pos).mp ?_
    rw [real_filter_card_div_card_eq_hypergeometric m P_bad]
    have hsub : {k : ℕ | P_bad k} ⊆ {k : ℕ | ε₁ * (m : ℝ) ≤ |(k : ℝ) - (m : ℝ) / 2|} := by
      intro k hk
      simp only [Set.mem_ofPred_eq, P_bad, not_and_or, not_le, le_abs, neg_sub] at hk ⊢
      rcases hk with hk | hk <;> [right; left] <;> linarith
    let _ : IsProbabilityMeasure
        (hypergeometricMeasure (2 * Fintype.card G) (Fintype.card G) m) :=
      isProbabilityMeasure_hypergeometricMeasure (by omega) hm2
    exact ((measureReal_mono hsub (measure_ne_top _ _)).trans
      (hypergeometricMeasure_real_abs_sub_ge_le hm2 (t := ε₁ * (m : ℝ))
        (by positivity))).trans_eq (by field_simp [hε₀.ne', hm_pos.ne'])
  have hBadC_le := card_filter_collisionHalfCount_gt_le (G := G) (m := m) hm2
    (thr := T₁ * (m : ℝ) ^ 2) (by positivity)
  let Good := @Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _) S
  have hcov : S ⊆ Good ∪ (BadW ∪ BadC) := fun A hA ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Good, BadW, BadC]
    by_cases hW : (1 / 2 - ε₁) * (m : ℝ) ≤ (#(genReflPart A) : ℝ) ∧
        (#(genReflPart A) : ℝ) ≤ (1 / 2 + ε₁) * (m : ℝ)
    · by_cases hC : collisionHalfCount A ≤ T₁ * (m : ℝ) ^ 2
      · have hmA : #A = m := mem_genDihCardSubsets_iff.mp hA
        exact Or.inl ⟨hA, satisfiesCollisionMSTD_of_eps_window hε₀ hε₆ (by omega)
          (by simpa [hmA] using hW.1) (by simpa [hmA] using hW.2) (by simpa [hmA, T₁] using hC)⟩
      · exact Or.inr (Or.inr ⟨hA, not_le.mp hC⟩)
    · exact Or.inr (Or.inl ⟨hA, hW⟩)
  have hcard_S : (#S : ℝ) ≤ (#Good : ℝ) + (#BadW : ℝ) + (#BadC : ℝ) := by
    have := Finset.card_le_card hcov; have := Finset.card_union_le Good (BadW ∪ BadC)
    have := Finset.card_union_le BadW BadC; exact_mod_cast (by omega : #S ≤ #Good + #BadW + #BadC)
  change (#S : ℝ) - (1 / (4 * ε₁ ^ 2 * (m : ℝ)) +
    expectationUniformFinset S collisionHalfCount / (T₁ * (m : ℝ) ^ 2)) * (#S : ℝ) ≤ (#Good : ℝ)
  linarith

private lemma card_filter_satisfied_le_mulDominantCardCount (G : Type*) [CommGroup G] [Fintype G]
    (m : ℕ) :
    #(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _) (genDihCardSubsets G m)) ≤
      Group.mulDominantCardCount (GeneralizedDihedral G) m := by
  classical
  rw [Group.mulDominantCardCount_eq_card_filter, ← genDihCardSubsets_def]
  refine Finset.card_le_card fun A hA ↦ ?_
  rw [Finset.mem_filter] at hA ⊢; exact ⟨hA.1, hA.2.isMulDominant⟩

private lemma divDominantCardCount_lt_mulDominantCardCount_of_half_lt (G : Type*) [CommGroup G]
    [Fintype G] (m : ℕ)
    (hhalf : #(genDihCardSubsets G m) <
      2 * #(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
        (genDihCardSubsets G m))) :
    Group.divDominantCardCount (GeneralizedDihedral G) m <
      Group.mulDominantCardCount (GeneralizedDihedral G) m := by
  have hmul_ge := card_filter_satisfied_le_mulDominantCardCount G m
  have hpart := Group.mulDominantCardCount_add_divDominantCardCount_add_balanced
    (GeneralizedDihedral G) m
  rw [GeneralizedDihedral.card_eq_two_mul, ← card_genDihCardSubsets G m] at hpart; omega

private lemma card_filter_isDivDominant_lt_isMulDominant_of_half_lt (G : Type*) [CommGroup G]
    [Fintype G] [DecidableEq G] (m : ℕ)
    (hhalf : #(genDihCardSubsets G m) <
      2 * #(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
        (genDihCardSubsets G m))) :
    #((genDihCardSubsets G m).filter Finset.IsDivDominant) <
      #((genDihCardSubsets G m).filter Finset.IsMulDominant) := by
  rw [genDihCardSubsets_def, ← Group.divDominantCardCount_eq_card_filter,
    ← Group.mulDominantCardCount_eq_card_filter]
  exact divDominantCardCount_lt_mulDominantCardCount_of_half_lt G m hhalf

/-- Strictly more than half of `genDihCardSubsets G m` satisfy `SatisfiesCollisionMSTD` whenever
`6 ≤ m ≤ cjConst (orderAtMostTwoCount G) * √|G|`. -/
theorem smallm_collision_count {G : Type*} [CommGroup G] [Fintype G] {m : ℕ} (hm6 : 6 ≤ m)
    (hm_le : (m : ℝ) ≤ cjConst (orderAtMostTwoCount G) * Real.sqrt (Fintype.card G : ℝ)) :
    #(genDihCardSubsets G m) <
      2 * #(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
        (genDihCardSubsets G m)) := by
  classical
  let n : ℕ := Fintype.card G; let j : ℕ := orderAtMostTwoCount G; let S := genDihCardSubsets G m
  let W := S.filter fun A ↦ 5 * m ≤ 12 * #(genReflPart A) ∧ 12 * #(genReflPart A) ≤ 11 * m
  let Bad := S.filter fun A ↦ (7 / 96 : ℝ) * (m : ℝ) ^ 2 < collisionHalfCount A
  have hm2 : m ≤ 2 * n := by have := (m_sq_and_lt_n_of_le_cj hm6 hm_le).2; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_gt := card_genDihCardSubsets_filter_five_twelfths_gt G hm6 hm_le
  have hexp_le : expectationUniformFinset S collisionHalfCount ≤
      ((1.3229 : ℝ) ^ 2 / 288) * (m : ℝ) ^ 2 := by
    have hm_sq_j : (m : ℝ) ^ 2 ≤ ((1.3229 : ℝ) ^ 2 / (111 + 5 * (j : ℝ))) * (n : ℝ) := by
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), cjConst_sq] at h2
    have hj_pos : (0 : ℝ) < 111 + 5 * (j : ℝ) := by positivity
    refine (expectation_collisionHalfCount_le_c2Const G hm6 hm2).trans ?_
    rw [c2Const_def, div_le_iff₀ hn_pos]
    have hmul : ((111 + 5 * (j : ℝ)) / 288) * (m : ℝ) ^ 2 ≤
        ((1.3229 : ℝ) ^ 2 / 288) * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hm_sq_j (by positivity : 0 ≤ (111 + 5 * (j : ℝ)) / 288)
      refine h1.trans_eq ?_
      field_simp [hj_pos.ne']
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (m : ℝ) ^ 2)
    refine le_trans (le_of_eq (by ring)) (hmul2.trans_eq (by ring))
  have hthr_pos : (0 : ℝ) < (7 / 96 : ℝ) * (m : ℝ) ^ 2 := by positivity
  have hBad_le : (#Bad : ℝ) ≤ (1 / 10 : ℝ) * (#S : ℝ) := by
    have hratio : expectationUniformFinset S collisionHalfCount / ((7 / 96 : ℝ) * (m : ℝ) ^ 2) ≤
        1 / 10 := (div_le_iff₀ hthr_pos).mpr (hexp_le.trans (by nlinarith [sq_pos_of_pos hm_pos]))
    exact (card_filter_collisionHalfCount_gt_le hm2 hthr_pos).trans
      (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))
  let Good := S.filter SatisfiesCollisionMSTD
  have hsub : W \ Bad ⊆ Good := fun A hA ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hA
    rcases hA with ⟨⟨hAS, hlo, hhi⟩, hnotBad⟩
    have hmA : #A = m := mem_genDihCardSubsets_iff.mp hAS
    exact Finset.mem_filter.mpr ⟨hAS, satisfiesCollisionMSTD_of_five_twelfths_bound
      (by omega) (by simpa [hmA] using hlo) (by simpa [hmA] using hhi)
      (by simpa [hmA] using not_lt.mp fun h ↦ hnotBad ⟨hAS, h⟩)⟩
  have hcard_Good : (#W : ℝ) - (#Bad : ℝ) ≤ (#Good : ℝ) := by
    have hcov : W ⊆ (W \ Bad) ∪ Bad := fun A hA ↦ by
      by_cases hB : A ∈ Bad <;> simp [hA, hB]
    have := Finset.card_le_card hcov; have := Finset.card_union_le (W \ Bad) Bad
    have := Finset.card_le_card hsub
    have : (#W : ℝ) ≤ (#Good : ℝ) + (#Bad : ℝ) := by exact_mod_cast (by omega : #W ≤ #Good + #Bad)
    linarith
  exact_mod_cast (by linarith : (#S : ℝ) < 2 * (#Good : ℝ))

/-- **Theorem `smallm`**: if `6 ≤ m ≤ c_j * √|G|` where `c_j = 1.3229 / √(111 + 5j)`, then
`GeneralizedDihedral G` has strictly more MSTD subsets than MDTS subsets of size `m`. -/
theorem smallm {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {m : ℕ} (hm6 : 6 ≤ m)
    (hm_le : (m : ℝ) ≤ cjConst (orderAtMostTwoCount G) * Real.sqrt (Fintype.card G : ℝ)) :
    #((genDihCardSubsets G m).filter Finset.IsDivDominant) <
        #((genDihCardSubsets G m).filter Finset.IsMulDominant) ∧
      Group.divDominantCardCount (GeneralizedDihedral G) m <
        Group.mulDominantCardCount (GeneralizedDihedral G) m :=
  ⟨card_filter_isDivDominant_lt_isMulDominant_of_half_lt G m (smallm_collision_count hm6 hm_le),
    divDominantCardCount_lt_mulDominantCardCount_of_half_lt G m
      (smallm_collision_count hm6 hm_le)⟩

private lemma largen_arith {c η ε₁ T₁ : ℝ} {j m : ℕ} (hc₀ : 0 < c)
    (hη_eq : η = 1 / 2 - (7 / 4) * c ^ 2) (hε₁_pos : 0 < ε₁) (hε₁_le12 : ε₁ ≤ 1 / 12)
    (hε₁_leη : ε₁ ≤ η / 8) (hT₁_eq : T₁ = 1 / 8 - ε₁ / 2 - 3 * ε₁ ^ 2 / 2)
    (hm1 : 1 ≤ m) (hm_gt : max (1 / (ε₁ ^ 2 * η)) (20 * (1 + (j : ℝ)) / η) < (m : ℝ)) :
    1 / (4 * ε₁ ^ 2 * (m : ℝ)) +
      ((7 / 32 + 1 / (m : ℝ) + 5 * (j : ℝ) / (8 * (m : ℝ) ^ 2)) * c ^ 2 * (m : ℝ) ^ 2) /
        (T₁ * (m : ℝ) ^ 2) < 1 / 2 ∧ 0 < T₁ ∧ ε₁ < 1 / 6 := by
  have hη_pos : 0 < η := by nlinarith
  have hη_lt : η < 1 / 2 := by nlinarith
  have hT₁_gt : (1 - η) / 8 < T₁ := by
    have : 3 * ε₁ ^ 2 / 2 ≤ (1 / 8 : ℝ) * ε₁ := (by nlinarith); linarith
  have hT₁_ge16 : (1 / 16 : ℝ) ≤ T₁ := by
    have : ε₁ / 2 + 3 * ε₁ ^ 2 / 2 ≤ (1 / 12 : ℝ) / 2 + 3 * (1 / 12 : ℝ) ^ 2 / 2 := (by nlinarith)
    linarith
  have hT₁_pos : 0 < T₁ := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hpW_lt : 1 / (4 * ε₁ ^ 2 * (m : ℝ)) < η / 4 := by
    have := (div_lt_iff₀' (by positivity : 0 < ε₁ ^ 2 * η)).mp ((le_max_left _ _).trans_lt hm_gt)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hmain : (7 / 32 : ℝ) * c ^ 2 / T₁ < 1 / 2 - η / 2 := by
    have hnum_eq : (7 / 32 : ℝ) * c ^ 2 = (1 / 8 : ℝ) * (1 / 2 - η) := by linarith
    have h1 : (1 / 8 : ℝ) * (1 / 2 - η) ≤ (1 / 2 - η / 2) * ((1 - η) / 8) := by nlinarith
    rw [hnum_eq, div_lt_iff₀ hT₁_pos]
    exact h1.trans_lt (mul_lt_mul_of_pos_left hT₁_gt (by linarith))
  have herr : (1 / (m : ℝ) + 5 * (j : ℝ) / (8 * (m : ℝ) ^ 2)) * c ^ 2 / T₁ < η / 4 := by
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hj_bound : 5 * (j : ℝ) / (8 * (m : ℝ) ^ 2) ≤ (j : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      have := mul_le_mul_of_nonneg_left (by nlinarith : 5 * (m : ℝ) ≤ 8 * (m : ℝ) ^ 2)
        (Nat.cast_nonneg j)
      linarith
    have hsum_m : 1 / (m : ℝ) + 5 * (j : ℝ) / (8 * (m : ℝ) ^ 2) ≤ (1 + (j : ℝ)) / (m : ℝ) := by
      rw [add_div]; linarith
    have hratio_cT : c ^ 2 / T₁ < 5 := by rw [div_lt_iff₀ hT₁_pos]; nlinarith
    have h5_lt : 5 * ((1 + (j : ℝ)) / (m : ℝ)) < η / 4 := by
      have := (div_lt_iff₀' hη_pos).mp ((le_max_right _ _).trans_lt hm_gt)
      rw [mul_div_assoc', div_lt_div_iff₀ hm_pos (by norm_num)]; linarith
    have h1 := mul_le_mul hsum_m hratio_cT.le (by positivity) (by positivity)
    rw [mul_div_assoc]; exact h1.trans_lt (by linarith)
  have hsplit : ((7 / 32 + 1 / (m : ℝ) + 5 * (j : ℝ) / (8 * (m : ℝ) ^ 2)) * c ^ 2 *
      (m : ℝ) ^ 2) / (T₁ * (m : ℝ) ^ 2) = (7 / 32 : ℝ) * c ^ 2 / T₁ +
        (1 / (m : ℝ) + 5 * (j : ℝ) / (8 * (m : ℝ) ^ 2)) * c ^ 2 / T₁ := by
    field_simp [hm_pos.ne', hT₁_pos.ne']; ring
  exact ⟨by linarith, hT₁_pos, by linarith⟩

/-- Counting form of **Theorem `largen`**: for fixed `j : ℕ` and `ε > 0`, there exists `n₀` such
that for every finite commutative group `G : Type u` with `n₀ ≤ |G|`, `orderAtMostTwoCount G ≤ j`,
and `6 ≤ m ≤ (√(2 / 7) - ε) * √|G|`, strictly more than half of `genDihCardSubsets G m` satisfy
`SatisfiesCollisionMSTD`. -/
theorem largen_collision_count.{u} (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (G : Type u) [CommGroup G] [Fintype G] (m : ℕ),
      n₀ ≤ Fintype.card G → orderAtMostTwoCount G ≤ j → 6 ≤ m →
        (m : ℝ) ≤ (Real.sqrt (2 / 7) - ε) * Real.sqrt (Fintype.card G : ℝ) →
          #(genDihCardSubsets G m) <
            2 * #(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
              (genDihCardSubsets G m)) := by
  by_cases hε_big : Real.sqrt (2 / 7) ≤ ε
  · refine ⟨1, fun G _ _ m _ _ hm6 hm_le ↦ ?_⟩; exfalso
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε_big)
      (Real.sqrt_nonneg (Fintype.card G : ℝ))
    have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
    linarith
  have hc_pos : 0 < Real.sqrt (2 / 7) - ε := sub_pos.mpr (not_le.mp hε_big)
  let c : ℝ := Real.sqrt (2 / 7) - ε
  have hc_sq_lt : c ^ 2 < 2 / 7 := (pow_lt_pow_left₀ (sub_lt_self _ hε) hc_pos.le
    (by decide : 2 ≠ 0)).trans_eq (Real.sq_sqrt (by norm_num))
  let η : ℝ := 1 / 2 - (7 / 4) * c ^ 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let ε₁ : ℝ := min (1 / 12) (η / 8)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by linarith)
  let T₁ : ℝ := 1 / 8 - ε₁ / 2 - 3 * ε₁ ^ 2 / 2
  let M₀ : ℕ := max 6 (Nat.ceil (max (1 / (ε₁ ^ 2 * η)) (20 * (1 + (j : ℝ)) / η)) + 1)
  have hcj_pos : 0 < cjConst j := cjConst_pos j
  let n₀ : ℕ := Nat.ceil ((M₀ : ℝ) ^ 2 / (cjConst j) ^ 2) + 1
  refine ⟨n₀, fun G _ _ m hn_ge hj_le hm6 hm_le ↦ ?_⟩
  by_cases hsmall : (m : ℝ) ≤ cjConst (orderAtMostTwoCount G) * Real.sqrt (Fintype.card G : ℝ)
  · exact smallm_collision_count hm6 hsmall
  have hcj_le : cjConst j ≤ cjConst (orderAtMostTwoCount G) := by
    rw [cjConst_def, cjConst_def]
    have : (orderAtMostTwoCount G : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_le
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by linarith))
  have hm_gt_M₀ : (M₀ : ℝ) < (m : ℝ) := by
    have hn₀_lt : (M₀ : ℝ) ^ 2 / (cjConst j) ^ 2 < (n₀ : ℝ) := by
      have := Nat.le_ceil ((M₀ : ℝ) ^ 2 / (cjConst j) ^ 2); push_cast [n₀]; linarith
    have hn_geR : (n₀ : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hn_ge
    have hsq : (M₀ : ℝ) ^ 2 < (cjConst j * Real.sqrt (Fintype.card G : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have := (div_lt_iff₀' (sq_pos_of_pos hcj_pos)).mp hn₀_lt
      have := mul_le_mul_of_nonneg_left hn_geR (sq_nonneg (cjConst j)); linarith
    have hbig := (mul_le_mul_of_nonneg_right hcj_le (Real.sqrt_nonneg _)).trans_lt
      (not_le.mp hsmall)
    exact (lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hcj_pos.le (Real.sqrt_nonneg _)) hsq).trans hbig
  have hm_sq_le : (m : ℝ) ^ 2 ≤ c ^ 2 * (Fintype.card G : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
  have hm2 : m ≤ 2 * Fintype.card G := by
    have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
    have := mul_le_mul_of_nonneg_right hc_sq_lt.le (Nat.cast_nonneg (Fintype.card G))
    have : m < Fintype.card G := by
      exact_mod_cast (by nlinarith : (m : ℝ) < (Fintype.card G : ℝ))
    omega
  have hm_gt_ceil : max (1 / (ε₁ ^ 2 * η)) (20 * (1 + (j : ℝ)) / η) < (m : ℝ) := by
    have hM₀ : Nat.ceil (max (1 / (ε₁ ^ 2 * η)) (20 * (1 + (j : ℝ)) / η)) < M₀ := by omega
    exact ((Nat.le_ceil _).trans_lt (by exact_mod_cast hM₀)).trans hm_gt_M₀
  obtain ⟨harith, hT₁_pos, hε₁_lt6⟩ := largen_arith hc_pos rfl hε₁_pos
    (min_le_left _ _) (min_le_right _ _) rfl (by omega) hm_gt_ceil
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_j : expectationUniformFinset (genDihCardSubsets G m) collisionHalfCount ≤
      (7 / 32 + 1 / (m : ℝ) + 5 * (j : ℝ) / (8 * (m : ℝ) ^ 2)) * c ^ 2 * (m : ℝ) ^ 2 := by
    have hjR : (orderAtMostTwoCount G : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_le
    have hcoeff : 7 / 32 + 1 / (m : ℝ) + 5 * (orderAtMostTwoCount G : ℝ) / (8 * (m : ℝ) ^ 2) ≤
        7 / 32 + 1 / (m : ℝ) + 5 * (j : ℝ) / (8 * (m : ℝ) ^ 2) := by gcongr
    have hm4 : (m : ℝ) ^ 4 ≤ c ^ 2 * (Fintype.card G : ℝ) * (m : ℝ) ^ 2 := by
      rw [show (m : ℝ) ^ 4 = (m : ℝ) ^ 2 * (m : ℝ) ^ 2 by ring]; gcongr
    exact (expectation_collisionHalfCount_le G (by omega) hm2).trans ((div_le_iff₀ hn_pos).mpr
      ((mul_le_mul hcoeff hm4 (by positivity) (by positivity)).trans_eq (by ring)))
  have hdiv := div_le_div_of_nonneg_right hexp_j (by positivity : (0 : ℝ) ≤ T₁ * (m : ℝ) ^ 2)
  have hS_pos : (0 : ℝ) < (#(genDihCardSubsets G m) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (genDihCardSubsets_nonempty_of_le hm2))
  have hgood := eps_window_collision_bad_bound (G := G) (by omega) hm2 hε₁_pos hε₁_lt6
  have h1 := mul_lt_mul_of_pos_right (by
    linarith : (1 / 2 : ℝ) < 1 - (1 / (4 * ε₁ ^ 2 * (m : ℝ)) +
      expectationUniformFinset (genDihCardSubsets G m) collisionHalfCount /
        (T₁ * (m : ℝ) ^ 2))) hS_pos
  exact_mod_cast (by change _ ≤ _ at hgood; linarith : (#(genDihCardSubsets G m) : ℝ) <
    2 * (#(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
      (genDihCardSubsets G m)) : ℝ))

/-- **Theorem `largen`**: for fixed `j : ℕ` and `ε > 0`, there exists `n₀` such that whenever
`n₀ ≤ |G|`, `orderAtMostTwoCount G ≤ j`, and `6 ≤ m ≤ (√(2 / 7) - ε) * √|G|`,
`GeneralizedDihedral G` has strictly more MSTD subsets than MDTS subsets of size `m`. -/
theorem largen.{u} (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (G : Type u) [CommGroup G] [Fintype G] (m : ℕ),
      n₀ ≤ Fintype.card G → orderAtMostTwoCount G ≤ j → 6 ≤ m →
        (m : ℝ) ≤ (Real.sqrt (2 / 7) - ε) * Real.sqrt (Fintype.card G : ℝ) →
          Group.divDominantCardCount (GeneralizedDihedral G) m <
              Group.mulDominantCardCount (GeneralizedDihedral G) m ∧
            ∀ [DecidableEq G],
              #((genDihCardSubsets G m).filter Finset.IsDivDominant) <
                #((genDihCardSubsets G m).filter Finset.IsMulDominant) := by
  obtain ⟨n₀, hn₀⟩ := largen_collision_count.{u} j hε
  refine ⟨n₀, fun G _ _ m hn hj hm6 hm_le ↦ ?_⟩
  have hcnt := hn₀ G m hn hj hm6 hm_le
  exact ⟨divDominantCardCount_lt_mulDominantCardCount_of_half_lt G m hcnt,
    fun [DecidableEq G] ↦ card_filter_isDivDominant_lt_isMulDominant_of_half_lt G m hcnt⟩

/-- Counting form of **Theorem `evensmallerm`**: for any `ε > 0`, there exist `m_eps : ℕ` and
`c_eps : ℕ → ℝ` (`c_eps j > 0`) such that for all `G : Type u` and `m` with `m_eps ≤ m` and
`m ≤ c_eps (orderAtMostTwoCount G) * √|G|`, at least a `1 - ε` proportion of
`genDihCardSubsets G m` satisfies `SatisfiesCollisionMSTD`. -/
theorem evensmallerm_collision_count.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ m_eps : ℕ, ∃ c_eps : ℕ → ℝ, (∀ j, 0 < c_eps j) ∧
      ∀ (G : Type u) [CommGroup G] [Fintype G] (m : ℕ),
        m_eps ≤ m →
        (m : ℝ) ≤ c_eps (orderAtMostTwoCount G) * Real.sqrt (Fintype.card G : ℝ) →
          (1 - ε) * (#(genDihCardSubsets G m) : ℝ) ≤
            (#(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
              (genDihCardSubsets G m)) : ℝ) := by
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  let m_eps : ℕ := max 6 (Nat.ceil (72 / δ) + 1)
  let c_eps : ℕ → ℝ := fun j ↦ Real.sqrt ((7 / 96 : ℝ) * (δ / 2) / c2Const j)
  have hc_pos : ∀ j, 0 < c_eps j := fun j ↦
    Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (by linarith)) (c2Const_pos j))
  refine ⟨m_eps, c_eps, hc_pos, fun G _ _ m hm_ge hm_le ↦ ?_⟩
  let n : ℕ := Fintype.card G; let j : ℕ := orderAtMostTwoCount G
  have hm6 : 6 ≤ m := (le_max_left _ _).trans hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_sq_lt : (c_eps j) ^ 2 < 1 := by
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (c2Const_pos j).le)]
    have hc2_ge : (111 / 288 : ℝ) ≤ c2Const j := by
      rw [c2Const_def]; have : (0 : ℝ) ≤ 5 * (j : ℝ) := (by positivity); linarith
    exact (div_le_div₀ (by norm_num) (by linarith [min_le_right ε (1 / 2)] :
      (7 / 96 : ℝ) * (δ / 2) ≤ 7 / 384) (by norm_num) hc2_ge).trans_lt (by norm_num)
  have hm_sq_le : (m : ℝ) ^ 2 ≤ (c_eps j) ^ 2 * (n : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
  have hm2 : m ≤ 2 * n := by
    have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
    have : m < n := by exact_mod_cast (by nlinarith : (m : ℝ) < (n : ℝ))
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpW_le : 1 / (4 * (1 / 12 : ℝ) ^ 2 * (m : ℝ)) ≤ δ / 2 := by
    have hceil_lt : Nat.ceil (72 / δ) < m_eps := by
      have : Nat.ceil (72 / δ) + 1 ≤ m_eps := le_max_right _ _; omega
    have hm_gt : 72 / δ < (m : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (hceil_lt.trans_le hm_ge))
    have := (div_lt_iff₀' hδ_pos).mp hm_gt
    rw [show 1 / (4 * (1 / 12 : ℝ) ^ 2 * (m : ℝ)) = 36 / (m : ℝ) by
      field_simp [hm_pos.ne']; norm_num, div_le_div_iff₀ hm_pos (by norm_num)]
    linarith
  have hpC_le : expectationUniformFinset (genDihCardSubsets G m) collisionHalfCount /
      ((1 / 8 - (1 / 12 : ℝ) / 2 - 3 * (1 / 12 : ℝ) ^ 2 / 2) * (m : ℝ) ^ 2) ≤ δ / 2 := by
    rw [show (1 / 8 - (1 / 12 : ℝ) / 2 - 3 * (1 / 12 : ℝ) ^ 2 / 2) * (m : ℝ) ^ 2 =
      (7 / 96 : ℝ) * (m : ℝ) ^ 2 by ring, div_le_iff₀ (by positivity)]
    have hc2_pos := c2Const_pos j
    have hm_sq' : c2Const j * (m : ℝ) ^ 2 ≤ (7 / 96 : ℝ) * (δ / 2) * (n : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hm_sq_le hc2_pos.le).trans_eq ?_
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (by linarith)) hc2_pos.le)]
      field_simp [hc2_pos.ne']
    have hm4 : c2Const j * (m : ℝ) ^ 4 / (n : ℝ) ≤ (7 / 96 : ℝ) * (δ / 2) * (m : ℝ) ^ 2 := by
      rw [div_le_iff₀ hn_pos,
        show c2Const j * (m : ℝ) ^ 4 = (c2Const j * (m : ℝ) ^ 2) * (m : ℝ) ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_right hm_sq' (by positivity)).trans_eq (by ring)
    exact ((expectation_collisionHalfCount_le_c2Const G hm6 hm2).trans hm4).trans_eq (by ring)
  have hgood := eps_window_collision_bad_bound (G := G) (by omega) hm2
    (ε₁ := 1 / 12) (by norm_num) (by norm_num)
  have hsum_le : 1 / (4 * (1 / 12 : ℝ) ^ 2 * (m : ℝ)) +
      expectationUniformFinset (genDihCardSubsets G m) collisionHalfCount /
        ((1 / 8 - (1 / 12 : ℝ) / 2 - 3 * (1 / 12 : ℝ) ^ 2 / 2) * (m : ℝ) ^ 2) ≤ ε :=
    (add_le_add hpW_le hpC_le).trans (by linarith [min_le_left ε (1 / 2)])
  have := mul_le_mul_of_nonneg_right (sub_le_sub_left hsum_le 1)
    (Nat.cast_nonneg #(genDihCardSubsets G m))
  linarith

/-- **Theorem `evensmallerm`**: for any `ε > 0`, there exist `m_eps : ℕ` (depending only on `ε`)
and `c_eps : ℕ → ℝ` (with `c_eps j > 0`, depending only on `ε` and `j`) such that whenever
`m_eps ≤ m ≤ c_eps (orderAtMostTwoCount G) * √|G|`, at least a `1 - ε` proportion of
`genDihCardSubsets G m` is MSTD (`Finset.IsMulDominant`). -/
theorem evensmallerm.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ m_eps : ℕ, ∃ c_eps : ℕ → ℝ, (∀ j, 0 < c_eps j) ∧
      ∀ (G : Type u) [CommGroup G] [Fintype G] (m : ℕ),
        m_eps ≤ m →
        (m : ℝ) ≤ c_eps (orderAtMostTwoCount G) * Real.sqrt (Fintype.card G : ℝ) →
          (1 - ε) * (#(genDihCardSubsets G m) : ℝ) ≤
              (Group.mulDominantCardCount (GeneralizedDihedral G) m : ℝ) ∧
            ∀ [DecidableEq G],
              (1 - ε) * (#(genDihCardSubsets G m) : ℝ) ≤
                (#((genDihCardSubsets G m).filter Finset.IsMulDominant) : ℝ) := by
  obtain ⟨m_eps, c_eps, hc_pos, hcnt⟩ := evensmallerm_collision_count.{u} hε
  refine ⟨m_eps, c_eps, hc_pos, fun G _ _ m hm_ge hm_le ↦ ?_⟩
  have h1 := hcnt G m hm_ge hm_le
  have hmul_ge : (#(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
        (genDihCardSubsets G m)) : ℝ) ≤
      (Group.mulDominantCardCount (GeneralizedDihedral G) m : ℝ) := by
    exact_mod_cast card_filter_satisfied_le_mulDominantCardCount G m
  refine ⟨h1.trans hmul_ge, fun [DecidableEq G] ↦ ?_⟩
  have hcard_eq : #((genDihCardSubsets G m).filter Finset.IsMulDominant) =
      Group.mulDominantCardCount (GeneralizedDihedral G) m := by
    rw [genDihCardSubsets_def, Group.mulDominantCardCount_eq_card_filter]
  rw [hcard_eq]; exact h1.trans hmul_ge

/-- Counterexample refuting the literal `MSTDpaper.tex:422-443` threshold
`6 * X ≤ 3 * m^2 / 4 - m * ε₁ - ε₁^2` (which dropped the factor `3 * m` on `ε₁`): at `m = 12`,
`k = 5 = (1 / 2 - ε₁) * m` with `ε₁ = 1 / 12`, and `X = 11`, the literal bound
`6 * X ≤ 3 * m^2 / 4 - m * ε₁ - ε₁^2` holds (`66 ≤ 108 - 1 - 1 / 144`), yet the quadratic
collision condition `withcol` (`3 * k^2 - 4 * m * k + m^2 + 2 * X ≤ 0`) fails (`1 > 0`). -/
theorem largen_L422_threshold_counterexample :
    let m : ℝ := 12
    let k : ℝ := 5
    let ε₁ : ℝ := 1 / 12
    let X : ℝ := 11
    k = (1 / 2 - ε₁) * m ∧
      6 * X ≤ 3 * m ^ 2 / 4 - m * ε₁ - ε₁ ^ 2 ∧
      0 < 3 * k ^ 2 - 4 * m * k + m ^ 2 + 2 * X := by
  norm_num

end MainTheorems

end Papers.arxiv_2210_00669

end

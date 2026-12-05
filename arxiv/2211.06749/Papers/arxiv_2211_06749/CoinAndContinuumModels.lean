module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06749.ChordModels
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Instances.CantorSet

/-!
# Coin-Flip and Continuum-Bijection Bertrand Chord Models (Solutions 5–7)

This module formalizes Solution 5 (endpoint, chord-length, and coin-flip model), Solution 6
(continuum cardinalities and De Montessus' family), and Solution 7 from Section 1 of Martin
Klazar, *Bertrand's paradox on a monitor* (`arXiv:2211.06749`), under standard Lean axioms.

## Main declarations

* `Solution5Space`, `fairCoinMeasure`, `solution5Measure`, `solution5UnnormMeasure`,
  `not_isProbabilityMeasure_solution5UnnormMeasure`, `solution5Map`,
  `solution5Map_surjective`, `ncard_preimage_solution5Map_of_not_diameter`,
  `ncard_preimage_solution5Map_of_diameter`, `bertrandProb_solution5`,
  `bertrandProb_solution5Unnorm`: endpoint, chord-length, and coin-flip model together with both
  normalized and unnormalized coin-measure evaluations.
* `mk_longGeometricChords`, `mk_compl_longGeometricChords`, `Solution7Space`, `solution7Measure`,
  `exists_bijective_bertrandProb_eq`, `solution7Map`, `solution7Map_bijective`,
  `bertrandProb_solution7`: continuum cardinalities, the De Montessus family, and Solution 7.

## Source correspondence

Maps Section 1 (lines 79–87, 117–124, 132, 144–151) of `main.tex`
in `arXiv:2211.06749`:
* Solution 5 (79–85, 117–120, 123–124, 132): `Solution5Space`, `solution5Measure`,
  `solution5Map`, `solution5Map_surjective`, `ncard_preimage_solution5Map_of_not_diameter`,
  `ncard_preimage_solution5Map_of_diameter`, `bertrandProb_solution5`.
* Solutions 6 & 7 (86–87, 144–151): `mk_longGeometricChords`, `mk_compl_longGeometricChords`,
  `Solution7Space`, `solution7Measure`, `exists_bijective_bertrandProb_eq`, `solution7Map`,
  `solution7Map_bijective`, `bertrandProb_solution7`.

## Formalization Notes

* On `main.tex` lines 117–120 (`arXiv:2211.06749`), Solution 5 is
  described on $C \times (0, 2] \times \{h, t\}$ as using the product of normalized Lebesgue
  measures and the counting measure on $\{h, t\}$. Using raw counting measure gives total mass $2$
  (`not_isProbabilityMeasure_solution5UnnormMeasure`), whereas lines 100–106 require a probability
  space $(\Omega, \Sigma, \mu)$ and lines 79–85 specify flipping a fair coin. Under raw counting
  measure `bertrandProb` evaluates to $2 - \sqrt{3}$ (`bertrandProb_solution5Unnorm`), matching
  line 84, whereas under the normalized fair-coin probability measure `solution5Measure` it
  evaluates to $(2 - \sqrt{3}) / 2$ (`bertrandProb_solution5`).
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace Cardinal

namespace Papers.arxiv_2211_06749

private theorem ext_vec2_coin {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private theorem norm_sq_eq_coords_coin (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem mem_unitSphere_iff_coin (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ (p 0) ^ 2 + (p 1) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← norm_sq_eq_coords_coin]
  exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg p]⟩

private noncomputable def planeMeasurableEquivCoin : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem isProbabilityMeasure_comap_volume_real {s : Set ℝ} {L : ℝ}
    (hs : MeasurableSet s) (hL : 0 < L) (hvol : volume s = ENNReal.ofReal L) :
    IsProbabilityMeasure
      (Measure.comap (Subtype.val : s → ℝ) ((ENNReal.ofReal L)⁻¹ • volume)) := by
  constructor
  rw [(MeasurableEmbedding.subtype_coe hs).comap_apply, Set.image_univ, Subtype.range_coe_subtype]
  simp only [Set.ofPred_mem_eq, smul_apply, hvol, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top

/-! ### Solution 5: Endpoint, Chord-Length, and Coin-Flip Model -/

/-- Sample space $\Omega_5 = C \times (0, 2] \times \mathrm{Bool}$ for Klazar's Solution 5. -/
abbrev Solution5Space : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioc (0 : ℝ) 2 × Bool

/-- Normalized Lebesgue probability measure on $(0, 2]$. -/
@[expose] noncomputable def chordLengthProbMeasure : Measure (Set.Ioc (0 : ℝ) 2) :=
  Measure.comap Subtype.val ((ENNReal.ofReal 2)⁻¹ • volume)

/-- Definitional equation for `chordLengthProbMeasure`. -/
theorem chordLengthProbMeasure_def :
    chordLengthProbMeasure = Measure.comap Subtype.val ((ENNReal.ofReal 2)⁻¹ • volume) := rfl

instance : IsProbabilityMeasure chordLengthProbMeasure :=
  isProbabilityMeasure_comap_volume_real measurableSet_Ioc zero_lt_two
    (by rw [Real.volume_Ioc, sub_zero])

/-- Fair-coin probability measure `(2 : ℝ≥0∞)⁻¹ • Measure.count` on `Bool`. -/
@[expose] noncomputable def fairCoinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional equation for `fairCoinMeasure`. -/
theorem fairCoinMeasure_def : fairCoinMeasure = (2 : ℝ≥0∞)⁻¹ • Measure.count := rfl

instance : IsProbabilityMeasure fairCoinMeasure := by
  constructor
  rw [fairCoinMeasure, smul_apply, Measure.count_univ, smul_eq_mul]
  simp [ENNReal.inv_mul_cancel two_ne_zero (by norm_num)]

/-- Normalized probability measure on `Solution5Space`, using `circleArcMeasure`, normalized
Lebesgue measure on $(0, 2]$, and the fair-coin measure `(2 : ℝ≥0∞)⁻¹ • Measure.count` on
`Bool`. -/
@[expose] noncomputable def solution5Measure : Measure Solution5Space :=
  circleArcMeasure.prod (chordLengthProbMeasure.prod fairCoinMeasure)

/-- Definitional equation for `solution5Measure`. -/
theorem solution5Measure_def :
    solution5Measure = circleArcMeasure.prod (chordLengthProbMeasure.prod fairCoinMeasure) := rfl

/-- The fair-coin product measure `solution5Measure` on $C \times (0, 2] \times \mathrm{Bool}$
is a probability measure. -/
instance : IsProbabilityMeasure solution5Measure := by
  dsimp only [solution5Measure]
  infer_instance

/-- Unnormalized product measure on `Solution5Space` using raw `Measure.count` on `Bool`, matching
the literal wording of `main.tex` lines 117–120. -/
@[expose] noncomputable def solution5UnnormMeasure : Measure Solution5Space :=
  circleArcMeasure.prod (chordLengthProbMeasure.prod Measure.count)

/-- Definitional equation for `solution5UnnormMeasure`. -/
theorem solution5UnnormMeasure_def :
    solution5UnnormMeasure =
      circleArcMeasure.prod (chordLengthProbMeasure.prod Measure.count) := rfl

/-- The unnormalized product measure `solution5UnnormMeasure` has total mass $2$, hence is not a
probability measure. -/
theorem not_isProbabilityMeasure_solution5UnnormMeasure :
    ¬ IsProbabilityMeasure solution5UnnormMeasure := by
  intro hprob
  have huniv : solution5UnnormMeasure Set.univ = 1 := hprob.measure_univ
  have hmass : solution5UnnormMeasure Set.univ = 2 := by
    rw [solution5UnnormMeasure, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.count_univ]
    simp
  rw [hmass] at huniv
  norm_num at huniv

/-- Endpoint distinctness for Solution 5: for any $a \in S^1$, $d \in (0, 2]$, and coin flip
$c \in \mathrm{Bool}$, the rotated endpoint at angle $\theta(a) \pm 2\arcsin(d/2)$ differs
from $a$. -/
theorem solution5_endpoint_ne {a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    {d : Set.Ioc (0 : ℝ) 2} (c : Bool) :
    a.1 ≠ (bertrandCirclePoint (circleAngle a +
      (if c then (1 : ℝ) else -1) * (2 * Real.arcsin (d.1 / 2)))).1 := by
  have hd1 : 0 < d.1 := d.2.1
  have hd2 : d.1 ≤ 2 := d.2.2
  have ha_eq : a.1 = (bertrandCirclePoint (circleAngle a)).1 :=
    congrArg Subtype.val (bertrandCirclePoint_circleAngle a).symm
  have hcos : Real.cos (2 * Real.arcsin (d.1 / 2)) = 1 - d.1 ^ 2 / 2 := by
    rw [Real.cos_two_mul', Real.cos_sq', Real.sin_arcsin (by linarith) (by linarith)]
    ring
  intro h
  have hdist : dist (bertrandCirclePoint (circleAngle a)).1
      (bertrandCirclePoint (circleAngle a +
        (if c then (1 : ℝ) else -1) * (2 * Real.arcsin (d.1 / 2)))).1 ^ 2 = 0 := by
    rw [← ha_eq, ← h, dist_self, zero_pow two_ne_zero]
  rw [dist_sq_bertrandCirclePoint] at hdist
  have hsub : circleAngle a -
      (circleAngle a + (if c then (1 : ℝ) else -1) * (2 * Real.arcsin (d.1 / 2))) =
      -((if c then (1 : ℝ) else -1) * (2 * Real.arcsin (d.1 / 2))) := by ring
  rw [hsub, Real.cos_neg] at hdist
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Real.cos_neg, hcos] at hdist
    nlinarith
  · simp only [↓reduceIte, one_mul, hcos] at hdist
    nlinarith

/-- Endpoint, chord-length, and coin-flip map $F_5 : C \times (0, 2] \times \mathrm{Bool} \to
\mathcal{CH}$. -/
@[expose] noncomputable def solution5Map (ω : Solution5Space) : GeometricChord :=
  mkGeometricChord ω.1.1
    (bertrandCirclePoint (circleAngle ω.1 +
      (if ω.2.2 then (1 : ℝ) else -1) * (2 * Real.arcsin (ω.2.1.1 / 2)))).1
    ω.1.2 (bertrandCirclePoint _).2 (solution5_endpoint_ne ω.2.2)

/-- Definitional equation for `solution5Map`. -/
theorem solution5Map_def (ω : Solution5Space) :
    solution5Map ω =
      mkGeometricChord ω.1.1
        (bertrandCirclePoint (circleAngle ω.1 +
          (if ω.2.2 then (1 : ℝ) else -1) * (2 * Real.arcsin (ω.2.1.1 / 2)))).1
        ω.1.2 (bertrandCirclePoint _).2 (solution5_endpoint_ne ω.2.2) := rfl

/-- The Euclidean distance between the two endpoints of `solution5Map (a, d, c)` equals `d.1`. -/
theorem dist_endpoints_solution5Map (ω : Solution5Space) :
    dist ω.1.1
      (bertrandCirclePoint (circleAngle ω.1 +
        (if ω.2.2 then (1 : ℝ) else -1) * (2 * Real.arcsin (ω.2.1.1 / 2)))).1 = ω.2.1.1 := by
  have hd1 : 0 < ω.2.1.1 := ω.2.1.2.1
  have hd2 : ω.2.1.1 ≤ 2 := ω.2.1.2.2
  have ha_eq : ω.1.1 = (bertrandCirclePoint (circleAngle ω.1)).1 :=
    congrArg Subtype.val (bertrandCirclePoint_circleAngle ω.1).symm
  have hcos : Real.cos (2 * Real.arcsin (ω.2.1.1 / 2)) = 1 - ω.2.1.1 ^ 2 / 2 := by
    rw [Real.cos_two_mul', Real.cos_sq', Real.sin_arcsin (by linarith) (by linarith)]
    ring
  have hsq : dist ω.1.1
      (bertrandCirclePoint (circleAngle ω.1 +
        (if ω.2.2 then (1 : ℝ) else -1) * (2 * Real.arcsin (ω.2.1.1 / 2)))).1 ^ 2 =
      ω.2.1.1 ^ 2 := by
    conv_lhs => rw [ha_eq]
    rw [dist_sq_bertrandCirclePoint]
    have hsub : circleAngle ω.1 -
        (circleAngle ω.1 +
          (if ω.2.2 then (1 : ℝ) else -1) * (2 * Real.arcsin (ω.2.1.1 / 2))) =
        -((if ω.2.2 then (1 : ℝ) else -1) * (2 * Real.arcsin (ω.2.1.1 / 2))) := by ring
    rw [hsub, Real.cos_neg]
    cases ω.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Real.cos_neg, hcos]
      ring
    · simp only [↓reduceIte, one_mul, hcos]
      ring
  nlinarith [dist_nonneg (x := ω.1.1)
    (y := (bertrandCirclePoint (circleAngle ω.1 +
      (if ω.2.2 then (1 : ℝ) else -1) * (2 * Real.arcsin (ω.2.1.1 / 2)))).1)]

/-- A chord `solution5Map ω` is long iff $\sqrt{3} < \omega.2.1.1$. -/
theorem solution5Map_mem_longGeometricChords_iff (ω : Solution5Space) :
    solution5Map ω ∈ longGeometricChords ↔ Real.sqrt 3 < ω.2.1.1 := by
  unfold solution5Map
  rw [mkGeometricChord_mem_longGeometricChords_iff, dist_endpoints_solution5Map ω]

private theorem exists_signed_angle_diff {a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hab : a ≠ b) :
    ∃ (c : Bool),
      b = bertrandCirclePoint (circleAngle a +
        (if c then (1 : ℝ) else -1) * (2 * Real.arcsin (dist a.1 b.1 / 2))) := by
  have hd_pos : 0 < dist a.1 b.1 := dist_pos.mpr (Subtype.coe_ne_coe.mpr hab)
  have ha1 : ‖a.1‖ = 1 := by simp
  have hb1 : ‖b.1‖ = 1 := by simp
  have hd_le2 : dist a.1 b.1 ≤ 2 := by
    calc dist a.1 b.1 ≤ dist a.1 0 + dist 0 b.1 := dist_triangle _ 0 _
      _ = ‖a.1‖ + ‖b.1‖ := by rw [dist_zero_right, dist_zero_left]
      _ = 2 := by rw [ha1, hb1]; norm_num
  set α := circleAngle a
  set β := circleAngle b
  have ha_eq : a = bertrandCirclePoint α := (bertrandCirclePoint_circleAngle a).symm
  have hb_eq : b = bertrandCirclePoint β := (bertrandCirclePoint_circleAngle b).symm
  let Δ := β - α
  have hcos_eq : Real.cos Δ = 1 - dist a.1 b.1 ^ 2 / 2 := by
    have hdsq : dist a.1 b.1 ^ 2 = 2 - 2 * Real.cos Δ := by
      rw [ha_eq, hb_eq, dist_comm, dist_sq_bertrandCirclePoint]
    linarith
  set ψ := 2 * Real.arcsin (dist a.1 b.1 / 2)
  have hψ_pos : 0 < ψ := by
    dsimp only [ψ]
    have harcsin : 0 < Real.arcsin (dist a.1 b.1 / 2) := Real.arcsin_pos.mpr (by positivity)
    linarith
  have hψ_le_pi : ψ ≤ Real.pi := by
    dsimp only [ψ]
    have harcsin : Real.arcsin (dist a.1 b.1 / 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    linarith
  have hcos_ψ : Real.cos ψ = Real.cos Δ := by
    rw [hcos_eq]
    dsimp only [ψ]
    rw [Real.cos_two_mul', Real.cos_sq', Real.sin_arcsin (by linarith) (by linarith)]
    ring
  have hsin_sq : Real.sin Δ ^ 2 = Real.sin ψ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq Δ
    have h2 := Real.sin_sq_add_cos_sq ψ
    rw [hcos_ψ] at h2
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hsin_pos | hsin_neg
  · refine ⟨true, ?_⟩
    rw [hb_eq]
    apply Subtype.ext; apply ext_vec2_coin
    · simp only [bertrandCirclePoint_apply_zero, ↓reduceIte, one_mul]
      have hc : Real.cos (α + ψ) = Real.cos β := by
        rw [Real.cos_add, hcos_ψ, ← hsin_pos, ← Real.cos_add, add_sub_cancel]
      exact hc.symm
    · simp only [bertrandCirclePoint_apply_one, ↓reduceIte, one_mul]
      have hs : Real.sin (α + ψ) = Real.sin β := by
        rw [Real.sin_add, hcos_ψ, ← hsin_pos, ← Real.sin_add, add_sub_cancel]
      exact hs.symm
  · refine ⟨false, ?_⟩
    rw [hb_eq]
    apply Subtype.ext; apply ext_vec2_coin
    · simp only [bertrandCirclePoint_apply_zero, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have hc : Real.cos (α + -ψ) = Real.cos β := by
        rw [Real.cos_add, Real.cos_neg, Real.sin_neg, hcos_ψ, ← hsin_neg]
        have hβ : Real.cos β = Real.cos (α + Δ) := by rw [add_sub_cancel]
        rw [hβ, Real.cos_add]
      exact hc.symm
    · simp only [bertrandCirclePoint_apply_one, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have hs : Real.sin (α + -ψ) = Real.sin β := by
        rw [Real.sin_add, Real.cos_neg, Real.sin_neg, hcos_ψ, ← hsin_neg]
        have hβ : Real.sin β = Real.sin (α + Δ) := by rw [add_sub_cancel]
        rw [hβ, Real.sin_add]
      exact hs.symm

/-- Solution 5's chord map `solution5Map` is surjective onto `GeometricChord`. -/
theorem solution5Map_surjective : Function.Surjective solution5Map := by
  intro T
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_eq_mkGeometricChord T
  let aS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨a, ha⟩
  let bS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨b, hb⟩
  have habS : aS ≠ bS := fun h ↦ hab (congrArg Subtype.val h)
  have hd_pos : 0 < dist a b := dist_pos.mpr hab
  have ha1 : ‖a‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using ha
  have hb1 : ‖b‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hb
  have hd_le2 : dist a b ≤ 2 := by
    calc dist a b ≤ dist a 0 + dist 0 b := dist_triangle _ 0 _
      _ = ‖a‖ + ‖b‖ := by rw [dist_zero_right, dist_zero_left]
      _ = 2 := by rw [ha1, hb1]; norm_num
  obtain ⟨c, hc⟩ := exists_signed_angle_diff habS
  refine ⟨(aS, ⟨dist a b, ⟨hd_pos, hd_le2⟩⟩, c), ?_⟩
  unfold solution5Map
  rw [mkGeometricChord_eq_iff]
  left
  refine ⟨rfl, ?_⟩
  exact (congrArg Subtype.val hc).symm

private theorem solution5_unique_coin_of_lt_two
    {a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    {d : Set.Ioc (0 : ℝ) 2} (hd : d.1 < 2) :
    bertrandCirclePoint (circleAngle a + 2 * Real.arcsin (d.1 / 2)) ≠
      bertrandCirclePoint (circleAngle a - 2 * Real.arcsin (d.1 / 2)) := by
  set ψ := 2 * Real.arcsin (d.1 / 2)
  have hψ_pos : 0 < ψ := by
    have : 0 < Real.arcsin (d.1 / 2) := Real.arcsin_pos.mpr (by linarith [d.2.1])
    linarith
  have hψ_lt_pi : ψ < Real.pi := by
    have : Real.arcsin (d.1 / 2) < Real.pi / 2 := by
      have hne : d.1 / 2 ≠ 1 := by linarith
      exact lt_of_le_of_ne (Real.arcsin_le_pi_div_two _) fun h ↦ by
        have hsin := congrArg Real.sin h
        rw [Real.sin_arcsin (by linarith [d.2.1]) (by linarith [d.2.2]),
          Real.sin_pi_div_two] at hsin
        exact hne hsin
    linarith
  intro h
  have h2ψ_cos : Real.cos (2 * ψ) = 1 := by
    have hs1 : Real.sin (circleAngle a + ψ) = Real.sin (circleAngle a - ψ) := by
      have h1 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ p.1 1) h
      simpa [bertrandCirclePoint_apply_one] using h1
    have hc1 : Real.cos (circleAngle a + ψ) = Real.cos (circleAngle a - ψ) := by
      have h0 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ p.1 0) h
      simpa [bertrandCirclePoint_apply_zero] using h0
    have hsub : Real.cos (circleAngle a + ψ - (circleAngle a - ψ)) =
        Real.cos (circleAngle a - ψ) ^ 2 + Real.sin (circleAngle a - ψ) ^ 2 := by
      rw [Real.cos_sub, hs1, hc1]; ring
    rw [Real.cos_sq_add_sin_sq, show circleAngle a + ψ - (circleAngle a - ψ) = 2 * ψ by ring]
      at hsub
    exact hsub
  have hcos_sq : Real.cos (2 * ψ) = 1 - 2 * Real.sin ψ ^ 2 := by
    rw [Real.cos_two_mul', Real.cos_sq']; ring
  have hsin_sq0 : Real.sin ψ ^ 2 = 0 := by linarith
  have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos hψ_lt_pi
  nlinarith

private theorem solution5_preimage_eq_of_not_diameter {T : GeometricChord}
    (hnodiam : ∀ a ∈ T.1, -a ∉ T.1) :
    ∃ ω₁ ω₂ : Solution5Space, ω₁ ≠ ω₂ ∧ solution5Map ⁻¹' {T} = {ω₁, ω₂} := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_eq_mkGeometricChord T
  let aS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨a, ha⟩
  let bS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨b, hb⟩
  have habS : aS ≠ bS := fun h ↦ hab (congrArg Subtype.val h)
  have hd_pos : 0 < dist a b := dist_pos.mpr hab
  have ha1 : ‖a‖ = 1 := by simpa [dist_zero_right] using Metric.mem_sphere.mp ha
  have hb1 : ‖b‖ = 1 := by simpa [dist_zero_right] using Metric.mem_sphere.mp hb
  have hd_lt2 : dist a b < 2 := by
    have hle : dist a b ≤ 2 := by
      calc dist a b ≤ dist a 0 + dist 0 b := dist_triangle _ 0 _
        _ = ‖a‖ + ‖b‖ := by rw [dist_zero_right, dist_zero_left]
        _ = 2 := by rw [ha1, hb1]; norm_num
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hsum : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by
      have ha1' := (mem_unitSphere_iff_coin a).mp ha
      have hb1' := (mem_unitSphere_iff_coin b).mp hb
      rw [norm_sq_eq_coords_coin, norm_sq_eq_coords_coin]
      simp only [PiLp.add_apply, PiLp.sub_apply]
      linarith
    have hdnorm : ‖a - b‖ = 2 := by rwa [← dist_eq_norm]
    have hapb : a + b = 0 := by
      have : ‖a + b‖ ^ 2 = 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hba : -a = b := (eq_neg_of_add_eq_zero_right hapb).symm
    exact hnodiam a ((mem_mkGeometricChord_iff ha hb hab).mpr (Or.inl rfl))
      ((mem_mkGeometricChord_iff ha hb hab).mpr (Or.inr hba))
  obtain ⟨c₁, hc₁⟩ := exists_signed_angle_diff habS
  obtain ⟨c₂, hc₂⟩ := exists_signed_angle_diff habS.symm
  let d : Set.Ioc (0 : ℝ) 2 := ⟨dist a b, ⟨hd_pos, hd_lt2.le⟩⟩
  let ω₁ : Solution5Space := (aS, d, c₁)
  let ω₂ : Solution5Space := (bS, d, c₂)
  have hne : ω₁ ≠ ω₂ := fun h ↦ habS (congrArg (fun q : Solution5Space ↦ q.1) h)
  refine ⟨ω₁, ω₂, hne, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · intro hω
    have hdist : dist ω.1.1
        (bertrandCirclePoint (circleAngle ω.1 +
          (if ω.2.2 then (1 : ℝ) else -1) * (2 * Real.arcsin (ω.2.1.1 / 2)))).1 = ω.2.1.1 :=
      dist_endpoints_solution5Map ω
    unfold solution5Map at hω
    rw [mkGeometricChord_eq_iff] at hω
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha_eq : ω.1 = aS := Subtype.ext h1
      have hd_eq : ω.2.1 = d := Subtype.ext (by rw [← hdist, h1, h2])
      have hb_eq : bertrandCirclePoint (circleAngle ω.1 +
          (if ω.2.2 then (1 : ℝ) else -1) * (2 * Real.arcsin (ω.2.1.1 / 2))) = bS :=
        Subtype.ext h2
      have hc_eq : ω.2.2 = c₁ := by
        by_contra hne_c
        have hdiff := solution5_unique_coin_of_lt_two (a := aS) (d := d) hd_lt2
        rw [ha_eq, hd_eq] at hb_eq
        have h_eq := hb_eq.trans hc₁
        cases hc1 : c₁ <;> cases hcω : ω.2.2
        · exact hne_c (hcω.trans hc1.symm)
        · rw [hcω, hc1] at h_eq
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at h_eq
          exact hdiff (by simpa [sub_eq_add_neg] using h_eq)
        · rw [hcω, hc1] at h_eq
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at h_eq
          exact hdiff (by simpa [sub_eq_add_neg] using h_eq.symm)
        · exact hne_c (hcω.trans hc1.symm)
      left; exact Prod.ext ha_eq (Prod.ext hd_eq hc_eq)
    · have hb_eq : ω.1 = bS := Subtype.ext h1
      have hd_eq : ω.2.1 = d := Subtype.ext (by rw [← hdist, h1, h2, dist_comm])
      have ha_eq : bertrandCirclePoint (circleAngle ω.1 +
          (if ω.2.2 then (1 : ℝ) else -1) * (2 * Real.arcsin (ω.2.1.1 / 2))) = aS :=
        Subtype.ext h2
      have hc_eq : ω.2.2 = c₂ := by
        by_contra hne_c
        have hdiff := solution5_unique_coin_of_lt_two (a := bS) (d := d) hd_lt2
        rw [hb_eq, hd_eq] at ha_eq
        have h_eq := ha_eq.trans hc₂
        cases hc2 : c₂ <;> cases hcω : ω.2.2
        · exact hne_c (hcω.trans hc2.symm)
        · rw [hcω, hc2] at h_eq
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at h_eq
          exact hdiff (by simpa [sub_eq_add_neg, dist_comm] using h_eq)
        · rw [hcω, hc2] at h_eq
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at h_eq
          exact hdiff (by simpa [sub_eq_add_neg, dist_comm] using h_eq.symm)
        · exact hne_c (hcω.trans hc2.symm)
      right; exact Prod.ext hb_eq (Prod.ext hd_eq hc_eq)
  · rintro (rfl | rfl)
    · unfold solution5Map
      rw [mkGeometricChord_eq_iff]
      left
      exact ⟨rfl, (congrArg Subtype.val hc₁).symm⟩
    · unfold solution5Map
      rw [mkGeometricChord_eq_iff]
      right
      refine ⟨rfl, ?_⟩
      simpa [d, dist_comm] using (congrArg Subtype.val hc₂).symm

/-- For every non-diametral chord $T \in \mathcal{CH}$, `(solution5Map ⁻¹' {T}).ncard = 2`. -/
theorem ncard_preimage_solution5Map_of_not_diameter {T : GeometricChord}
    (hnodiam : ∀ a ∈ T.1, -a ∉ T.1) :
    (solution5Map ⁻¹' {T}).ncard = 2 := by
  obtain ⟨ω₁, ω₂, hne, hset⟩ := solution5_preimage_eq_of_not_diameter hnodiam
  rw [hset, Set.ncard_pair hne]

/-- For every diametral chord $T \in \mathcal{CH}$ ($d = 2$), `(solution5Map ⁻¹' {T}).ncard = 4`. -/
theorem ncard_preimage_solution5Map_of_diameter {T : GeometricChord}
    (hdiam : ∃ a ∈ T.1, -a ∈ T.1) :
    (solution5Map ⁻¹' {T}).ncard = 4 := by
  obtain ⟨a, haT, hnaT⟩ := hdiam
  have ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := T.2.1 haT
  have hna : -a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := T.2.1 hnaT
  have hne : a ≠ -a := fun h ↦ by
    have : a = 0 := by
      apply ext_vec2_coin
      · have h0 : a 0 = -a 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        rw [PiLp.zero_apply]; linarith
      · have h1 : a 1 = -a 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        rw [PiLp.zero_apply]; linarith
    rw [this, Metric.mem_sphere, dist_self] at ha; norm_num at ha
  have hT : T = mkGeometricChord a (-a) ha hna hne := by
    apply Subtype.ext
    ext x
    rw [mem_mkGeometricChord_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hcard : ({a, -a} : Finset (EuclideanSpace ℝ (Fin 2))).card = 2 := Finset.card_pair hne
      have hsub : {a, -a} ⊆ T.1 := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [T.2.2, hcard])
      rw [← heq] at hx
      simpa using hx
    · rintro (rfl | rfl) <;> assumption
  let aS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨a, ha⟩
  let naS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨-a, hna⟩
  let d₂ : Set.Ioc (0 : ℝ) 2 := ⟨2, by norm_num⟩
  let ω₁ : Solution5Space := (aS, d₂, true)
  let ω₂ : Solution5Space := (aS, d₂, false)
  let ω₃ : Solution5Space := (naS, d₂, true)
  let ω₄ : Solution5Space := (naS, d₂, false)
  have hset : solution5Map ⁻¹' {T} = {ω₁, ω₂, ω₃, ω₄} := by
    have h_anti : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (c : Bool),
        (bertrandCirclePoint (circleAngle u +
          (if c then (1 : ℝ) else -1) * (2 * Real.arcsin ((2 : ℝ) / 2)))).1 = -u.1 := by
      intro u c
      have hu := congrArg Subtype.val (bertrandCirclePoint_circleAngle u)
      have harcsin : 2 * Real.arcsin ((2 : ℝ) / 2) = Real.pi := by
        rw [div_self two_ne_zero, Real.arcsin_one]; ring
      rw [harcsin]
      apply ext_vec2_coin
      · cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, bertrandCirclePoint_apply_zero,
            ← sub_eq_add_neg, Real.cos_sub_pi]
          have hu0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu
          rw [bertrandCirclePoint_apply_zero] at hu0
          simp [hu0]
        · simp only [↓reduceIte, one_mul, bertrandCirclePoint_apply_zero, Real.cos_add_pi]
          have hu0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu
          rw [bertrandCirclePoint_apply_zero] at hu0
          simp [hu0]
      · cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, bertrandCirclePoint_apply_one,
            ← sub_eq_add_neg, Real.sin_sub_pi]
          have hu1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu
          rw [bertrandCirclePoint_apply_one] at hu1
          simp [hu1]
        · simp only [↓reduceIte, one_mul, bertrandCirclePoint_apply_one, Real.sin_add_pi]
          have hu1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu
          rw [bertrandCirclePoint_apply_one] at hu1
          simp [hu1]
    ext ω
    rw [Set.mem_preimage, Set.mem_singleton_iff, hT, solution5Map, mkGeometricChord_eq_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have hdist := dist_endpoints_solution5Map ω
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : ω.2.1 = d₂ := Subtype.ext (by
          rw [← hdist, h1, h2, dist_eq_norm, sub_neg_eq_add, (by module : a + a = (2 : ℝ) • a),
            norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two,
            show ‖a‖ = 1 by simpa [dist_zero_right] using Metric.mem_sphere.mp ha, mul_one])
        have h1' : ω.1 = aS := Subtype.ext h1
        cases hc : ω.2.2
        · right; left; exact Prod.ext h1' (Prod.ext hd (by simp [ω₂, hc]))
        · left; exact Prod.ext h1' (Prod.ext hd (by simp [ω₁, hc]))
      · have hd : ω.2.1 = d₂ := Subtype.ext (by
          rw [← hdist, h1, h2, dist_comm, dist_eq_norm, sub_neg_eq_add,
            (by module : a + a = (2 : ℝ) • a), norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two,
            show ‖a‖ = 1 by simpa [dist_zero_right] using Metric.mem_sphere.mp ha, mul_one])
        have h1' : ω.1 = naS := Subtype.ext h1
        cases hc : ω.2.2
        · right; right; right; exact Prod.ext h1' (Prod.ext hd (by simp [ω₄, hc]))
        · right; right; left; exact Prod.ext h1' (Prod.ext hd (by simp [ω₃, hc]))
    · rintro (rfl | rfl | rfl | rfl)
      · left
        dsimp only [ω₁, d₂]
        exact ⟨rfl, h_anti aS true⟩
      · left
        dsimp only [ω₂, d₂]
        exact ⟨rfl, h_anti aS false⟩
      · right
        dsimp only [ω₃, naS, d₂]
        rw [h_anti naS true, neg_neg]
        exact ⟨rfl, rfl⟩
      · right
        dsimp only [ω₄, naS, d₂]
        rw [h_anti naS false, neg_neg]
        exact ⟨rfl, rfl⟩
  have h12 : ω₁ ≠ ω₂ := by intro h; simp [ω₁, ω₂] at h
  have h13 : ω₁ ≠ ω₃ := fun h ↦ hne (congrArg (fun q : Solution5Space ↦ q.1.1) h)
  have h14 : ω₁ ≠ ω₄ := fun h ↦ hne (congrArg (fun q : Solution5Space ↦ q.1.1) h)
  have h23 : ω₂ ≠ ω₃ := fun h ↦ hne (congrArg (fun q : Solution5Space ↦ q.1.1) h)
  have h24 : ω₂ ≠ ω₄ := fun h ↦ hne (congrArg (fun q : Solution5Space ↦ q.1.1) h)
  have h34 : ω₃ ≠ ω₄ := by intro h; simp [ω₃, ω₄] at h
  rw [hset, Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
    Set.ncard_insert_of_notMem (by simp [h23, h24]), Set.ncard_pair h34]

private theorem preimage_solution5Map_eq :
    solution5Map ⁻¹' longGeometricChords =
      Set.univ ×ˢ ({d : Set.Ioc (0 : ℝ) 2 | Real.sqrt 3 < d.1} ×ˢ (Set.univ : Set Bool)) := by
  ext ω
  simp only [Set.mem_preimage, solution5Map_mem_longGeometricChords_iff, Set.mem_prod,
    Set.mem_univ, true_and, Set.mem_ofPred_eq, and_true]

/-- The preimage of `longGeometricChords` under `solution5Map` is measurable. -/
theorem measurableSet_preimage_solution5Map :
    MeasurableSet (solution5Map ⁻¹' longGeometricChords) := by
  rw [preimage_solution5Map_eq]
  exact MeasurableSet.univ.prod ((measurable_subtype_coe measurableSet_Ioi).prod MeasurableSet.univ)

private theorem chordLengthProbMeasure_long :
    chordLengthProbMeasure {d : Set.Ioc (0 : ℝ) 2 | Real.sqrt 3 < d.1} =
      ENNReal.ofReal ((2 - Real.sqrt 3) / 2) := by
  have himg : Subtype.val '' {d : Set.Ioc (0 : ℝ) 2 | Real.sqrt 3 < d.1} =
      Set.Ioc (Real.sqrt 3) 2 := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Ioc, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨⟨_, hx2⟩, hx1⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨⟨by linarith [Real.sqrt_nonneg 3],
      hx2⟩, hx1⟩⟩
  rw [chordLengthProbMeasure, (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply,
    himg, smul_apply, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Under the normalized fair-coin probability measure `solution5Measure`, Solution 5 yields
$\mathrm{Pr}_{\mathrm{Be}} = (2 - \sqrt{3}) / 2$. -/
theorem bertrandProb_solution5 :
    bertrandProb solution5Measure solution5Map = (2 - Real.sqrt 3) / 2 := by
  rw [bertrandProb_def, preimage_solution5Map_eq, solution5Measure, Measure.prod_prod,
    measure_univ, one_mul, Measure.prod_prod, chordLengthProbMeasure_long, measure_univ, mul_one,
    ENNReal.toReal_ofReal (by
      have hs : Real.sqrt 3 < 2 := by
        refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      linarith)]

/-- The normalized fair-coin Bertrand probability of Solution 5 differs from $2 - \sqrt{3}$. -/
theorem bertrandProb_solution5_ne :
    bertrandProb solution5Measure solution5Map ≠ 2 - Real.sqrt 3 := by
  rw [bertrandProb_solution5]
  have hs : Real.sqrt 3 < 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  intro h
  linarith

/-- Under the literal unnormalized counting-measure product `solution5UnnormMeasure` from
`main.tex` lines 117–120, `bertrandProb` evaluates to $2 - \sqrt{3}$. -/
theorem bertrandProb_solution5Unnorm :
    bertrandProb solution5UnnormMeasure solution5Map = 2 - Real.sqrt 3 := by
  rw [bertrandProb_def, preimage_solution5Map_eq, solution5UnnormMeasure, Measure.prod_prod,
    measure_univ, one_mul, Measure.prod_prod, chordLengthProbMeasure_long, Measure.count_univ]
  have hs : Real.sqrt 3 ≤ 2 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hbool : (ENat.card Bool : ℝ≥0∞) = 2 := by simp
  rw [hbool, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- The total mass of `solution5UnnormMeasure` equals $2$. -/
theorem solution5UnnormMeasure_univ_toReal :
    (solution5UnnormMeasure Set.univ).toReal = 2 := by
  rw [solution5UnnormMeasure, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
    ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.count_univ]
  simp

/-! ### Solutions 6 & 7: Continuum Cardinalities, De Montessus Family, and Solution 7 -/

private theorem mk_geometricChord_le_continuum : #GeometricChord ≤ 𝔠 := by
  have hplane : #(EuclideanSpace ℝ (Fin 2)) = 𝔠 := by
    rw [Cardinal.eq.mpr ⟨planeMeasurableEquivCoin.toEquiv⟩, Cardinal.mk_prod,
      Cardinal.lift_id, Cardinal.mk_real, Cardinal.continuum_mul_self]
  have hsp : #(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ 𝔠 :=
    (Cardinal.mk_set_le _).trans hplane.le
  have hsurj : Function.Surjective
      (fun p : Solution1HalfSpace ↦ solution1HalfMap p) := solution1HalfMap_bijective.2
  have hle1 : #GeometricChord ≤ #Solution1HalfSpace := Cardinal.mk_le_of_surjective hsurj
  have hle2 : #Solution1HalfSpace ≤
      #(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Cardinal.mk_subtype_le _
  have hprod : #(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' hsp hsp).trans_eq Cardinal.continuum_mul_self
  exact hle1.trans (hle2.trans hprod)

/-- The set `longGeometricChords` of chords longer than $\sqrt{3}$ has cardinality of the
continuum. -/
theorem mk_longGeometricChords : #longGeometricChords = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_set_le _).trans mk_geometricChord_le_continuum) ?_
  let f : Set.Ioo (0 : ℝ) (Real.pi / 6) → longGeometricChords := fun θ ↦
    let a := bertrandCirclePoint θ.1
    let b := bertrandCirclePoint (θ.1 + Real.pi)
    have hab : a.1 ≠ b.1 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp only [a, b, bertrandCirclePoint_apply_zero, Real.cos_add_pi] at h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp only [a, b, bertrandCirclePoint_apply_one, Real.sin_add_pi] at h1
      have hsq : Real.cos θ.1 ^ 2 + Real.sin θ.1 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ.1
      have hc0 : Real.cos θ.1 = 0 := by linarith
      have hs0 : Real.sin θ.1 = 0 := by linarith
      rw [hc0, hs0] at hsq; norm_num at hsq
    ⟨mkGeometricChord a.1 b.1 a.2 b.2 hab, by
      rw [mkGeometricChord_mem_longGeometricChords_iff]
      have hsq : dist a.1 b.1 ^ 2 = 4 := by
        rw [dist_sq_bertrandCirclePoint]
        have hsub : θ.1 - (θ.1 + Real.pi) = -Real.pi := by ring
        rw [hsub, Real.cos_neg, Real.cos_pi]; norm_num
      have hd2 : dist a.1 b.1 = 2 := by nlinarith [dist_nonneg (x := a.1) (y := b.1)]
      rw [hd2]
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [Real.sq_sqrt (by norm_num)]; norm_num⟩
  have hf : Function.Injective f := fun θ₁ θ₂ h ↦ by
    have hmem : (bertrandCirclePoint θ₁.1).1 ∈ (f θ₂).1.1 := by
      have h' := congrArg Subtype.val h
      rw [← h']
      exact (mem_mkGeometricChord_iff _ _ _).mpr (Or.inl rfl)
    rw [show (f θ₂).1 = mkGeometricChord (bertrandCirclePoint θ₂.1).1
        (bertrandCirclePoint (θ₂.1 + Real.pi)).1 _ _ _ from rfl,
      mem_mkGeometricChord_iff] at hmem
    rcases hmem with h_eq | h_eq
    · have hsin : Real.sin θ₁.1 = Real.sin θ₂.1 := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h_eq
        simpa [bertrandCirclePoint_apply_one] using h1
      exact Subtype.ext (Real.injOn_sin
        ⟨by linarith [Real.pi_pos, θ₁.2.1], by linarith [Real.pi_pos, θ₁.2.2]⟩
        ⟨by linarith [Real.pi_pos, θ₂.2.1], by linarith [Real.pi_pos, θ₂.2.2]⟩ hsin)
    · have hsin : Real.sin θ₁.1 = -Real.sin θ₂.1 := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h_eq
        simpa [bertrandCirclePoint_apply_one, Real.sin_add_pi] using h1
      have h1 : 0 < Real.sin θ₁.1 :=
        Real.sin_pos_of_pos_of_lt_pi θ₁.2.1 (by linarith [Real.pi_pos, θ₁.2.2])
      have h2 : 0 < Real.sin θ₂.1 :=
        Real.sin_pos_of_pos_of_lt_pi θ₂.2.1 (by linarith [Real.pi_pos, θ₂.2.2])
      linarith
  rw [← Cardinal.mk_Ioo_real (by positivity : (0 : ℝ) < Real.pi / 6)]
  exact Cardinal.mk_le_of_injective hf

/-- The complement `(longGeometricChordsᶜ : Set GeometricChord)` of short and triangle-side
chords has cardinality of the continuum. -/
theorem mk_compl_longGeometricChords : #(longGeometricChordsᶜ : Set GeometricChord) = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_set_le _).trans mk_geometricChord_le_continuum) ?_
  let f : Set.Ioo (0 : ℝ) (Real.pi / 6) → (longGeometricChordsᶜ : Set GeometricChord) := fun θ ↦
    let a := bertrandCirclePoint θ.1
    let b := bertrandCirclePoint (θ.1 + Real.pi / 3)
    have hab : a.1 ≠ b.1 := fun h ↦ by
      have hdsq : dist a.1 b.1 ^ 2 = 1 := by
        rw [dist_sq_bertrandCirclePoint]
        have hsub : θ.1 - (θ.1 + Real.pi / 3) = -(Real.pi / 3) := by ring
        rw [hsub, Real.cos_neg, Real.cos_pi_div_three]; norm_num
      rw [h, dist_self, zero_pow two_ne_zero] at hdsq; norm_num at hdsq
    ⟨mkGeometricChord a.1 b.1 a.2 b.2 hab, by
      rw [Set.mem_compl_iff, mkGeometricChord_mem_longGeometricChords_iff]
      have hdsq : dist a.1 b.1 ^ 2 = 1 := by
        rw [dist_sq_bertrandCirclePoint]
        have hsub : θ.1 - (θ.1 + Real.pi / 3) = -(Real.pi / 3) := by ring
        rw [hsub, Real.cos_neg, Real.cos_pi_div_three]; norm_num
      have hd1 : dist a.1 b.1 = 1 := by nlinarith [dist_nonneg (x := a.1) (y := b.1)]
      rw [hd1]
      intro hlt
      have h1 : (Real.sqrt 3) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg 3) two_ne_zero
      rw [Real.sq_sqrt (by norm_num)] at h1; norm_num at h1⟩
  have hf : Function.Injective f := fun θ₁ θ₂ h ↦ by
    have hmem : (bertrandCirclePoint θ₁.1).1 ∈ (f θ₂).1.1 := by
      have h' := congrArg Subtype.val h
      rw [← h']
      exact (mem_mkGeometricChord_iff _ _ _).mpr (Or.inl rfl)
    rw [show (f θ₂).1 = mkGeometricChord (bertrandCirclePoint θ₂.1).1
        (bertrandCirclePoint (θ₂.1 + Real.pi / 3)).1 _ _ _ from rfl,
      mem_mkGeometricChord_iff] at hmem
    rcases hmem with h_eq | h_eq
    · have hsin : Real.sin θ₁.1 = Real.sin θ₂.1 := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h_eq
        simpa [bertrandCirclePoint_apply_one] using h1
      exact Subtype.ext (Real.injOn_sin
        ⟨by linarith [Real.pi_pos, θ₁.2.1], by linarith [Real.pi_pos, θ₁.2.2]⟩
        ⟨by linarith [Real.pi_pos, θ₂.2.1], by linarith [Real.pi_pos, θ₂.2.2]⟩ hsin)
    · have hcos : Real.cos θ₁.1 = Real.cos (θ₂.1 + Real.pi / 3) := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h_eq
        simpa [bertrandCirclePoint_apply_zero] using h0
      have hinj := Real.injOn_cos
        ⟨θ₁.2.1.le, by linarith [Real.pi_pos, θ₁.2.2]⟩
        ⟨by linarith [θ₂.2.1, Real.pi_pos], by linarith [Real.pi_pos, θ₂.2.2]⟩ hcos
      exfalso
      linarith [θ₁.2.2, θ₂.2.1, Real.pi_pos]
  rw [← Cardinal.mk_Ioo_real (by positivity : (0 : ℝ) < Real.pi / 6)]
  exact Cardinal.mk_le_of_injective hf

/-- Sample space $[0, 1]$ for Klazar's Solution 7 and De Montessus continuum bijections. -/
abbrev Solution7Space : Type := Set.Icc (0 : ℝ) 1

/-- Normalized Lebesgue probability measure on $[0, 1]$. -/
@[expose] noncomputable def solution7Measure : Measure Solution7Space :=
  Measure.comap Subtype.val volume

/-- Definitional equation for `solution7Measure`. -/
theorem solution7Measure_def :
    solution7Measure = Measure.comap Subtype.val volume := rfl

private theorem measurableEmbedding_solution7 :
    MeasurableEmbedding (Subtype.val : Solution7Space → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

/-- The normalized Lebesgue measure `solution7Measure` on $[0, 1]$ is a probability measure. -/
instance : IsProbabilityMeasure solution7Measure := by
  constructor
  rw [solution7Measure, measurableEmbedding_solution7.comap_apply, Set.image_univ,
    Subtype.range_coe_subtype, Set.ofPred_mem_eq, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private theorem solution7Space_card_eq : #Solution7Space = 𝔠 := by
  rw [Cardinal.mk_Icc_real zero_lt_one]

private theorem exists_bijective_of_card_eq_continuum {A : Set Solution7Space}
    {B : Set GeometricChord} (hA : #A = 𝔠) (hAc : #(Aᶜ : Set Solution7Space) = 𝔠)
    (hB : #B = 𝔠) (hBc : #(Bᶜ : Set GeometricChord) = 𝔠) :
    ∃ F : Solution7Space → GeometricChord, Function.Bijective F ∧ F ⁻¹' B = A := by
  obtain ⟨e₁⟩ := Quotient.exact (hA.trans hB.symm)
  obtain ⟨e₂⟩ := Quotient.exact (hAc.trans hBc.symm)
  classical
  let F : Solution7Space → GeometricChord := fun x ↦
    if hx : x ∈ A then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
  have hpre : F ⁻¹' B = A := by
    ext x
    simp only [Set.mem_preimage, F]
    by_cases hx : x ∈ A
    · rw [dite_eq_left hx]
      exact iff_of_true (e₁ ⟨x, hx⟩).2 hx
    · rw [dite_eq_right hx]
      exact iff_of_false (e₂ ⟨x, hx⟩).2 hx
  have hinj : Function.Injective F := fun x y hxy ↦ by
    dsimp only [F] at hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [dite_eq_left hx, dite_eq_left hy] at hxy
      exact congrArg Subtype.val (e₁.injective (Subtype.ext hxy))
    · rw [dite_eq_left hx, dite_eq_right hy] at hxy
      exact absurd ((e₁ ⟨x, hx⟩).2) (hxy ▸ (e₂ ⟨y, hy⟩).2)
    · rw [dite_eq_right hx, dite_eq_left hy] at hxy
      exact absurd ((e₁ ⟨y, hy⟩).2) (hxy.symm ▸ (e₂ ⟨x, hx⟩).2)
    · rw [dite_eq_right hx, dite_eq_right hy] at hxy
      exact congrArg Subtype.val (e₂.injective (Subtype.ext hxy))
  have hsurj : Function.Surjective F := fun T ↦ by
    by_cases hT : T ∈ B
    · refine ⟨(e₁.symm ⟨T, hT⟩).1, ?_⟩
      dsimp only [F]
      rw [dite_eq_left (e₁.symm ⟨T, hT⟩).2]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨T, hT⟩)
    · refine ⟨(e₂.symm ⟨T, hT⟩).1, ?_⟩
      dsimp only [F]
      rw [dite_eq_right (e₂.symm ⟨T, hT⟩).2]
      exact congrArg Subtype.val (e₂.apply_symm_apply ⟨T, hT⟩)
  exact ⟨F, ⟨hinj, hsurj⟩, hpre⟩

private theorem mk_solution7Space_Ioc_le (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    #({x : Solution7Space | x.1 ≤ p} : Set Solution7Space) = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_set_le _).trans solution7Space_card_eq.le) ?_
  let f : Set.Icc (0 : ℝ) p → {x : Solution7Space | x.1 ≤ p} := fun x ↦
    ⟨⟨x.1, ⟨x.2.1, x.2.2.trans hp1⟩⟩, x.2.2⟩
  have hf : Function.Injective f := fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
  rw [← Cardinal.mk_Icc_real hp0]
  exact Cardinal.mk_le_of_injective hf

private theorem mk_solution7Space_Ioi_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    #(({x : Solution7Space | x.1 ≤ p}ᶜ : Set Solution7Space)) = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_set_le _).trans solution7Space_card_eq.le) ?_
  let f : Set.Ioc p 1 → ({x : Solution7Space | x.1 ≤ p}ᶜ : Set Solution7Space) := fun x ↦
    ⟨⟨x.1, ⟨hp0.trans x.2.1.le, x.2.2⟩⟩, not_le.mpr x.2.1⟩
  have hf : Function.Injective f := fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
  rw [← Cardinal.mk_Ioc_real hp1]
  exact Cardinal.mk_le_of_injective hf

private theorem cantorSet_card_continuum : #cantorSet = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_set_le _).trans Cardinal.mk_real.le) ?_
  let φ : (ℕ → Bool) → cantorSet := fun f ↦
    ⟨Real.ofDigits (fun n ↦ if f n then 2 else 0),
      ofDigits_zero_two_sequence_mem_cantorSet fun n ↦ by cases hfn : f n <;> simp⟩
  have hφ : Function.Injective φ := fun f g h ↦ by
    have ha : ∀ n, (fun n ↦ if f n then (2 : Fin 3) else 0) n ≠ 1 := fun n ↦ by
      cases hfn : f n <;> simp [hfn]
    have hb : ∀ n, (fun n ↦ if g n then (2 : Fin 3) else 0) n ≠ 1 := fun n ↦ by
      cases hgn : g n <;> simp [hgn]
    have heq := ofDigits_zero_two_sequence_unique ha hb (congrArg Subtype.val h)
    ext n
    have hn := congrFun heq n
    cases hf : f n <;> cases hg : g n <;> simp_all
  have hcard : #(ℕ → Bool) = 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_fintype, Fintype.card_bool, Cardinal.mk_nat,
      Cardinal.lift_natCast, Cardinal.lift_aleph0, Nat.cast_ofNat, Cardinal.two_power_aleph0]
  exact hcard ▸ Cardinal.mk_le_of_injective hφ

private theorem preCantorSet_measurable (n : ℕ) : MeasurableSet (preCantorSet n) := by
  induction n with
  | zero => rw [preCantorSet_zero]; exact measurableSet_Icc
  | succ n ih =>
    rw [preCantorSet_succ]
    have hm1 : MeasurableEmbedding (fun x : ℝ ↦ x * (1 / 3 : ℝ)) :=
      (Homeomorph.mulRight₀ (1 / 3 : ℝ) (by norm_num)).isClosedEmbedding.measurableEmbedding
    have hm2 : MeasurableEmbedding (fun x : ℝ ↦ (2 + x) * (1 / 3 : ℝ)) :=
      ((Homeomorph.addLeft (2 : ℝ)).trans
        (Homeomorph.mulRight₀ (1 / 3 : ℝ) (by norm_num))).isClosedEmbedding.measurableEmbedding
    have h1 : (· / 3) '' preCantorSet n = (fun x : ℝ ↦ x * (1 / 3 : ℝ)) '' preCantorSet n := by
      ext y; simp [div_eq_mul_inv]
    have h2 : (fun x ↦ (2 + x) / 3) '' preCantorSet n =
        (fun x : ℝ ↦ (2 + x) * (1 / 3 : ℝ)) '' preCantorSet n := by
      ext y; simp [div_eq_mul_inv]
    rw [h1, h2]
    exact (hm1.measurableSet_image.mpr ih).union (hm2.measurableSet_image.mpr ih)

private theorem volume_preCantorSet_le (n : ℕ) :
    volume (preCantorSet n) ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
  induction n with
  | zero =>
    rw [preCantorSet_zero, Real.volume_Icc, sub_zero, pow_zero]
  | succ n ih =>
    rw [preCantorSet_succ]
    have hscale : ∀ (f : ℝ → ℝ) (d : ℝ), (∀ x, f x = (1 / 3 : ℝ) * x + d) →
        ∀ s : Set ℝ, MeasurableSet s →
          volume (f '' s) ≤ ENNReal.ofReal (1 / 3) * volume s := by
      intro f d hf s hs
      have hpre : f '' s = (fun x : ℝ ↦ (3 : ℝ) * (x - d)) ⁻¹' s := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [hf x]; convert hx using 1; ring
        · intro hy
          refine ⟨(3 : ℝ) * (y - d), hy, ?_⟩
          rw [hf]; ring
      rw [hpre]
      have hpre_sub : (fun x : ℝ ↦ (3 : ℝ) * (x - d)) ⁻¹' s =
          (fun x : ℝ ↦ x + (-d)) ⁻¹' ((fun x : ℝ ↦ (3 : ℝ) * x) ⁻¹' s) := by
        ext y; simp [Set.mem_preimage, sub_eq_add_neg]
      rw [hpre_sub, measure_preimage_add_right volume (-d),
        Real.volume_preimage_mul_left (by norm_num)]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹), show (3 : ℝ)⁻¹ = 1 / 3 by norm_num]
    have h1 : volume ((· / 3) '' preCantorSet n) ≤
        ENNReal.ofReal (1 / 3) * volume (preCantorSet n) :=
      hscale _ 0 (fun x ↦ by ring) _ (preCantorSet_measurable n)
    have h2 : volume ((fun x ↦ (2 + x) / 3) '' preCantorSet n) ≤
        ENNReal.ofReal (1 / 3) * volume (preCantorSet n) :=
      hscale _ (2 / 3) (fun x ↦ by ring) _ (preCantorSet_measurable n)
    calc volume ((· / 3) '' preCantorSet n ∪ (fun x ↦ (2 + x) / 3) '' preCantorSet n)
        ≤ volume ((· / 3) '' preCantorSet n) +
            volume ((fun x ↦ (2 + x) / 3) '' preCantorSet n) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 3) * volume (preCantorSet n) +
            ENNReal.ofReal (1 / 3) * volume (preCantorSet n) := add_le_add h1 h2
      _ = ENNReal.ofReal (2 / 3) * volume (preCantorSet n) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
      _ ≤ ENNReal.ofReal (2 / 3) * ENNReal.ofReal ((2 / 3 : ℝ) ^ n) :=
          mul_le_mul_right ih _
      _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), pow_succ']

private theorem volume_cantorSet : volume cantorSet = 0 := by
  refine le_antisymm ?_ zero_le
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, _, hr0, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr_pos (by norm_num : (2 / 3 : ℝ) < 1)
  have hle : volume cantorSet ≤ volume (preCantorSet n) :=
    measure_mono (Set.iInter_subset preCantorSet n)
  exact ((hle.trans (volume_preCantorSet_le n)).trans_lt
    (((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hn).trans hr_lt)).le

private theorem cantorSet_measurable : MeasurableSet cantorSet :=
  MeasurableSet.iInter preCantorSet_measurable

/-- Every value $p \in [0, 1]$ arises as $\mathrm{Pr}_{\mathrm{Be}}$ for a bijective measurable
chord map $F : [0, 1] \to \mathcal{CH}$ (De Montessus' continuum family). -/
theorem exists_bijective_bertrandProb_eq {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ F : Solution7Space → GeometricChord,
      Function.Bijective F ∧ MeasurableSet (F ⁻¹' longGeometricChords) ∧
        bertrandProb solution7Measure F = p := by
  let C : Set Solution7Space := Subtype.val ⁻¹' cantorSet
  have hCm : MeasurableSet C := measurable_subtype_coe cantorSet_measurable
  have hC_card : #C = 𝔠 := by
    let e : cantorSet ≃ C :=
      { toFun := fun x ↦ ⟨⟨x.1, cantorSet_subset_unitInterval x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Cardinal.eq.mpr ⟨e⟩, cantorSet_card_continuum]
  have hCc_card : #(Cᶜ : Set Solution7Space) = 𝔠 := by
    refine le_antisymm ((Cardinal.mk_set_le _).trans solution7Space_card_eq.le) ?_
    let f : Set.Ioo (1 / 3 : ℝ) (2 / 3) → (Cᶜ : Set Solution7Space) := fun x ↦
      ⟨⟨x.1, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩, fun hx ↦ by
        have h1 : x.1 ∈ preCantorSet 1 := Set.iInter_subset preCantorSet 1 hx
        rw [preCantorSet_succ, preCantorSet_zero] at h1
        rcases h1 with ⟨y, hy, hy_eq⟩ | ⟨y, hy, hy_eq⟩ <;> linarith [hy.1, hy.2, x.2.1, x.2.2]⟩
    have hf : Function.Injective f := fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
    rw [← Cardinal.mk_Ioo_real (by norm_num : (1 / 3 : ℝ) < 2 / 3)]
    exact Cardinal.mk_le_of_injective hf
  have hC_meas : solution7Measure C = 0 := by
    rw [solution7Measure, measurableEmbedding_solution7.comap_apply]
    refine measure_mono_null ?_ volume_cantorSet
    rintro y ⟨x, hx, rfl⟩; exact hx
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · obtain ⟨F, hF_bij, hF_pre⟩ := exists_bijective_of_card_eq_continuum
      hC_card hCc_card mk_longGeometricChords mk_compl_longGeometricChords
    refine ⟨F, hF_bij, hF_pre ▸ hCm, ?_⟩
    rw [bertrandProb_apply, hF_pre, hC_meas]; simp
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · have hCcc : #((Cᶜ : Set Solution7Space)ᶜ : Set Solution7Space) = 𝔠 := by
        simpa [compl_compl] using hC_card
      obtain ⟨F, hF_bij, hF_pre⟩ := exists_bijective_of_card_eq_continuum
        hCc_card hCcc mk_longGeometricChords mk_compl_longGeometricChords
      refine ⟨F, hF_bij, hF_pre ▸ hCm.compl, ?_⟩
      simp [bertrandProb_apply, hF_pre, measure_compl hCm (measure_ne_top _ _), hC_meas]
    · obtain ⟨F, hF_bij, hF_pre⟩ := exists_bijective_of_card_eq_continuum
        (mk_solution7Space_Ioc_le p hp0 hp1.le) (mk_solution7Space_Ioi_le p hp0.le hp1)
        mk_longGeometricChords mk_compl_longGeometricChords
      refine ⟨F, hF_bij, ?_, ?_⟩
      · rw [hF_pre]
        exact measurable_subtype_coe measurableSet_Iic
      · rw [bertrandProb_apply, hF_pre, solution7Measure, measurableEmbedding_solution7.comap_apply]
        have himg : Subtype.val '' {x : Solution7Space | x.1 ≤ p} = Set.Icc (0 : ℝ) p := by
          ext x
          simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Icc,
            exists_and_right, exists_eq_right]
          exact ⟨fun ⟨⟨hx0, _⟩, hx1⟩ ↦ ⟨hx0, hx1⟩,
            fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, hx1.trans hp1.le⟩, hx1⟩⟩
        rw [himg, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hp0.le]

private noncomputable def solution7Spec :
    {F : Solution7Space → GeometricChord //
      Function.Bijective F ∧
        F ⁻¹' longGeometricChords = {x : Solution7Space | x.1 ≤ 2021 / 2022}} :=
  Classical.indefiniteDescription _ (by
    obtain ⟨F, h1, h2⟩ := exists_bijective_of_card_eq_continuum
      (mk_solution7Space_Ioc_le (2021 / 2022) (by norm_num) (by norm_num))
      (mk_solution7Space_Ioi_le (2021 / 2022) (by norm_num) (by norm_num))
      mk_longGeometricChords mk_compl_longGeometricChords
    exact ⟨F, h1, h2⟩)

/-- Explicit bijection $F_7 : [0, 1] \to \mathcal{CH}$ sending $[0, 2021/2022]$ onto
$\mathcal{CH}_l$ and $(2021/2022, 1]$ onto $\mathcal{CH} \setminus \mathcal{CH}_l$. -/
noncomputable def solution7Map : Solution7Space → GeometricChord :=
  solution7Spec.1

/-- Klazar's Solution 7 map `solution7Map` is a bijection onto `GeometricChord`. -/
theorem solution7Map_bijective : Function.Bijective solution7Map :=
  solution7Spec.2.1

/-- The preimage of `longGeometricChords` under `solution7Map` is $[0, 2021/2022]$. -/
theorem preimage_solution7Map_longGeometricChords :
    solution7Map ⁻¹' longGeometricChords = {x : Solution7Space | x.1 ≤ 2021 / 2022} :=
  solution7Spec.2.2

/-- The preimage of `longGeometricChords` under `solution7Map` is measurable. -/
theorem measurableSet_preimage_solution7Map :
    MeasurableSet (solution7Map ⁻¹' longGeometricChords) := by
  rw [preimage_solution7Map_longGeometricChords]
  exact measurable_subtype_coe measurableSet_Iic

/-- Klazar's Solution 7 yields $\mathrm{Pr}_{\mathrm{Be}} = 2021 / 2022$. -/
theorem bertrandProb_solution7 :
    bertrandProb solution7Measure solution7Map = 2021 / 2022 := by
  rw [bertrandProb_apply, preimage_solution7Map_longGeometricChords, solution7Measure,
    measurableEmbedding_solution7.comap_apply]
  have himg : Subtype.val '' {x : Solution7Space | x.1 ≤ 2021 / 2022} =
      Set.Icc (0 : ℝ) (2021 / 2022) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Icc, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨⟨hx0, _⟩, hx1⟩ ↦ ⟨hx0, hx1⟩, fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, by linarith⟩, hx1⟩⟩
  rw [himg, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]

end Papers.arxiv_2211_06749

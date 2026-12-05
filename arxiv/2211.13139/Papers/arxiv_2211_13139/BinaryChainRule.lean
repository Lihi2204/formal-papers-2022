module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Extension of a Method of
   Gilmer", arXiv:2211.13139, https://arxiv.org/abs/2211.13139. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.IdentDistrib

/-!
# Binary Conditional Entropy, Coordinate Chain Rule, and Union Reduction

Formalization of the Boolean conditional entropy formula in terms of `Real.binEntropy`, the
coordinate-by-coordinate Shannon entropy chain rule on `Finset (Fin n)`, and the i.i.d. union
coordinate reduction underlying Theorem 1 and its reduction to Lemma 1 in Luke Pebody's
*Extension of a method of Gilmer* (`arXiv:2211.13139v1`,
`GilmerPaper.tex`), using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_13139.condEntropyReal_bool_eq_sum`: conditional Shannon entropy of a
  finite measure on `Bool × ι` expressed via `Real.binEntropy`.
* `Papers.arxiv_2211_13139.condEntropyRVReal_bool_eq_sum`: conditional Shannon entropy of a
  Boolean random variable `U : Ω → Bool` given `V : Ω → ι` expressed via `Real.binEntropy`.
* `Papers.arxiv_2211_13139.finsetFinMeasurableEquiv`, `finsetFinMeasurableEquiv_def`,
  `finsetFinMeasurableEquiv_apply`, `finsetFinMeasurableEquiv_symm_apply`: measurable
  equivalence between `Finset (Fin n)` and `Fin n → Bool`.
* `Papers.arxiv_2211_13139.shannonEntropyRVReal_finset_fin_eq_sum_condEntropy`:
  coordinate-by-coordinate chain rule decomposing `shannonEntropyRVReal S P` for
  `S : Ω → Finset (Fin n)` into conditional entropies of membership indicators.
* `Papers.arxiv_2211_13139.condEntropyRVReal_bool_or_reduction`: exact binary conditional
  entropy reduction for `X₁ ω || X₂ ω` conditioned on `(S₁ ω, S₂ ω)` for i.i.d. pairs
  `(X₁, S₁)` and `(X₂, S₂)`.
* `Papers.arxiv_2211_13139.condEntropyRVReal_union_coord_reduction`: for i.i.d. random
  subsets `A, B : Ω → Finset (Fin n)` and `k : Fin n`, existence of prefix weights `p` and
  conditional probabilities `v` matching `k`'s conditional entropy in `A` and lower-bounding
  `k`'s conditional entropy in `A ∪ B` via `InformationTheory.condEntropyRVReal_le_comp_right`.
* `Papers.arxiv_2211_13139.exists_nondegenerate_union_coord_reduction_witness`:
  non-degenerate `Fin 2` probability distribution witness for
  `shannonEntropyRVReal_finset_fin_eq_sum_condEntropy` and
  `condEntropyRVReal_union_coord_reduction`.

## Source correspondence

Formalizes the information-theoretic chain rule and i.i.d. coordinate reduction connecting
Section 1 (`\label{T:main}`, `GilmerPaper.tex:43-47`) to Section 2 (`\label{L:main}`,
`GilmerPaper.tex:66-74`) of `arXiv:2211.13139v1` (citing Gilmer's argument at
`GilmerPaper.tex:73`):
* Boolean conditional entropy in terms of `Real.binEntropy`:
  `condEntropyReal_bool_eq_sum`, `condEntropyRVReal_bool_eq_sum`.
* Subset coordinate chain rule via `InformationTheory.shannonEntropyRVReal_pi_fin`:
  `finsetFinMeasurableEquiv`, `shannonEntropyRVReal_finset_fin_eq_sum_condEntropy`.
* Exact Boolean OR reduction and conditional data-processing reduction for `A ∪ B` via
  `InformationTheory.condEntropyRVReal_le_comp_right` and independence:
  `condEntropyRVReal_bool_or_reduction`, `condEntropyRVReal_union_coord_reduction`,
  `exists_nondegenerate_union_coord_reduction_witness`.

## Formalization notes

None for the binary conditional entropy identity, coordinate chain rule, and i.i.d. coordinate
reduction (`GilmerPaper.tex:73` delegates this step to Gilmer).
-/

public section

namespace Papers.arxiv_2211_13139

open Filter Set Real MeasureTheory ProbabilityTheory
open scoped BigOperators

section BinaryConditionalEntropy

private lemma mul_log_div_eq_mul_negMulLog (a p : ℝ) (hp : p ≠ 0) :
    a * Real.log (p / a) = p * Real.negMulLog (a / p) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.log_div hp ha, Real.negMulLog, Real.log_div ha hp]
    field_simp
    ring

private lemma bool_snd_measureReal_singleton {ι : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ρ : Measure (Bool × ι)) [IsFiniteMeasure ρ] (y : ι) :
    ρ.snd.real {y} = ρ.real {(true, y)} + ρ.real {(false, y)} := by
  have hpre : Prod.snd ⁻¹' ({y} : Set ι) = {(true, y)} ∪ {(false, y)} := by
    ext ⟨b, y'⟩
    cases b <;> simp
  have hdisj : Disjoint ({(true, y)} : Set (Bool × ι)) {(false, y)} := by
    simp
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y), hpre,
    measure_union hdisj (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _), Measure.real, Measure.real]

private lemma bool_fst_measureReal_singleton {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ρ : Measure (Bool × ι)) [IsFiniteMeasure ρ] (b : Bool) :
    ρ.fst.real {b} = ∑ y : ι, ρ.real {(b, y)} := by
  have hpre : Prod.fst ⁻¹' ({b} : Set Bool) =
      ((({b} : Finset Bool) ×ˢ (Finset.univ : Finset ι) : Finset (Bool × ι)) :
        Set (Bool × ι)) := by
    ext ⟨b', y⟩
    simp [eq_comm]
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton b), hpre,
    ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

private lemma map_prodMk_bool_real_singleton {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {U : Ω → Bool} {V : Ω → ι}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (b : Bool) (y : ι) :
    (P.map fun ω ↦ (U ω, V ω)).real {(b, y)} = P.real (U ⁻¹' {b} ∩ V ⁻¹' {y}) := by
  rw [Measure.real,
    Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton (b, y)),
    ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]

private lemma bool_inter_measureReal_add {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → Bool} {V : Ω → ι}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (y : ι) :
    P.real (U ⁻¹' {true} ∩ V ⁻¹' {y}) + P.real (U ⁻¹' {false} ∩ V ⁻¹' {y}) =
      P.real (V ⁻¹' {y}) := by
  have h := bool_snd_measureReal_singleton (P.map fun ω ↦ (U ω, V ω)) y
  rw [Measure.snd_map_prodMk₀ hU hV, map_prodMk_bool_real_singleton hU hV true y,
    map_prodMk_bool_real_singleton hU hV false y] at h
  rw [← h, Measure.real, Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y),
    Measure.real]

private lemma sum_bool_inter_measureReal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → Bool} {V : Ω → ι}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (b : Bool) :
    ∑ y : ι, P.real (U ⁻¹' {b} ∩ V ⁻¹' {y}) = P.real (U ⁻¹' {b}) := by
  have h := bool_fst_measureReal_singleton (P.map fun ω ↦ (U ω, V ω)) b
  rw [Measure.fst_map_prodMk₀ hU hV] at h
  simp_rw [map_prodMk_bool_real_singleton hU hV b] at h
  rw [← h, Measure.real, Measure.map_apply_of_aemeasurable hU (measurableSet_singleton b),
    Measure.real]

private lemma sum_preimage_singleton_measureReal_eq_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ι} (hV : AEMeasurable V P) :
    ∑ y : ι, P.real (V ⁻¹' {y}) = 1 := by
  have huniv : (P.map V) Set.univ = 1 := by
    rw [Measure.map_apply_of_aemeasurable hV MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hmap : ∑ y : ι, (P.map V).real {y} = 1 := by
    have hsum : ∑ y : ι, (P.map V) {y} = (P.map V) Set.univ := by
      rw [← Finset.coe_univ, sum_measure_singleton]
    rw [show (1 : ℝ) = ((P.map V) Set.univ).toReal by simp [huniv], ← hsum,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  refine Eq.trans ?_ hmap
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y)]

/-- Conditional Shannon entropy of a finite measure `ρ` on `Bool × ι` expressed in terms of
`Real.binEntropy`. -/
theorem condEntropyReal_bool_eq_sum
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ρ : Measure (Bool × ι)) [IsFiniteMeasure ρ] :
    InformationTheory.condEntropyReal ρ =
      ∑ y : ι,
        let py := ρ.snd.real {y}
        let vy := if py = 0 then 0 else ρ.real {(true, y)} / py
        py * Real.binEntropy vy := by
  rw [InformationTheory.condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool]
  dsimp only
  have hsum : ρ.snd.real {y} = ρ.real {(true, y)} + ρ.real {(false, y)} :=
    bool_snd_measureReal_singleton ρ y
  split_ifs with hy
  · have ht0 : ρ.real {(true, y)} = 0 := by
      linarith [measureReal_nonneg (μ := ρ) (s := {(true, y)}),
        measureReal_nonneg (μ := ρ) (s := {(false, y)})]
    have hf0 : ρ.real {(false, y)} = 0 := by linarith
    simp [hy, ht0, hf0]
  · rw [mul_log_div_eq_mul_negMulLog _ _ hy, mul_log_div_eq_mul_negMulLog _ _ hy, ← mul_add,
      show ρ.real {(false, y)} / ρ.snd.real {y} = 1 - ρ.real {(true, y)} / ρ.snd.real {y} by
        field_simp; linarith [hsum],
      ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Conditional Shannon entropy of a Boolean random variable `U : Ω → Bool` given a finite
random variable `V : Ω → ι` expressed in terms of `Real.binEntropy`. -/
theorem condEntropyRVReal_bool_eq_sum
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → Bool} {V : Ω → ι}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    InformationTheory.condEntropyRVReal U V P =
      ∑ y : ι,
        let py := P.real (V ⁻¹' {y})
        let vy := if py = 0 then 0 else P.real (U ⁻¹' {true} ∩ V ⁻¹' {y}) / py
        py * Real.binEntropy vy := by
  rw [InformationTheory.condEntropyRVReal_def, condEntropyReal_bool_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsnd : (P.map fun ω ↦ (U ω, V ω)).snd.real {y} = P.real (V ⁻¹' {y}) := by
    rw [Measure.snd_map_prodMk₀ hU hV, Measure.real,
      Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y), Measure.real]
  rw [hsnd, map_prodMk_bool_real_singleton hU hV true y]

end BinaryConditionalEntropy

section FinsetChainRule

/-- Measurable equivalence identifying subsets `S : Finset (Fin n)` with their Boolean
membership indicator vectors `Fin n → Bool`. -/
def finsetFinMeasurableEquiv (n : ℕ)
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))] :
    Finset (Fin n) ≃ᵐ (Fin n → Bool) where
  toFun s k := decide (k ∈ s)
  invFun v := Finset.univ.filter fun k ↦ v k = true
  left_inv s := by
    ext k
    simp
  right_inv v := by
    ext k
    simp
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- Definitional unfolding of `finsetFinMeasurableEquiv` as a function. -/
lemma finsetFinMeasurableEquiv_def (n : ℕ)
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))] :
    (finsetFinMeasurableEquiv n : Finset (Fin n) → (Fin n → Bool)) =
      fun s k ↦ decide (k ∈ s) := by rfl

/-- Pointwise evaluation of `finsetFinMeasurableEquiv` at a subset and coordinate. -/
@[simp, grind =]
lemma finsetFinMeasurableEquiv_apply (n : ℕ)
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    (s : Finset (Fin n)) (k : Fin n) :
    finsetFinMeasurableEquiv n s k = decide (k ∈ s) := by rfl

/-- Inverse evaluation of `finsetFinMeasurableEquiv` on a Boolean vector. -/
@[simp, grind =]
lemma finsetFinMeasurableEquiv_symm_apply (n : ℕ)
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    (v : Fin n → Bool) :
    (finsetFinMeasurableEquiv n).symm v = Finset.univ.filter (fun k ↦ v k = true) := by rfl

/-- Coordinate-by-coordinate chain rule decomposing the Shannon entropy of a random subset
`S : Ω → Finset (Fin n)` into conditional entropies of its membership indicators. -/
theorem shannonEntropyRVReal_finset_fin_eq_sum_condEntropy
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → Finset (Fin n)} (hS : AEMeasurable S P) :
    InformationTheory.shannonEntropyRVReal S P =
      ∑ k : Fin n, InformationTheory.condEntropyRVReal
        (fun ω ↦ decide (k ∈ S ω))
        (fun ω (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ S ω)) P := by
  rw [← InformationTheory.shannonEntropyRVReal_comp_equiv (finsetFinMeasurableEquiv n) hS]
  have hcomp :
      ((finsetFinMeasurableEquiv n : Finset (Fin n) → (Fin n → Bool)) ∘ S) =
        fun ω (k : Fin n) ↦ decide (k ∈ S ω) := by
    ext ω k
    simp
  rw [hcomp]
  exact InformationTheory.shannonEntropyRVReal_pi_fin
    (U := fun (k : Fin n) ω ↦ decide (k ∈ S ω))
    fun k ↦
      (Measurable.of_discrete (f := fun s : Finset (Fin n) ↦ decide (k ∈ s))).comp_aemeasurable
        hS

end FinsetChainRule

section UnionCoordinateReduction

private lemma iid_preimage_inter_measureReal {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} {F G : Ω → γ}
    (hind : F ⟂ᵢ[P] G) (hid : IdentDistrib F G P P) (s t : γ) :
    P.real (F ⁻¹' {s} ∩ G ⁻¹' {t}) = P.real (F ⁻¹' {s}) * P.real (F ⁻¹' {t}) := by
  have hmeas : P (F ⁻¹' {s} ∩ G ⁻¹' {t}) = P (F ⁻¹' {s}) * P (G ⁻¹' {t}) :=
    hind.measure_inter_preimage_eq_mul {s} {t}
      (measurableSet_singleton s) (measurableSet_singleton t)
  have hid_meas : P (G ⁻¹' {t}) = P (F ⁻¹' {t}) :=
    (hid.measure_mem_eq (measurableSet_singleton t)).symm
  rw [Measure.real, hmeas, hid_meas, ENNReal.toReal_mul, Measure.real, Measure.real]

/-- For i.i.d. pairs `(X₁, S₁)` and `(X₂, S₂)` with Boolean `X₁, X₂` and finite-valued `S₁, S₂`,
the conditional entropy of `X₁ ω || X₂ ω` given `(S₁ ω, S₂ ω)` equals the bivariate binary-entropy
expectation `∑ s, ∑ t, p s * p t * Real.binEntropy (v s + v t - v s * v t)`. -/
theorem condEntropyRVReal_bool_or_reduction
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → Bool} {S₁ S₂ : Ω → ι}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hS₁ : AEMeasurable S₁ P) (hS₂ : AEMeasurable S₂ P)
    (hind : (fun ω ↦ (X₁ ω, S₁ ω)) ⟂ᵢ[P] (fun ω ↦ (X₂ ω, S₂ ω)))
    (hid : IdentDistrib (fun ω ↦ (X₁ ω, S₁ ω)) (fun ω ↦ (X₂ ω, S₂ ω)) P P) :
    ∃ p v : ι → ℝ,
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
      (∀ s, v s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ s, p s * v s = P.real {ω | X₁ ω = true}) ∧
      InformationTheory.condEntropyRVReal X₁ S₁ P =
        ∑ s, p s * Real.binEntropy (v s) ∧
      ∑ s, ∑ t, p s * p t * Real.binEntropy (v s + v t - v s * v t) =
        InformationTheory.condEntropyRVReal
          (fun ω ↦ X₁ ω || X₂ ω) (fun ω ↦ (S₁ ω, S₂ ω)) P := by
  let Z : Ω → Bool := fun ω ↦ X₁ ω || X₂ ω
  have hZ : AEMeasurable Z P :=
    (Measurable.of_discrete (f := fun b : Bool × Bool ↦ b.1 || b.2)).comp_aemeasurable
      (hX₁.prodMk hX₂)
  let p : ι → ℝ := fun s ↦ P.real (S₁ ⁻¹' {s})
  let v : ι → ℝ :=
    fun s ↦ if p s = 0 then 0 else P.real (X₁ ⁻¹' {true} ∩ S₁ ⁻¹' {s}) / p s
  refine ⟨p, v, fun _ ↦ measureReal_nonneg, sum_preimage_singleton_measureReal_eq_one hS₁,
    fun s ↦ ?_, ?_, condEntropyRVReal_bool_eq_sum hX₁ hS₁, ?_⟩
  · dsimp only [v]
    split_ifs with hs
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < p s := lt_of_le_of_ne measureReal_nonneg (Ne.symm hs)
      have hle : P.real (X₁ ⁻¹' {true} ∩ S₁ ⁻¹' {s}) ≤ p s :=
        measureReal_mono Set.inter_subset_right
      exact ⟨div_nonneg measureReal_nonneg hpos.le, (div_le_one hpos).2 hle⟩
  · have hterm : ∀ s, p s * v s = P.real (X₁ ⁻¹' {true} ∩ S₁ ⁻¹' {s}) := by
      intro s
      dsimp only [v]
      split_ifs with hs
      · have hle : P.real (X₁ ⁻¹' {true} ∩ S₁ ⁻¹' {s}) ≤ p s :=
          measureReal_mono Set.inter_subset_right
        have h0 : P.real (X₁ ⁻¹' {true} ∩ S₁ ⁻¹' {s}) = 0 :=
          le_antisymm (hle.trans_eq hs) measureReal_nonneg
        simp [hs, h0]
      · exact mul_div_cancel₀ _ hs
    simp_rw [hterm, sum_bool_inter_measureReal hX₁ hS₁ true]
    congr 1
  · have hind_S : S₁ ⟂ᵢ[P] S₂ := hind.comp measurable_snd measurable_snd
    have hid_S : IdentDistrib S₁ S₂ P P := hid.comp measurable_snd
    have hp_prod : ∀ s t,
        P.real ((fun ω ↦ (S₁ ω, S₂ ω)) ⁻¹' {(s, t)}) = p s * p t := by
      intro s t
      have hpre : (fun ω ↦ (S₁ ω, S₂ ω)) ⁻¹' ({(s, t)} : Set (ι × ι)) =
          S₁ ⁻¹' {s} ∩ S₂ ⁻¹' {t} := by
        ext ω
        simp
      rw [hpre, iid_preimage_inter_measureReal hind_S hid_S s t]
    have hfalse_self : ∀ r, P.real (X₁ ⁻¹' {false} ∩ S₁ ⁻¹' {r}) = p r * (1 - v r) := by
      intro r
      have hadd := bool_inter_measureReal_add hX₁ hS₁ r
      dsimp only [v]
      split_ifs with hr
      · have hle : P.real (X₁ ⁻¹' {false} ∩ S₁ ⁻¹' {r}) ≤ p r :=
          measureReal_mono Set.inter_subset_right
        have h0 : P.real (X₁ ⁻¹' {false} ∩ S₁ ⁻¹' {r}) = 0 :=
          le_antisymm (hle.trans_eq hr) measureReal_nonneg
        simp [hr, h0]
      · have hfalse : P.real (X₁ ⁻¹' {false} ∩ S₁ ⁻¹' {r}) =
            p r - P.real (X₁ ⁻¹' {true} ∩ S₁ ⁻¹' {r}) := by
          change P.real (X₁ ⁻¹' {true} ∩ S₁ ⁻¹' {r}) + P.real (X₁ ⁻¹' {false} ∩ S₁ ⁻¹' {r}) =
            p r at hadd
          linarith
        rw [hfalse]
        field_simp
    have hfalse_prod : ∀ s t,
        P.real (Z ⁻¹' {false} ∩ (fun ω ↦ (S₁ ω, S₂ ω)) ⁻¹' {(s, t)}) =
          p s * (1 - v s) * (p t * (1 - v t)) := by
      intro s t
      have hpre : Z ⁻¹' {false} ∩ (fun ω ↦ (S₁ ω, S₂ ω)) ⁻¹' {(s, t)} =
          (fun ω ↦ (X₁ ω, S₁ ω)) ⁻¹' {(false, s)} ∩
            (fun ω ↦ (X₂ ω, S₂ ω)) ⁻¹' {(false, t)} := by
        ext ω
        simp [Z, Prod.ext_iff]
        tauto
      have hpre_pair : ∀ r,
          (fun ω ↦ (X₁ ω, S₁ ω)) ⁻¹' ({(false, r)} : Set (Bool × ι)) =
            X₁ ⁻¹' {false} ∩ S₁ ⁻¹' {r} := by
        intro r
        ext ω
        simp
      rw [hpre, iid_preimage_inter_measureReal hind hid (false, s) (false, t),
        hpre_pair s, hpre_pair t, hfalse_self s, hfalse_self t]
    have hbool_union := condEntropyRVReal_bool_eq_sum hZ (hS₁.prodMk hS₂)
    rw [Fintype.sum_prod_type] at hbool_union
    refine Eq.trans ?_ hbool_union.symm
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only
    rw [hp_prod s t]
    split_ifs with hst
    · rw [hst, zero_mul, zero_mul]
    · have hadd_st := bool_inter_measureReal_add hZ (hS₁.prodMk hS₂) (s, t)
      rw [hp_prod s t, hfalse_prod s t] at hadd_st
      have htrue_st : P.real (Z ⁻¹' {true} ∩ (fun ω ↦ (S₁ ω, S₂ ω)) ⁻¹' {(s, t)}) =
          p s * p t * (v s + v t - v s * v t) := by
        linarith
      rw [htrue_st, mul_div_cancel_left₀ _ hst]

/-- For i.i.d. random subsets `A, B : Ω → Finset (Fin n)` and index `k : Fin n`, there exist
prefix-state weights `p : (Fin k.val → Bool) → ℝ` and conditional membership probabilities
`v : (Fin k.val → Bool) → ℝ` matching `k`'s conditional entropy in `A` and lower-bounding
`k`'s conditional entropy in `A ∪ B`. -/
theorem condEntropyRVReal_union_coord_reduction
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Ω → Finset (Fin n)} (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hind : A ⟂ᵢ[P] B) (hid : IdentDistrib A B P P) (k : Fin n) :
    ∃ p v : (Fin k.val → Bool) → ℝ,
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
      (∀ s, v s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ s, p s * v s = P.real {ω | k ∈ A ω}) ∧
      InformationTheory.condEntropyRVReal
        (fun ω ↦ decide (k ∈ A ω))
        (fun ω (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ A ω)) P =
        ∑ s, p s * Real.binEntropy (v s) ∧
      ∑ s, ∑ t, p s * p t * Real.binEntropy (v s + v t - v s * v t) ≤
        InformationTheory.condEntropyRVReal
          (fun ω ↦ decide (k ∈ A ω ∪ B ω))
          (fun ω (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ A ω ∪ B ω)) P := by
  have hX₁ : AEMeasurable (fun ω ↦ decide (k ∈ A ω)) P :=
    (Measurable.of_discrete (f := fun u : Finset (Fin n) ↦ decide (k ∈ u))).comp_aemeasurable hA
  have hX₂ : AEMeasurable (fun ω ↦ decide (k ∈ B ω)) P :=
    (Measurable.of_discrete (f := fun u : Finset (Fin n) ↦ decide (k ∈ u))).comp_aemeasurable hB
  have hS₁ :
      AEMeasurable (fun ω (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ A ω)) P :=
    (Measurable.of_discrete
      (f := fun (u : Finset (Fin n)) (j : Fin k.val) ↦
        decide ((⟨j.val, j.isLt.trans k.isLt⟩ : Fin n) ∈ u))).comp_aemeasurable hA
  have hS₂ :
      AEMeasurable (fun ω (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ B ω)) P :=
    (Measurable.of_discrete
      (f := fun (u : Finset (Fin n)) (j : Fin k.val) ↦
        decide ((⟨j.val, j.isLt.trans k.isLt⟩ : Fin n) ∈ u))).comp_aemeasurable hB
  have hfg : Measurable (fun u : Finset (Fin n) ↦
      (decide (k ∈ u),
       fun j : Fin k.val ↦ decide ((⟨j.val, j.isLt.trans k.isLt⟩ : Fin n) ∈ u))) :=
    Measurable.of_discrete
  obtain ⟨p, v, hp0, hp1, hv, hmean, hA_ent, hAB_eq⟩ :=
    condEntropyRVReal_bool_or_reduction hX₁ hX₂ hS₁ hS₂ (hind.comp hfg hfg) (hid.comp hfg)
  have hmean' : ∑ s, p s * v s = P.real {ω | k ∈ A ω} :=
    hmean.trans (by congr 1; ext ω; simp)
  refine ⟨p, v, hp0, hp1, hv, hmean', hA_ent, hAB_eq.trans_le ?_⟩
  have hZ_eq : (fun ω ↦ decide (k ∈ A ω) || decide (k ∈ B ω)) =
      (fun ω ↦ decide (k ∈ A ω ∪ B ω)) := by
    ext ω
    simp [Finset.mem_union]
  have hZlt_eq :
      (fun ω (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ A ω ∪ B ω)) =
        (fun (z : (Fin k.val → Bool) × (Fin k.val → Bool)) (j : Fin k.val) ↦ z.1 j || z.2 j) ∘
          fun ω ↦
            (fun (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ A ω),
             fun (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ B ω)) := by
    ext ω j
    simp [Finset.mem_union]
  have hZ : AEMeasurable (fun ω ↦ decide (k ∈ A ω ∪ B ω)) P :=
    (Measurable.of_discrete
      (f := fun u : Finset (Fin n) × Finset (Fin n) ↦ decide (k ∈ u.1 ∪ u.2))).comp_aemeasurable
      (hA.prodMk hB)
  rw [hZ_eq, hZlt_eq]
  exact InformationTheory.condEntropyRVReal_le_comp_right hZ (hS₁.prodMk hS₂)
    Measurable.of_discrete

/-- Non-degenerate `Fin 2` witness instantiating both the subset coordinate chain rule
`shannonEntropyRVReal_finset_fin_eq_sum_condEntropy` and the union coordinate reduction
`condEntropyRVReal_union_coord_reduction` on a product distribution with positive marginal
Shannon entropy. -/
theorem exists_nondegenerate_union_coord_reduction_witness :
    ∃ P : Measure (Finset (Fin 2) × Finset (Fin 2)),
      IsProbabilityMeasure P ∧
      0 < InformationTheory.shannonEntropyRVReal Prod.fst P ∧
      InformationTheory.shannonEntropyRVReal Prod.fst P =
        ∑ k : Fin 2, InformationTheory.condEntropyRVReal
          (fun ω : Finset (Fin 2) × Finset (Fin 2) ↦ decide (k ∈ ω.1))
          (fun ω (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ ω.1)) P ∧
      ∀ k : Fin 2, ∃ p v : (Fin k.val → Bool) → ℝ,
        (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
        (∀ s, v s ∈ Set.Icc (0 : ℝ) 1) ∧
        (∑ s, p s * v s = P.real {ω | k ∈ ω.1}) ∧
        InformationTheory.condEntropyRVReal
          (fun ω ↦ decide (k ∈ ω.1))
          (fun ω (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ ω.1)) P =
          ∑ s, p s * Real.binEntropy (v s) ∧
        ∑ s, ∑ t, p s * p t * Real.binEntropy (v s + v t - v s * v t) ≤
          InformationTheory.condEntropyRVReal
            (fun ω ↦ decide (k ∈ ω.1 ∪ ω.2))
            (fun ω (j : Fin k.val) ↦ decide (⟨j.val, j.isLt.trans k.isLt⟩ ∈ ω.1 ∪ ω.2)) P := by
  let μ : Measure (Finset (Fin 2)) := (PMF.uniformFintype (Finset (Fin 2))).toMeasure
  let P : Measure (Finset (Fin 2) × Finset (Fin 2)) := μ.prod μ
  have hfst : P.map Prod.fst = μ := by
    rw [← Measure.fst, Measure.fst_prod]
  have hsnd : P.map Prod.snd = μ := by
    rw [← Measure.snd, Measure.snd_prod]
  have hind : (Prod.fst : Finset (Fin 2) × Finset (Fin 2) → Finset (Fin 2)) ⟂ᵢ[P] Prod.snd :=
    (indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable).2 (by
        rw [show P.map (fun z : Finset (Fin 2) × Finset (Fin 2) ↦ (z.1, z.2)) = P from
          Measure.map_id, hfst, hsnd])
  have hid : IdentDistrib (Prod.fst : Finset (Fin 2) × Finset (Fin 2) → Finset (Fin 2))
      Prod.snd P P :=
    ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, hfst.trans hsnd.symm⟩
  refine ⟨P, inferInstance, ?_,
    shannonEntropyRVReal_finset_fin_eq_sum_condEntropy measurable_fst.aemeasurable,
    fun k ↦ condEntropyRVReal_union_coord_reduction
      measurable_fst.aemeasurable measurable_snd.aemeasurable hind hid k⟩
  rw [InformationTheory.shannonEntropyRVReal_def, hfst,
    (InformationTheory.shannonEntropyReal_eq_log_card_iff μ).2 fun s ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s),
        PMF.uniformFintype_apply]]
  exact Real.log_pos (by norm_num)

end UnionCoordinateReduction

end Papers.arxiv_2211_13139

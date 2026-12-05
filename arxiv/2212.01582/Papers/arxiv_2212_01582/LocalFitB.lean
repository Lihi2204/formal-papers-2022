module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tiskin, "The Chv\'atal-Sankoff
   problem: Understanding random string comparison through stochastic processes",
   arXiv:2212.01582, https://arxiv.org/abs/2212.01582. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01582.LocalFitOneStep

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 8 Three-Half-Step Model B vs Model CS Linking, `⧄`-Independence, and Step-3 Failure

Formalizes Section 8 (`cs-problem_jms.tex`, lines 1235–1354, 1403–1412) under standard Lean
axioms: `modelBTwoHalfStepMeasure` / `modelBThreeHalfStepMeasure`, `csParityCell` &
`csHalfStepCells_parity`, causal factorizations and Eq. (6a–c)
(`modelBThreeHalfStepMeasure_linking_iff`), `⧄`-independence at `B(opt)`, and failure of AB
independence at half-step 3 (`csParity_step3_not_ab`, `csParity_step3_not_isABSeq`).

## Source correspondence

- `arXiv:2212.01582` (`cs-problem_jms.tex`, Section 8,
  lines 1235–1354, 1403–1412).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_01582

open MeasureTheory ProbabilityTheory

/-! ### Section 1: Multi-half-step Model B measures and Model CS parity -/

private lemma measurable_cellStep_of {α : Type*} [MeasurableSpace α] {c x y : α → Bool}
    (hc : Measurable c) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a ↦ cellStep (c a) (x a) (y a)) :=
  (measurable_of_finite fun t : Bool × Bool × Bool ↦ cellStep t.1 t.2.1 t.2.2).comp
    (hc.prodMk (hx.prodMk hy))

/-- Measurability of the even half-step map `(ξ₀, c₀) ↦ halfStepEven c₀ ξ₀`. -/
lemma measurable_halfStepEven_pair :
    Measurable (fun p : SiteConfig × (ℤ → Bool) ↦ halfStepEven p.2 p.1) := by
  refine Measurable.of_eval fun s ↦ ?_
  have hc (k : ℤ) : Measurable (fun p : SiteConfig × (ℤ → Bool) ↦ p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hx (k : ℤ) : Measurable (fun p : SiteConfig × (ℤ → Bool) ↦ p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  simp_rw [halfStepEven_def]; split_ifs
  · exact measurable_snd.comp <| measurable_cellStep_of (hc _) (hx _) (hx _)
  · exact measurable_fst.comp <| measurable_cellStep_of (hc _) (hx _) (hx _)

/-- Measurability of the two-half-step site map `((ξ₀, c₀), c₁) ↦ ξ₂`. -/
lemma measurable_step2Config :
    Measurable (fun ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) ↦
      halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1)) := by
  refine Measurable.of_eval fun s ↦ ?_
  have h1 (k : ℤ) : Measurable (fun ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) ↦
      halfStepEven ω.1.2 ω.1.1 k) :=
    (measurable_pi_apply k).comp (measurable_halfStepEven_pair.comp measurable_fst)
  have hc (k : ℤ) : Measurable (fun ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) ↦ ω.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  simp_rw [halfStepOdd_def]; split_ifs
  · exact measurable_fst.comp <| measurable_cellStep_of (hc _) (h1 _) (h1 _)
  · exact measurable_snd.comp <| measurable_cellStep_of (hc _) (h1 _) (h1 _)

/-- Joint probability measure over entry `SiteConfig`, step-1 cells `c₀`, and step-2 cells `c₁`
in generalized Model $B$ with duality $p_3 = p_0$. -/
noncomputable def modelBTwoHalfStepMeasure (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) :
    Measure ((SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) :=
  modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂ ⊗ₘ
    (modelBCellsOddKernel p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀).comap
      (fun ω ↦ halfStepEven ω.2 ω.1) measurable_halfStepEven_pair

/-- Definitional unfolding of `modelBTwoHalfStepMeasure`. -/
lemma modelBTwoHalfStepMeasure_def (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) :
    modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂ =
      modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂ ⊗ₘ
        (modelBCellsOddKernel p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀).comap
          (fun ω ↦ halfStepEven ω.2 ω.1) measurable_halfStepEven_pair := by rfl

instance instIsProbabilityMeasure_modelBTwoHalfStepMeasure (u p₀ p₁ p₂ : ℝ)
    (hu : u ∈ Set.Icc 0 1) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1)
    (h₂ : p₂ ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂) := by
  rw [modelBTwoHalfStepMeasure_def]; infer_instance

/-- Joint probability measure over entry `SiteConfig` and three half-steps of Model $B$ cells
`(c₀, c₁, c₂)` with duality $p_3 = p_0$. -/
noncomputable def modelBThreeHalfStepMeasure (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) :
    Measure (((SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) × (ℤ → Bool)) :=
  modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂ ⊗ₘ
    (modelBCellsKernel p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀).comap
      (fun ω ↦ halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1)) measurable_step2Config

/-- Definitional unfolding of `modelBThreeHalfStepMeasure`. -/
lemma modelBThreeHalfStepMeasure_def (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) :
    modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂ =
      modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂ ⊗ₘ
        (modelBCellsKernel p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀).comap
          (fun ω ↦ halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1)) measurable_step2Config := by rfl

instance instIsProbabilityMeasure_modelBThreeHalfStepMeasure (u p₀ p₁ p₂ : ℝ)
    (hu : u ∈ Set.Icc 0 1) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1)
    (h₂ : p₂ ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂) := by
  rw [modelBThreeHalfStepMeasure_def]; infer_instance

/-- Model `CS` parity-forced step-3 cell `c₂ m` determined by `(c₀ m, c₁ (m - 1), c₁ m)`. -/
def csParityCell (c₀ c₁ : ℤ → Bool) (m : ℤ) : Bool :=
  xor (c₀ m) (xor (c₁ (m - 1)) (c₁ m))

/-- Definitional unfolding of `csParityCell`. -/
lemma csParityCell_def (c₀ c₁ : ℤ → Bool) :
    csParityCell c₀ c₁ = fun m ↦ xor (c₀ m) (xor (c₁ (m - 1)) (c₁ m)) := by rfl

/-- Evaluation of `csParityCell` at site `m`. -/
@[simp, grind =] lemma csParityCell_apply (c₀ c₁ : ℤ → Bool) (m : ℤ) :
    csParityCell c₀ c₁ m = xor (c₀ m) (xor (c₁ (m - 1)) (c₁ m)) := by rfl

/-- Quarter-plane bridge: `csHalfStepCells` satisfies `csParityCell` inside `m ≤ t ∧ 0 ≤ t + m`. -/
theorem csHalfStepCells_parity (a b : ℕ → Bool) {t : ℕ} {m : ℤ}
    (hm : m ≤ t ∧ 0 ≤ (t : ℤ) + m) :
    csHalfStepCells a b (2 * (t + 1)) m =
      csParityCell (csHalfStepCells a b (2 * t)) (csHalfStepCells a b (2 * t + 1)) m := by
  let i : ℕ := ((t : ℤ) - m).toNat; let j : ℕ := ((t : ℤ) + m).toNat
  have h0 := csHalfStepCells_even_eq (a := a) (b := b) (t := t) (i := i) (j := j) (m := m)
    (by omega) (by omega)
  have h1 := csHalfStepCells_odd_eq (a := a) (b := b) (t := t) (i := i + 1) (j := j) (m := m - 1)
    (by omega) (by omega)
  have h2 := csHalfStepCells_odd_eq (a := a) (b := b) (t := t) (i := i) (j := j + 1) (m := m)
    (by omega) (by omega)
  have h3 := csHalfStepCells_even_eq (a := a) (b := b) (t := t + 1) (i := i + 1) (j := j + 1)
    (m := m) (by omega) (by omega)
  have hxor := csCellType_four_xor a b i j
  rw [csParityCell_apply, h0, h1, h2, h3]; revert hxor
  cases csCellType a b i j <;> cases csCellType a b (i + 1) j <;>
    cases csCellType a b i (j + 1) <;> cases csCellType a b (i + 1) (j + 1) <;> decide

/-- Step-3 site configuration feeding `csParityCell c₀ c₁` into `halfStepEven` after `(c₀, c₁)`. -/
def csParityStep3Config (ξ₀ : SiteConfig) (c₀ c₁ : ℤ → Bool) : SiteConfig :=
  halfStepEven (csParityCell c₀ c₁) (halfStepOdd c₁ (halfStepEven c₀ ξ₀))

/-- Definitional unfolding of `csParityStep3Config`. -/
lemma csParityStep3Config_def (ξ₀ : SiteConfig) (c₀ c₁ : ℤ → Bool) :
    csParityStep3Config ξ₀ c₀ c₁ =
      halfStepEven (csParityCell c₀ c₁) (halfStepOdd c₁ (halfStepEven c₀ ξ₀)) := by rfl

/-- Evaluation of `csParityStep3Config` at site `s`. -/
@[simp, grind =] lemma csParityStep3Config_apply (ξ₀ : SiteConfig) (c₀ c₁ : ℤ → Bool) (s : ℤ) :
    csParityStep3Config ξ₀ c₀ c₁ s =
      halfStepEven (csParityCell c₀ c₁) (halfStepOdd c₁ (halfStepEven c₀ ξ₀)) s := by rfl

private lemma m_fst_xi (k : ℤ) :
    Measurable (fun ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) ↦ ω.1.1 k) :=
  ((measurable_pi_apply k).comp measurable_fst).comp measurable_fst

private lemma m_fst_c0 (k : ℤ) :
    Measurable (fun ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) ↦ ω.1.2 k) :=
  ((measurable_pi_apply k).comp measurable_snd).comp measurable_fst

private lemma m_snd (k : ℤ) :
    Measurable (fun ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) ↦ ω.2 k) :=
  (measurable_pi_apply k).comp measurable_snd

private lemma m_s1 (s : ℤ) :
    Measurable (fun ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) ↦
      halfStepEven ω.1.2 ω.1.1 s) :=
  (measurable_pi_apply s).comp (measurable_halfStepEven_pair.comp measurable_fst)

private lemma m_s2 (s : ℤ) :
    Measurable (fun ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) ↦
      halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) s) :=
  (measurable_pi_apply s).comp measurable_step2Config

/-- Measurability of the Model `CS` parity-coupled step-3 configuration map. -/
lemma measurable_csParityStep3Config :
    Measurable (fun ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) ↦
      csParityStep3Config ω.1.1 ω.1.2 ω.2) := by
  simp_rw [csParityStep3Config_def]
  exact measurable_halfStepEven_pair.comp (measurable_step2Config.prodMk (Measurable.of_eval fun m ↦
    (measurable_of_finite fun t : Bool × Bool × Bool ↦ xor t.1 (xor t.2.1 t.2.2)).comp
      ((m_fst_c0 m).prodMk ((m_snd (m - 1)).prodMk (m_snd m)))))

/-! ### Section 2: Finite-window factorization and 2-term causal reductions -/

private lemma ms_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Ω → α} (hf : Measurable f) (a : α) :
    MeasurableSet {ω | f ω = a} := (measurableSet_singleton a).preimage hf

private lemma ms_and {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → Prop}
    (hP : MeasurableSet {ω | P ω}) (hQ : MeasurableSet {ω | Q ω}) :
    MeasurableSet {ω | P ω ∧ Q ω} := hP.inter hQ

private lemma ofReal_measureReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Set Ω) : ENNReal.ofReal (μ.real s) = μ s := by
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ s)]

private lemma measureReal_pred_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype α]
    {φ : Ω → α} (hφ : Measurable φ) (P : α → Prop) [DecidablePred P] :
    μ.real {ω | P (φ ω)} = ∑ a : α, if P a then μ.real (φ ⁻¹' {a}) else 0 := by
  classical
  have hun : {ω | P (φ ω)} = ⋃ a ∈ Finset.univ.filter P, φ ⁻¹' {a} := by ext ω; simp
  have hdisj : (Finset.univ.filter P : Set α).PairwiseDisjoint (fun a ↦ φ ⁻¹' {a}) :=
    fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ (h1 : φ _ = _) (h2 : φ _ = _) ↦
      hab (h1.symm.trans h2)
  rw [hun, measureReal_biUnion_finset hdisj fun a _ ↦ hφ (measurableSet_singleton a),
    Finset.sum_filter]

private lemma measureReal_fiber_sum {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype α]
    {φ : Ω → α} (hφ : Measurable φ) {Q : Ω → Prop} (hQ : MeasurableSet {ω | Q ω}) :
    μ.real {ω | Q ω} = ∑ a : α, μ.real {ω | Q ω ∧ φ ω = a} := by
  classical
  have hun : {ω | Q ω} = ⋃ a ∈ (Finset.univ : Finset α), {ω | Q ω ∧ φ ω = a} := by ext ω; simp
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint
      (fun a ↦ {ω | Q ω ∧ φ ω = a}) :=
    fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hab (h1.2.symm.trans h2.2)
  rw [hun, measureReal_biUnion_finset hdisj fun a _ ↦ hQ.inter (hφ (measurableSet_singleton a))]

private lemma modelBThreeHalfStepMeasure_fst_real (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    {S : Set ((SiteConfig × (ℤ → Bool)) × (ℤ → Bool))} (hS : MeasurableSet S) :
    (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real (Prod.fst ⁻¹' S) =
      (modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real S := by
  rw [← map_measureReal_apply measurable_fst hS, ← Measure.fst, modelBThreeHalfStepMeasure_def,
    Measure.fst_compProd]

private def cellAtomWeight (u p₀ p₁ p₂ : ℝ) (L T c : Bool) : ℝ :=
  (if L then probCompl u else u) * (if T then u else probCompl u) *
    (if c then modelBCellRate p₀ p₁ p₂ p₀ L T else probCompl (modelBCellRate p₀ p₁ p₂ p₀ L T))

private def oddCellWeight (p₀ p₁ p₂ : ℝ) (L T d : Bool) : ℝ :=
  if d then modelBCellRate p₀ p₁ p₂ p₀ L T else probCompl (modelBCellRate p₀ p₁ p₂ p₀ L T)

private lemma oddCellWeight_mem_Icc {p₀ p₁ p₂ : ℝ} (h₀ : p₀ ∈ Set.Icc 0 1)
    (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (L T d : Bool) :
    oddCellWeight p₀ p₁ p₂ L T d ∈ Set.Icc 0 1 := by
  dsimp only [oddCellWeight]; split_ifs
  · exact modelBCellRate_mem_Icc h₀ h₁ h₂ h₀ L T
  · exact probCompl_mem_Icc (modelBCellRate_mem_Icc h₀ h₁ h₂ h₀ L T)

private lemma modelBCellMeasure_singleton_real {p₀ p₁ p₂ : ℝ} (h₀ : p₀ ∈ Set.Icc 0 1)
    (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (L T d : Bool) :
    (modelBCellMeasure p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀ L T) {d} =
      ENNReal.ofReal (oddCellWeight p₀ p₁ p₂ L T d) := by
  cases d <;> simp [oddCellWeight]

/-- Finite-window independent-cell factorization on `modelBOneHalfStepMeasure` for any `K`. -/
theorem modelBOneHalfStepMeasure_finset_atom (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (K : Finset ℤ) (L T c : ℤ → Bool) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ∀ k ∈ K, ω.1 (2 * k - 1) = L k ∧ ω.1 (2 * k) = T k ∧ ω.2 k = c k} =
      ∏ k ∈ K, (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.1 (2 * k - 1) = L k ∧ ω.1 (2 * k) = T k ∧ ω.2 k = c k} := by
  let S₁ : Set SiteConfig := {ξ | ∀ k ∈ K, ξ (2 * k - 1) = L k ∧ ξ (2 * k) = T k}
  let S₂ : Set (ℤ → Bool) := (K : Set ℤ).pi (fun k ↦ {c k})
  let pairs : ℤ → Finset ℤ := fun k ↦ {2 * k - 1, 2 * k}
  let ts : ℤ → Set Bool := fun s ↦ {if Even s then T (s / 2) else L ((s + 1) / 2)}
  have hpar (k : ℤ) : ¬ Even (2 * k - 1) ∧ Even (2 * k) ∧
      (2 * k - 1 + 1) / 2 = k ∧ 2 * k / 2 = k :=
    ⟨by rintro ⟨m, hm⟩; omega, ⟨k, by ring⟩, by omega, by omega⟩
  have hS₁_meas : MeasurableSet S₁ := by
    rw [show S₁ = ⋂ k ∈ K, {ξ : SiteConfig | ξ (2 * k - 1) = L k ∧ ξ (2 * k) = T k} by
      ext ξ; simp [S₁]]
    exact Finset.measurableSet_biInter K fun k _ ↦
      ms_and (ms_eq (measurable_pi_apply _) _) (ms_eq (measurable_pi_apply _) _)
  have hS₂_meas : MeasurableSet S₂ :=
    MeasurableSet.pi K.countable_toSet fun _ _ ↦ measurableSet_singleton _
  have hprod : {ω : SiteConfig × (ℤ → Bool) |
      ∀ k ∈ K, ω.1 (2 * k - 1) = L k ∧ ω.1 (2 * k) = T k ∧ ω.2 k = c k} = S₁ ×ˢ S₂ := by
    ext ω; simp [S₁, S₂, forall_and, and_assoc]
  have hS₁_pi : S₁ = ((K.biUnion pairs : Finset ℤ) : Set ℤ).pi ts := by
    ext ξ; simp only [S₁, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_biUnion,
      pairs, Finset.mem_insert, Finset.mem_singleton, ts, Set.mem_singleton_iff]
    refine ⟨fun h s ⟨k, hk, hs⟩ ↦ ?_, fun h k hk ↦ ?_⟩
    · rcases hs with rfl | rfl
      · simp [(hpar k).1, (h k hk).1]
      · simp [(hpar k).2.1, (hpar k).2.2.2, (h k hk).2]
    · have h1 := h (2 * k - 1) ⟨k, hk, Or.inl rfl⟩; have h2 := h (2 * k) ⟨k, hk, Or.inr rfl⟩
      simp only [(hpar k).1, (hpar k).2.1, (hpar k).2.2.1, (hpar k).2.2.2, ↓reduceIte] at h1 h2
      exact ⟨h1, h2⟩
  have hdisj : (K : Set ℤ).PairwiseDisjoint pairs := fun k₁ _ k₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro s hs1 hs2
    simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
    rcases hs1 with rfl | rfl <;> rcases hs2 with h | h <;> exact hne (by omega)
  have hker : ∀ ξ ∈ S₁, modelBCellsKernel p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀ ξ S₂ =
      ∏ k ∈ K, ENNReal.ofReal (oddCellWeight p₀ p₁ p₂ (L k) (T k) (c k)) := fun ξ hξ ↦ by
    rw [modelBCellsKernel_apply, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
    exact Finset.prod_congr rfl fun k hk ↦ by
      rw [(hξ k hk).1, (hξ k hk).2, modelBCellMeasure_singleton_real h₀ h₁ h₂]
  have hS₁_eval : (abMeasure u hu).real S₁ = ∏ k ∈ K,
      ((if L k then probCompl u else u) * (if T k then u else probCompl u)) := by
    rw [Measure.real_def, hS₁_pi, abMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _),
      Finset.prod_biUnion hdisj, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_pair (by omega : (2 * k - 1 : ℤ) ≠ 2 * k), ENNReal.toReal_mul]
    simp only [(hpar k).1, (hpar k).2.1, (hpar k).2.2.1, (hpar k).2.2.2, ↓reduceIte]
    cases L k <;> cases T k <;> simp [ENNReal.toReal_ofReal hu.1,
      ENNReal.toReal_ofReal (probCompl_nonneg hu.2)]
  rw [hprod, modelBOneHalfStepMeasure_def, Measure.real_def,
    Measure.compProd_apply_prod hS₁_meas hS₂_meas, setLIntegral_congr_fun hS₁_meas hker,
    setLIntegral_const, ENNReal.toReal_mul, mul_comm, ← Measure.real_def, hS₁_eval,
    ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_ofReal (oddCellWeight_mem_Icc h₀ h₁ h₂ _ _ _).1,
    ← modelBOneHalfStepMeasure_def, modelBOneHalfStepMeasure_entry_cell]; rfl

/-- Finite-window independent-cell factorization on `modelBTwoHalfStepMeasure` whenever
`∀ j ∈ J, j ∈ K ∧ j + 1 ∈ K`. -/
theorem modelBTwoHalfStepMeasure_finset_atom (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    {K J : Finset ℤ} (hKJ : ∀ j ∈ J, j ∈ K ∧ j + 1 ∈ K) (L T c d : ℤ → Bool) :
    (modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | (∀ k ∈ K, ω.1.1 (2 * k - 1) = L k ∧ ω.1.1 (2 * k) = T k ∧ ω.1.2 k = c k) ∧
          (∀ j ∈ J, ω.2 j = d j)} =
      (∏ k ∈ K, (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
          {ω | ω.1 (2 * k - 1) = L k ∧ ω.1 (2 * k) = T k ∧ ω.2 k = c k}) *
        ∏ j ∈ J, if d j then
          modelBCellRate p₀ p₁ p₂ p₀
            (cellStep (c j) (L j) (T j)).2 (cellStep (c (j + 1)) (L (j + 1)) (T (j + 1))).1
        else probCompl (modelBCellRate p₀ p₁ p₂ p₀
          (cellStep (c j) (L j) (T j)).2 (cellStep (c (j + 1)) (L (j + 1)) (T (j + 1))).1) := by
  let A : Set (SiteConfig × (ℤ → Bool)) :=
    {ω | ∀ k ∈ K, ω.1 (2 * k - 1) = L k ∧ ω.1 (2 * k) = T k ∧ ω.2 k = c k}
  let S₂ : Set (ℤ → Bool) := (J : Set ℤ).pi (fun j ↦ {d j})
  have hA : MeasurableSet A := by
    rw [show A = ⋂ k ∈ K, {ω : SiteConfig × (ℤ → Bool) |
        ω.1 (2 * k - 1) = L k ∧ ω.1 (2 * k) = T k ∧ ω.2 k = c k} by ext ω; simp [A]]
    exact Finset.measurableSet_biInter K fun k _ ↦
      ms_and (ms_eq ((measurable_pi_apply _).comp measurable_fst) _)
        (ms_and (ms_eq ((measurable_pi_apply _).comp measurable_fst) _)
          (ms_eq ((measurable_pi_apply _).comp measurable_snd) _))
  have hS₂ : MeasurableSet S₂ :=
    MeasurableSet.pi J.countable_toSet fun _ _ ↦ measurableSet_singleton _
  have hker : ∀ ω ∈ A, ((modelBCellsOddKernel p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀).comap
        (fun ω ↦ halfStepEven ω.2 ω.1) measurable_halfStepEven_pair) ω S₂ =
      ∏ j ∈ J, ENNReal.ofReal (oddCellWeight p₀ p₁ p₂ (cellStep (c j) (L j) (T j)).2
        (cellStep (c (j + 1)) (L (j + 1)) (T (j + 1))).1 (d j)) := fun ω hω ↦ by
    rw [Kernel.comap_apply, modelBCellsOddKernel_apply,
      Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
    exact Finset.prod_congr rfl fun j hj ↦ by
      obtain ⟨hj1, hj2⟩ := hKJ j hj; obtain ⟨h1, h2, h3⟩ := hω j hj1
      obtain ⟨h4, h5, h6⟩ := hω (j + 1) hj2
      rw [halfStepEven_even, h1, h2, h3, show 2 * j + 1 = 2 * (j + 1) - 1 by ring,
        halfStepEven_odd, h4, h5, h6, modelBCellMeasure_singleton_real h₀ h₁ h₂]
  rw [show {ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) |
      (∀ k ∈ K, ω.1.1 (2 * k - 1) = L k ∧ ω.1.1 (2 * k) = T k ∧ ω.1.2 k = c k) ∧
        ∀ j ∈ J, ω.2 j = d j} = A ×ˢ S₂ by ext ω; simp [A, S₂],
    modelBTwoHalfStepMeasure_def, Measure.real_def, Measure.compProd_apply_prod hA hS₂,
    setLIntegral_congr_fun hA hker, setLIntegral_const, ENNReal.toReal_mul, mul_comm,
    ← Measure.real_def, modelBOneHalfStepMeasure_finset_atom, ENNReal.toReal_prod]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
    rw [ENNReal.toReal_ofReal (oddCellWeight_mem_Icc h₀ h₁ h₂ _ _ _).1]; rfl

/-- Step-1 single-cell entry-to-exit joint probability `P(c₀ m = c, ξ₁(2m-1) = B, ξ₁(2m) = R)`. -/
def exitCellProb (u p₀ p₁ p₂ : ℝ) (c B R : Bool) : ℝ :=
  ∑ L : Bool, ∑ T : Bool, if cellStep c L T = (B, R) then cellAtomWeight u p₀ p₁ p₂ L T c else 0

/-- Definitional unfolding of `exitCellProb`. -/
lemma exitCellProb_def (u p₀ p₁ p₂ : ℝ) (c B R : Bool) :
    exitCellProb u p₀ p₁ p₂ c B R =
      ∑ L : Bool, ∑ T : Bool, if cellStep c L T = (B, R) then
        (if L then probCompl u else u) * (if T then u else probCompl u) *
          (if c then modelBCellRate p₀ p₁ p₂ p₀ L T
            else probCompl (modelBCellRate p₀ p₁ p₂ p₀ L T)) else 0 := by rfl

private lemma exitCellProb_eq_atom (u p₀ p₁ p₂ : ℝ) (c B R : Bool) :
    exitCellProb u p₀ p₁ p₂ c B R =
      ∑ L : Bool, ∑ T : Bool, if cellStep c L T = (B, R) then
        cellAtomWeight u p₀ p₁ p₂ L T c else 0 := by rfl

/-- Closed-form table for `exitCellProb`. -/
lemma exitCellProb_eq (u p₀ p₁ p₂ : ℝ) (c B R : Bool) :
    exitCellProb u p₀ p₁ p₂ c B R = match c, B, R with
      | true, false, false => u * probCompl u * p₀
      | false, false, false => u * probCompl u * probCompl p₀
      | true, true, true => u * probCompl u * p₀
      | false, true, true => u * probCompl u * probCompl p₀
      | false, false, true => u ^ 2 * probCompl p₁
      | true, false, true => u ^ 2 * p₁ + (probCompl u) ^ 2 * p₂
      | false, true, false => (probCompl u) ^ 2 * probCompl p₂
      | true, true, false => 0 := by
  rw [exitCellProb_def]; fin_cases c <;> fin_cases B <;> fin_cases R <;>
    (simp only [probCompl_def]; conv_lhs => simp) <;> ring

/-- Marginalized left step-2 branch probability
`P(c₁(m-1) = d₁, ξ₂(2m-1) = b₁ | ξ₁(2m-1) = x₁)`. -/
def leftStep2Prob (u p₀ p₁ p₂ : ℝ) (x₁ d₁ b₁ : Bool) : ℝ :=
  ∑ l : Bool, (if l then probCompl u else u) *
    (if d₁ then modelBCellRate p₀ p₁ p₂ p₀ l x₁
      else probCompl (modelBCellRate p₀ p₁ p₂ p₀ l x₁)) *
    (if (cellStep d₁ l x₁).2 = b₁ then 1 else 0)

/-- Definitional unfolding of `leftStep2Prob`. -/
lemma leftStep2Prob_def (u p₀ p₁ p₂ : ℝ) (x₁ d₁ b₁ : Bool) :
    leftStep2Prob u p₀ p₁ p₂ x₁ d₁ b₁ =
      ∑ l : Bool, (if l then probCompl u else u) *
        (if d₁ then modelBCellRate p₀ p₁ p₂ p₀ l x₁
          else probCompl (modelBCellRate p₀ p₁ p₂ p₀ l x₁)) *
        (if (cellStep d₁ l x₁).2 = b₁ then 1 else 0) := by rfl

/-- Closed-form table for `leftStep2Prob`. -/
lemma leftStep2Prob_eq (u p₀ p₁ p₂ : ℝ) (x₁ d₁ b₁ : Bool) :
    leftStep2Prob u p₀ p₁ p₂ x₁ d₁ b₁ = match x₁, d₁, b₁ with
      | false, false, false => probCompl (auxQ1 u p₀ p₂)
      | false, true, false => u * p₀
      | false, true, true => probCompl u * p₂
      | true, false, true => probCompl (auxQ0 u p₀ p₁)
      | true, true, true => auxQ0 u p₀ p₁
      | _, _, _ => 0 := by
  rw [leftStep2Prob_def]; fin_cases x₁ <;> fin_cases d₁ <;> fin_cases b₁ <;>
    (simp only [auxQ0_def, auxQ1_def, probCompl_def]; conv_lhs => simp) <;> ring

/-- Marginalized right step-2 branch probability
`P(c₁ m = d₂, ξ₂(2m) = b₂ | ξ₁(2m) = x₂)`. -/
def rightStep2Prob (u p₀ p₁ p₂ : ℝ) (x₂ d₂ b₂ : Bool) : ℝ :=
  ∑ r : Bool, (if r then u else probCompl u) *
    (if d₂ then modelBCellRate p₀ p₁ p₂ p₀ x₂ r
      else probCompl (modelBCellRate p₀ p₁ p₂ p₀ x₂ r)) *
    (if (cellStep d₂ x₂ r).1 = b₂ then 1 else 0)

/-- Definitional unfolding of `rightStep2Prob`. -/
lemma rightStep2Prob_def (u p₀ p₁ p₂ : ℝ) (x₂ d₂ b₂ : Bool) :
    rightStep2Prob u p₀ p₁ p₂ x₂ d₂ b₂ =
      ∑ r : Bool, (if r then u else probCompl u) *
        (if d₂ then modelBCellRate p₀ p₁ p₂ p₀ x₂ r
          else probCompl (modelBCellRate p₀ p₁ p₂ p₀ x₂ r)) *
        (if (cellStep d₂ x₂ r).1 = b₂ then 1 else 0) := by rfl

/-- Closed-form table for `rightStep2Prob`. -/
lemma rightStep2Prob_eq (u p₀ p₁ p₂ : ℝ) (x₂ d₂ b₂ : Bool) :
    rightStep2Prob u p₀ p₁ p₂ x₂ d₂ b₂ = match x₂, d₂, b₂ with
      | false, false, false => probCompl (auxQ0 u p₀ p₁)
      | false, true, false => auxQ0 u p₀ p₁
      | true, false, true => probCompl (auxQ1 u p₀ p₂)
      | true, true, false => probCompl u * p₂
      | true, true, true => u * p₀
      | _, _, _ => 0 := by
  rw [rightStep2Prob_def]; fin_cases x₂ <;> fin_cases d₂ <;> fin_cases b₂ <;>
    (simp only [auxQ0_def, auxQ1_def, probCompl_def]; conv_lhs => simp) <;> ring

private lemma sum_leftStep2_cellAtom {u p₀ p₁ p₂ : ℝ} (hBI : SatisfiesTimeInv u p₂)
    (x₁ d₁ a : Bool) :
    (∑ L : Bool, ∑ T : Bool, ∑ c : Bool,
        if (cellStep d₁ (cellStep c L T).2 x₁).2 = a then
          cellAtomWeight u p₀ p₁ p₂ L T c * oddCellWeight p₀ p₁ p₂ (cellStep c L T).2 x₁ d₁
        else 0) = leftStep2Prob u p₀ p₁ p₂ x₁ d₁ a := by
  rw [satisfiesTimeInv_def] at hBI
  have hs (l : Bool) : (∑ L : Bool, ∑ T : Bool, ∑ c : Bool,
      if (cellStep c L T).2 = l then cellAtomWeight u p₀ p₁ p₂ L T c else 0) =
      if l then probCompl u else u := by
    fin_cases l <;>
      (simp only [↓reduceIte, Bool.false_eq_true, cellAtomWeight]; conv_lhs => simp) <;>
      simp only [probCompl_def] at hBI ⊢ <;> linarith
  trans ∑ l : Bool, (∑ L : Bool, ∑ T : Bool, ∑ c : Bool,
      if (cellStep c L T).2 = l then cellAtomWeight u p₀ p₁ p₂ L T c else 0) *
      oddCellWeight p₀ p₁ p₂ l x₁ d₁ * (if (cellStep d₁ l x₁).2 = a then 1 else 0)
  · simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.sum_bool]
    cases (cellStep c L T).2
    · by_cases ha : (cellStep d₁ false x₁).2 = a <;> simp [ha]
    · by_cases ha : (cellStep d₁ true x₁).2 = a <;> simp [ha]
  · rw [leftStep2Prob_def]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hs l, oddCellWeight]

private lemma sum_rightStep2_cellAtom {u p₀ p₁ p₂ : ℝ} (hBI : SatisfiesTimeInv u p₂)
    (x₂ d₂ b : Bool) :
    (∑ L : Bool, ∑ T : Bool, ∑ c : Bool,
        if (cellStep d₂ x₂ (cellStep c L T).1).1 = b then
          cellAtomWeight u p₀ p₁ p₂ L T c * oddCellWeight p₀ p₁ p₂ x₂ (cellStep c L T).1 d₂
        else 0) = rightStep2Prob u p₀ p₁ p₂ x₂ d₂ b := by
  rw [satisfiesTimeInv_def] at hBI
  have hs (r : Bool) : (∑ L : Bool, ∑ T : Bool, ∑ c : Bool,
      if (cellStep c L T).1 = r then cellAtomWeight u p₀ p₁ p₂ L T c else 0) =
      if r then u else probCompl u := by
    fin_cases r <;>
      (simp only [↓reduceIte, Bool.false_eq_true, cellAtomWeight]; conv_lhs => simp) <;>
      simp only [probCompl_def] at hBI ⊢ <;> linarith
  trans ∑ r : Bool, (∑ L : Bool, ∑ T : Bool, ∑ c : Bool,
      if (cellStep c L T).1 = r then cellAtomWeight u p₀ p₁ p₂ L T c else 0) *
      oddCellWeight p₀ p₁ p₂ x₂ r d₂ * (if (cellStep d₂ x₂ r).1 = b then 1 else 0)
  · simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.sum_bool]
    cases (cellStep c L T).1
    · by_cases hb : (cellStep d₂ x₂ false).1 = b <;> simp [hb]
    · by_cases hb : (cellStep d₂ x₂ true).1 = b <;> simp [hb]
  · rw [rightStep2Prob_def]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hs r, oddCellWeight]

private lemma modelBTwoHalfStepMeasure_step2_causal_atom (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (m : ℤ) (c₀₀ x₁ x₂ d₁ a d₂ b : Bool) :
    (modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.1.2 m = c₀₀ ∧ halfStepEven ω.1.2 ω.1.1 (2 * m - 1) = x₁ ∧
          halfStepEven ω.1.2 ω.1.1 (2 * m) = x₂ ∧ ω.2 (m - 1) = d₁ ∧
          halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m - 1) = a ∧ ω.2 m = d₂ ∧
          halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m) = b} =
      exitCellProb u p₀ p₁ p₂ c₀₀ x₁ x₂ *
        leftStep2Prob u p₀ p₁ p₂ x₁ d₁ a * rightStep2Prob u p₀ p₁ p₂ x₂ d₂ b := by
  let μ := modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
  let E (ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) : Prop :=
    ω.1.2 m = c₀₀ ∧ halfStepEven ω.1.2 ω.1.1 (2 * m - 1) = x₁ ∧
      halfStepEven ω.1.2 ω.1.1 (2 * m) = x₂ ∧ ω.2 (m - 1) = d₁ ∧
      halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m - 1) = a ∧ ω.2 m = d₂ ∧
      halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m) = b
  let φ : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) →
      (Bool × Bool × Bool) × (Bool × Bool) × (Bool × Bool × Bool) := fun ω ↦
    ((ω.1.1 (2 * (m - 1) - 1), ω.1.1 (2 * (m - 1)), ω.1.2 (m - 1)),
      (ω.1.1 (2 * m - 1), ω.1.1 (2 * m)),
      (ω.1.1 (2 * (m + 1) - 1), ω.1.1 (2 * (m + 1)), ω.1.2 (m + 1)))
  have hφ : Measurable φ :=
    ((m_fst_xi _).prodMk ((m_fst_xi _).prodMk (m_fst_c0 _))).prodMk
      (((m_fst_xi _).prodMk (m_fst_xi _)).prodMk
        ((m_fst_xi _).prodMk ((m_fst_xi _).prodMk (m_fst_c0 _))))
  have hQ : MeasurableSet {ω | E ω} :=
    ms_and (ms_eq (m_fst_c0 m) _) (ms_and (ms_eq (m_s1 _) _) (ms_and (ms_eq (m_s1 _) _)
      (ms_and (ms_eq (m_snd (m - 1)) _) (ms_and (ms_eq (m_s2 _) _)
        (ms_and (ms_eq (m_snd m) _) (ms_eq (m_s2 _) _))))))
  change μ.real {ω | E ω} = _
  rw [measureReal_fiber_sum μ hφ hQ, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun b : (Bool × Bool) × _ ↦ _)]
  let K : Finset ℤ := {m - 1, m, m + 1}; let J : Finset ℤ := {m - 1, m}
  have hKJ : ∀ j ∈ J, j ∈ K ∧ j + 1 ∈ K := fun j hj ↦ by simp [J, K] at hj ⊢; omega
  have hterm (L₀ T₀ c₀ L₁ T₁ L₂ T₂ c₂ : Bool) :
      μ.real {ω | E ω ∧ φ ω = ((L₀, T₀, c₀), (L₁, T₁), (L₂, T₂, c₂))} =
        if cellStep c₀₀ L₁ T₁ = (x₁, x₂) ∧
            (cellStep d₁ (cellStep c₀ L₀ T₀).2 x₁).2 = a ∧
            (cellStep d₂ x₂ (cellStep c₂ L₂ T₂).1).1 = b then
          cellAtomWeight u p₀ p₁ p₂ L₁ T₁ c₀₀ *
            (cellAtomWeight u p₀ p₁ p₂ L₀ T₀ c₀ *
              oddCellWeight p₀ p₁ p₂ (cellStep c₀ L₀ T₀).2 x₁ d₁) *
            (cellAtomWeight u p₀ p₁ p₂ L₂ T₂ c₂ *
              oddCellWeight p₀ p₁ p₂ x₂ (cellStep c₂ L₂ T₂).1 d₂)
        else 0 := by
    let L : ℤ → Bool := fun k ↦ if k = m - 1 then L₀ else if k = m then L₁ else L₂
    let T : ℤ → Bool := fun k ↦ if k = m - 1 then T₀ else if k = m then T₁ else T₂
    let c : ℤ → Bool := fun k ↦ if k = m - 1 then c₀ else if k = m then c₀₀ else c₂
    let d : ℤ → Bool := fun j ↦ if j = m - 1 then d₁ else d₂
    have hstep (ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) :
        halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m - 1) =
          (cellStep (ω.2 (m - 1)) (halfStepEven ω.1.2 ω.1.1 (2 * (m - 1)))
            (halfStepEven ω.1.2 ω.1.1 (2 * m - 1))).2 ∧
        halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m) =
          (cellStep (ω.2 m) (halfStepEven ω.1.2 ω.1.1 (2 * m))
            (halfStepEven ω.1.2 ω.1.1 (2 * (m + 1) - 1))).1 := by
      rw [show 2 * m - 1 = 2 * (m - 1) + 1 by ring, halfStepOdd_odd, halfStepOdd_even,
        show 2 * (m - 1) + 1 = 2 * m - 1 by ring, show 2 * (m + 1) - 1 = 2 * m + 1 by ring]
      exact ⟨rfl, rfl⟩
    by_cases hok : cellStep c₀₀ L₁ T₁ = (x₁, x₂) ∧
        (cellStep d₁ (cellStep c₀ L₀ T₀).2 x₁).2 = a ∧
        (cellStep d₂ x₂ (cellStep c₂ L₂ T₂).1).1 = b
    · have hev : {ω | E ω ∧ φ ω = ((L₀, T₀, c₀), (L₁, T₁), (L₂, T₂, c₂))} =
          {ω | (∀ k ∈ K, ω.1.1 (2 * k - 1) = L k ∧ ω.1.1 (2 * k) = T k ∧ ω.1.2 k = c k) ∧
            (∀ j ∈ J, ω.2 j = d j)} := by
        ext ω; simp only [E, Set.mem_ofPred_eq, K, J, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, L, T, c, d, ↓reduceIte,
          show m ≠ m - 1 by omega, show m + 1 ≠ m - 1 by omega, show m + 1 ≠ m by omega,
          φ, Prod.ext_iff, (hstep ω).1, (hstep ω).2, halfStepEven_even, halfStepEven_odd]
        constructor
        · rintro ⟨⟨hmc, _, _, hd1, _, hd2, _⟩, ⟨hL0, hT0, hc0⟩, ⟨hL1, hT1⟩, ⟨hL2, hT2, hc2⟩⟩
          tauto
        · rintro ⟨⟨⟨hL0, hT0, hc0⟩, ⟨hL1, hT1, hmc⟩, ⟨hL2, hT2, hc2⟩⟩, hd1, hd2⟩
          have hx1 : (cellStep c₀₀ L₁ T₁).1 = x₁ := congrArg Prod.fst hok.1
          have hx2 : (cellStep c₀₀ L₁ T₁).2 = x₂ := congrArg Prod.snd hok.1
          rw [hL0, hT0, hc0, hL1, hT1, hmc, hL2, hT2, hc2, hd1, hd2, hx1, hx2]
          exact ⟨⟨rfl, rfl, rfl, rfl, hok.2.1, rfl, hok.2.2⟩,
            ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
      simp only [hok, and_self, ↓reduceIte]; change μ.real _ = _
      rw [hev, modelBTwoHalfStepMeasure_finset_atom u p₀ p₁ p₂ hu h₀ h₁ h₂ hKJ L T c d,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton,
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]
      simp_rw [modelBOneHalfStepMeasure_entry_cell]
      have hidx : m - 1 + 1 = m ∧ m ≠ m - 1 ∧ m + 1 ≠ m - 1 ∧ m + 1 ≠ m := by omega
      have hx1 : (cellStep c₀₀ L₁ T₁).1 = x₁ := congrArg Prod.fst hok.1
      have hx2 : (cellStep c₀₀ L₁ T₁).2 = x₂ := congrArg Prod.snd hok.1
      dsimp only [L, T, c, d]
      rw [hidx.1]; simp only [↓reduceIte, hidx.2.1, hidx.2.2.1, hidx.2.2.2, hx1, hx2]
      dsimp only [cellAtomWeight, oddCellWeight]; cases c₀₀ <;> ring
    · have hev0 : {ω | E ω ∧ φ ω = ((L₀, T₀, c₀), (L₁, T₁), (L₂, T₂, c₂))} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; intro ω hω
        simp only [E, Set.mem_ofPred_eq, φ, Prod.ext_iff, (hstep ω).1, (hstep ω).2,
          halfStepEven_even, halfStepEven_odd] at hω
        rcases hω with ⟨⟨hmc, hx1, hx2, hd1, ha, hd2, hb⟩, ⟨hL0, hT0, hc0⟩, ⟨hL1, hT1⟩,
          ⟨hL2, hT2, hc2⟩⟩
        rw [hmc, hL1, hT1] at hx1 hx2 ha hb; rw [hd1, hc0, hL0, hT0, hx1] at ha
        rw [hd2, hx2, hc2, hL2, hT2] at hb
        exact hok ⟨Prod.ext hx1 hx2, ha, hb⟩
      simp only [hok, ↓reduceIte, hev0, measureReal_empty]
  simp_rw [hterm]
  rw [mul_comm (exitCellProb u p₀ p₁ p₂ c₀₀ x₁ x₂), exitCellProb_eq_atom,
    ← sum_leftStep2_cellAtom hBI x₁ d₁ a, ← sum_rightStep2_cellAtom hBI x₂ d₂ b]
  simp_rw [Finset.sum_mul, mul_assoc]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun L₀ _ ↦ Finset.sum_congr rfl fun T₀ _ ↦
    Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun L₁ _ ↦
    Finset.sum_congr rfl fun T₁ _ ↦ Finset.sum_congr rfl fun L₂ _ ↦
    Finset.sum_congr rfl fun T₂ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
  by_cases h1 : cellStep c₀₀ L₁ T₁ = (x₁, x₂) <;>
    by_cases h2 : (cellStep d₁ (cellStep c₀ L₀ T₀).2 x₁).2 = a <;>
    by_cases h3 : (cellStep d₂ x₂ (cellStep c₂ L₂ T₂).1).1 = b <;>
    simp [h1, h2, h3]; ring

/-! ### Section 3: Eq. (6a–c) (`eq-BS`) and linking equivalence -/

private lemma modelBThreeHalfStepMeasure_prod_singleton (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    {A : Set ((SiteConfig × (ℤ → Bool)) × (ℤ → Bool))} (hA : MeasurableSet A)
    {m : ℤ} {a b e : Bool}
    (hab : ∀ ω ∈ A, halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m - 1) = a ∧
      halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m) = b) :
    (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real (A ×ˢ {c₂ : ℤ → Bool | c₂ m = e}) =
      (modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real A * oddCellWeight p₀ p₁ p₂ a b e := by
  let S₂ : Set (ℤ → Bool) := {c₂ : ℤ → Bool | c₂ m = e}
  have hS₂ : MeasurableSet S₂ := (measurableSet_singleton e).preimage (measurable_pi_apply m)
  have hker : ∀ ω ∈ A, ((modelBCellsKernel p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀).comap
        (fun ω ↦ halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1)) measurable_step2Config) ω S₂ =
      ENNReal.ofReal (oddCellWeight p₀ p₁ p₂ a b e) := fun ω hω ↦ by
    obtain ⟨ha, hb⟩ := hab ω hω
    rw [Kernel.comap_apply, modelBCellsKernel_apply,
      show S₂ = (Function.eval m : (ℤ → Bool) → Bool) ⁻¹' {e} from rfl,
      ← Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton e),
      Measure.infinitePi_map_eval, ha, hb, modelBCellMeasure_singleton_real h₀ h₁ h₂]
  rw [modelBThreeHalfStepMeasure_def, Measure.real_def, Measure.compProd_apply_prod hA hS₂,
    setLIntegral_congr_fun hA hker, setLIntegral_const, ENNReal.toReal_mul, mul_comm,
    ← Measure.real_def, ENNReal.toReal_ofReal (oddCellWeight_mem_Icc h₀ h₁ h₂ a b e).1]

private lemma modelBThreeHalfStepMeasure_cell_event (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (m : ℤ) (a b : Bool)
    (P : Bool → Bool → Bool → Bool → Prop) [∀ c₀ d₁ d₂ e, Decidable (P c₀ d₁ d₂ e)] :
    (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m - 1) = a ∧
          halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m) = b ∧
          P (ω.1.1.2 m) (ω.1.2 (m - 1)) (ω.1.2 m) (ω.2 m)} =
      ∑ c₀₀ : Bool, ∑ d₁ : Bool, ∑ d₂ : Bool, ∑ e : Bool,
        if P c₀₀ d₁ d₂ e then
          oddCellWeight p₀ p₁ p₂ a b e *
            ∑ x₁ : Bool, ∑ x₂ : Bool, exitCellProb u p₀ p₁ p₂ c₀₀ x₁ x₂ *
              leftStep2Prob u p₀ p₁ p₂ x₁ d₁ a * rightStep2Prob u p₀ p₁ p₂ x₂ d₂ b
        else 0 := by
  let μ := modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
  let E (ω : ((SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) × (ℤ → Bool)) : Prop :=
    halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m - 1) = a ∧
      halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m) = b ∧
      P (ω.1.1.2 m) (ω.1.2 (m - 1)) (ω.1.2 m) (ω.2 m)
  let φ : (((SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) × (ℤ → Bool)) →
      (Bool × Bool × Bool × Bool) × (Bool × Bool) := fun ω ↦
    ((ω.1.1.2 m, ω.1.2 (m - 1), ω.1.2 m, ω.2 m),
      (halfStepEven ω.1.1.2 ω.1.1.1 (2 * m - 1), halfStepEven ω.1.1.2 ω.1.1.1 (2 * m)))
  have hP_meas : Measurable (fun ω : ((SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) × (ℤ → Bool) ↦
      (ω.1.1.2 m, ω.1.2 (m - 1), ω.1.2 m, ω.2 m)) :=
    ((m_fst_c0 m).comp measurable_fst).prodMk (((m_snd (m - 1)).comp measurable_fst).prodMk
      (((m_snd m).comp measurable_fst).prodMk ((measurable_pi_apply m).comp measurable_snd)))
  have hφ : Measurable φ := hP_meas.prodMk
    (((m_s1 _).comp measurable_fst).prodMk ((m_s1 _).comp measurable_fst))
  have hQ : MeasurableSet {ω | E ω} :=
    ms_and (ms_eq ((m_s2 _).comp measurable_fst) _) (ms_and (ms_eq ((m_s2 _).comp measurable_fst) _)
      ((MeasurableSet.of_discrete (s :=
        {t : Bool × Bool × Bool × Bool | P t.1 t.2.1 t.2.2.1 t.2.2.2})).preimage hP_meas))
  change μ.real {ω | E ω} = _
  rw [measureReal_fiber_sum μ hφ hQ, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₀₀ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦
    Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hP : P c₀₀ d₁ d₂ e
  · simp only [hP, ↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ ↦
      Finset.sum_congr rfl fun x₂ _ ↦ ?_
    let A : Set ((SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) :=
      {ω | ω.1.2 m = c₀₀ ∧ halfStepEven ω.1.2 ω.1.1 (2 * m - 1) = x₁ ∧
        halfStepEven ω.1.2 ω.1.1 (2 * m) = x₂ ∧ ω.2 (m - 1) = d₁ ∧
        halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m - 1) = a ∧ ω.2 m = d₂ ∧
        halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m) = b}
    have hA : MeasurableSet A := ms_and (ms_eq (m_fst_c0 m) _) (ms_and (ms_eq (m_s1 _) _)
      (ms_and (ms_eq (m_s1 _) _) (ms_and (ms_eq (m_snd (m - 1)) _)
      (ms_and (ms_eq (m_s2 _) _) (ms_and (ms_eq (m_snd m) _) (ms_eq (m_s2 _) _))))))
    have heq : {ω | E ω ∧ φ ω = ((c₀₀, d₁, d₂, e), (x₁, x₂))} =
        A ×ˢ {c₂ : ℤ → Bool | c₂ m = e} := by
      ext ω; simp only [E, Set.mem_ofPred_eq, φ, Prod.ext_iff, Set.mem_prod, A]
      exact ⟨fun ⟨⟨ha, hb, _⟩, ⟨hc, hd1, hd2, he⟩, hx1, hx2⟩ ↦
          ⟨⟨hc, hx1, hx2, hd1, ha, hd2, hb⟩, he⟩,
        fun ⟨⟨hc, hx1, hx2, hd1, ha, hd2, hb⟩, he⟩ ↦
          ⟨⟨ha, hb, by simpa [hc, hd1, hd2, he] using hP⟩, ⟨hc, hd1, hd2, he⟩, hx1, hx2⟩⟩
    change μ.real _ = _
    rw [heq, modelBThreeHalfStepMeasure_prod_singleton u p₀ p₁ p₂ hu h₀ h₁ h₂ hA
        (fun _ hω ↦ ⟨hω.2.2.2.2.1, hω.2.2.2.2.2.2⟩),
      modelBTwoHalfStepMeasure_step2_causal_atom u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI, mul_comm]
  · simp only [hP, ↓reduceIte]
    refine Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦ ?_
    have heq_empty : {ω | E ω ∧ φ ω = ((c₀₀, d₁, d₂, e), (x₁, x₂))} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ω ⟨⟨_, _, hPm⟩, hφ⟩
      simp only [φ, Prod.ext_iff] at hφ
      exact hP (by simpa [hφ.1.1, hφ.1.2.1, hφ.1.2.2.1, hφ.1.2.2.2] using hPm)
    rw [heq_empty, measureReal_empty]

/-- Exact 3-half-step Model `B` probability table for `(ξ₂(2m-1) = a, ξ₂(2m) = b, c₂ m = true)`
under `SatisfiesTimeInv u p₂`. -/
theorem modelBThreeHalfStepMeasure_step3_cell_eq (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (m : ℤ) (a b : Bool) :
    (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m - 1) = a ∧
          halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m) = b ∧ ω.2 m = true} =
      match a, b with
      | true, false => (probCompl u) ^ 2 * p₂
      | false, false => u * probCompl u * p₀
      | true, true => u * probCompl u * p₀
      | false, true => u ^ 2 * p₁ := by
  rw [modelBThreeHalfStepMeasure_cell_event u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI m a b
    (fun _ _ _ e ↦ e = true), satisfiesTimeInv_def] at *; rw [← sub_eq_zero]
  let q : ℝ := match a, b with
    | false, false => -p₀ * p₂ * (u - 1) * (p₂ * u - p₂ + u)
    | false, true => p₁ * p₂ * (u - 1) * (p₂ * u - p₂ + u + 1)
    | true, false => p₂ ^ 2 * (p₂ + 1) * (u - 1) ^ 2
    | true, true => -p₀ * p₂ * (u - 1) * (p₂ * u - p₂ + u)
  trans q * (u ^ 2 - (probCompl u) ^ 2 * probCompl p₂)
  · cases a <;> cases b <;> (simp only [oddCellWeight, exitCellProb_eq, leftStep2Prob_eq,
      rightStep2Prob_eq, auxQ0_def, auxQ1_def, probCompl_def]; conv_lhs => simp) <;> ring
  · rw [← hBI, sub_self, mul_zero]

/-- Exact 3-half-step Model `CS` parity-coupled probability table for `(ξ₂(2m-1) = a, ξ₂(2m) = b,
csParityCell c₀ c₁ m = true)` under `SatisfiesTimeInv u p₂`, matching Eq. (6a–c). -/
theorem modelBThreeHalfStepMeasure_csParity_cell_eq (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (m : ℤ) (a b : Bool) :
    (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m - 1) = a ∧
          halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m) = b ∧
          csParityCell ω.1.1.2 ω.1.2 m = true} =
      let U := probCompl u; let q₀ := auxQ0 u p₀ p₁; let q₁ := auxQ1 u p₀ p₂
      let u2R1 := u ^ 2 * probCompl p₁; let u2r1 := U ^ 2 - u2R1
      match a, b with
      | true, false => 2 * u ^ 2 * q₀ * probCompl q₀ +
          2 * U ^ 2 * u * (p₀ * p₂ * q₀ + probCompl p₀ * p₂ * probCompl q₀) + U ^ 2 * u2r1 * p₂ ^ 2
      | false, false =>
          U * u * (probCompl p₀ * probCompl q₁ * q₀ + p₀ * probCompl q₁ * probCompl q₀) +
          u * U * u * (p₀ * p₀ * q₀ + probCompl p₀ * p₀ * probCompl q₀) +
          u * U * u2r1 * p₀ * p₂ + U * u2R1 * probCompl q₁ * p₂
      | true, true =>
          U * u * (probCompl p₀ * probCompl q₁ * q₀ + p₀ * probCompl q₁ * probCompl q₀) +
          u * U * u * (p₀ * p₀ * q₀ + probCompl p₀ * p₀ * probCompl q₀) +
          u * U * u2r1 * p₀ * p₂ + U * u2R1 * probCompl q₁ * p₂
      | false, true =>
        u ^ 2 * u2r1 * p₀ ^ 2 + 2 * u * u2R1 * p₀ * probCompl q₁ + u2r1 * probCompl q₁ ^ 2 := by
  simp_rw [csParityCell_apply]
  rw [modelBThreeHalfStepMeasure_cell_event u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI m a b
    (fun c₀ d₁ d₂ _ ↦ xor c₀ (xor d₁ d₂) = true), satisfiesTimeInv_def] at *; rw [← sub_eq_zero]
  let q : ℝ := match a, b with
    | false, false => -p₀ * p₂ * u * (u - 1)
    | false, true => 2 * p₀ ^ 2 * u ^ 2 - 2 * p₀ * p₂ * u ^ 2 + 2 * p₀ * p₂ * u - 2 * p₀ * u +
        p₂ ^ 2 * u ^ 2 - 2 * p₂ ^ 2 * u + p₂ ^ 2 + 2 * p₂ * u - 2 * p₂ + 1
    | true, false => 2 * p₀ ^ 2 * u ^ 2 - 4 * p₀ ^ 2 * u + 2 * p₀ ^ 2 - 4 * p₀ * p₁ * u ^ 2 +
        4 * p₀ * p₁ * u + 2 * p₀ * u - 2 * p₀ + 2 * p₁ ^ 2 * u ^ 2 - 2 * p₁ * u +
        p₂ ^ 2 * u ^ 2 - 2 * p₂ ^ 2 * u + p₂ ^ 2
    | true, true => -p₀ * p₂ * u * (u - 1)
  trans q * (u ^ 2 - (probCompl u) ^ 2 * probCompl p₂)
  · cases a <;> cases b <;> (simp only [oddCellWeight, exitCellProb_eq, leftStep2Prob_eq,
      rightStep2Prob_eq, auxQ0_def, auxQ1_def, probCompl_def]; conv_lhs => simp) <;> ring
  · rw [← hBI, sub_self, mul_zero]

/-- **Eq. (6a–c) probabilistic equivalence**: under `SatisfiesTimeInv u p₂`, Model `B` matches
the Model `CS` parity-coupled step-3 cell probability iff `SatisfiesLinkingEqs u p₀ p₁ p₂`. -/
theorem modelBThreeHalfStepMeasure_linking_iff (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (m : ℤ) :
    SatisfiesLinkingEqs u p₀ p₁ p₂ ↔
      ∀ a b : Bool,
        (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
            {ω | halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m - 1) = a ∧
              halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m) = b ∧ ω.2 m = true} =
          (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
            {ω | halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m - 1) = a ∧
              halfStepOdd ω.1.2 (halfStepEven ω.1.1.2 ω.1.1.1) (2 * m) = b ∧
              csParityCell ω.1.1.2 ω.1.2 m = true} := by
  simp only [modelBThreeHalfStepMeasure_step3_cell_eq u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI m,
    modelBThreeHalfStepMeasure_csParity_cell_eq u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI m,
    satisfiesLinkingEqs_def]
  exact ⟨fun ⟨h6a, h6b, h6c⟩ a b ↦ by cases a <;> cases b <;> assumption,
    fun h ↦ ⟨h true false, h false false, h false true⟩⟩

/-! ### Section 4: `⧄`-independence and instantiation at `B(opt)` -/

/-- Closed unit-interval bounds for the optimal parameter tuple `B(opt)`. -/
lemma bOpt_mem_Icc : uOpt ∈ Set.Icc (0 : ℝ) 1 ∧ p0Opt ∈ Set.Icc (0 : ℝ) 1 ∧
    p1Opt ∈ Set.Icc (0 : ℝ) 1 ∧ p2Opt ∈ Set.Icc (0 : ℝ) 1 :=
  (isAdmissibleParams_def _ _ _ _).mp isInteriorParams_bOpt.isAdmissibleParams

/-- Under `SatisfiesTimeInv`, `SatisfiesTotalProb`, and `auxQ0 = 1 / 2`, `auxQ1 = 1 / 2`. -/
lemma auxQ1_eq_half_of_totalProb_auxQ0 {u p₀ p₁ p₂ : ℝ} (hu : u ∈ Set.Icc 0 1)
    (h₂ : p₂ ∈ Set.Icc 0 1) (hBI : SatisfiesTimeInv u p₂) (hBT : SatisfiesTotalProb u p₀ p₁ p₂)
    (hq0 : auxQ0 u p₀ p₁ = 1 / 2) : auxQ1 u p₀ p₂ = 1 / 2 := by
  have hU_pos : 0 < probCompl u := probCompl_pos_of_satisfiesTimeInv hu h₂ hBI
  have hid : probCompl u * (auxQ1 u p₀ p₂ - 1 / 2) =
      ((probCompl u) ^ 2 * p₂ + 2 * u * probCompl u * p₀ + u ^ 2 * p₁ - 1 / 2) -
        u * (auxQ0 u p₀ p₁ - 1 / 2) := by simp only [auxQ0_def, auxQ1_def, probCompl_def]; ring
  rw [satisfiesTotalProb_def] at hBT; rw [hBT, hq0] at hid; simp only [sub_self, mul_zero] at hid
  linarith [(mul_eq_zero.mp hid).resolve_left hU_pos.ne']

/-- Exact `(1 / 8)` uniform joint distribution on `(c₀ m, c₁ (m - 1), c₁ m)`. -/
theorem modelBTwoHalfStepMeasure_LShape_eq (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (hBT : SatisfiesTotalProb u p₀ p₁ p₂)
    (hq0 : auxQ0 u p₀ p₁ = 1 / 2) (hq1 : auxQ1 u p₀ p₂ = 1 / 2) (m : ℤ) (x y z : Bool) :
    (modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.1.2 m = x ∧ ω.2 (m - 1) = y ∧ ω.2 m = z} = 1 / 8 := by
  let μ := modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
  let φ : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) → Bool × Bool × Bool × Bool := fun ω ↦
    (halfStepEven ω.1.2 ω.1.1 (2 * m - 1), halfStepEven ω.1.2 ω.1.1 (2 * m),
      halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m - 1),
      halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m))
  have hφ : Measurable φ := (m_s1 _).prodMk ((m_s1 _).prodMk ((m_s2 _).prodMk (m_s2 _)))
  have hQ : MeasurableSet {ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) |
      ω.1.2 m = x ∧ ω.2 (m - 1) = y ∧ ω.2 m = z} :=
    ms_and (ms_eq (m_fst_c0 m) _) (ms_and (ms_eq (m_snd (m - 1)) _) (ms_eq (m_snd m) _))
  change μ.real _ = _
  rw [measureReal_fiber_sum μ hφ hQ, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have hterm (x₁ x₂ a b : Bool) :
      μ.real {ω | (ω.1.2 m = x ∧ ω.2 (m - 1) = y ∧ ω.2 m = z) ∧ φ ω = (x₁, x₂, a, b)} =
        exitCellProb u p₀ p₁ p₂ x x₁ x₂ *
          leftStep2Prob u p₀ p₁ p₂ x₁ y a * rightStep2Prob u p₀ p₁ p₂ x₂ z b := by
    rw [show {ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) |
        (ω.1.2 m = x ∧ ω.2 (m - 1) = y ∧ ω.2 m = z) ∧ φ ω = (x₁, x₂, a, b)} =
        {ω | ω.1.2 m = x ∧ halfStepEven ω.1.2 ω.1.1 (2 * m - 1) = x₁ ∧
          halfStepEven ω.1.2 ω.1.1 (2 * m) = x₂ ∧ ω.2 (m - 1) = y ∧
          halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m - 1) = a ∧ ω.2 m = z ∧
          halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (2 * m) = b} by
      ext ω; simp only [Set.mem_ofPred_eq, φ, Prod.ext_iff]; tauto]
    exact modelBTwoHalfStepMeasure_step2_causal_atom u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI m x x₁ x₂ y a z b
  have hq0' : (1 - u) * p₀ + u * p₁ = 1 / 2 := by simpa [auxQ0_def, probCompl_def] using hq0
  have hq1' : (1 - u) * p₂ + u * p₀ = 1 / 2 := by simpa [auxQ1_def, probCompl_def] using hq1
  have hL (x₁ : Bool) : ∑ a : Bool, leftStep2Prob u p₀ p₁ p₂ x₁ y a = 1 / 2 := by
    cases x₁ <;> cases y <;>
      (simp [leftStep2Prob_eq, auxQ0_def, auxQ1_def, probCompl_def]; linarith)
  have hR (x₂ : Bool) : ∑ b : Bool, rightStep2Prob u p₀ p₁ p₂ x₂ z b = 1 / 2 := by
    cases x₂ <;> cases z <;>
      (simp [rightStep2Prob_eq, auxQ0_def, auxQ1_def, probCompl_def]; linarith)
  have hS (x₁ x₂ : Bool) :
      (∑ a : Bool, ∑ b : Bool, exitCellProb u p₀ p₁ p₂ x x₁ x₂ *
          leftStep2Prob u p₀ p₁ p₂ x₁ y a * rightStep2Prob u p₀ p₁ p₂ x₂ z b) =
        exitCellProb u p₀ p₁ p₂ x x₁ x₂ * (1 / 4) := by
    simp_rw [← Finset.mul_sum, hR x₂, ← Finset.sum_mul]; rw [← Finset.mul_sum, hL x₁]; ring
  simp_rw [hterm, hS, ← Finset.sum_mul]; rw [satisfiesTotalProb_def] at hBT
  have hE : (∑ x₁ : Bool, ∑ x₂ : Bool, exitCellProb u p₀ p₁ p₂ x x₁ x₂) = 1 / 2 := by
    cases x <;> (simp only [exitCellProb_eq, probCompl_def]; conv_lhs => simp) <;>
      simp only [probCompl_def] at hBT <;> linarith
  rw [hE]; ring

private lemma LShape_iIndepFun_of_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f₀ f₁ f₂ : Ω → Bool} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hL : ∀ x y z : Bool, μ.real {ω | f₀ ω = x ∧ f₁ ω = y ∧ f₂ ω = z} = 1 / 8) :
    iIndepFun (fun (r : Fin 3) (ω : Ω) ↦ match r with | 0 => f₀ ω | 1 => f₁ ω | 2 => f₂ ω) μ := by
  let X : Fin 3 → Ω → Bool := fun r ω ↦ match r with | 0 => f₀ ω | 1 => f₁ ω | 2 => f₂ ω
  have hXm : ∀ r : Fin 3, Measurable (X r) := fun r ↦ by fin_cases r <;> assumption
  rw [iIndepFun_iff_map_fun_eq_pi_map fun r ↦ (hXm r).aemeasurable]
  refine Measure.ext_of_singleton fun t ↦ ?_
  have hm : Measurable (fun ω (r : Fin 3) ↦ X r ω) := Measurable.of_eval hXm
  have hpre : (fun ω (r : Fin 3) ↦ X r ω) ⁻¹' {t} =
      {ω | f₀ ω = t 0 ∧ f₁ ω = t 1 ∧ f₂ ω = t 2} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ r ↦ by fin_cases r <;> assumption⟩
  have hmarg (r : Fin 3) : (μ.map (X r)) {t r} = ENNReal.ofReal (1 / 2) := by
    have hr : μ.real (X r ⁻¹' {t r}) = 1 / 2 := by
      change μ.real {ω | X r ω = t r} = 1 / 2
      rw [measureReal_fiber_sum μ (hf₀.prodMk (hf₁.prodMk hf₂)) (ms_eq (hXm r) _),
        Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hsub (x y z : Bool) : μ.real {ω | X r ω = t r ∧ (f₀ ω, f₁ ω, f₂ ω) = (x, y, z)} =
          if (match r with | 0 => x | 1 => y | 2 => z) = t r then 1 / 8 else 0 := by
        by_cases h : (match r with | 0 => x | 1 => y | 2 => z) = t r
        · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
            show {ω | X r ω = t r ∧ (f₀ ω, f₁ ω, f₂ ω) = (x, y, z)} =
              {ω | f₀ ω = x ∧ f₁ ω = y ∧ f₂ ω = z} by ext ω; fin_cases r <;> simp_all [X], hL]
        · have heq_empty : {ω | X r ω = t r ∧ (f₀ ω, f₁ ω, f₂ ω) = (x, y, z)} = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro ω ⟨h1, h2⟩
            simp only [Prod.mk.injEq] at h2
            fin_cases r
            · exact h (h2.1.symm.trans h1)
            · exact h (h2.2.1.symm.trans h1)
            · exact h (h2.2.2.symm.trans h1)
          rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, heq_empty, measureReal_empty]
      simp_rw [hsub]; fin_cases r <;> cases t _ <;> norm_num
    rw [Measure.map_apply (hXm r) (measurableSet_singleton _), ← ofReal_measureReal, hr]
  have hpow : (ENNReal.ofReal (1 / 2)) ^ 3 = ENNReal.ofReal (1 / 8) := by
    rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
  rw [Measure.map_apply hm (measurableSet_singleton t), Measure.pi_singleton,
    ← ofReal_measureReal, hpre, hL]
  simp_rw [hmarg, Finset.prod_const, Finset.card_fin, hpow]

/-- **⧄-independence on `modelBTwoHalfStepMeasure`**: `(c₀ m, c₁ (m - 1), c₁ m)` are mutually
independent `Bernoulli(1 / 2)`. -/
theorem modelBTwoHalfStepMeasure_LShape_iIndepFun (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (hBT : SatisfiesTotalProb u p₀ p₁ p₂)
    (hq0 : auxQ0 u p₀ p₁ = 1 / 2) (hq1 : auxQ1 u p₀ p₂ = 1 / 2) (m : ℤ) :
    iIndepFun (fun (r : Fin 3) (ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) ↦
        match r with | 0 => ω.1.2 m | 1 => ω.2 (m - 1) | 2 => ω.2 m)
      (modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂) :=
  LShape_iIndepFun_of_eq _ (m_fst_c0 m) (m_snd (m - 1)) (m_snd m)
    (modelBTwoHalfStepMeasure_LShape_eq u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI hBT hq0 hq1 m)

/-- Exact `(1 / 8)` `⧄`-shape joint law on `modelBThreeHalfStepMeasure`. -/
theorem modelBThreeHalfStepMeasure_LShape_eq (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (hBT : SatisfiesTotalProb u p₀ p₁ p₂)
    (hq0 : auxQ0 u p₀ p₁ = 1 / 2) (hq1 : auxQ1 u p₀ p₂ = 1 / 2) (m : ℤ) (x y z : Bool) :
    (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.1.1.2 m = x ∧ ω.1.2 (m - 1) = y ∧ ω.1.2 m = z} = 1 / 8 := by
  let S : Set ((SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) :=
    {ω | ω.1.2 m = x ∧ ω.2 (m - 1) = y ∧ ω.2 m = z}
  have hs : MeasurableSet S :=
    ms_and (ms_eq (m_fst_c0 m) _) (ms_and (ms_eq (m_snd (m - 1)) _) (ms_eq (m_snd m) _))
  change (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real (Prod.fst ⁻¹' S) = _
  rw [modelBThreeHalfStepMeasure_fst_real u p₀ p₁ p₂ hu h₀ h₁ h₂ hs]
  exact modelBTwoHalfStepMeasure_LShape_eq u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI hBT hq0 hq1 m x y z

/-- **⧄-independence on `modelBThreeHalfStepMeasure`**: `(c₀ m, c₁ (m - 1), c₁ m)` are mutually
independent `Bernoulli(1 / 2)`. -/
theorem modelBThreeHalfStepMeasure_LShape_iIndepFun (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (hBT : SatisfiesTotalProb u p₀ p₁ p₂)
    (hq0 : auxQ0 u p₀ p₁ = 1 / 2) (hq1 : auxQ1 u p₀ p₂ = 1 / 2) (m : ℤ) :
    iIndepFun (fun (r : Fin 3) (ω : ((SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) × (ℤ → Bool)) ↦
        match r with | 0 => ω.1.1.2 m | 1 => ω.1.2 (m - 1) | 2 => ω.1.2 m)
      (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂) :=
  LShape_iIndepFun_of_eq _ ((m_fst_c0 m).comp measurable_fst)
    ((m_snd (m - 1)).comp measurable_fst) ((m_snd m).comp measurable_fst)
    (modelBThreeHalfStepMeasure_LShape_eq u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI hBT hq0 hq1 m)

/-- Instantiation of `(1 / 8)` `⧄`-shape joint law at `B(opt)`. -/
theorem bOpt_LShape_eq (m : ℤ) (x y z : Bool) :
    (modelBThreeHalfStepMeasure uOpt p0Opt p1Opt p2Opt bOpt_mem_Icc.1 bOpt_mem_Icc.2.1
        bOpt_mem_Icc.2.2.1 bOpt_mem_Icc.2.2.2).real
        {ω | ω.1.1.2 m = x ∧ ω.1.2 (m - 1) = y ∧ ω.1.2 m = z} = 1 / 8 :=
  modelBThreeHalfStepMeasure_LShape_eq uOpt p0Opt p1Opt p2Opt _ _ _ _
    bOpt_satisfiesTimeInv bOpt_satisfiesTotalProb auxQ0_bOpt auxQ1_bOpt m x y z

/-- Instantiation of `⧄`-independence at `B(opt)`. -/
theorem bOpt_LShape_iIndepFun (m : ℤ) :
    iIndepFun (fun (r : Fin 3) (ω : ((SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) × (ℤ → Bool)) ↦
        match r with | 0 => ω.1.1.2 m | 1 => ω.1.2 (m - 1) | 2 => ω.1.2 m)
      (modelBThreeHalfStepMeasure uOpt p0Opt p1Opt p2Opt bOpt_mem_Icc.1 bOpt_mem_Icc.2.1
        bOpt_mem_Icc.2.2.1 bOpt_mem_Icc.2.2.2) :=
  modelBThreeHalfStepMeasure_LShape_iIndepFun uOpt p0Opt p1Opt p2Opt _ _ _ _
    bOpt_satisfiesTimeInv bOpt_satisfiesTotalProb auxQ0_bOpt auxQ1_bOpt m

/-! ### Section 5: Non-preservation of AB independence at half-step 3 -/

/-- Left conditional branch probability
`P(ξ₃^CS 0 = false ∧ ... | ξ₁ 0 = y₀, c₁ 0 = d₀, ξ₂ 0 = z₀)`. -/
def leftBranchProb (u p₀ p₁ p₂ : ℝ) (y₀ d₀ z₀ : Bool) : ℝ :=
  ∑ c₀₀ : Bool, ∑ x₁ : Bool, ∑ d₁ : Bool, ∑ a : Bool,
    if (cellStep (xor c₀₀ (xor d₁ d₀)) a z₀).2 = false then
      exitCellProb u p₀ p₁ p₂ c₀₀ x₁ y₀ * leftStep2Prob u p₀ p₁ p₂ x₁ d₁ a else 0

/-- Definitional unfolding of `leftBranchProb`. -/
lemma leftBranchProb_def (u p₀ p₁ p₂ : ℝ) (y₀ d₀ z₀ : Bool) :
    leftBranchProb u p₀ p₁ p₂ y₀ d₀ z₀ =
      ∑ c₀₀ : Bool, ∑ x₁ : Bool, ∑ d₁ : Bool, ∑ a : Bool,
        if (cellStep (xor c₀₀ (xor d₁ d₀)) a z₀).2 = false then
          exitCellProb u p₀ p₁ p₂ c₀₀ x₁ y₀ * leftStep2Prob u p₀ p₁ p₂ x₁ d₁ a else 0 := by rfl

/-- Right conditional branch probability
`P(ξ₃^CS 1 = false ∧ ... | ξ₁ 1 = y₁, c₁ 0 = d₀, ξ₂ 1 = z₁)`. -/
def rightBranchProb (u p₀ p₁ p₂ : ℝ) (y₁ d₀ z₁ : Bool) : ℝ :=
  ∑ c₀₁ : Bool, ∑ x₂ : Bool, ∑ d₂ : Bool, ∑ b : Bool,
    if (cellStep (xor c₀₁ (xor d₀ d₂)) z₁ b).1 = false then
      exitCellProb u p₀ p₁ p₂ c₀₁ y₁ x₂ * rightStep2Prob u p₀ p₁ p₂ x₂ d₂ b else 0

/-- Definitional unfolding of `rightBranchProb`. -/
lemma rightBranchProb_def (u p₀ p₁ p₂ : ℝ) (y₁ d₀ z₁ : Bool) :
    rightBranchProb u p₀ p₁ p₂ y₁ d₀ z₁ =
      ∑ c₀₁ : Bool, ∑ x₂ : Bool, ∑ d₂ : Bool, ∑ b : Bool,
        if (cellStep (xor c₀₁ (xor d₀ d₂)) z₁ b).1 = false then
          exitCellProb u p₀ p₁ p₂ c₀₁ y₁ x₂ * rightStep2Prob u p₀ p₁ p₂ x₂ d₂ b else 0 := by rfl

private lemma modelBTwoHalfStepMeasure_window4_causal (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (y₀ y₁ d₀ c₀₀ x₁ d₁ a c₀₁ x₂ d₂ b : Bool) :
    (modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.1.2 0 = c₀₀ ∧ halfStepEven ω.1.2 ω.1.1 (-1) = x₁ ∧
          halfStepEven ω.1.2 ω.1.1 0 = y₀ ∧ ω.2 (-1) = d₁ ∧
          halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (-1) = a ∧ ω.2 0 = d₀ ∧
          halfStepEven ω.1.2 ω.1.1 1 = y₁ ∧ halfStepEven ω.1.2 ω.1.1 2 = x₂ ∧
          ω.1.2 1 = c₀₁ ∧ ω.2 1 = d₂ ∧ halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) 2 = b} =
      oddCellWeight p₀ p₁ p₂ y₀ y₁ d₀ *
        (exitCellProb u p₀ p₁ p₂ c₀₀ x₁ y₀ * leftStep2Prob u p₀ p₁ p₂ x₁ d₁ a) *
        (exitCellProb u p₀ p₁ p₂ c₀₁ y₁ x₂ * rightStep2Prob u p₀ p₁ p₂ x₂ d₂ b) := by
  let μ := modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
  let E (ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) : Prop :=
    ω.1.2 0 = c₀₀ ∧ halfStepEven ω.1.2 ω.1.1 (-1) = x₁ ∧ halfStepEven ω.1.2 ω.1.1 0 = y₀ ∧
      ω.2 (-1) = d₁ ∧ halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (-1) = a ∧ ω.2 0 = d₀ ∧
      halfStepEven ω.1.2 ω.1.1 1 = y₁ ∧ halfStepEven ω.1.2 ω.1.1 2 = x₂ ∧ ω.1.2 1 = c₀₁ ∧
      ω.2 1 = d₂ ∧ halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) 2 = b
  let φ : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) →
      (Bool × Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool × Bool) := fun ω ↦
    ((ω.1.1 (-3), ω.1.1 (-2), ω.1.2 (-1)), (ω.1.1 (-1), ω.1.1 0),
      (ω.1.1 1, ω.1.1 2), (ω.1.1 3, ω.1.1 4, ω.1.2 2))
  have hφ : Measurable φ :=
    ((m_fst_xi _).prodMk ((m_fst_xi _).prodMk (m_fst_c0 _))).prodMk
      (((m_fst_xi _).prodMk (m_fst_xi _)).prodMk (((m_fst_xi _).prodMk (m_fst_xi _)).prodMk
        ((m_fst_xi _).prodMk ((m_fst_xi _).prodMk (m_fst_c0 _)))))
  have hQ : MeasurableSet {ω | E ω} :=
    ms_and (ms_eq (m_fst_c0 0) _) (ms_and (ms_eq (m_s1 _) _) (ms_and (ms_eq (m_s1 _) _)
      (ms_and (ms_eq (m_snd (-1)) _) (ms_and (ms_eq (m_s2 _) _) (ms_and (ms_eq (m_snd 0) _)
        (ms_and (ms_eq (m_s1 _) _) (ms_and (ms_eq (m_s1 _) _) (ms_and (ms_eq (m_fst_c0 1) _)
          (ms_and (ms_eq (m_snd 1) _) (ms_eq (m_s2 _) _))))))))))
  change μ.real {ω | E ω} = _
  rw [measureReal_fiber_sum μ hφ hQ, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun b : (Bool × Bool) × _ ↦ _)]
  let K : Finset ℤ := {-1, 0, 1, 2}; let J : Finset ℤ := {-1, 0, 1}
  have hKJ : ∀ j ∈ J, j ∈ K ∧ j + 1 ∈ K := by decide
  have hterm (L_1 T_1 c_1 L₀ T₀ L₁ T₁ L₂ T₂ c₂ : Bool) :
      μ.real {ω | E ω ∧ φ ω = ((L_1, T_1, c_1), (L₀, T₀), (L₁, T₁), (L₂, T₂, c₂))} =
        if cellStep c₀₀ L₀ T₀ = (x₁, y₀) ∧ cellStep c₀₁ L₁ T₁ = (y₁, x₂) ∧
            (cellStep d₁ (cellStep c_1 L_1 T_1).2 x₁).2 = a ∧
            (cellStep d₂ x₂ (cellStep c₂ L₂ T₂).1).1 = b then
          oddCellWeight p₀ p₁ p₂ y₀ y₁ d₀ *
            (cellAtomWeight u p₀ p₁ p₂ L₀ T₀ c₀₀ *
              (cellAtomWeight u p₀ p₁ p₂ L_1 T_1 c_1 *
                oddCellWeight p₀ p₁ p₂ (cellStep c_1 L_1 T_1).2 x₁ d₁)) *
            (cellAtomWeight u p₀ p₁ p₂ L₁ T₁ c₀₁ *
              (cellAtomWeight u p₀ p₁ p₂ L₂ T₂ c₂ *
                oddCellWeight p₀ p₁ p₂ x₂ (cellStep c₂ L₂ T₂).1 d₂))
        else 0 := by
    let L : ℤ → Bool :=
      fun k ↦ if k = -1 then L_1 else if k = 0 then L₀ else if k = 1 then L₁ else L₂
    let T : ℤ → Bool :=
      fun k ↦ if k = -1 then T_1 else if k = 0 then T₀ else if k = 1 then T₁ else T₂
    let c : ℤ → Bool :=
      fun k ↦ if k = -1 then c_1 else if k = 0 then c₀₀ else if k = 1 then c₀₁ else c₂
    let d : ℤ → Bool := fun j ↦ if j = -1 then d₁ else if j = 0 then d₀ else d₂
    have hstep (ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) :
        halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (-1) =
          (cellStep (ω.2 (-1)) (halfStepEven ω.1.2 ω.1.1 (-2))
            (halfStepEven ω.1.2 ω.1.1 (-1))).2 ∧
        halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) 2 =
          (cellStep (ω.2 1) (halfStepEven ω.1.2 ω.1.1 2)
            (halfStepEven ω.1.2 ω.1.1 3)).1 := by
      have ha' := halfStepOdd_odd ω.2 (halfStepEven ω.1.2 ω.1.1) (-1)
      have hb' := halfStepOdd_even ω.2 (halfStepEven ω.1.2 ω.1.1) 1
      norm_num at ha' hb'; exact ⟨ha', hb'⟩
    have hev_step (c' : ℤ → Bool) (ξ' : SiteConfig) :
        halfStepEven c' ξ' 0 = (cellStep (c' 0) (ξ' (-1)) (ξ' 0)).2 ∧
        halfStepEven c' ξ' 1 = (cellStep (c' 1) (ξ' 1) (ξ' 2)).1 ∧
        halfStepEven c' ξ' 2 = (cellStep (c' 1) (ξ' 1) (ξ' 2)).2 ∧
        halfStepEven c' ξ' (-1) = (cellStep (c' 0) (ξ' (-1)) (ξ' 0)).1 ∧
        halfStepEven c' ξ' (-2) = (cellStep (c' (-1)) (ξ' (-3)) (ξ' (-2))).2 ∧
        halfStepEven c' ξ' 3 = (cellStep (c' 2) (ξ' 3) (ξ' 4)).1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        [simpa using halfStepEven_even c' ξ' 0; simpa using halfStepEven_odd c' ξ' 1;
         simpa using halfStepEven_even c' ξ' 1; simpa using halfStepEven_odd c' ξ' 0;
         simpa using halfStepEven_even c' ξ' (-1); simpa using halfStepEven_odd c' ξ' 2]
    by_cases hok : cellStep c₀₀ L₀ T₀ = (x₁, y₀) ∧ cellStep c₀₁ L₁ T₁ = (y₁, x₂) ∧
        (cellStep d₁ (cellStep c_1 L_1 T_1).2 x₁).2 = a ∧
        (cellStep d₂ x₂ (cellStep c₂ L₂ T₂).1).1 = b
    · have hev : {ω | E ω ∧ φ ω = ((L_1, T_1, c_1), (L₀, T₀), (L₁, T₁), (L₂, T₂, c₂))} =
          {ω | (∀ k ∈ K, ω.1.1 (2 * k - 1) = L k ∧ ω.1.1 (2 * k) = T k ∧ ω.1.2 k = c k) ∧
            (∀ j ∈ J, ω.2 j = d j)} := by
        ext ω; simp only [E, Set.mem_ofPred_eq, K, J, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, L, T, c, d, ↓reduceIte, φ, Prod.ext_iff, (hstep ω).1,
          (hstep ω).2, (hev_step _ _).1, (hev_step _ _).2.1, (hev_step _ _).2.2.1,
          (hev_step _ _).2.2.2.1, (hev_step _ _).2.2.2.2.1, (hev_step _ _).2.2.2.2.2]
        norm_num
        constructor
        · rintro ⟨⟨hc0, _, _, hd1, _, hd0, _, _, hc1, hd2, _⟩, ⟨hL_1, hT_1, hc_1⟩,
            ⟨hL0, hT0⟩, ⟨hL1, hT1⟩, ⟨hL2, hT2, hc2⟩⟩; tauto
        · rintro ⟨⟨⟨hL_1, hT_1, hc_1⟩, ⟨hL0, hT0, hc0⟩, ⟨hL1, hT1, hc1⟩, ⟨hL2, hT2, hc2⟩⟩,
            hd1, hd0, hd2⟩
          have hx10 : (cellStep c₀₀ L₀ T₀).1 = x₁ := congrArg Prod.fst hok.1
          have hy0 : (cellStep c₀₀ L₀ T₀).2 = y₀ := congrArg Prod.snd hok.1
          have hy1 : (cellStep c₀₁ L₁ T₁).1 = y₁ := congrArg Prod.fst hok.2.1
          have hx2 : (cellStep c₀₁ L₁ T₁).2 = x₂ := congrArg Prod.snd hok.2.1
          rw [hL_1, hT_1, hc_1, hL0, hT0, hc0, hL1, hT1, hc1, hL2, hT2, hc2, hd1, hd0, hd2,
            hx10, hy0, hy1, hx2]
          exact ⟨⟨rfl, rfl, rfl, rfl, hok.2.2.1, rfl, rfl, rfl, rfl, rfl, hok.2.2.2⟩,
            ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
      simp only [hok, and_self, ↓reduceIte]; change μ.real _ = _
      rw [hev, modelBTwoHalfStepMeasure_finset_atom u p₀ p₁ p₂ hu h₀ h₁ h₂ hKJ L T c d,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      simp_rw [modelBOneHalfStepMeasure_entry_cell]
      have hidx : (-1 : ℤ) + 1 = 0 ∧ (0 : ℤ) + 1 = 1 ∧ (1 : ℤ) + 1 = 2 := by decide
      rw [hidx.1, hidx.2.1, hidx.2.2]
      have hL_ev : L (-1) = L_1 ∧ L 0 = L₀ ∧ L 1 = L₁ ∧ L 2 = L₂ := ⟨rfl, rfl, rfl, rfl⟩
      have hT_ev : T (-1) = T_1 ∧ T 0 = T₀ ∧ T 1 = T₁ ∧ T 2 = T₂ := ⟨rfl, rfl, rfl, rfl⟩
      have hc_ev : c (-1) = c_1 ∧ c 0 = c₀₀ ∧ c 1 = c₀₁ ∧ c 2 = c₂ := ⟨rfl, rfl, rfl, rfl⟩
      have hd_ev : d (-1) = d₁ ∧ d 0 = d₀ ∧ d 1 = d₂ := ⟨rfl, rfl, rfl⟩
      rw [hL_ev.1, hL_ev.2.1, hL_ev.2.2.1, hL_ev.2.2.2, hT_ev.1, hT_ev.2.1, hT_ev.2.2.1,
        hT_ev.2.2.2, hc_ev.1, hc_ev.2.1, hc_ev.2.2.1, hc_ev.2.2.2, hd_ev.1, hd_ev.2.1, hd_ev.2.2,
        congrArg Prod.fst hok.1, congrArg Prod.snd hok.1, congrArg Prod.fst hok.2.1,
        congrArg Prod.snd hok.2.1]
      dsimp only [cellAtomWeight, oddCellWeight]; cases c₀₀ <;> cases c₀₁ <;> cases d₀ <;> ring
    · have hev0 : {ω | E ω ∧ φ ω = ((L_1, T_1, c_1), (L₀, T₀), (L₁, T₁), (L₂, T₂, c₂))} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; intro ω hω
        simp only [E, Set.mem_ofPred_eq, φ, Prod.ext_iff, (hstep ω).1, (hstep ω).2,
          (hev_step _ _).1, (hev_step _ _).2.1, (hev_step _ _).2.2.1, (hev_step _ _).2.2.2.1,
          (hev_step _ _).2.2.2.2.1, (hev_step _ _).2.2.2.2.2] at hω
        rcases hω with ⟨⟨hc0, hx1, hy0, hd1, ha, _, hy1, hx2, hc1, hd2, hb⟩,
          ⟨hL_1, hT_1, hc_1⟩, ⟨hL0, hT0⟩, ⟨hL1, hT1⟩, ⟨hL2, hT2, hc2⟩⟩
        rw [hc0, hL0, hT0] at hx1 hy0 ha; rw [hc1, hL1, hT1] at hy1 hx2 hb
        rw [hd1, hc_1, hL_1, hT_1, hx1] at ha; rw [hd2, hx2, hc2, hL2, hT2] at hb
        exact hok ⟨Prod.ext hx1 hy0, Prod.ext hy1 hx2, ha, hb⟩
      simp only [hok, ↓reduceIte, hev0, measureReal_empty]
  simp_rw [hterm]
  rw [mul_assoc (oddCellWeight p₀ p₁ p₂ y₀ y₁ d₀), mul_comm (exitCellProb u p₀ p₁ p₂ c₀₀ x₁ y₀),
    exitCellProb_eq_atom u p₀ p₁ p₂ c₀₀ x₁ y₀, exitCellProb_eq_atom u p₀ p₁ p₂ c₀₁ y₁ x₂,
    ← sum_leftStep2_cellAtom hBI x₁ d₁ a, ← sum_rightStep2_cellAtom hBI x₂ d₂ b]
  simp_rw [Finset.sum_mul, mul_assoc]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun L_1 _ ↦ Finset.sum_congr rfl fun T_1 _ ↦
    Finset.sum_congr rfl fun c_1 _ ↦ Finset.sum_congr rfl fun L₀ _ ↦
    Finset.sum_congr rfl fun T₀ _ ↦ Finset.sum_congr rfl fun L₁ _ ↦
    Finset.sum_congr rfl fun T₁ _ ↦ Finset.sum_congr rfl fun L₂ _ ↦
    Finset.sum_congr rfl fun T₂ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
  by_cases h1 : cellStep c₀₀ L₀ T₀ = (x₁, y₀) <;> by_cases h2 : cellStep c₀₁ L₁ T₁ = (y₁, x₂) <;>
    by_cases h3 : (cellStep d₁ (cellStep c_1 L_1 T_1).2 x₁).2 = a <;>
    by_cases h4 : (cellStep d₂ x₂ (cellStep c₂ L₂ T₂).1).1 = b <;>
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, h1, h2, h3, h4]; ring

private lemma modelBTwoHalfStepMeasure_csParity_step3_event (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (P₀ P₁ : Bool → Prop) [DecidablePred P₀] [DecidablePred P₁] :
    (modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | P₀ (csParityStep3Config ω.1.1 ω.1.2 ω.2 0) ∧
          P₁ (csParityStep3Config ω.1.1 ω.1.2 ω.2 1)} =
      ∑ y₀ : Bool, ∑ y₁ : Bool, ∑ d₀ : Bool,
        oddCellWeight p₀ p₁ p₂ y₀ y₁ d₀ *
          (∑ c₀₀ : Bool, ∑ x₁ : Bool, ∑ d₁ : Bool, ∑ a : Bool,
            if P₀ (cellStep (xor c₀₀ (xor d₁ d₀)) a (cellStep d₀ y₀ y₁).1).2 then
              exitCellProb u p₀ p₁ p₂ c₀₀ x₁ y₀ * leftStep2Prob u p₀ p₁ p₂ x₁ d₁ a else 0) *
          (∑ c₀₁ : Bool, ∑ x₂ : Bool, ∑ d₂ : Bool, ∑ b : Bool,
            if P₁ (cellStep (xor c₀₁ (xor d₀ d₂)) (cellStep d₀ y₀ y₁).2 b).1 then
              exitCellProb u p₀ p₁ p₂ c₀₁ y₁ x₂ * rightStep2Prob u p₀ p₁ p₂ x₂ d₂ b else 0) := by
  let μ := modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
  let φ : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) →
      (Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) := fun ω ↦
    ((halfStepEven ω.1.2 ω.1.1 0, halfStepEven ω.1.2 ω.1.1 1, ω.2 0),
      (ω.1.2 0, halfStepEven ω.1.2 ω.1.1 (-1), ω.2 (-1),
        halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (-1)),
      (ω.1.2 1, halfStepEven ω.1.2 ω.1.1 2, ω.2 1,
        halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) 2))
  have hφ : Measurable φ :=
    ((m_s1 0).prodMk ((m_s1 1).prodMk (m_snd 0))).prodMk
      (((m_fst_c0 0).prodMk ((m_s1 (-1)).prodMk ((m_snd (-1)).prodMk (m_s2 (-1))))).prodMk
        ((m_fst_c0 1).prodMk ((m_s1 2).prodMk ((m_snd 1).prodMk (m_s2 2)))))
  let f₀ : (Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) →
      Bool := fun p ↦ (cellStep (xor p.2.1.1 (xor p.2.1.2.2.1 p.1.2.2)) p.2.1.2.2.2
        (cellStep p.1.2.2 p.1.1 p.1.2.1).1).2
  let f₁ : (Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) →
      Bool := fun p ↦ (cellStep (xor p.2.2.1 (xor p.1.2.2 p.2.2.2.2.1))
        (cellStep p.1.2.2 p.1.1 p.1.2.1).2 p.2.2.2.2.2).1
  have hev : {ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) |
      P₀ (csParityStep3Config ω.1.1 ω.1.2 ω.2 0) ∧ P₁ (csParityStep3Config ω.1.1 ω.1.2 ω.2 1)} =
      {ω | (fun p ↦ P₀ (f₀ p) ∧ P₁ (f₁ p)) (φ ω)} := by
    ext ω
    have h0 := halfStepEven_even (csParityCell ω.1.2 ω.2)
      (halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1)) 0
    have h1 := halfStepEven_odd (csParityCell ω.1.2 ω.2)
      (halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1)) 1
    have ho0 := halfStepOdd_even ω.2 (halfStepEven ω.1.2 ω.1.1) 0
    have ho1 := halfStepOdd_odd ω.2 (halfStepEven ω.1.2 ω.1.1) 0
    norm_num at h0 h1 ho0 ho1
    simp only [Set.mem_ofPred_eq, csParityStep3Config_apply, h0, h1, ho0, ho1]
    simp [f₀, f₁, φ]
  have hatom (q₀ : Bool × Bool × Bool) (q₁ q₂ : Bool × Bool × Bool × Bool) :
      μ.real (φ ⁻¹' {(q₀, q₁, q₂)}) = oddCellWeight p₀ p₁ p₂ q₀.1 q₀.2.1 q₀.2.2 *
          (exitCellProb u p₀ p₁ p₂ q₁.1 q₁.2.1 q₀.1 *
            leftStep2Prob u p₀ p₁ p₂ q₁.2.1 q₁.2.2.1 q₁.2.2.2) *
          (exitCellProb u p₀ p₁ p₂ q₂.1 q₀.2.1 q₂.2.1 *
            rightStep2Prob u p₀ p₁ p₂ q₂.2.1 q₂.2.2.1 q₂.2.2.2) := by
    rw [show φ ⁻¹' {(q₀, q₁, q₂)} =
        {ω | ω.1.2 0 = q₁.1 ∧ halfStepEven ω.1.2 ω.1.1 (-1) = q₁.2.1 ∧
          halfStepEven ω.1.2 ω.1.1 0 = q₀.1 ∧ ω.2 (-1) = q₁.2.2.1 ∧
          halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) (-1) = q₁.2.2.2 ∧ ω.2 0 = q₀.2.2 ∧
          halfStepEven ω.1.2 ω.1.1 1 = q₀.2.1 ∧ halfStepEven ω.1.2 ω.1.1 2 = q₂.2.1 ∧
          ω.1.2 1 = q₂.1 ∧ ω.2 1 = q₂.2.2.1 ∧
          halfStepOdd ω.2 (halfStepEven ω.1.2 ω.1.1) 2 = q₂.2.2.2} by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, φ,
        Prod.ext_iff]; tauto]
    exact modelBTwoHalfStepMeasure_window4_causal u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI
      q₀.1 q₀.2.1 q₀.2.2 q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2
  change μ.real _ = _
  rw [hev, measureReal_pred_comp μ hφ (fun p ↦ P₀ (f₀ p) ∧ P₁ (f₁ p)), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun b : (Bool × Bool × Bool × Bool) × _ ↦ _), hatom]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type (f := fun b : Bool × Bool ↦ _)]
  refine Finset.sum_congr rfl fun y₀ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦
    Finset.sum_congr rfl fun d₀ _ ↦ ?_
  let g₁ (q : Bool × Bool × Bool × Bool) : ℝ :=
    if P₀ (cellStep (xor q.1 (xor q.2.2.1 d₀)) q.2.2.2 (cellStep d₀ y₀ y₁).1).2 then
      exitCellProb u p₀ p₁ p₂ q.1 q.2.1 y₀ * leftStep2Prob u p₀ p₁ p₂ q.2.1 q.2.2.1 q.2.2.2
    else 0
  let g₂ (q : Bool × Bool × Bool × Bool) : ℝ :=
    if P₁ (cellStep (xor q.1 (xor d₀ q.2.2.1)) (cellStep d₀ y₀ y₁).2 q.2.2.2).1 then
      exitCellProb u p₀ p₁ p₂ q.1 y₁ q.2.1 * rightStep2Prob u p₀ p₁ p₂ q.2.1 q.2.2.1 q.2.2.2
    else 0
  trans oddCellWeight p₀ p₁ p₂ y₀ y₁ d₀ * (∑ q₁, g₁ q₁) * (∑ q₂, g₂ q₂)
  · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    by_cases hp1 : P₀ (cellStep (xor q₁.1 (xor q₁.2.2.1 d₀)) q₁.2.2.2 (cellStep d₀ y₀ y₁).1).2 <;>
      by_cases hp2 : P₁ (cellStep (xor q₂.1 (xor d₀ q₂.2.2.1)) (cellStep d₀ y₀ y₁).2 q₂.2.2.2).1 <;>
      simp [f₀, f₁, g₁, g₂, hp1, hp2, mul_assoc]
  · simp only [g₁, g₂]; congr 1; · congr 1; simp_rw [Fintype.sum_prod_type]
    · simp_rw [Fintype.sum_prod_type]

/-- Exact 8-term causal branch factorization of `P(ξ₃^CS 0 = false ∧ ξ₃^CS 1 = false)` under
`modelBTwoHalfStepMeasure` whenever `SatisfiesTimeInv u p₂` holds. -/
theorem modelBTwoHalfStepMeasure_csParity_step3_eq (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) :
    (modelBTwoHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false ∧
          csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false} =
      ∑ y₀ : Bool, ∑ y₁ : Bool, ∑ d₀ : Bool,
        (if d₀ then modelBCellRate p₀ p₁ p₂ p₀ y₀ y₁
          else probCompl (modelBCellRate p₀ p₁ p₂ p₀ y₀ y₁)) *
          leftBranchProb u p₀ p₁ p₂ y₀ d₀ (cellStep d₀ y₀ y₁).1 *
          rightBranchProb u p₀ p₁ p₂ y₁ d₀ (cellStep d₀ y₀ y₁).2 :=
  modelBTwoHalfStepMeasure_csParity_step3_event u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI
    (· = false) (· = false)

/-- Lift of `modelBTwoHalfStepMeasure_csParity_step3_eq` to `modelBThreeHalfStepMeasure`. -/
theorem modelBThreeHalfStepMeasure_csParity_step3_eq (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) :
    (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | csParityStep3Config ω.1.1.1 ω.1.1.2 ω.1.2 0 = false ∧
          csParityStep3Config ω.1.1.1 ω.1.1.2 ω.1.2 1 = false} =
      ∑ y₀ : Bool, ∑ y₁ : Bool, ∑ d₀ : Bool,
        (if d₀ then modelBCellRate p₀ p₁ p₂ p₀ y₀ y₁
          else probCompl (modelBCellRate p₀ p₁ p₂ p₀ y₀ y₁)) *
          leftBranchProb u p₀ p₁ p₂ y₀ d₀ (cellStep d₀ y₀ y₁).1 *
          rightBranchProb u p₀ p₁ p₂ y₁ d₀ (cellStep d₀ y₀ y₁).2 := by
  let S : Set ((SiteConfig × (ℤ → Bool)) × (ℤ → Bool)) :=
    {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false ∧
      csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false}
  have hs : MeasurableSet S :=
    ms_and (ms_eq ((measurable_pi_apply 0).comp measurable_csParityStep3Config) false)
      (ms_eq ((measurable_pi_apply 1).comp measurable_csParityStep3Config) false)
  change (modelBThreeHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real (Prod.fst ⁻¹' S) = _
  rw [modelBThreeHalfStepMeasure_fst_real u p₀ p₁ p₂ hu h₀ h₁ h₂ hs]
  exact modelBTwoHalfStepMeasure_csParity_step3_eq u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI

private lemma leftBranch_bOpt_true (y₀ d₀ : Bool) :
    leftBranchProb uOpt p0Opt p1Opt p2Opt y₀ d₀ true = 0 := by
  rw [leftBranchProb_def]
  refine Finset.sum_eq_zero fun c₀₀ _ ↦ Finset.sum_eq_zero fun x₁ _ ↦
    Finset.sum_eq_zero fun d₁ _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
  cases xor c₀₀ (xor d₁ d₀) <;> cases a <;> simp

private lemma leftBranch_bOpt_false (y₀ d₀ : Bool) :
    leftBranchProb uOpt p0Opt p1Opt p2Opt y₀ d₀ false = match y₀, d₀ with
      | false, false => -uOpt ^ 3 - 7 / 2 * uOpt ^ 2 + 13 / 3 * uOpt - 5 / 6
      | false, true => uOpt ^ 3 + 9 / 2 * uOpt ^ 2 - 10 / 3 * uOpt + 5 / 6
      | true, false => 3 / 2 * uOpt ^ 3 + 6 * uOpt ^ 2 - 13 / 2 * uOpt + 2
      | true, true => -3 / 2 * uOpt ^ 3 - 7 * uOpt ^ 2 + 13 / 2 * uOpt - 1 := by
  rw [leftBranchProb_def, ← sub_eq_zero, ← mul_right_inj' (by norm_num : (18 : ℝ) ≠ 0), mul_zero]
  let q : ℝ := match y₀, d₀ with
    | false, false =>
      -216 * uOpt ^ 5 - 618 * uOpt ^ 4 + 2358 * uOpt ^ 3 - 2137 * uOpt ^ 2 + 744 * uOpt - 125
    | false, true =>
      216 * uOpt ^ 5 + 618 * uOpt ^ 4 - 2358 * uOpt ^ 3 + 2161 * uOpt ^ 2 - 750 * uOpt + 95
    | true, false =>
      273 * uOpt ^ 5 + 903 * uOpt ^ 4 - 2548 * uOpt ^ 3 + 1643 * uOpt ^ 2 - 331 * uOpt + 48
    | true, true =>
      -177 * uOpt ^ 5 - 663 * uOpt ^ 4 + 1370 * uOpt ^ 3 - 469 * uOpt ^ 2 - 39 * uOpt + 2
  trans q * optQuarticPoly uOpt
  · cases y₀ <;> cases d₀ <;> (simp only [exitCellProb_eq, leftStep2Prob_eq, auxQ0_def, auxQ1_def,
      p0Opt_def, p1Opt_def, p2Opt_def, probCompl_def, optQuarticPoly_def]; conv_lhs => simp) <;>
      ring
  · rw [optQuarticPoly_uOpt, mul_zero]

private lemma rightBranch_bOpt (y₁ d₀ z₁ : Bool) :
    rightBranchProb uOpt p0Opt p1Opt p2Opt y₁ d₀ z₁ = match y₁, d₀, z₁ with
      | false, _, false => 1 - uOpt
      | false, false, true => -3 / 2 * uOpt ^ 3 - 6 * uOpt ^ 2 + 11 / 2 * uOpt - 1
      | false, true, true => 3 / 2 * uOpt ^ 3 + 7 * uOpt ^ 2 - 15 / 2 * uOpt + 2
      | true, _, false => uOpt
      | true, false, true => uOpt ^ 3 + 7 / 2 * uOpt ^ 2 - 10 / 3 * uOpt + 5 / 6
      | true, true, true => -uOpt ^ 3 - 9 / 2 * uOpt ^ 2 + 13 / 3 * uOpt - 5 / 6 := by
  rw [rightBranchProb_def, ← sub_eq_zero, ← mul_right_inj' (by norm_num : (18 : ℝ) ≠ 0), mul_zero]
  let q : ℝ := match y₁, d₀, z₁ with
    | false, _, false => 30 - 24 * uOpt
    | false, false, true =>
      -273 * uOpt ^ 5 - 903 * uOpt ^ 4 + 2548 * uOpt ^ 3 - 1643 * uOpt ^ 2 + 307 * uOpt - 18
    | false, true, true =>
      177 * uOpt ^ 5 + 663 * uOpt ^ 4 - 1370 * uOpt ^ 3 + 469 * uOpt ^ 2 + 15 * uOpt + 28
    | true, _, false => 24 * uOpt - 30
    | true, false, true =>
      216 * uOpt ^ 5 + 618 * uOpt ^ 4 - 2358 * uOpt ^ 3 + 2137 * uOpt ^ 2 - 720 * uOpt + 95
    | true, true, true =>
      -216 * uOpt ^ 5 - 618 * uOpt ^ 4 + 2358 * uOpt ^ 3 - 2161 * uOpt ^ 2 + 774 * uOpt - 125
  trans q * optQuarticPoly uOpt
  · cases y₁ <;> cases d₀ <;> cases z₁ <;> simp only [exitCellProb_eq, rightStep2Prob_eq,
      auxQ0_def, auxQ1_def, p0Opt_def, p1Opt_def, p2Opt_def, probCompl_def, optQuarticPoly_def] <;>
      (conv_lhs => simp) <;> ring
  · rw [optQuarticPoly_uOpt, mul_zero]

/-- Exact algebraic gap `P(ξ₃^CS 0 = false ∧ ξ₃^CS 1 = false) - uOpt * probCompl uOpt` at `B(opt)`
and strict positive lower bound `> 0.005` (`Δ ≈ +5.12398e-3`). -/
theorem bOpt_csParity_step3_gap :
    let μ := modelBTwoHalfStepMeasure uOpt p0Opt p1Opt p2Opt
      bOpt_mem_Icc.1 bOpt_mem_Icc.2.1 bOpt_mem_Icc.2.2.1 bOpt_mem_Icc.2.2.2
    let Δ := μ.real {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false ∧
        csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false} - uOpt * probCompl uOpt
    Δ = 3 * uOpt ^ 3 - 13 / 4 * uOpt ^ 2 + 7 / 2 * uOpt - 13 / 12 ∧ 0.005 < Δ := by
  dsimp only
  have heq : (modelBTwoHalfStepMeasure uOpt p0Opt p1Opt p2Opt bOpt_mem_Icc.1 bOpt_mem_Icc.2.1
      bOpt_mem_Icc.2.2.1 bOpt_mem_Icc.2.2.2).real
      {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false ∧
        csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false} - uOpt * probCompl uOpt =
      3 * uOpt ^ 3 - 13 / 4 * uOpt ^ 2 + 7 / 2 * uOpt - 13 / 12 := by
    rw [modelBTwoHalfStepMeasure_csParity_step3_eq _ _ _ _ _ _ _ _ bOpt_satisfiesTimeInv,
      ← sub_eq_zero, ← mul_right_inj' (by norm_num : (36 : ℝ) ≠ 0), mul_zero]
    trans (108 * uOpt ^ 5 + 873 * uOpt ^ 4 + 1266 * uOpt ^ 3 -
        2265 * uOpt ^ 2 + 692 * uOpt + 128) * optQuarticPoly uOpt
    · simp only [Fintype.sum_bool, cellStep_false_false, cellStep_false_true, cellStep_true_true,
        cellStep_false_true_false, cellStep_true_true_false, leftBranch_bOpt_true,
        leftBranch_bOpt_false, rightBranch_bOpt, modelBCellRate_false_false,
        modelBCellRate_false_true, modelBCellRate_true_false, ↓reduceIte, Bool.false_eq_true]
      simp only [p0Opt_def, p1Opt_def, p2Opt_def, probCompl_def, optQuarticPoly_def]; ring
    · rw [optQuarticPoly_uOpt, mul_zero]
  refine ⟨heq, ?_⟩
  have hlo : (0.407025 : ℝ) < uOpt := uOpt_bounds.1
  have hhi : uOpt < (0.407026 : ℝ) := uOpt_bounds.2
  have h3 : (0.407025 : ℝ) ^ 3 < uOpt ^ 3 := by nlinarith [sq_nonneg uOpt]
  have h2 : uOpt ^ 2 < (0.407026 : ℝ) ^ 2 := by nlinarith
  linarith

/-- **Non-preservation of AB independence at half-step 3 (`cs-problem_jms.tex:1343–1352, 1406`)**:
at `B(opt)`, `P(ξ₃^CS 0 = false ∧ ξ₃^CS 1 = false) ≠ uOpt * probCompl uOpt`. -/
theorem csParity_step3_not_ab :
    (modelBTwoHalfStepMeasure uOpt p0Opt p1Opt p2Opt
        bOpt_mem_Icc.1 bOpt_mem_Icc.2.1 bOpt_mem_Icc.2.2.1 bOpt_mem_Icc.2.2.2).real
        {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false ∧
          csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false} ≠ uOpt * probCompl uOpt := by
  intro heq; have hg := bOpt_csParity_step3_gap; dsimp only at hg; rw [heq, sub_self] at hg
  linarith [hg.2]

private lemma sum_leftBranch_all {u p₀ p₁ p₂ : ℝ} (hBI : SatisfiesTimeInv u p₂) (y₀ : Bool) :
    (∑ c₀₀ : Bool, ∑ x₁ : Bool, ∑ d₁ : Bool, ∑ a : Bool,
        exitCellProb u p₀ p₁ p₂ c₀₀ x₁ y₀ * leftStep2Prob u p₀ p₁ p₂ x₁ d₁ a) =
      if y₀ then probCompl u else u := by
  rw [satisfiesTimeInv_def] at hBI; rw [← sub_eq_zero]
  trans (if y₀ then (1 : ℝ) else -1) * (u ^ 2 - (probCompl u) ^ 2 * probCompl p₂)
  · cases y₀ <;> (simp only [exitCellProb_eq, leftStep2Prob_eq, auxQ0_def, auxQ1_def,
      probCompl_def, ↓reduceIte, Bool.false_eq_true]; conv_lhs => simp) <;> ring
  · rw [← hBI, sub_self, mul_zero]

private lemma sum_rightBranch_all {u p₀ p₁ p₂ : ℝ} (hBI : SatisfiesTimeInv u p₂) (y₁ : Bool) :
    (∑ c₀₁ : Bool, ∑ x₂ : Bool, ∑ d₂ : Bool, ∑ b : Bool,
        exitCellProb u p₀ p₁ p₂ c₀₁ y₁ x₂ * rightStep2Prob u p₀ p₁ p₂ x₂ d₂ b) =
      if y₁ then u else probCompl u := by
  rw [satisfiesTimeInv_def] at hBI; rw [← sub_eq_zero]
  trans (if y₁ then (-1 : ℝ) else 1) * (u ^ 2 - (probCompl u) ^ 2 * probCompl p₂)
  · cases y₁ <;> (simp only [exitCellProb_eq, rightStep2Prob_eq, auxQ0_def, auxQ1_def,
      probCompl_def, ↓reduceIte, Bool.false_eq_true]; conv_lhs => simp) <;> ring
  · rw [← hBI, sub_self, mul_zero]

/-- Exact single-site marginals of `ξ₃^CS` at sites `0` and `1` under `B(opt)`. -/
theorem bOpt_csParity_step3_marginals :
    let μ := modelBTwoHalfStepMeasure uOpt p0Opt p1Opt p2Opt
      bOpt_mem_Icc.1 bOpt_mem_Icc.2.1 bOpt_mem_Icc.2.2.1 bOpt_mem_Icc.2.2.2
    μ.real {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false} = uOpt ∧
      μ.real {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false} = probCompl uOpt := by
  dsimp only; constructor
  · rw [show {ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) |
        csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false} =
        {ω | (· = false) (csParityStep3Config ω.1.1 ω.1.2 ω.2 0) ∧
          (fun _ : Bool ↦ True) (csParityStep3Config ω.1.1 ω.1.2 ω.2 1)} by ext ω; simp,
      modelBTwoHalfStepMeasure_csParity_step3_event _ _ _ _ _ _ _ _ bOpt_satisfiesTimeInv
        (· = false) (fun _ ↦ True)]
    simp_rw [ite_true, sum_rightBranch_all bOpt_satisfiesTimeInv, ← leftBranchProb_def]
    rw [← sub_eq_zero, ← mul_right_inj' (by norm_num : (36 : ℝ) ≠ 0), mul_zero]
    trans (156 * uOpt ^ 3 + 594 * uOpt ^ 2 - 460 * uOpt + 166) * optQuarticPoly uOpt
    · simp only [Fintype.sum_bool, oddCellWeight, cellStep_false_false, cellStep_false_true,
        cellStep_true_true, cellStep_false_true_false, cellStep_true_true_false,
        leftBranch_bOpt_true, leftBranch_bOpt_false, modelBCellRate_false_false,
        modelBCellRate_false_true, modelBCellRate_true_false, ↓reduceIte, Bool.false_eq_true]
      simp only [p0Opt_def, p1Opt_def, p2Opt_def, probCompl_def, optQuarticPoly_def]; ring
    · rw [optQuarticPoly_uOpt, mul_zero]
  · rw [show {ω : (SiteConfig × (ℤ → Bool)) × (ℤ → Bool) |
        csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false} =
        {ω | (fun _ : Bool ↦ True) (csParityStep3Config ω.1.1 ω.1.2 ω.2 0) ∧
          (· = false) (csParityStep3Config ω.1.1 ω.1.2 ω.2 1)} by ext ω; simp,
      modelBTwoHalfStepMeasure_csParity_step3_event _ _ _ _ _ _ _ _ bOpt_satisfiesTimeInv
        (fun _ ↦ True) (· = false)]
    simp_rw [ite_true, sum_leftBranch_all bOpt_satisfiesTimeInv, ← rightBranchProb_def]
    rw [← sub_eq_zero, ← mul_right_inj' (by norm_num : (36 : ℝ) ≠ 0), mul_zero]
    trans (-156 * uOpt ^ 3 - 594 * uOpt ^ 2 + 460 * uOpt - 166) * optQuarticPoly uOpt
    · simp only [Fintype.sum_bool, oddCellWeight, cellStep_false_false, cellStep_false_true,
        cellStep_true_true, cellStep_false_true_false, cellStep_true_true_false, rightBranch_bOpt,
        modelBCellRate_false_false, modelBCellRate_false_true, modelBCellRate_true_false,
        modelBCellRate_true_true, ↓reduceIte, Bool.false_eq_true]
      simp only [p0Opt_def, p1Opt_def, p2Opt_def, probCompl_def, optQuarticPoly_def]; ring
    · rw [optQuarticPoly_uOpt, mul_zero]

/-- Adjacent sites `0` and `1` of `ξ₃^CS` at `B(opt)` are NOT independent. -/
theorem csParity_step3_not_indepFun :
    ¬ IndepFun (fun ω ↦ csParityStep3Config ω.1.1 ω.1.2 ω.2 0)
        (fun ω ↦ csParityStep3Config ω.1.1 ω.1.2 ω.2 1)
        (modelBTwoHalfStepMeasure uOpt p0Opt p1Opt p2Opt bOpt_mem_Icc.1 bOpt_mem_Icc.2.1
          bOpt_mem_Icc.2.2.1 bOpt_mem_Icc.2.2.2) := by
  intro hind
  let μ := modelBTwoHalfStepMeasure uOpt p0Opt p1Opt p2Opt bOpt_mem_Icc.1 bOpt_mem_Icc.2.1
    bOpt_mem_Icc.2.2.1 bOpt_mem_Icc.2.2.2
  have hr := congrArg ENNReal.toReal <| hind.measure_inter_preimage_eq_mul
    ({false} : Set Bool) ({false} : Set Bool)
    (measurableSet_singleton false) (measurableSet_singleton false)
  rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def] at hr
  have hm := bOpt_csParity_step3_marginals; dsimp only at hm
  change μ.real {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false ∧
      csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false} =
    μ.real {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false} *
      μ.real {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false} at hr
  rw [hm.1, hm.2] at hr; exact csParity_step3_not_ab hr

/-- The step-3 Model `CS`-coupled site distribution starting from `B(opt)` is NOT an AB sequence. -/
theorem csParity_step3_not_isABSeq :
    ¬ IsABSeq ((modelBTwoHalfStepMeasure uOpt p0Opt p1Opt p2Opt bOpt_mem_Icc.1 bOpt_mem_Icc.2.1
        bOpt_mem_Icc.2.2.1 bOpt_mem_Icc.2.2.2).map
        fun ω ↦ csParityStep3Config ω.1.1 ω.1.2 ω.2) := by
  intro hAB; rw [isABSeq_def] at hAB
  let μ := modelBTwoHalfStepMeasure uOpt p0Opt p1Opt p2Opt bOpt_mem_Icc.1 bOpt_mem_Icc.2.1
    bOpt_mem_Icc.2.2.1 bOpt_mem_Icc.2.2.2
  have hr := congrArg ENNReal.toReal <|
    (hAB.2.indepFun (by decide : (0 : ℤ) ≠ 1)).measure_inter_preimage_eq_mul
      ({false} : Set Bool) ({false} : Set Bool)
      (measurableSet_singleton false) (measurableSet_singleton false)
  have hm0 : MeasurableSet ((fun ξ : SiteConfig ↦ ξ 0) ⁻¹' {false}) :=
    (measurableSet_singleton false).preimage (measurable_pi_apply 0)
  have hm1 : MeasurableSet ((fun ξ : SiteConfig ↦ ξ 1) ⁻¹' {false}) :=
    (measurableSet_singleton false).preimage (measurable_pi_apply 1)
  rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def,
    map_measureReal_apply measurable_csParityStep3Config (hm0.inter hm1),
    map_measureReal_apply measurable_csParityStep3Config hm0,
    map_measureReal_apply measurable_csParityStep3Config hm1] at hr
  have hm := bOpt_csParity_step3_marginals; dsimp only at hm
  change μ.real {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false ∧
      csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false} =
    μ.real {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 0 = false} *
      μ.real {ω | csParityStep3Config ω.1.1 ω.1.2 ω.2 1 = false} at hr
  rw [hm.1, hm.2] at hr; exact csParity_step3_not_ab hr

end Papers.arxiv_2212_01582

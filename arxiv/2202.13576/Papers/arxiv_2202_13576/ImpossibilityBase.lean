module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Parikshit Gopalan, Nina Narodytska, Omer Reingold,
   Vatsal Sharan, and Udi Wieder, "KL Divergence Estimation with Multi-group
   Attribution", arXiv:2202.13576 (v1), https://arxiv.org/abs/2202.13576.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Joint i.i.d. Sample Law for KL Divergence Testing

This module defines the joint i.i.d. sample law `Papers.arxiv_2202_13576.sampleLaw`
(`P^{\otimes m} \otimes R^{\otimes m}`) used in the sample complexity lower bound of Appendix A
(`arxiv_app.tex`, line 28) of Parikshit Gopalan, Nina Narodytska, Omer Reingold, Vatsal Sharan,
and Udi Wieder, *"KL Divergence Estimation with Multi-group Attribution"* (`arXiv:2202.13576v1`).
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2202_13576

section SampleLaw

/-- Joint law `(P^{\otimes m}) \otimes (R^{\otimes m})` of `m` i.i.d. samples from `P` and `m`
i.i.d. samples from `R` (`arxiv_app.tex`, line 28). -/
noncomputable def sampleLaw {α : Type*} [MeasurableSpace α] (m : ℕ) (P R : Measure α) :
    Measure ((Fin m → α) × (Fin m → α)) :=
  (Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ R)

/-- Definitional unfolding of `sampleLaw`. -/
theorem sampleLaw_def {α : Type*} [MeasurableSpace α] (m : ℕ) (P R : Measure α) :
    sampleLaw m P R = (Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ R) := by
  rfl

/-- `sampleLaw m P R` is a probability measure whenever `P` and `R` are probability measures. -/
instance isProbabilityMeasure_sampleLaw {α : Type*} [MeasurableSpace α] (m : ℕ) (P R : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    IsProbabilityMeasure (sampleLaw m P R) := by
  rw [sampleLaw_def]
  infer_instance

private lemma toReal_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∏ i ∈ s, f i).toReal = ∏ i ∈ s, (f i).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.toReal_mul, ih]

/-- Singleton probability of a sample pair `(x, y)` under `sampleLaw m P R`. -/
theorem sampleLaw_real_singleton {α : Type*} [MeasurableSpace α]
    (m : ℕ) (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (s : (Fin m → α) × (Fin m → α)) :
    (sampleLaw m P R).real {s} =
      (∏ j : Fin m, P.real {s.1 j}) * (∏ j : Fin m, R.real {s.2 j}) := by
  have hsing : ({s} : Set ((Fin m → α) × (Fin m → α))) =
      ({s.1} : Set (Fin m → α)) ×ˢ ({s.2} : Set (Fin m → α)) := by
    ext ⟨x, y⟩
    simp [Prod.ext_iff]
  rw [sampleLaw_def, Measure.real, hsing, Measure.prod_prod, Measure.pi_singleton,
    Measure.pi_singleton, ENNReal.toReal_mul, toReal_finset_prod, toReal_finset_prod]
  rfl

end SampleLaw

end Papers.arxiv_2202_13576

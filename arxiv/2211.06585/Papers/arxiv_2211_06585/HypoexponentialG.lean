module

public import Papers.arxiv_2211_06585.HypoexponentialG1
public import Papers.arxiv_2211_06585.HypoexponentialG2

/-!
# The New Mixed Hypoexponential-G Family

Re-exports the six Mixed Hypoexponential-$G$ sub-families of Section 5 of Therar Kadri and Amina
Halat, *"The New Mixed Hypoexponential-G Family"* (`arXiv:2211.06585v1`), split across:

* `Papers.«arxiv-2211.06585».HypoexponentialG1`: Sections 5.1–5.3 (`MHW`, `MHF`, `MHT`).
* `Papers.«arxiv-2211.06585».HypoexponentialG2`: Sections 5.4–5.6 (`MHP`, `MHG`, `MHE`).

Also provides a joint intended-domain non-vacuity witness (`exists_nondegenerate_hypoexponentialG`)
confirming that all six sub-families are simultaneously inhabited as genuine probability measures
with pairwise distinct positive rates and a negative partial-fraction weight (`-1`).

## Main declarations

* `Papers.«arxiv-2211.06585».exists_nondegenerate_hypoexponentialG`
* `Papers.«arxiv-2211.06585».exists_nondegenerate_mhw_and_mhe`

## Source correspondence

* `Amina.tex`, Section 5 (lines 878–1289).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace Papers.arxiv_2211_06585

/-- Joint non-degenerate 2-component witness (`α = ![1, 2]`) showing that all six Mixed
Hypoexponential-$G$ families (`MHW`, `MHF`, `MHT`, `MHP`, `MHG`, `MHE`) are simultaneously
inhabited as genuine probability measures with pairwise distinct positive rates and a negative
partial-fraction weight `(hypoWeight α 1)⁻¹ = -1`. -/
theorem exists_nondegenerate_hypoexponentialG :
    ∃ (α : Fin 2 → ℝ), (∀ i, 0 < α i) ∧ Function.Injective α ∧
      (hypoWeight α 0)⁻¹ = 2 ∧ (hypoWeight α 1)⁻¹ = -1 ∧
      IsProbabilityMeasure (mhwMeasure (1 / 2) (fun i ↦ (α i) ^ (-(2 : ℝ)))) ∧
      IsProbabilityMeasure (mhfMeasure (1 / 2) (fun i ↦ (α i) ^ (2 : ℝ))) ∧
      IsProbabilityMeasure (mhtMeasure 2 α) ∧
      IsProbabilityMeasure (mhpMeasure (1 / 2) α) ∧
      IsProbabilityMeasure (mhgMeasure (fun i ↦ -2 * Real.log (α i)) 2) ∧
      IsProbabilityMeasure (mheMeasure (fun i ↦ 2 * Real.log (α i)) 2) := by
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hpos : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hinj : Function.Injective (![1, 2] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨![1, 2], hpos, hinj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hypoWeight_def, he0]; norm_num
  · simp [hypoWeight_def, he1]; norm_num
  · refine isProbabilityMeasure_mhwMeasure (by norm_num)
      (fun i ↦ rpow_pos_of_pos (hpos i) _) fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij
  · refine isProbabilityMeasure_mhfMeasure (by norm_num)
      (fun i ↦ rpow_pos_of_pos (hpos i) _) fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij
  · exact isProbabilityMeasure_mhtMeasure (by norm_num) hpos hinj
  · exact isProbabilityMeasure_mhpMeasure (by norm_num) hpos hinj
  · refine isProbabilityMeasure_mhgMeasure (by norm_num) fun i j hij ↦ ?_
    exact hinj (Real.log_injOn_pos (hpos i) (hpos j) (by linarith))
  · refine isProbabilityMeasure_mheMeasure (by norm_num) fun i j hij ↦ ?_
    exact hinj (Real.log_injOn_pos (hpos i) (hpos j) (by linarith))

/-- Concrete 2-component witness (`α = ![1, 2]`) showing that `MHW` and `MHE` are jointly
inhabited on non-degenerate distinct-rate parameters with a negative weight `-1`. -/
theorem exists_nondegenerate_mhw_and_mhe :
    ∃ (α : Fin 2 → ℝ), (∀ i, 0 < α i) ∧ Function.Injective α ∧
      (hypoWeight α 0)⁻¹ = 2 ∧ (hypoWeight α 1)⁻¹ = -1 ∧
      IsProbabilityMeasure (mhwMeasure (1 / 2) (fun i ↦ (α i) ^ (-(2 : ℝ)))) ∧
      IsProbabilityMeasure (mheMeasure (fun i ↦ 2 * Real.log (α i)) 2) := by
  rcases exists_nondegenerate_hypoexponentialG with
    ⟨α, hpos, hinj, hw0, hw1, hmhw, _, _, _, _, hmhe⟩
  exact ⟨α, hpos, hinj, hw0, hw1, hmhw, hmhe⟩

end Papers.arxiv_2211_06585

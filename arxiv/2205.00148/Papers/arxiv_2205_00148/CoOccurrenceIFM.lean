module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Ryland Williams, Hunter Scott
   Heidenreich, "To Know by the Company Words Keep and What Else Lies in the Vicinity",
   arXiv:2205.00148 (v1), https://arxiv.org/abs/2205.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Co-Occurrence Matrices and the Independent Frequencies Model (IFM)

Formalizes the harmonic unigram frequency model, co-occurrence marginalization, and closed-form
Independent Frequencies Model (IFM) from Sections 3 and 4.1 of Williams and Heidenreich
(`arXiv:2205.00148v1`).

## Main declarations

- `Papers.arxiv_2205_00148.totalTokens`: total unigram token count `M = ∑ t, f t`.
- `Papers.arxiv_2205_00148.inflatedFreq`: `m`-window inflated unigram marginal
  `f^m_t = ∑ l, F t l`.
- `Papers.arxiv_2205_00148.coocTotal`: total co-occurrence count `M^m_F = ∑ t, ∑ s, F t s`.
- `Papers.arxiv_2205_00148.coocTotal_le_two_mul_window_mul_totalTokens`: window inflation bound
  `M^m_F ≤ 2 * m * M` when each marginal satisfies `f^m_t ≤ 2 * m * f t`.
- `Papers.arxiv_2205_00148.harmonicFreq`: Zipfian harmonic frequency `N * (r t : ℝ)⁻¹`.
- `Papers.arxiv_2205_00148.ifmMatrix`: Independent Frequencies Model
  `\hat{F}^m_{t,s} = (2 * m * f t * f s) / M`.
- `Papers.arxiv_2205_00148.ifm_proportionality_constant`: derivation of the proportionality
  factor `C_t = 2 * m * f_t^2 / M` and closed-form IFM from row-marginal normalization.

## Source correspondence

- `acl_latex.tex:91-98` (Section 3): harmonic frequency approximation
  `f_t \approx N \cdot r_t^{-1}` and co-occurrence marginals `M_F^m`, `f^m_t`.
- `acl_latex.tex:104-110` (Eq. 1): derivation and closed-form specification of
  the Independent Frequencies Model `\hat{F}^m_{t,s} = 2 m f_t f_s / M`.
-/

public section

namespace Papers.arxiv_2205_00148

section HarmonicFrequency

variable {V : Type*}

/-- Zipfian harmonic frequency approximation `f_t ≈ N · r_t⁻¹` for vocabulary scale `N` and
positive frequency rank `r t`. -/
noncomputable def harmonicFreq (N : ℝ) (r : V → ℕ) (t : V) : ℝ :=
  N * ((r t : ℝ)⁻¹)

/-- Definitional unfolding of `harmonicFreq`. -/
lemma harmonicFreq_def (N : ℝ) (r : V → ℕ) (t : V) :
    harmonicFreq N r t = N * ((r t : ℝ)⁻¹) := by
  rw [harmonicFreq]

/-- Harmonic frequency is strictly positive for positive `N` and nonzero rank `r t`. -/
theorem harmonicFreq_pos {N : ℝ} (hN : 0 < N) {r : V → ℕ} {t : V} (hr : 0 < r t) :
    0 < harmonicFreq N r t :=
  mul_pos hN (inv_pos.mpr (Nat.cast_pos.mpr hr))

/-- Harmonic frequency is antitone in positive rank: higher rank (larger `r`) implies lower
or equal frequency. -/
theorem harmonicFreq_antitone_rank {N : ℝ} (hN : 0 ≤ N) {r : V → ℕ} {t s : V}
    (hrt : 0 < r t) (hts : r t ≤ r s) :
    harmonicFreq N r s ≤ harmonicFreq N r t := by
  rw [harmonicFreq_def, harmonicFreq_def]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (Nat.cast_pos.mpr hrt) (Nat.cast_le.mpr hts)) hN

end HarmonicFrequency

section CoOccurrence

variable {V : Type*} [Fintype V]

/-- Total token count `M = ∑ t ∈ V, f t` of a unigram frequency distribution `f`. -/
def totalTokens (f : V → ℝ) : ℝ :=
  ∑ t : V, f t

/-- Definitional unfolding of `totalTokens`. -/
lemma totalTokens_def (f : V → ℝ) : totalTokens f = ∑ t : V, f t := by
  rw [totalTokens]

/-- Total token count is strictly positive when every vocabulary type has positive frequency
and the vocabulary is nonempty. -/
theorem totalTokens_pos [Nonempty V] {f : V → ℝ} (hf : ∀ t : V, 0 < f t) :
    0 < totalTokens f := by
  rw [totalTokens_def]
  exact Finset.sum_pos (fun t _ ↦ hf t) Finset.univ_nonempty

/-- The `m`-window inflated unigram marginal frequency `f^m_t = ∑ l ∈ V, F t l` of a
co-occurrence matrix `F`. -/
def inflatedFreq (F : V → V → ℝ) (t : V) : ℝ :=
  ∑ l : V, F t l

/-- Definitional unfolding of `inflatedFreq`. -/
lemma inflatedFreq_def (F : V → V → ℝ) (t : V) : inflatedFreq F t = ∑ l : V, F t l := by
  rw [inflatedFreq]

/-- Inflated unigram frequency is strictly positive when all co-occurrences are nonnegative and
at least one co-occurrence in row `t` is strictly positive. -/
theorem inflatedFreq_pos {F : V → V → ℝ} (hF : ∀ t s : V, 0 ≤ F t s) {t s₀ : V}
    (hs₀ : 0 < F t s₀) : 0 < inflatedFreq F t := by
  rw [inflatedFreq_def]
  exact Finset.sum_pos' (fun s _ ↦ hF t s) ⟨s₀, Finset.mem_univ s₀, hs₀⟩

/-- Total co-occurrence mass `M^m_F = ∑ t ∈ V, ∑ s ∈ V, F t s`. -/
def coocTotal (F : V → V → ℝ) : ℝ :=
  ∑ t : V, ∑ s : V, F t s

/-- Definitional unfolding of `coocTotal`. -/
lemma coocTotal_def (F : V → V → ℝ) : coocTotal F = ∑ t : V, ∑ s : V, F t s := by
  rw [coocTotal]

/-- Total co-occurrence mass equals the sum of the `m`-inflated unigram marginals. -/
theorem coocTotal_eq_sum_inflatedFreq (F : V → V → ℝ) :
    coocTotal F = ∑ t : V, inflatedFreq F t := by
  rw [coocTotal_def]
  exact Finset.sum_congr rfl fun t _ ↦ (inflatedFreq_def F t).symm

/-- Total co-occurrence mass is bounded above by `2 * m * totalTokens f` whenever each
`m`-window marginal satisfies `inflatedFreq F t ≤ 2 * m * f t`. -/
theorem coocTotal_le_two_mul_window_mul_totalTokens (m : ℕ) {F : V → V → ℝ} {f : V → ℝ}
    (hle : ∀ t : V, inflatedFreq F t ≤ 2 * (m : ℝ) * f t) :
    coocTotal F ≤ 2 * (m : ℝ) * totalTokens f := by
  rw [coocTotal_eq_sum_inflatedFreq, totalTokens_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ hle t

/-- Total co-occurrence mass is strictly positive when all entries are nonnegative and at
least one pair has strictly positive co-occurrence. -/
theorem coocTotal_pos {F : V → V → ℝ} (hF : ∀ t s : V, 0 ≤ F t s) {t₀ s₀ : V}
    (h₀ : 0 < F t₀ s₀) : 0 < coocTotal F := by
  rw [coocTotal_def]
  exact Finset.sum_pos' (fun t _ ↦ Finset.sum_nonneg (fun s _ ↦ hF t s))
    ⟨t₀, Finset.mem_univ t₀, inflatedFreq_def F t₀ ▸ inflatedFreq_pos hF h₀⟩

/-- Independent Frequencies Model (IFM) co-occurrence matrix
`\hat{F}^m_{t,s} = (2 * m * f t * f s) / M`, where `M = totalTokens f`. -/
noncomputable def ifmMatrix (m : ℕ) (f : V → ℝ) (t s : V) : ℝ :=
  (2 * (m : ℝ) * f t * f s) / totalTokens f

/-- Definitional unfolding of `ifmMatrix`. -/
lemma ifmMatrix_def (m : ℕ) (f : V → ℝ) (t s : V) :
    ifmMatrix m f t s = (2 * (m : ℝ) * f t * f s) / totalTokens f := by
  rw [ifmMatrix]

/-- The IFM co-occurrence matrix is symmetric in `t` and `s`. -/
theorem ifmMatrix_symm (m : ℕ) (f : V → ℝ) (t s : V) :
    ifmMatrix m f t s = ifmMatrix m f s t := by
  simp only [ifmMatrix_def]
  ring

/-- Every entry of the IFM co-occurrence matrix is strictly positive when `0 < m` and all
unigram frequencies are strictly positive. -/
theorem ifmMatrix_pos [Nonempty V] {m : ℕ} (hm : 0 < m) {f : V → ℝ}
    (hf : ∀ w : V, 0 < f w) (t s : V) : 0 < ifmMatrix m f t s := by
  rw [ifmMatrix_def]
  apply div_pos _ (totalTokens_pos hf)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hft : 0 < f t := hf t
  have hfs : 0 < f s := hf s
  positivity

/-- Row-marginal sum of the IFM matrix equals `2 * m * f t` whenever `totalTokens f ≠ 0`. -/
@[simp]
theorem inflatedFreq_ifmMatrix (m : ℕ) {f : V → ℝ} (hM : totalTokens f ≠ 0) (t : V) :
    inflatedFreq (ifmMatrix m f) t = 2 * (m : ℝ) * f t := by
  rw [inflatedFreq_def]
  simp only [ifmMatrix_def, ← Finset.sum_div, ← Finset.mul_sum, ← totalTokens_def]
  field_simp [hM]

/-- Marginal sum of the IFM built from Zipfian harmonic frequencies equals `2 * m * N / r t`. -/
theorem inflatedFreq_ifmMatrix_harmonic (m : ℕ) {N : ℝ} {r : V → ℕ}
    (hM : totalTokens (harmonicFreq N r) ≠ 0) (t : V) :
    inflatedFreq (ifmMatrix m (harmonicFreq N r)) t = 2 * (m : ℝ) * N / (r t : ℝ) := by
  rw [inflatedFreq_ifmMatrix m hM t, harmonicFreq_def, div_eq_mul_inv]
  ring

/-- Total co-occurrence mass of the IFM matrix equals `2 * m * M` whenever `totalTokens f ≠ 0`. -/
@[simp]
theorem coocTotal_ifmMatrix (m : ℕ) {f : V → ℝ} (hM : totalTokens f ≠ 0) :
    coocTotal (ifmMatrix m f) = 2 * (m : ℝ) * totalTokens f := by
  rw [coocTotal_eq_sum_inflatedFreq]
  simp only [inflatedFreq_ifmMatrix m hM, ← Finset.mul_sum, ← totalTokens_def]

/-- Derivation of the IFM proportionality constant `C_t = 2 * m * f_t^2 / M` and closed-form
matrix `\hat{F}^m_{t,s}` from the ansatz `F_hat t s = C t * f s / f t` and the row-sum
normalization `∑ s, F_hat t s = 2 * m * f t`. -/
theorem ifm_proportionality_constant (m : ℕ) {f C : V → ℝ} {F_hat : V → V → ℝ}
    (hf : ∀ w : V, f w ≠ 0) (hM : totalTokens f ≠ 0)
    (hprop : ∀ t s : V, F_hat t s = C t * f s / f t)
    (hnorm : ∀ t : V, ∑ s : V, F_hat t s = 2 * (m : ℝ) * f t) (t s : V) :
    C t = 2 * (m : ℝ) * f t ^ 2 / totalTokens f ∧ F_hat t s = ifmMatrix m f t s := by
  have hCt : C t = 2 * (m : ℝ) * f t ^ 2 / totalTokens f := by
    have hsum := hnorm t
    simp only [hprop] at hsum
    have hsum' : ∑ x : V, C t * f x / f t = (C t / f t) * totalTokens f := by
      rw [totalTokens_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsum'] at hsum
    have hft : f t ≠ 0 := hf t
    field_simp [hft, hM] at hsum ⊢
    linarith
  refine ⟨hCt, ?_⟩
  rw [hprop, hCt, ifmMatrix_def]
  have hft : f t ≠ 0 := hf t
  field_simp [hft, hM]

/-- Intended-domain sanity check: on a 2-word vocabulary with frequencies `(3, 1)` and window
`m = 2`, the IFM matrix has positive entries and total co-occurrence mass `16`. -/
theorem exists_nondegenerate_ifm :
    ∃ (f : Fin 2 → ℝ), (∀ t, 0 < f t) ∧
      ifmMatrix 2 f 0 1 = 3 ∧ coocTotal (ifmMatrix 2 f) = 16 := by
  refine ⟨![3, 1], ?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> norm_num
  · simp [ifmMatrix_def, totalTokens_def, Fin.sum_univ_two]
    norm_num
  · rw [coocTotal_ifmMatrix]
    · simp [totalTokens_def, Fin.sum_univ_two]
      norm_num
    · simp [totalTokens_def, Fin.sum_univ_two]
      norm_num

end CoOccurrence

end Papers.arxiv_2205_00148

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryotaro Mitsuboshi, Kohei Hatano, Eiji
   Takimoto, "Boosting as Frank-Wolfe", arXiv:2209.10831 (v2), https://arxiv.org/abs/2209.10831.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Convex.Conjugate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Capped Probability Simplex, Dual Norms, Relative Entropy, and Base Definitions

This module formalizes the foundational objects on `Fin m → ℝ` from Section 2 and Appendix A.1 of
Mitsuboshi, Hatano, and Takimoto, *Boosting as Frank-Wolfe* (`arXiv:2209.10831v2`).

## Main declarations

- `cappedSimplex`: the capped probability simplex
  `𝒫^m_ν = { d ∈ [0, 1/ν]^m | ∑ i, d i = 1 }`.
- `probSimplex`: the standard probability simplex `stdSimplex ℝ (Fin m)`.
- `uniformDist`, `stdBasis`, `activeBasisSet`, `clipUnit`: uniform distribution, standard basis
  vectors, active vertex sets `ℰ_t`, and `[0, 1]`-clipping.
- `l1Norm` and `linfNorm`: the `ℓ₁` and `ℓ∞` norms on `Fin m → ℝ`, together with `WithLp 1` norm
  identification, Hölder duality, and `ℓ∞` bounds `‖A (w₁ - w₂)‖_∞ ≤ 2` and `‖A e_j‖_∞ ≤ 1`.
- `uniformRelEntropy`: the relative entropy `Δ(d) = ∑ i, d i * log (d i) + log m` from the
  uniform distribution, its upper bound `Δ(d) ≤ log (m / ν)` over `𝒫^m_ν`, Pinsker's inequality,
  and strong convexity with respect to `l1Norm` (including `TauCeti.IsStronglyConvexWrt`).
- `dotBilinear`, `dotDual`, `fenchelConj`, `indicatorCappedSimplex`, `regularizedSimplexObj`,
  `IsSmoothWithGradOn`, `IsStronglyConvexWithGradOn`: shared Fenchel conjugate and Fréchet
  smoothness / strong-convexity definitions.

## Source correspondence

- `preliminary.tex:14-17`: capped probability simplex `𝒫^m_ν` and standard simplex `𝒫^m`.
- `preliminary.tex:30-67`: Definitions 1–3 (`IsSmoothWithGradOn`, `IsStronglyConvexWithGradOn`,
  `fenchelConj`).
- `preliminary.tex:152-156`, `contribution.tex:21`: `indicatorCappedSimplex`,
  `regularizedSimplexObj`.
- `preliminary.tex:243`: `clipUnit`.
- `appendix/technical_lemma.tex:6-38` (`\label{lem:relative_entropy_bound}`):
  `uniformRelEntropy_le_log_div`.
- `contribution.tex:22-24`: `(1 / η)`-strong convexity of `(1 / η) Δ` with respect to `ℓ₁`.
-/

public section

namespace Papers.arxiv_2209_10831

open Finset

/-! ### Capped probability simplex, standard probability simplex, and basis sets -/

/-- The `m`-dimensional capped probability simplex
`𝒫^m_ν = { d ∈ [0, 1 / ν]^m | ∑ i, d i = 1 }`. -/
@[expose] def cappedSimplex (m : ℕ) (ν : ℝ) : Set (Fin m → ℝ) :=
  { d | (∀ i, d i ∈ Set.Icc (0 : ℝ) (1 / ν)) ∧ ∑ i, d i = 1 }

theorem cappedSimplex_def (m : ℕ) (ν : ℝ) :
    cappedSimplex m ν = { d | (∀ i, d i ∈ Set.Icc (0 : ℝ) (1 / ν)) ∧ ∑ i, d i = 1 } :=
  rfl

@[simp]
theorem mem_cappedSimplex_iff {m : ℕ} {ν : ℝ} {d : Fin m → ℝ} :
    d ∈ cappedSimplex m ν ↔ (∀ i, d i ∈ Set.Icc (0 : ℝ) (1 / ν)) ∧ ∑ i, d i = 1 :=
  Iff.rfl

/-- The `m`-dimensional probability simplex `𝒫^m = { w ∈ ℝ^m | w ≥ 0, ∑ i, w i = 1 }`. -/
@[expose] def probSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  { w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 }

theorem probSimplex_def (m : ℕ) :
    probSimplex m = { w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 } :=
  rfl

@[simp]
theorem mem_probSimplex_iff {m : ℕ} {w : Fin m → ℝ} :
    w ∈ probSimplex m ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 :=
  Iff.rfl

/-- Every element of `cappedSimplex m ν` belongs to `probSimplex m`. -/
theorem cappedSimplex_subset_probSimplex (m : ℕ) (ν : ℝ) :
    cappedSimplex m ν ⊆ probSimplex m :=
  fun _ hd ↦ ⟨fun i ↦ (hd.1 i).1, hd.2⟩

/-- When `ν = 1`, the capped probability simplex coincides with `probSimplex m`. -/
theorem cappedSimplex_one_eq_probSimplex (m : ℕ) :
    cappedSimplex m 1 = probSimplex m := by
  ext d
  simp only [mem_cappedSimplex_iff, mem_probSimplex_iff, div_one]
  refine ⟨fun h ↦ ⟨fun i ↦ (h.1 i).1, h.2⟩, fun h ↦ ⟨fun i ↦ ⟨h.1 i, ?_⟩, h.2⟩⟩
  calc d i ≤ ∑ j : Fin m, d j :=
        Finset.single_le_sum (fun j _ ↦ h.1 j) (Finset.mem_univ i)
    _ = 1 := h.2

/-- The capped probability simplex is convex. -/
theorem convex_cappedSimplex (m : ℕ) (ν : ℝ) : Convex ℝ (cappedSimplex m ν) := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hd₁.1 i).1) (mul_nonneg hb (hd₂.1 i).1)
  · calc a * d₁ i + b * d₂ i ≤ a * (1 / ν) + b * (1 / ν) :=
          add_le_add (mul_le_mul_of_nonneg_left (hd₁.1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hd₂.1 i).2 hb)
      _ = (a + b) * (1 / ν) := by ring
      _ = 1 / ν := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hd₁.2, hd₂.2, mul_one, hab]

/-- The probability simplex `probSimplex m` is convex. -/
theorem convex_probSimplex (m : ℕ) : Convex ℝ (probSimplex m) := by
  rw [← cappedSimplex_one_eq_probSimplex]
  exact convex_cappedSimplex m 1

/-- The capped probability simplex is compact. -/
theorem isCompact_cappedSimplex (m : ℕ) (ν : ℝ) : IsCompact (cappedSimplex m ν) := by
  have h_eq : cappedSimplex m ν =
      Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) (1 / ν)) ∩
        { d : Fin m → ℝ | ∑ i, d i = 1 } := by
    ext d
    simp only [mem_cappedSimplex_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_ofPred_eq]
  rw [h_eq]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
  exact isClosed_eq (by fun_prop) continuous_const

/-- The probability simplex `probSimplex m` is compact. -/
theorem isCompact_probSimplex (m : ℕ) : IsCompact (probSimplex m) := by
  rw [← cappedSimplex_one_eq_probSimplex]
  exact isCompact_cappedSimplex m 1

/-- The uniform probability distribution `(1 / m, ..., 1 / m)` on `Fin m`. -/
@[expose] noncomputable def uniformDist (m : ℕ) : Fin m → ℝ := fun _ ↦ (1 : ℝ) / (m : ℝ)

theorem uniformDist_def (m : ℕ) : uniformDist m = fun _ ↦ (1 : ℝ) / (m : ℝ) := rfl

@[simp]
theorem uniformDist_apply (m : ℕ) (i : Fin m) : uniformDist m i = (1 : ℝ) / (m : ℝ) := rfl

/-- The uniform distribution lies in `probSimplex m` whenever `1 ≤ m`. -/
theorem uniformDist_mem_probSimplex {m : ℕ} (hm : 1 ≤ m) :
    uniformDist m ∈ probSimplex m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun _ ↦ div_nonneg zero_le_one hm_pos.le, ?_⟩
  simp [uniformDist, mul_inv_cancel₀ hm_pos.ne']

/-- The uniform distribution lies in `cappedSimplex m ν` whenever `0 < ν` and `ν ≤ m`. -/
theorem uniformDist_mem_cappedSimplex {m : ℕ} {ν : ℝ} (hν_pos : 0 < ν) (hν_le : ν ≤ m) :
    uniformDist m ∈ cappedSimplex m ν := by
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le hν_pos hν_le
  have hm1 : 1 ≤ m := Nat.cast_pos.mp hm_pos
  refine ⟨fun _ ↦ ⟨div_nonneg zero_le_one hm_pos.le, ?_⟩, (uniformDist_mem_probSimplex hm1).2⟩
  exact div_le_div_of_nonneg_left zero_le_one hν_pos hν_le

/-- The capped probability simplex is nonempty whenever `0 < ν` and `ν ≤ m`. -/
theorem nonempty_cappedSimplex {m : ℕ} {ν : ℝ} (hν_pos : 0 < ν) (hν_le : ν ≤ m) :
    (cappedSimplex m ν).Nonempty :=
  ⟨uniformDist m, uniformDist_mem_cappedSimplex hν_pos hν_le⟩

/-- The `j`-th standard basis vector `e_j ∈ ℝ^n`. -/
@[expose] def stdBasis (n : ℕ) (j : Fin n) : Fin n → ℝ := Pi.single j 1

theorem stdBasis_def (n : ℕ) (j : Fin n) : stdBasis n j = Pi.single j 1 := rfl

@[simp]
theorem stdBasis_apply_self (n : ℕ) (j : Fin n) : stdBasis n j j = 1 :=
  Pi.single_eq_same j 1

@[simp]
theorem stdBasis_apply_of_ne (n : ℕ) {j k : Fin n} (hjk : k ≠ j) : stdBasis n j k = 0 :=
  Pi.single_eq_of_ne hjk 1

theorem stdBasis_mem_probSimplex (n : ℕ) (j : Fin n) :
    stdBasis n j ∈ probSimplex n := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · simp [stdBasis, Pi.single_apply]
    split_ifs <;> norm_num
  · simp [stdBasis, Pi.single_apply]

theorem sum_smul_stdBasis_eq {n : ℕ} (w : Fin n → ℝ) :
    ∑ j : Fin n, w j • stdBasis n j = w := by
  ext k
  simp [stdBasis, Pi.single_apply]

theorem mem_convexHull_stdBasis_of_mem_probSimplex {n : ℕ} {w : Fin n → ℝ}
    (hw : w ∈ probSimplex n) :
    w ∈ convexHull ℝ (Set.range (stdBasis n)) := by
  rw [← sum_smul_stdBasis_eq w]
  exact (convex_convexHull ℝ (Set.range (stdBasis n))).sum_mem
    (fun j _ ↦ hw.1 j) hw.2
    (fun j _ ↦ subset_convexHull ℝ (Set.range (stdBasis n)) (Set.mem_range_self j))

/-- The set `{ e_j | j ∈ J }` of standard basis vectors indexed by `J : Finset (Fin n)`. -/
@[expose] def activeBasisSet {n : ℕ} (J : Finset (Fin n)) : Set (Fin n → ℝ) :=
  (fun j ↦ stdBasis n j) '' (J : Set (Fin n))

theorem activeBasisSet_def {n : ℕ} (J : Finset (Fin n)) :
    activeBasisSet J = (fun j ↦ stdBasis n j) '' (J : Set (Fin n)) :=
  rfl

theorem activeBasisSet_subset_probSimplex {n : ℕ} (J : Finset (Fin n)) :
    activeBasisSet J ⊆ probSimplex n := by
  rintro _ ⟨j, _, rfl⟩
  exact stdBasis_mem_probSimplex n j

theorem convexHull_activeBasisSet_subset_probSimplex {n : ℕ} (J : Finset (Fin n)) :
    convexHull ℝ (activeBasisSet J) ⊆ probSimplex n :=
  convexHull_min (activeBasisSet_subset_probSimplex J) (convex_probSimplex n)

/-- Clipping operator `clip_{[0, 1]}(x) = max 0 (min 1 x)` (`preliminary.tex:243`). -/
@[expose] def clipUnit (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clipUnit_def (x : ℝ) : clipUnit x = max 0 (min 1 x) := rfl

theorem clipUnit_mem_Icc (x : ℝ) : clipUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

theorem clipUnit_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clipUnit x = x := by
  simp [clipUnit, min_eq_right hx.2, max_eq_right hx.1]

/-! ### `ℓ₁` and `ℓ∞` norms on `Fin m → ℝ` and Hölder duality -/

/-- The `ℓ₁` norm `‖d‖₁ = ∑ i, |d i|` on `Fin m → ℝ`. -/
@[expose] def l1Norm {m : ℕ} (d : Fin m → ℝ) : ℝ := ∑ i, |d i|

theorem l1Norm_def {m : ℕ} (d : Fin m → ℝ) : l1Norm d = ∑ i, |d i| := rfl

@[simp]
theorem l1Norm_zero (m : ℕ) : l1Norm (0 : Fin m → ℝ) = 0 := by
  simp [l1Norm]

theorem l1Norm_nonneg {m : ℕ} (d : Fin m → ℝ) : 0 ≤ l1Norm d :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (d i)

theorem l1Norm_eq_one_of_mem_probSimplex {m : ℕ} {d : Fin m → ℝ}
    (hd : d ∈ probSimplex m) : l1Norm d = 1 := by
  simp only [l1Norm]
  rw [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hd.1 i), hd.2]

theorem l1Norm_eq_toLp_norm {m : ℕ} (d : Fin m → ℝ) :
    l1Norm d = ‖WithLp.toLp 1 d‖ := by
  rw [PiLp.norm_eq_of_L1]
  simp [l1Norm, Real.norm_eq_abs]

/-- The `ℓ∞` norm `‖θ‖_∞ = ‖θ‖` on `Fin m → ℝ`. -/
abbrev linfNorm {m : ℕ} (θ : Fin m → ℝ) : ℝ := ‖θ‖

theorem linfNorm_def {m : ℕ} (θ : Fin m → ℝ) : linfNorm θ = ‖θ‖ := rfl

theorem linfNorm_zero (m : ℕ) : linfNorm (0 : Fin m → ℝ) = 0 :=
  norm_zero

theorem linfNorm_nonneg {m : ℕ} (θ : Fin m → ℝ) : 0 ≤ linfNorm θ :=
  norm_nonneg θ

theorem abs_apply_le_linfNorm {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    |θ i| ≤ linfNorm θ :=
  norm_le_pi_norm θ i

theorem linfNorm_le_iff {m : ℕ} {θ : Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    linfNorm θ ≤ c ↔ ∀ i, |θ i| ≤ c :=
  pi_norm_le_iff_of_nonneg hc

/-- Hölder inequality for `(ℓ₁, ℓ∞)` on `Fin m → ℝ`: `|d ⬝ᵥ θ| ≤ ‖d‖₁ * ‖θ‖_∞`. -/
theorem abs_dotProduct_le_l1Norm_mul_linfNorm {m : ℕ} (d θ : Fin m → ℝ) :
    |d ⬝ᵥ θ| ≤ l1Norm d * linfNorm θ := by
  calc |d ⬝ᵥ θ| = |∑ i, d i * θ i| := rfl
    _ ≤ ∑ i, |d i * θ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |d i| * |θ i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i, |d i| * linfNorm θ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (abs_apply_le_linfNorm θ i)
          (abs_nonneg _)
    _ = l1Norm d * linfNorm θ := by rw [← Finset.sum_mul, l1Norm]

/-- If `A ∈ [-1, 1]^{m × n}` and `w₁, w₂ ∈ 𝒫^n`, then `‖A (w₁ - w₂)‖_∞ ≤ 2`. -/
theorem linfNorm_mulVec_sub_le_two {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1) {w₁ w₂ : Fin n → ℝ}
    (hw₁ : w₁ ∈ probSimplex n) (hw₂ : w₂ ∈ probSimplex n) :
    linfNorm (A.mulVec (w₁ - w₂)) ≤ 2 := by
  rw [linfNorm_le_iff zero_le_two]
  intro i
  have h_row : (A.mulVec (w₁ - w₂)) i = ∑ j, A i j * (w₁ j - w₂ j) := by
    simp [Matrix.mulVec, dotProduct]
  rw [h_row]
  calc |∑ j, A i j * (w₁ j - w₂ j)|
      ≤ ∑ j, |A i j * (w₁ j - w₂ j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |A i j| * |w₁ j - w₂ j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j, 1 * (w₁ j + w₂ j) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
        · rw [abs_le]; exact hA i j
        · exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hw₁.1 j), abs_of_nonneg (hw₂.1 j)])
    _ = (∑ j, w₁ j) + (∑ j, w₂ j) := by simp [Finset.sum_add_distrib]
    _ = 2 := by rw [hw₁.2, hw₂.2]; norm_num

/-- If `∀ i j, |A i j| ≤ 1` and `j : Fin n`, then `‖A e_j‖_∞ ≤ 1`. -/
theorem linfNorm_mulVec_stdBasis_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, |A i j| ≤ 1) (j : Fin n) :
    linfNorm (A.mulVec (stdBasis n j)) ≤ 1 := by
  rw [linfNorm_le_iff zero_le_one]
  intro i
  have h_row : (A.mulVec (stdBasis n j)) i = A i j := by
    simp [Matrix.mulVec, dotProduct, stdBasis, Pi.single_apply]
  rw [h_row]
  exact hA i j

/-! ### Relative entropy from the uniform distribution and Pinsker's inequality -/

/-- Relative entropy `Δ(d) = ∑ i, d i * log (d i) + log m` from the uniform distribution
`1 / m` on `Fin m` (with `0 * log 0 = 0` via `Real.log 0 = 0`). -/
@[expose] noncomputable def uniformRelEntropy {m : ℕ} (d : Fin m → ℝ) : ℝ :=
  ∑ i, d i * Real.log (d i) + Real.log m

theorem uniformRelEntropy_def {m : ℕ} (d : Fin m → ℝ) :
    uniformRelEntropy d = ∑ i, d i * Real.log (d i) + Real.log m :=
  rfl

/-- At the uniform distribution, `Δ((1/m) 1) = 0`. -/
theorem uniformRelEntropy_uniformDist {m : ℕ} (hm : 1 ≤ m) :
    uniformRelEntropy (uniformDist m) = 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp only [uniformRelEntropy, uniformDist_apply, one_div, Real.log_inv, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_pos.ne']
  ring

/-- `x * log x - x + 1 ≥ 0` for all `x ≥ 0`. -/
private lemma mul_log_sub_add_one_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * Real.log x - x + 1 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have h_log := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at h_log
    have h_mul := mul_le_mul_of_nonneg_left h_log hx_pos.le
    rw [mul_neg, mul_sub, mul_inv_cancel₀ hx_pos.ne', mul_one] at h_mul
    linarith

/-- Nonnegativity of `Δ(d)` over the probability simplex `probSimplex m`. -/
theorem uniformRelEntropy_nonneg {m : ℕ} {d : Fin m → ℝ}
    (hd : d ∈ probSimplex m) : 0 ≤ uniformRelEntropy d := by
  by_cases hm : m = 0
  · subst hm; have hsum := hd.2; simp at hsum
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have h_sum : ∑ i : Fin m, (d i * Real.log (d i) + d i * Real.log m) = uniformRelEntropy d := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hd.2, one_mul, uniformRelEntropy]
  have h_each : ∀ i : Fin m, 0 ≤ d i * Real.log (d i) + d i * Real.log m - d i + 1 / (m : ℝ) := by
    intro i
    rcases eq_or_lt_of_le (hd.1 i) with h0 | hpos
    · rw [← h0]; simp
    · have h1 := mul_log_sub_add_one_nonneg (mul_nonneg hpos.le hm_pos.le)
      rw [Real.log_mul hpos.ne' hm_pos.ne'] at h1
      have hdiv := div_nonneg h1 hm_pos.le
      have h_eq : (d i * m * (Real.log (d i) + Real.log m) - d i * m + 1) / m =
          d i * Real.log (d i) + d i * Real.log m - d i + 1 / (m : ℝ) := by
        field_simp [hm_pos.ne']
      linarith
  have h_total := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ h_each i
  have h_total' : 0 ≤ (∑ i : Fin m, (d i * Real.log (d i) + d i * Real.log m)) -
      (∑ i : Fin m, d i) + (m : ℝ) * (1 / (m : ℝ)) := by
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h_total
  have hm_cancel : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel hm_pos.ne'
  rw [h_sum, hd.2, hm_cancel] at h_total'
  linarith

/-- **Lemma `lem:relative_entropy_bound` (`appendix/technical_lemma.tex:6-38`)**:
For every `d ∈ 𝒫^m_ν` with `0 < ν`, `Δ(d) ≤ log (m / ν)`. -/
theorem uniformRelEntropy_le_log_div {m : ℕ} {ν : ℝ} (hν : 0 < ν) {d : Fin m → ℝ}
    (hd : d ∈ cappedSimplex m ν) :
    uniformRelEntropy d ≤ Real.log ((m : ℝ) / ν) := by
  by_cases hm : m = 0
  · subst hm; have hsum := hd.2; simp at hsum
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have h_term : ∀ i : Fin m, d i * Real.log (d i) ≤ d i * Real.log (1 / ν) := by
    intro i
    rcases eq_or_lt_of_le (hd.1 i).1 with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hd.1 i).2) hpos.le
  calc uniformRelEntropy d
      = ∑ i, d i * Real.log (d i) + Real.log m := rfl
    _ ≤ ∑ i, d i * Real.log (1 / ν) + Real.log m :=
        add_le_add_left (Finset.sum_le_sum fun i _ ↦ h_term i) (Real.log m)
    _ = (∑ i, d i) * Real.log (1 / ν) + Real.log m := by rw [← Finset.sum_mul]
    _ = -Real.log ν + Real.log m := by rw [hd.2, one_mul, one_div, Real.log_inv]
    _ = Real.log ((m : ℝ) / ν) := by rw [Real.log_div hm_pos.ne' hν.ne']; ring

/-- Elementary rational lower bound for Pinsker's inequality:
`x * log x - x + 1 ≥ 3 * (x - 1)^2 / (2 * (x + 2))` for all `x ≥ 0`. -/
private lemma mul_log_sub_add_one_ge_rational {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 / (2 * (x + 2)) ≤ x * Real.log x - x + 1 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · let φ : ℝ → ℝ := fun t ↦ t * Real.log t - t + 1 - 3 * (t - 1) ^ 2 / (2 * (t + 2))
    let φ' : ℝ → ℝ := fun t ↦ Real.log t - 3 * (t - 1) * (t + 5) / (2 * (t + 2) ^ 2)
    have h_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht_ne : t ≠ 0 := ht.ne'
      have ht2_ne : t + 2 ≠ 0 := by linarith [ht.out]
      have h1 : HasDerivAt (fun s ↦ s * Real.log s - s + 1) (Real.log t) t := by
        have hadd := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht_ne)).sub
          (hasDerivAt_id t) |>.add_const (1 : ℝ)
        convert hadd using 1
        · ext s; simp
        · unfold id; field_simp [ht_ne]; ring
      have h2 : HasDerivAt (fun s ↦ 3 * (s - 1) ^ 2 / (2 * (s + 2)))
          (3 * (t - 1) * (t + 5) / (2 * (t + 2) ^ 2)) t := by
        have hnum : HasDerivAt (fun s ↦ 3 * (s - 1) ^ 2) (6 * (t - 1)) t := by
          convert (((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2).const_mul (3 : ℝ) using 1
          · ext s; simp
          · simp only [id_eq]; norm_num; ring
        have hden : HasDerivAt (fun s ↦ 2 * (s + 2)) 2 t := by
          convert ((hasDerivAt_id t).add_const (2 : ℝ)).const_mul (2 : ℝ) using 1
          · ext s; simp
          · simp
        convert hnum.div hden (by positivity) using 1
        field_simp [ht2_ne]; ring
      exact h1.sub h2
    have h_deriv2 : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt φ' ((t - 1) ^ 2 * (t + 8) / (t * (t + 2) ^ 3)) t := by
      intro t ht
      have ht_ne : t ≠ 0 := ht.ne'
      have ht2_ne : t + 2 ≠ 0 := by linarith [ht.out]
      have h2 : HasDerivAt (fun s ↦ 3 * (s - 1) * (s + 5) / (2 * (s + 2) ^ 2))
          (27 / (t + 2) ^ 3) t := by
        have hnum : HasDerivAt (fun s ↦ 3 * (s - 1) * (s + 5)) (6 * t + 12) t := by
          have ha := ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (3 : ℝ)
          have hb := (hasDerivAt_id t).add_const (5 : ℝ)
          convert ha.mul hb using 1
          · ext s; simp
          · simp only [id_eq]; ring
        have hden : HasDerivAt (fun s ↦ 2 * (s + 2) ^ 2) (4 * (t + 2)) t := by
          convert (((hasDerivAt_id t).add_const (2 : ℝ)).pow 2).const_mul (2 : ℝ) using 1
          · ext s; simp
          · simp only [id_eq]; norm_num; ring
        convert hnum.div hden (by positivity) using 1
        field_simp [ht2_ne]; ring
      convert (Real.hasDerivAt_log ht_ne).sub h2 using 1
      field_simp [ht_ne, ht2_ne]; ring
    have hφ'_mono : MonotoneOn φ' (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun t ht ↦ (h_deriv2 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ioi] at ht
          exact (h_deriv2 t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ioi] at ht
          have ht_pos : 0 < t := ht
          have ht8 : 0 < t + 8 := by linarith
          have ht2 : 0 < t + 2 := by linarith
          rw [(h_deriv2 t ht).deriv]; positivity)
    have hφ'_one : φ' 1 = 0 := by simp [φ']
    have hφ_anti : AntitoneOn φ (Set.Ioc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun t ht ↦ (h_deriv t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ioc] at ht
          exact (h_deriv t ht.1).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ioc] at ht
          rw [(h_deriv t ht.1).deriv, ← hφ'_one]
          exact hφ'_mono ht.1 zero_lt_one ht.2.le)
    have hφ_mono : MonotoneOn φ (Set.Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun t ht ↦ (h_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          exact (h_deriv t (lt_trans zero_lt_one ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          rw [(h_deriv t (lt_trans zero_lt_one ht)).deriv, ← hφ'_one]
          exact hφ'_mono zero_lt_one (lt_trans zero_lt_one ht) ht.le)
    have hφ_one : φ 1 = 0 := by simp [φ]
    have hφ_nonneg : 0 ≤ φ x := by
      rcases le_total x 1 with hx1 | hx1
      · rw [← hφ_one]; exact hφ_anti ⟨hx_pos, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
      · rw [← hφ_one]; exact hφ_mono (by simp : (1 : ℝ) ∈ Set.Ici 1) hx1 hx1
    dsimp [φ] at hφ_nonneg
    linarith

/-- Pinsker's inequality restricted to a support `S : Finset (Fin m)` where `d₀ > 0`. -/
private lemma pinsker_sum_subset {m : ℕ} (S : Finset (Fin m)) {d d₀ : Fin m → ℝ}
    (hd : d ∈ probSimplex m) (hd₀_pos : ∀ i ∈ S, 0 < d₀ i)
    (hoff_d : ∀ i ∉ S, d i = 0) (hoff_d₀ : ∀ i ∉ S, d₀ i = 0)
    (hsum_d : ∑ i ∈ S, d i = 1) (hsum_d₀ : ∑ i ∈ S, d₀ i = 1) :
    (1 / 2 : ℝ) * l1Norm (d - d₀) ^ 2 ≤
      ∑ i ∈ S, (d i * Real.log (d i) - d₀ i * Real.log (d₀ i) -
        (Real.log (d₀ i) + 1) * (d i - d₀ i)) := by
  have h_pt : ∀ i ∈ S,
      3 * (d i - d₀ i) ^ 2 / (2 * (d i + 2 * d₀ i)) ≤
        d i * Real.log (d i) - d₀ i * Real.log (d₀ i) -
          (Real.log (d₀ i) + 1) * (d i - d₀ i) := by
    intro i hi
    have hb : 0 < d₀ i := hd₀_pos i hi
    have h_mul := mul_le_mul_of_nonneg_left
      (mul_log_sub_add_one_ge_rational (div_nonneg (hd.1 i) hb.le)) hb.le
    have h_lhs : d₀ i * (3 * (d i / d₀ i - 1) ^ 2 / (2 * (d i / d₀ i + 2))) =
        3 * (d i - d₀ i) ^ 2 / (2 * (d i + 2 * d₀ i)) := by
      field_simp [hb.ne']
    have h_rhs : d₀ i * ((d i / d₀ i) * Real.log (d i / d₀ i) - d i / d₀ i + 1) =
        d i * Real.log (d i) - d₀ i * Real.log (d₀ i) -
          (Real.log (d₀ i) + 1) * (d i - d₀ i) := by
      rcases eq_or_lt_of_le (hd.1 i) with ha0 | ha_pos
      · rw [← ha0]; simp; field_simp [hb.ne']; ring
      · rw [Real.log_div ha_pos.ne' hb.ne']; field_simp [hb.ne']; ring
    linarith
  have h_den_pos : ∀ i ∈ S, 0 < d i + 2 * d₀ i :=
    fun i hi ↦ by linarith [hd.1 i, hd₀_pos i hi]
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i ↦ Real.sqrt (d i + 2 * d₀ i))
    (fun i ↦ |d i - d₀ i| / Real.sqrt (d i + 2 * d₀ i))
  have h_prod : ∀ i ∈ S,
      Real.sqrt (d i + 2 * d₀ i) * (|d i - d₀ i| / Real.sqrt (d i + 2 * d₀ i)) =
        |d i - d₀ i| :=
    fun i hi ↦ mul_div_cancel₀ _ (Real.sqrt_pos.mpr (h_den_pos i hi)).ne'
  rw [Finset.sum_congr rfl h_prod] at h_cs
  have h_f2 : ∑ i ∈ S, Real.sqrt (d i + 2 * d₀ i) ^ 2 = 3 := by
    have hsq : ∀ i ∈ S, Real.sqrt (d i + 2 * d₀ i) ^ 2 = d i + 2 * d₀ i :=
      fun i hi ↦ Real.sq_sqrt (h_den_pos i hi).le
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d, hsum_d₀]
    norm_num
  have h_g2 : ∑ i ∈ S, (|d i - d₀ i| / Real.sqrt (d i + 2 * d₀ i)) ^ 2 =
      ∑ i ∈ S, (d i - d₀ i) ^ 2 / (d i + 2 * d₀ i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (h_den_pos i hi).le]
  rw [h_f2, h_g2] at h_cs
  have h_sum_l1 : ∑ i ∈ S, |d i - d₀ i| = l1Norm (d - d₀) := by
    simp only [l1Norm, Pi.sub_apply]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    simp [hoff_d i hi, hoff_d₀ i hi]
  have h_sum_pt := Finset.sum_le_sum h_pt
  have h_lhs_eq : ∑ i ∈ S, 3 * (d i - d₀ i) ^ 2 / (2 * (d i + 2 * d₀ i)) =
      (1 / 2 : ℝ) * (3 * ∑ i ∈ S, (d i - d₀ i) ^ 2 / (d i + 2 * d₀ i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    field_simp [(h_den_pos i hi).ne']
  rw [h_sum_l1] at h_cs
  linarith

/-- Pinsker's inequality for `uniformRelEntropy` at an interior point `d' > 0` of the simplex:
`Δ(d) - Δ(d') - ∑ i, (log (d' i) + 1) * (d i - d' i) ≥ (1 / 2) * ‖d - d'‖₁^2`. -/
theorem uniformRelEntropy_bregman_ge_half_l1Norm_sq {m : ℕ} {d d' : Fin m → ℝ}
    (hd : d ∈ probSimplex m) (hd' : d' ∈ probSimplex m)
    (hd'_pos : ∀ i, 0 < d' i) :
    (1 / 2 : ℝ) * l1Norm (d - d') ^ 2 ≤
      uniformRelEntropy d - uniformRelEntropy d' -
        ∑ i, (Real.log (d' i) + 1) * (d i - d' i) := by
  have h := pinsker_sum_subset Finset.univ hd (fun i _ ↦ hd'_pos i)
    (fun _ hi ↦ (hi (Finset.mem_univ _)).elim) (fun _ hi ↦ (hi (Finset.mem_univ _)).elim)
    hd.2 hd'.2
  have h_rhs_eq : ∑ i : Fin m, (d i * Real.log (d i) - d' i * Real.log (d' i) -
        (Real.log (d' i) + 1) * (d i - d' i)) =
      uniformRelEntropy d - uniformRelEntropy d' -
        ∑ i, (Real.log (d' i) + 1) * (d i - d' i) := by
    simp only [uniformRelEntropy, Finset.sum_sub_distrib]
    ring
  linarith

/-- `1`-strong convexity of `uniformRelEntropy` with respect to `l1Norm` on the entire
probability simplex `probSimplex m` (including boundary points). -/
theorem uniformRelEntropy_strong_convex_l1 {m : ℕ} {d₁ d₂ : Fin m → ℝ}
    (hd₁ : d₁ ∈ probSimplex m) (hd₂ : d₂ ∈ probSimplex m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    uniformRelEntropy (a • d₁ + b • d₂) + (a * b / 2) * l1Norm (d₁ - d₂) ^ 2 ≤
      a * uniformRelEntropy d₁ + b * uniformRelEntropy d₂ := by
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add] at hab; subst hab; simp
  by_cases hb0 : b = 0
  · subst hb0; rw [add_zero] at hab; subst hab; simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let d₀ : Fin m → ℝ := a • d₁ + b • d₂
  have hd₀ : d₀ ∈ probSimplex m := convex_probSimplex m hd₁ hd₂ ha hb hab
  let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < d₀ i)
  have h_off : ∀ i ∉ S, d₁ i = 0 ∧ d₂ i = 0 ∧ d₀ i = 0 := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have hd0_eq : d₀ i = 0 := le_antisymm hi (hd₀.1 i)
    have h_sum0 : a * d₁ i + b * d₂ i = 0 := hd0_eq
    have h1_nonneg : 0 ≤ a * d₁ i := mul_nonneg ha (hd₁.1 i)
    have h2_nonneg : 0 ≤ b * d₂ i := mul_nonneg hb (hd₂.1 i)
    exact ⟨(mul_eq_zero.mp (by linarith)).resolve_left ha_pos.ne',
      (mul_eq_zero.mp (by linarith)).resolve_left hb_pos.ne', hd0_eq⟩
  have h_sum_S_d₁ : ∑ i ∈ S, d₁ i = 1 :=
    hd₁.2 ▸ Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ (h_off i hi).1
  have h_sum_S_d₂ : ∑ i ∈ S, d₂ i = 1 :=
    hd₂.2 ▸ Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ (h_off i hi).2.1
  have h_sum_S_d₀ : ∑ i ∈ S, d₀ i = 1 :=
    hd₀.2 ▸ Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ (h_off i hi).2.2
  have hd₀_pos : ∀ i ∈ S, 0 < d₀ i :=
    fun i hi ↦ (Finset.mem_filter.mp hi).2
  have h1 := mul_le_mul_of_nonneg_left
    (pinsker_sum_subset S hd₁ hd₀_pos (fun i hi ↦ (h_off i hi).1) (fun i hi ↦ (h_off i hi).2.2)
      h_sum_S_d₁ h_sum_S_d₀) ha
  have h2 := mul_le_mul_of_nonneg_left
    (pinsker_sum_subset S hd₂ hd₀_pos (fun i hi ↦ (h_off i hi).2.1) (fun i hi ↦ (h_off i hi).2.2)
      h_sum_S_d₂ h_sum_S_d₀) hb
  have h_lin_cancel :
      a * ∑ i ∈ S, (Real.log (d₀ i) + 1) * (d₁ i - d₀ i) +
      b * ∑ i ∈ S, (Real.log (d₀ i) + 1) * (d₂ i - d₀ i) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcomb : a * d₁ i + b * d₂ i = d₀ i := rfl
    calc a * ((Real.log (d₀ i) + 1) * (d₁ i - d₀ i)) +
          b * ((Real.log (d₀ i) + 1) * (d₂ i - d₀ i))
        = (Real.log (d₀ i) + 1) * ((a * d₁ i + b * d₂ i) - (a + b) * d₀ i) := by ring
      _ = 0 := by rw [hcomb, hab, one_mul, sub_self, mul_zero]
  have h_ent_S : ∀ (d : Fin m → ℝ), (∀ i ∉ S, d i = 0) →
      ∑ i ∈ S, d i * Real.log (d i) = uniformRelEntropy d - Real.log m := by
    intro d hoff_d
    have hfull : ∑ i ∈ S, d i * Real.log (d i) = ∑ i : Fin m, d i * Real.log (d i) :=
      Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [hoff_d i hi]
    rw [hfull, uniformRelEntropy]
    ring
  have h_rhs_comb :
      a * ∑ i ∈ S, (d₁ i * Real.log (d₁ i) - d₀ i * Real.log (d₀ i) -
        (Real.log (d₀ i) + 1) * (d₁ i - d₀ i)) +
      b * ∑ i ∈ S, (d₂ i * Real.log (d₂ i) - d₀ i * Real.log (d₀ i) -
        (Real.log (d₀ i) + 1) * (d₂ i - d₀ i)) =
      a * uniformRelEntropy d₁ + b * uniformRelEntropy d₂ - uniformRelEntropy d₀ := by
    simp only [Finset.sum_sub_distrib]
    rw [h_ent_S d₁ (fun i hi ↦ (h_off i hi).1),
        h_ent_S d₂ (fun i hi ↦ (h_off i hi).2.1),
        h_ent_S d₀ (fun i hi ↦ (h_off i hi).2.2)]
    calc a * (uniformRelEntropy d₁ - Real.log m - (uniformRelEntropy d₀ - Real.log m) -
            ∑ i ∈ S, (Real.log (d₀ i) + 1) * (d₁ i - d₀ i)) +
          b * (uniformRelEntropy d₂ - Real.log m - (uniformRelEntropy d₀ - Real.log m) -
            ∑ i ∈ S, (Real.log (d₀ i) + 1) * (d₂ i - d₀ i))
        = a * uniformRelEntropy d₁ + b * uniformRelEntropy d₂ -
            (a + b) * uniformRelEntropy d₀ -
            (a * ∑ i ∈ S, (Real.log (d₀ i) + 1) * (d₁ i - d₀ i) +
             b * ∑ i ∈ S, (Real.log (d₀ i) + 1) * (d₂ i - d₀ i)) := by ring
      _ = a * uniformRelEntropy d₁ + b * uniformRelEntropy d₂ - uniformRelEntropy d₀ := by
          rw [hab, one_mul, h_lin_cancel, sub_zero]
  have h_l1_rel : l1Norm (d₁ - d₀) = b * l1Norm (d₁ - d₂) ∧
      l1Norm (d₂ - d₀) = a * l1Norm (d₁ - d₂) := by
    refine ⟨?_, ?_⟩
    · simp only [l1Norm, Pi.sub_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_eq : d₁ i - d₀ i = b * (d₁ i - d₂ i) := by
        have hcomb : d₀ i = a * d₁ i + b * d₂ i := rfl
        rw [hcomb]
        calc d₁ i - (a * d₁ i + b * d₂ i) = (a + b) * d₁ i - (a * d₁ i + b * d₂ i) := by
              rw [hab, one_mul]
          _ = b * (d₁ i - d₂ i) := by ring
      rw [hi_eq, abs_mul, abs_of_nonneg hb]
    · simp only [l1Norm, Pi.sub_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_eq : d₂ i - d₀ i = -(a * (d₁ i - d₂ i)) := by
        have hcomb : d₀ i = a * d₁ i + b * d₂ i := rfl
        rw [hcomb]
        calc d₂ i - (a * d₁ i + b * d₂ i) = (a + b) * d₂ i - (a * d₁ i + b * d₂ i) := by
              rw [hab, one_mul]
          _ = -(a * (d₁ i - d₂ i)) := by ring
      rw [hi_eq, abs_neg, abs_mul, abs_of_nonneg ha]
  have h_quad :
      a * ((1 / 2 : ℝ) * l1Norm (d₁ - d₀) ^ 2) +
      b * ((1 / 2 : ℝ) * l1Norm (d₂ - d₀) ^ 2) =
      (a * b / 2) * l1Norm (d₁ - d₂) ^ 2 := by
    rw [h_l1_rel.1, h_l1_rel.2]
    calc a * ((1 / 2 : ℝ) * (b * l1Norm (d₁ - d₂)) ^ 2) +
          b * ((1 / 2 : ℝ) * (a * l1Norm (d₁ - d₂)) ^ 2)
        = (a * b / 2) * (a + b) * l1Norm (d₁ - d₂) ^ 2 := by ring
      _ = (a * b / 2) * l1Norm (d₁ - d₂) ^ 2 := by rw [hab, mul_one]
  dsimp only [d₀] at h_rhs_comb h1 h2
  linarith

/-- For `η > 0`, `(1 / η) * Δ` is `(1 / η)`-strongly convex over `cappedSimplex m ν` with
respect to `l1Norm` in the canonical sense of `TauCeti.IsStronglyConvexWrt`. -/
theorem scaled_uniformRelEntropy_isStronglyConvexWrt_l1 (m : ℕ) (ν : ℝ) {η : ℝ} (hη : 0 < η) :
    TauCeti.IsStronglyConvexWrt (cappedSimplex m ν) l1Norm (1 / η)
      (fun d ↦ (1 / η) * uniformRelEntropy d) := by
  refine ⟨convex_cappedSimplex m ν, fun d₁ hd₁ d₂ hd₂ a b ha hb hab ↦ ?_⟩
  have h1 := uniformRelEntropy_strong_convex_l1
    (cappedSimplex_subset_probSimplex m ν hd₁)
    (cappedSimplex_subset_probSimplex m ν hd₂) ha hb hab
  have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hη.le)
  have h_lhs : (1 / η) * (uniformRelEntropy (a • d₁ + b • d₂) +
      (a * b / 2) * l1Norm (d₁ - d₂) ^ 2) =
      (1 / η) * uniformRelEntropy (a • d₁ + b • d₂) +
        a * b * ((1 / η) / 2 * l1Norm (d₁ - d₂) ^ 2) := by ring
  have h_rhs : (1 / η) * (a * uniformRelEntropy d₁ + b * uniformRelEntropy d₂) =
      a * ((1 / η) * uniformRelEntropy d₁) + b * ((1 / η) * uniformRelEntropy d₂) := by ring
  linarith

/-! ### Shared Fenchel conjugate, simplex objectives, and Fréchet smoothness / strong convexity -/

/-- The standard Euclidean dot-product bilinear map on `Fin m → ℝ`. -/
@[expose] def dotBilinear (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dotProduct
    (fun x₁ x₂ y ↦ add_dotProduct x₁ x₂ y)
    (fun c x y ↦ smul_dotProduct c x y)
    (fun x y₁ y₂ ↦ dotProduct_add x y₁ y₂)
    (fun c x y ↦ dotProduct_smul c x y)

@[simp]
theorem dotBilinear_apply (m : ℕ) (x y : Fin m → ℝ) :
    dotBilinear m x y = x ⬝ᵥ y :=
  rfl

/-- The continuous linear functional `x ↦ x ⬝ᵥ w` on `Fin n → ℝ` induced by `w : Fin n → ℝ`. -/
@[expose] noncomputable def dotDual {n : ℕ} (w : Fin n → ℝ) : StrongDual ℝ (Fin n → ℝ) :=
  ((dotBilinear n).flip w).toContinuousLinearMap

@[simp]
theorem dotDual_apply {n : ℕ} (w x : Fin n → ℝ) : dotDual w x = x ⬝ᵥ w := rfl

/-- Every continuous linear functional `yStar : StrongDual ℝ (Fin n → ℝ)` is represented by
`dotDual (fun j ↦ yStar (stdBasis n j))`. -/
theorem eq_dotDual_of_strongDual {n : ℕ} (yStar : StrongDual ℝ (Fin n → ℝ)) :
    yStar = dotDual (fun j ↦ yStar (stdBasis n j)) := by
  ext x
  conv_lhs => rw [← sum_smul_stdBasis_eq x]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotDual_apply, dotProduct]

/-- **Definition 3 (`preliminary.tex:60-67`)**: the Fenchel conjugate
`f⋆(θ) = sup_{d ∈ ℝ^m} (d ⬝ᵥ θ - f(d))` defined via `TauCeti.fenchelConjugate`. -/
@[expose] noncomputable def fenchelConj {m : ℕ} (f : (Fin m → ℝ) → EReal)
    (θ : Fin m → ℝ) : EReal :=
  TauCeti.fenchelConjugate (dotBilinear m) f θ

theorem fenchelConj_def {m : ℕ} (f : (Fin m → ℝ) → EReal) (θ : Fin m → ℝ) :
    fenchelConj f θ = TauCeti.fenchelConjugate (dotBilinear m) f θ :=
  rfl

@[simp]
theorem fenchelConj_apply {m : ℕ} (f : (Fin m → ℝ) → EReal) (θ : Fin m → ℝ) :
    fenchelConj f θ = ⨆ d : Fin m → ℝ, (((d ⬝ᵥ θ : ℝ) : EReal) - f d) :=
  TauCeti.fenchelConjugate_apply (dotBilinear m) f θ

/-- Indicator function `f(d) = 0` if `d ∈ 𝒫^m_ν` else `+∞` (`preliminary.tex:152-156`). -/
@[expose] noncomputable def indicatorCappedSimplex (m : ℕ) (ν : ℝ) (d : Fin m → ℝ) : EReal :=
  by classical exact if d ∈ cappedSimplex m ν then (0 : EReal) else ⊤

theorem indicatorCappedSimplex_def (m : ℕ) (ν : ℝ) (d : Fin m → ℝ) :
    indicatorCappedSimplex m ν d =
      by classical exact if d ∈ cappedSimplex m ν then (0 : EReal) else ⊤ :=
  rfl

/-- Regularized indicator `f̃(d) = f(d) + (1 / η) Δ(d)` (`contribution.tex:21`,
`appendix/technical_lemma.tex:125`). -/
@[expose] noncomputable def regularizedSimplexObj (m : ℕ) (ν η : ℝ) (d : Fin m → ℝ) : EReal :=
  by classical exact
    if d ∈ cappedSimplex m ν then (((1 / η) * uniformRelEntropy d : ℝ) : EReal) else ⊤

theorem regularizedSimplexObj_def (m : ℕ) (ν η : ℝ) (d : Fin m → ℝ) :
    regularizedSimplexObj m ν η d =
      by classical exact
        if d ∈ cappedSimplex m ν then (((1 / η) * uniformRelEntropy d : ℝ) : EReal) else ⊤ :=
  rfl

/-- **Definition 1 (`preliminary.tex:30-42`)**: `f : (Fin m → ℝ) → ℝ` is `η`-smooth over a
convex set `C` with respect to a norm `N` and gradient map `grad` if `C` is convex,
`HasFDerivAt f (dotDual (grad x)) x` on `C`, and
`∀ x ∈ C, ∀ y ∈ C, f y ≤ f x + (y - x) ⬝ᵥ grad x + (η / 2) * N (y - x) ^ 2`. -/
@[expose] def IsSmoothWithGradOn {m : ℕ} (C : Set (Fin m → ℝ)) (η : ℝ)
    (N : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → ℝ)
    (grad : (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  Convex ℝ C ∧
    (∀ x ∈ C, HasFDerivAt f (dotDual (grad x)) x) ∧
    ∀ x ∈ C, ∀ y ∈ C,
      f y ≤ f x + (y - x) ⬝ᵥ grad x + (η / 2) * N (y - x) ^ 2

theorem isSmoothWithGradOn_def {m : ℕ} (C : Set (Fin m → ℝ)) (η : ℝ)
    (N : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → ℝ)
    (grad : (Fin m → ℝ) → (Fin m → ℝ)) :
    IsSmoothWithGradOn C η N f grad ↔
      Convex ℝ C ∧
        (∀ x ∈ C, HasFDerivAt f (dotDual (grad x)) x) ∧
        ∀ x ∈ C, ∀ y ∈ C,
          f y ≤ f x + (y - x) ⬝ᵥ grad x + (η / 2) * N (y - x) ^ 2 :=
  Iff.rfl

/-- **Definition 2 (`preliminary.tex:45-57`)**: `f : (Fin m → ℝ) → ℝ` is `η`-strongly convex over
a convex set `C` with respect to a norm `N` and gradient map `grad` if `C` is convex,
`HasFDerivAt f (dotDual (grad x)) x` on `C`, and
`∀ x ∈ C, ∀ y ∈ C, f x + (y - x) ⬝ᵥ grad x + (η / 2) * N (y - x) ^ 2 ≤ f y`. -/
@[expose] def IsStronglyConvexWithGradOn {m : ℕ} (C : Set (Fin m → ℝ)) (η : ℝ)
    (N : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → ℝ)
    (grad : (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  Convex ℝ C ∧
    (∀ x ∈ C, HasFDerivAt f (dotDual (grad x)) x) ∧
    ∀ x ∈ C, ∀ y ∈ C,
      f x + (y - x) ⬝ᵥ grad x + (η / 2) * N (y - x) ^ 2 ≤ f y

theorem isStronglyConvexWithGradOn_def {m : ℕ} (C : Set (Fin m → ℝ)) (η : ℝ)
    (N : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → ℝ)
    (grad : (Fin m → ℝ) → (Fin m → ℝ)) :
    IsStronglyConvexWithGradOn C η N f grad ↔
      Convex ℝ C ∧
        (∀ x ∈ C, HasFDerivAt f (dotDual (grad x)) x) ∧
        ∀ x ∈ C, ∀ y ∈ C,
          f x + (y - x) ⬝ᵥ grad x + (η / 2) * N (y - x) ^ 2 ≤ f y :=
  Iff.rfl

/-! ### Binary classification payoff matrix and combined classifier (`preliminary.tex:5-13, 174,
  200-202`) -/

/-- The `m × n` payoff matrix `A_{i, j} = y_i h_j(x_i)` induced by training examples
`S = ((x_i, y_i))_{i=1}^m` and base hypotheses `h_1, ..., h_n : X → ℝ`
(`preliminary.tex:12-13`, `contribution.tex:132`). -/
@[expose] def payoffMatrix {X : Type*} {m n : ℕ} (S : Fin m → X × ℝ) (h : Fin n → X → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (S i).2 * h j (S i).1

theorem payoffMatrix_apply {X : Type*} {m n : ℕ} (S : Fin m → X × ℝ) (h : Fin n → X → ℝ)
    (i : Fin m) (j : Fin n) :
    payoffMatrix S h i j = (S i).2 * h j (S i).1 :=
  rfl

/-- If `y_i ∈ {-1, 1}` and `h_j(x_i) ∈ [-1, 1]`, then `|A_{i, j}| ≤ 1`. -/
theorem payoffMatrix_abs_le_one {X : Type*} {m n : ℕ} {S : Fin m → X × ℝ}
    {h : Fin n → X → ℝ} (hy : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1)
    (hh : ∀ j x, |h j x| ≤ 1) (i : Fin m) (j : Fin n) :
    |payoffMatrix S h i j| ≤ 1 := by
  rw [payoffMatrix_apply, abs_mul]
  have hy_abs : |(S i).2| = 1 := by
    rcases hy i with h1 | h1 <;> simp [h1]
  rw [hy_abs, one_mul]
  exact hh j (S i).1

/-- Combined classifier `H_w(x) = ∑ j, w_j h_j(x)` (`preliminary.tex:174, 193`,
`contribution.tex:200`). -/
@[expose] def combinedClassifier {X : Type*} {n : ℕ} (w : Fin n → ℝ) (h : Fin n → X → ℝ)
    (x : X) : ℝ :=
  ∑ j, w j * h j x

theorem combinedClassifier_apply {X : Type*} {n : ℕ} (w : Fin n → ℝ) (h : Fin n → X → ℝ)
    (x : X) :
    combinedClassifier w h x = ∑ j, w j * h j x :=
  rfl

/-- Margin identity `dᵀ A w = ∑ i, d_i y_i H_w(x_i)` (`preliminary.tex:200-202`). -/
theorem dotProduct_payoffMatrix_mulVec_eq {X : Type*} {m n : ℕ} (S : Fin m → X × ℝ)
    (h : Fin n → X → ℝ) (d : Fin m → ℝ) (w : Fin n → ℝ) :
    d ⬝ᵥ (payoffMatrix S h).mulVec w =
      ∑ i, d i * (S i).2 * combinedClassifier w h (S i).1 := by
  simp only [dotProduct, Matrix.mulVec, payoffMatrix_apply, combinedClassifier_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Papers.arxiv_2209_10831

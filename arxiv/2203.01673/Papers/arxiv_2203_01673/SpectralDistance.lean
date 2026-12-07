module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charo I. del Genio, Sergio Faci-Lázaro,
   Jesús Gómez-Gardeñes, Stefano Boccaletti, "Mean-field nature of synchronization stability in
   networks with multiple interaction layers", arXiv:2203.01673 (v2),
   https://arxiv.org/abs/2203.01673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Overlap Matrices and Dynamical Distance Between Network Layers

Formalizes the spectral overlap matrices $\boldsymbol\Xi^{(\alpha,\beta)}$ and
$\boldsymbol\Gamma^{(\alpha)}$, their orthogonality and first-mode decoupling, the dynamical
distance $\ell_{\alpha,\beta}$ (`\eqref{dyndist}`), its sharp bounds $0 \le \ell_{\alpha,\beta}
\le N - 1$, the normalized dynamical distance $\tilde{\ell}_{\alpha,\beta} \in [0, 1]$, and the
reference-layer coupling ratio bound of del Genio et al. (`arXiv:2203.01673v2`).

## Main declarations

- `spectralOverlap` & `refSpectralOverlap`: $\boldsymbol\Xi^{(\alpha,\beta)} =
  {\mathbf V^{(\alpha)}}^{\mathrm T} \mathbf V^{(\beta)}$ and $\boldsymbol\Gamma^{(\alpha)} =
  \boldsymbol\Xi^{(\alpha, 0)}$.
- `spectralOverlap_mem_orthogonalGroup`: Orthogonality of $\boldsymbol\Xi^{(\alpha,\beta)}$.
- `spectralOverlap_zero_zero`, `spectralOverlap_zero_right`, `spectralOverlap_left_zero`:
  First-row and first-column decoupling $\Gamma^{(\alpha)}_{0,0} = 1$,
  $\Gamma^{(\alpha)}_{0,k} = \Gamma^{(\alpha)}_{k,0} = 0$ ($k \neq 0$).
- `dynamicalDistanceFunc` & `dynamicalDistance`: Dynamical distance $\ell_{\alpha,\beta}$
  (`\eqref{dyndist}`).
- `dynamicalDistance_le_sub_one` & `normalizedDynamicalDistance_mem_Icc`: Sharp bounds
  $0 \le \ell_{\alpha,\beta} \le N - 1$ and $\tilde{\ell}_{\alpha,\beta} \in [0, 1]$.

## Source correspondence

- `QIsynch.tex`, Results ("Mean-field theory", lines 188–219, Eq.
  `\eqref{dyndist}`) and Results ("Numerical validation", lines 403–430).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_01673

open Matrix Finset

public section

/-- Spectral overlap matrix $\boldsymbol\Xi^{(\alpha,\beta)} =
{\mathbf V^{(\alpha)}}^{\mathrm T} \mathbf V^{(\beta)}$ between two layers' eigenvector matrices. -/
@[expose] def spectralOverlap {N : ℕ} (Vα Vβ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Vαᵀ * Vβ

lemma spectralOverlap_def {N : ℕ} (Vα Vβ : Matrix (Fin N) (Fin N) ℝ) :
    spectralOverlap Vα Vβ = Vαᵀ * Vβ :=
  rfl

@[simp]
lemma spectralOverlap_apply {N : ℕ} (Vα Vβ : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    spectralOverlap Vα Vβ i j = ∑ k : Fin N, Vα k i * Vβ k j := by
  simp [spectralOverlap, Matrix.mul_apply]

/-- Spectral overlap matrix $\boldsymbol\Gamma^{(\alpha)} = \boldsymbol\Xi^{(\alpha, 0)}$
relative to the reference layer `0`. -/
@[expose] def refSpectralOverlap {N : ℕ} (Vα V₀ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  spectralOverlap Vα V₀

lemma refSpectralOverlap_def {N : ℕ} (Vα V₀ : Matrix (Fin N) (Fin N) ℝ) :
    refSpectralOverlap Vα V₀ = spectralOverlap Vα V₀ :=
  rfl

/-- Product of two orthogonal eigenvector matrices' spectral overlap is orthogonal. -/
theorem spectralOverlap_mem_orthogonalGroup {N : ℕ} {Vα Vβ : Matrix (Fin N) (Fin N) ℝ}
    (hVα : Vα ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hVβ : Vβ ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    spectralOverlap Vα Vβ ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hVα
  rw [Matrix.mem_orthogonalGroup_iff] at hVβ ⊢
  simp only [spectralOverlap, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (Vαᵀ * Vβ) * (Vβᵀ * Vα) = Vαᵀ * ((Vβ * Vβᵀ) * Vα) := by simp [Matrix.mul_assoc]
    _ = Vαᵀ * (1 * Vα) := by rw [hVβ]
    _ = 1 := by rw [Matrix.one_mul, hVα]

/-- Factorization $\boldsymbol\Xi^{(\alpha,\beta)} =
\boldsymbol\Gamma^{(\alpha)} {\boldsymbol\Gamma^{(\beta)}}^{\mathrm T}$ via the reference layer
`0`. -/
theorem spectralOverlap_eq_ref_mul_transpose {N : ℕ}
    (Vα Vβ V₀ : Matrix (Fin N) (Fin N) ℝ)
    (hV₀ : V₀ ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    spectralOverlap Vα Vβ = refSpectralOverlap Vα V₀ * (refSpectralOverlap Vβ V₀)ᵀ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hV₀
  simp only [spectralOverlap, refSpectralOverlap, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    Vαᵀ * Vβ = Vαᵀ * (1 * Vβ) := by rw [Matrix.one_mul]
    _ = Vαᵀ * ((V₀ * V₀ᵀ) * Vβ) := by rw [hV₀]
    _ = (Vαᵀ * V₀) * (V₀ᵀ * Vβ) := by simp [Matrix.mul_assoc]

/-- Eigenvector basis transformation $\mathbf V^{(\alpha)} =
\mathbf V^{(0)} {\boldsymbol\Gamma^{(\alpha)}}^{\mathrm T}$. -/
theorem eigenvectorMatrix_eq_ref_mul_transpose {N : ℕ}
    (Vα V₀ : Matrix (Fin N) (Fin N) ℝ)
    (hV₀ : V₀ ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    Vα = V₀ * (refSpectralOverlap Vα V₀)ᵀ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hV₀
  simp only [refSpectralOverlap, spectralOverlap, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, hV₀, Matrix.one_mul]

/-- When the first Laplacian eigenvector of both layers is $N^{-1/2} (1, \dotsc, 1)^{\mathrm T}$,
the $(0, 0)$ entry of $\boldsymbol\Xi^{(\alpha,\beta)}$ equals $1$. -/
theorem spectralOverlap_zero_zero {N : ℕ} (hN : 0 < N) {Vα Vβ : Matrix (Fin N) (Fin N) ℝ}
    (hVα : Vα ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hcolα : ∀ i : Fin N, Vα i ⟨0, hN⟩ = 1 / Real.sqrt N)
    (hcolβ : ∀ i : Fin N, Vβ i ⟨0, hN⟩ = 1 / Real.sqrt N) :
    spectralOverlap Vα Vβ ⟨0, hN⟩ ⟨0, hN⟩ = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hVα
  have h := congrFun (congrFun hVα ⟨0, hN⟩) ⟨0, hN⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at h
  simp only [spectralOverlap_apply]
  convert h using 2 with k
  rw [hcolα k, hcolβ k]

/-- Off-diagonal entries in the first row of $\boldsymbol\Xi^{(\alpha,\beta)}$ vanish:
$\Xi^{(\alpha,\beta)}_{0, k} = 0$ for $k \neq 0$. -/
theorem spectralOverlap_zero_right {N : ℕ} (hN : 0 < N) {Vα Vβ : Matrix (Fin N) (Fin N) ℝ}
    (hVβ : Vβ ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hcolα : ∀ i : Fin N, Vα i ⟨0, hN⟩ = 1 / Real.sqrt N)
    (hcolβ : ∀ i : Fin N, Vβ i ⟨0, hN⟩ = 1 / Real.sqrt N)
    {k : Fin N} (hk : k ≠ ⟨0, hN⟩) :
    spectralOverlap Vα Vβ ⟨0, hN⟩ k = 0 := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hVβ
  have h := congrFun (congrFun hVβ ⟨0, hN⟩) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hk.symm, ↓reduceIte] at h
  simp only [spectralOverlap_apply]
  convert h using 2 with i
  rw [hcolα i, hcolβ i]

/-- Off-diagonal entries in the first column of $\boldsymbol\Xi^{(\alpha,\beta)}$ vanish:
$\Xi^{(\alpha,\beta)}_{k, 0} = 0$ for $k \neq 0$. -/
theorem spectralOverlap_left_zero {N : ℕ} (hN : 0 < N) {Vα Vβ : Matrix (Fin N) (Fin N) ℝ}
    (hVα : Vα ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hcolα : ∀ i : Fin N, Vα i ⟨0, hN⟩ = 1 / Real.sqrt N)
    (hcolβ : ∀ i : Fin N, Vβ i ⟨0, hN⟩ = 1 / Real.sqrt N)
    {k : Fin N} (hk : k ≠ ⟨0, hN⟩) :
    spectralOverlap Vα Vβ k ⟨0, hN⟩ = 0 := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hVα
  have h := congrFun (congrFun hVα k) ⟨0, hN⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hk, ↓reduceIte] at h
  simp only [spectralOverlap_apply]
  convert h using 2 with i
  rw [hcolα i, hcolβ i]

/-- Dynamical distance functional (`\eqref{dyndist}`) applied to an $N \times N$ overlap matrix
$\boldsymbol\Xi$: $\sum_{i \neq 0} \left( \left(\sum_{j \neq 0} \Xi_{i,j}^2\right) -
\Xi_{i,i}^2 \right)$. -/
@[expose] def dynamicalDistanceFunc {N : ℕ} (Xi : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, if i.val ≠ 0 then (∑ j : Fin N, if j.val ≠ 0 then Xi i j ^ 2 else 0) - Xi i i ^ 2
    else 0

lemma dynamicalDistanceFunc_def {N : ℕ} (Xi : Matrix (Fin N) (Fin N) ℝ) :
    dynamicalDistanceFunc Xi =
      ∑ i : Fin N, if i.val ≠ 0 then (∑ j : Fin N, if j.val ≠ 0 then Xi i j ^ 2 else 0) - Xi i i ^ 2
        else 0 :=
  rfl

/-- Dynamical distance $\ell_{\alpha,\beta}$ between two network layers with Laplacian
eigenvector matrices $V^{(\alpha)}$ and $V^{(\beta)}$ (`\eqref{dyndist}`). -/
@[expose] def dynamicalDistance {N : ℕ} (Vα Vβ : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  dynamicalDistanceFunc (spectralOverlap Vα Vβ)

lemma dynamicalDistance_def {N : ℕ} (Vα Vβ : Matrix (Fin N) (Fin N) ℝ) :
    dynamicalDistance Vα Vβ = dynamicalDistanceFunc (spectralOverlap Vα Vβ) :=
  rfl

/-- Normalized dynamical distance $\tilde{\ell}_{\alpha,\beta} = \ell_{\alpha,\beta} / (N - 1)$
(`Results: Numerical validation`). -/
@[expose] noncomputable def normalizedDynamicalDistance {N : ℕ}
    (Vα Vβ : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  dynamicalDistance Vα Vβ / ((N : ℝ) - 1)

lemma normalizedDynamicalDistance_def {N : ℕ} (Vα Vβ : Matrix (Fin N) (Fin N) ℝ) :
    normalizedDynamicalDistance Vα Vβ = dynamicalDistance Vα Vβ / ((N : ℝ) - 1) :=
  rfl

/-- The dynamical distance functional equals the sum of squared transverse off-diagonal
entries $\sum_{i \neq 0, j \neq 0, i \neq j} \Xi_{i,j}^2$. -/
theorem dynamicalDistanceFunc_eq_sum_offDiag {N : ℕ} (Xi : Matrix (Fin N) (Fin N) ℝ) :
    dynamicalDistanceFunc Xi =
      ∑ i : Fin N, ∑ j : Fin N, if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j then Xi i j ^ 2 else 0 := by
  rw [dynamicalDistanceFunc_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val ≠ 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j.val ≠ 0 then Xi i j ^ 2 else 0)
      (Finset.mem_univ i)]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))]
    have hrest :
        (∑ j ∈ Finset.univ.erase i, if j.val ≠ 0 then Xi i j ^ 2 else 0) =
          ∑ j : Fin N, if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j then Xi i j ^ 2 else 0 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j then Xi i j ^ 2 else 0) (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hi, hij]
    linarith
  · simp [hi]

/-- The dynamical distance functional is always nonnegative. -/
theorem dynamicalDistanceFunc_nonneg {N : ℕ} (Xi : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ dynamicalDistanceFunc Xi := by
  rw [dynamicalDistanceFunc_eq_sum_offDiag]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The dynamical distance $\ell_{\alpha,\beta}$ between any two layers is nonnegative. -/
theorem dynamicalDistance_nonneg {N : ℕ} (Vα Vβ : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ dynamicalDistance Vα Vβ :=
  dynamicalDistanceFunc_nonneg _

/-- Any diagonal overlap matrix (such as commuting layers sharing an eigenbasis) has
vanishing dynamical distance. -/
theorem dynamicalDistanceFunc_eq_zero_of_isDiag {N : ℕ} {Xi : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : ∀ i j : Fin N, i ≠ j → Xi i j = 0) :
    dynamicalDistanceFunc Xi = 0 := by
  rw [dynamicalDistanceFunc_eq_sum_offDiag]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with h
  · rw [hdiag i j h.2.2]
    ring
  · rfl

/-- The dynamical distance from any layer to itself vanishes: $\ell_{\alpha,\alpha} = 0$. -/
theorem dynamicalDistance_self_eq_zero {N : ℕ} {Vα : Matrix (Fin N) (Fin N) ℝ}
    (hVα : Vα ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    dynamicalDistance Vα Vα = 0 := by
  refine dynamicalDistanceFunc_eq_zero_of_isDiag fun i j hij ↦ ?_
  rw [Matrix.mem_orthogonalGroup_iff'] at hVα
  have h := congrFun (congrFun hVα i) j
  simpa [spectralOverlap, Matrix.mul_apply, Matrix.one_apply, hij] using h

/-- Symmetry of dynamical distance: $\ell_{\alpha,\beta} = \ell_{\beta,\alpha}$. -/
theorem dynamicalDistance_symm {N : ℕ} (Vα Vβ : Matrix (Fin N) (Fin N) ℝ) :
    dynamicalDistance Vα Vβ = dynamicalDistance Vβ Vα := by
  simp only [dynamicalDistance, dynamicalDistanceFunc_eq_sum_offDiag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j
  · have h' : j.val ≠ 0 ∧ i.val ≠ 0 ∧ j ≠ i := ⟨h.2.1, h.1, h.2.2.symm⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h)),
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h')),
      spectralOverlap_apply, spectralOverlap_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm (Vα k i) (Vβ k j)
  · have h' : ¬ (j.val ≠ 0 ∧ i.val ≠ 0 ∧ j ≠ i) := fun hc ↦ h ⟨hc.2.1, hc.1, hc.2.2.symm⟩
    rw [ite_eq_right_iff.mpr (fun hy ↦ False.elim (h hy)),
      ite_eq_right_iff.mpr (fun hy ↦ False.elim (h' hy))]

/-- Upper bound $\ell_{\alpha,\beta} \le N - 1$ for orthogonal eigenvector matrices sharing
the normalized uniform first eigenvector $N^{-1/2} (1, \dotsc, 1)^{\mathrm T}$. -/
theorem dynamicalDistance_le_sub_one {N : ℕ} (hN : 0 < N) {Vα Vβ : Matrix (Fin N) (Fin N) ℝ}
    (hVα : Vα ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hVβ : Vβ ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hcolα : ∀ i : Fin N, Vα i ⟨0, hN⟩ = 1 / Real.sqrt N)
    (hcolβ : ∀ i : Fin N, Vβ i ⟨0, hN⟩ = 1 / Real.sqrt N) :
    dynamicalDistance Vα Vβ ≤ (N : ℝ) - 1 := by
  have horthXi : spectralOverlap Vα Vβ ∈ Matrix.orthogonalGroup (Fin N) ℝ :=
    spectralOverlap_mem_orthogonalGroup hVα hVβ
  rw [Matrix.mem_orthogonalGroup_iff] at horthXi
  have hrow_norm : ∀ i : Fin N, i.val ≠ 0 →
      (∑ j : Fin N, if j.val ≠ 0 then spectralOverlap Vα Vβ i j ^ 2 else 0) = 1 := by
    intro i hi
    have hi_ne : i ≠ ⟨0, hN⟩ := fun h ↦ hi (congrArg Fin.val h)
    have h0 : spectralOverlap Vα Vβ i ⟨0, hN⟩ = 0 :=
      spectralOverlap_left_zero hN hVα hcolα hcolβ hi_ne
    have h1 : ∑ j : Fin N, spectralOverlap Vα Vβ i j ^ 2 = 1 := by
      have h := congrFun (congrFun horthXi i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at h
      simpa [sq] using h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hN⟩)] at h1 ⊢
    simp only [↓reduceIte, h0, ne_eq, not_true_eq_false, zero_pow (by decide : 2 ≠ 0),
      zero_add] at h1 ⊢
    have hrest :
        (∑ j ∈ Finset.univ.erase ⟨0, hN⟩, if j.val ≠ 0 then spectralOverlap Vα Vβ i j ^ 2 else 0) =
          ∑ j ∈ Finset.univ.erase ⟨0, hN⟩, spectralOverlap Vα Vβ i j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ ⟨0, hN⟩ := Finset.ne_of_mem_erase hj
      have hjv : j.val ≠ 0 := fun hv ↦ hj_ne (Fin.ext hv)
      simp [hjv]
    rw [hrest, h1]
  have hterm_le : ∀ i : Fin N,
      (if i.val ≠ 0 then
        (∑ j : Fin N, if j.val ≠ 0 then spectralOverlap Vα Vβ i j ^ 2 else 0) -
          spectralOverlap Vα Vβ i i ^ 2
      else 0) ≤ if i.val ≠ 0 then (1 : ℝ) else 0 := by
    intro i
    by_cases hi : i.val ≠ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi)), hrow_norm i hi]
      linarith [sq_nonneg (spectralOverlap Vα Vβ i i)]
    · simp [hi]
  rw [dynamicalDistance_def, dynamicalDistanceFunc_def]
  calc
    (∑ i : Fin N,
      if i.val ≠ 0 then
        (∑ j : Fin N, if j.val ≠ 0 then spectralOverlap Vα Vβ i j ^ 2 else 0) -
          spectralOverlap Vα Vβ i i ^ 2
      else 0)
      ≤ ∑ i : Fin N, if i.val ≠ 0 then (1 : ℝ) else 0 :=
        Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_le i
    _ = (N : ℝ) - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hN⟩)]
      simp only [↓reduceIte, ne_eq, not_true_eq_false, zero_add]
      have hrest :
          (∑ i ∈ (Finset.univ : Finset (Fin N)).erase ⟨0, hN⟩,
            if i.val ≠ 0 then (1 : ℝ) else 0) =
          ∑ _i ∈ (Finset.univ : Finset (Fin N)).erase ⟨0, hN⟩, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_ne : i ≠ ⟨0, hN⟩ := Finset.ne_of_mem_erase hi
        have hiv : i.val ≠ 0 := fun hv ↦ hi_ne (Fin.ext hv)
        simp [hiv]
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]

/-- For $N \ge 2$, the normalized dynamical distance $\tilde{\ell}_{\alpha,\beta} =
\ell_{\alpha,\beta} / (N - 1)$ lies in $[0, 1]$ (`Results: Numerical validation`). -/
theorem normalizedDynamicalDistance_mem_Icc {N : ℕ} (hN2 : 2 ≤ N)
    {Vα Vβ : Matrix (Fin N) (Fin N) ℝ}
    (hVα : Vα ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hVβ : Vβ ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hcolα : ∀ i : Fin N, Vα i ⟨0, by omega⟩ = 1 / Real.sqrt N)
    (hcolβ : ∀ i : Fin N, Vβ i ⟨0, by omega⟩ = 1 / Real.sqrt N) :
    normalizedDynamicalDistance Vα Vβ ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : 0 < N := by omega
  have hden : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN2
    linarith
  refine ⟨div_nonneg (dynamicalDistance_nonneg Vα Vβ) hden.le, ?_⟩
  rw [normalizedDynamicalDistance, div_le_one hden]
  exact dynamicalDistance_le_sub_one hN hVα hVβ hcolα hcolβ

/-- Choosing the layer with maximum coupling strength $\sigma_{\alpha_0}$ as the reference layer
guarantees that every layer coupling ratio $\sigma_\alpha / \sigma_{\alpha_0} \le 1$
(`Results: Numerical validation`). -/
theorem exists_max_coupling_ratio_le_one {M : ℕ} (σ : Fin (M + 1) → ℝ)
    (hpos : ∃ α : Fin (M + 1), 0 < σ α) :
    ∃ α₀ : Fin (M + 1), 0 < σ α₀ ∧ ∀ α : Fin (M + 1), σ α / σ α₀ ≤ 1 := by
  obtain ⟨α₀, _, hmax⟩ := Finset.exists_max_image Finset.univ σ Finset.univ_nonempty
  rcases hpos with ⟨α₁, hα₁⟩
  have hα₀ : 0 < σ α₀ := lt_of_lt_of_le hα₁ (hmax α₁ (Finset.mem_univ α₁))
  refine ⟨α₀, hα₀, fun α ↦ ?_⟩
  rw [div_le_one hα₀]
  exact hmax α (Finset.mem_univ α)

/-- If two symmetric Laplacians $L^{(\alpha)}$ and $L^{(\beta)}$ commute, $L^{(\alpha)}$ has
simple spectrum ($\lambda^{(\alpha)}_i \neq \lambda^{(\alpha)}_j$ for $i \neq j$), and the
corresponding eigenvalues of $L^{(\beta)}$ satisfy $\mu^{(\beta)}_i \neq \lambda^{(\beta)}_j$ for
$i \neq j$ (in particular, when $L^{(\alpha)} = L^{(\beta)}$ with simple spectrum), then
$\boldsymbol\Xi^{(\alpha,\beta)}$ is diagonal and $\ell_{\alpha,\beta} = 0$
(`QIsynch.tex:199-201`). -/
theorem dynamicalDistance_eq_zero_of_eq_of_injective {N : ℕ}
    {L : Matrix (Fin N) (Fin N) ℝ} {Vα Vβ : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ}
    (hL : L.IsSymm)
    (heigα : ∀ i r : Fin N, ∑ j : Fin N, L i j * Vα j r = lam r * Vα i r)
    (heigβ : ∀ i r : Fin N, ∑ j : Fin N, L i j * Vβ j r = lam r * Vβ i r)
    (hinj : Function.Injective lam) :
    dynamicalDistance Vα Vβ = 0 := by
  refine dynamicalDistanceFunc_eq_zero_of_isDiag fun i j hij ↦ ?_
  have hne : lam i ≠ lam j := fun h ↦ hij (hinj h)
  have hquad :
      lam i * spectralOverlap Vα Vβ i j = lam j * spectralOverlap Vα Vβ i j := by
    calc
      lam i * spectralOverlap Vα Vβ i j
        = ∑ k : Fin N, (lam i * Vα k i) * Vβ k j := by
            simp only [spectralOverlap_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin N, (∑ l : Fin N, L k l * Vα l i) * Vβ k j := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [heigα k i]
      _ = ∑ l : Fin N, Vα l i * ∑ k : Fin N, L l k * Vβ k j := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hsym : L k l = L l k := (congrFun (congrFun hL k) l).symm
            rw [hsym]
            ring
      _ = ∑ l : Fin N, Vα l i * (lam j * Vβ l j) := by
            refine Finset.sum_congr rfl fun l _ ↦ by rw [heigβ l j]
      _ = lam j * spectralOverlap Vα Vβ i j := by
            simp only [spectralOverlap_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hzero : (lam i - lam j) * spectralOverlap Vα Vβ i j = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- Sharpness of the upper bound $\ell_{\alpha,\beta} \le N - 1$ (`Results: Numerical validation`,
lines 403–405): for $N = 3$, there exist orthogonal eigenvector matrices sharing the first
column $3^{-1/2}(1, 1, 1)^{\mathrm T}$ whose dynamical distance attains $N - 1 = 2$. -/
theorem exists_dynamicalDistance_eq_sub_one_three :
    ∃ (Vα Vβ : Matrix (Fin 3) (Fin 3) ℝ),
      Vα ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      Vβ ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      (∀ i : Fin 3, Vα i 0 = 1 / Real.sqrt 3) ∧
      (∀ i : Fin 3, Vβ i 0 = 1 / Real.sqrt 3) ∧
      dynamicalDistance Vα Vβ = (3 : ℝ) - 1 := by
  let s3 : ℝ := Real.sqrt 3
  let s2 : ℝ := Real.sqrt 2
  let s6 : ℝ := Real.sqrt 6
  let Vα : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / s3 | 0, 1 => 1 / s2    | 0, 2 => 1 / s6
      | 1, 0 => 1 / s3 | 1, 1 => -(1 / s2) | 1, 2 => 1 / s6
      | 2, 0 => 1 / s3 | 2, 1 => 0         | 2, 2 => -(2 / s6)
  let Vβ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / s3 | 0, 1 => 1 / s6    | 0, 2 => 1 / s2
      | 1, 0 => 1 / s3 | 1, 1 => 1 / s6    | 1, 2 => -(1 / s2)
      | 2, 0 => 1 / s3 | 2, 1 => -(2 / s6) | 2, 2 => 0
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3_ne : s3 ≠ 0 := by positivity
  have hs2_ne : s2 ≠ 0 := by positivity
  have hs6_ne : s6 ≠ 0 := by positivity
  have hVα : Vα ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Vα, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs3_ne, hs2_ne, hs6_ne] <;>
      (try rw [hs3]) <;> (try rw [hs2]) <;> (try rw [hs6]) <;> ring
  have hVβ : Vβ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Vβ, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs3_ne, hs2_ne, hs6_ne] <;>
      (try rw [hs3]) <;> (try rw [hs2]) <;> (try rw [hs6]) <;> ring
  refine ⟨Vα, Vβ, hVα, hVβ, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl, ?_⟩
  rw [dynamicalDistance_def, dynamicalDistanceFunc_def]
  simp only [spectralOverlap_apply, Fin.sum_univ_three, Vα, Vβ]
  norm_num
  field_simp [hs2_ne, hs6_ne]
  rw [show s2 ^ 4 = (s2 ^ 2) ^ 2 by ring, show s6 ^ 4 = (s6 ^ 2) ^ 2 by ring, hs2, hs6]
  norm_num

end

end Papers.arxiv_2203_01673

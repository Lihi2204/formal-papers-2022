module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2204_11347.Defs

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2204_11347.AnalyticSquareRoot

/-!
# Spectral Properties of $K(x)$, Drury–Guo Equivalence, and Analytic Eigenfunctions

This file formalizes the spectral part of Section 2 (Preliminaries) of Godoy and Rocha
(`arXiv:2204.11347`):
- Characterization of elliptic points via the eigenvalues of the symmetric matrix $K(x)$
  (Lemma `\ref{elliptic point}`),
- Equivalence with the Drury–Guo nondegeneracy condition $\det(\varphi''(x) h) \neq 0$,
- Existence of homogeneous real-analytic eigenvalue functions $\Lambda_1, \Lambda_2$ on $V^{a,b}$
  together with local minimum dominance, polynomial vanishing rates at $\sigma$, and uniform
  lower bounds on compact subsets away from $\sigma$ (Lemma `\ref{eigen functions}`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open Set Filter
open scoped ContDiff InnerProductSpace Matrix Topology

/-! ### Explicit eigenvalues of $K(x)$ and Lemma `\ref{elliptic point}` -/

/-- Discriminant $4 k_{12}(x)^2 + (k_{11}(x) - k_{22}(x))^2$ of the characteristic polynomial of
$K(x)$. -/
noncomputable def discriminantK (φ : R2 → R2) (x : R2) : ℝ :=
  4 * (k12 φ x) ^ 2 + (k11 φ x - k22 φ x) ^ 2

/-- Smaller explicit eigenvalue $\Lambda_1(x)$ of $K(x)$. -/
noncomputable def eigenvalueK1 (φ : R2 → R2) (x : R2) : ℝ :=
  (1 / 2 : ℝ) * (k11 φ x + k22 φ x - Real.sqrt (discriminantK φ x))

/-- Larger explicit eigenvalue $\Lambda_2(x)$ of $K(x)$. -/
noncomputable def eigenvalueK2 (φ : R2 → R2) (x : R2) : ℝ :=
  (1 / 2 : ℝ) * (k11 φ x + k22 φ x + Real.sqrt (discriminantK φ x))

theorem discriminantK_def (φ : R2 → R2) (x : R2) :
    discriminantK φ x = 4 * (k12 φ x) ^ 2 + (k11 φ x - k22 φ x) ^ 2 := by
  rw [discriminantK]

theorem eigenvalueK1_def (φ : R2 → R2) (x : R2) :
    eigenvalueK1 φ x = (1 / 2 : ℝ) * (k11 φ x + k22 φ x - Real.sqrt (discriminantK φ x)) := by
  rw [eigenvalueK1]

theorem eigenvalueK2_def (φ : R2 → R2) (x : R2) :
    eigenvalueK2 φ x = (1 / 2 : ℝ) * (k11 φ x + k22 φ x + Real.sqrt (discriminantK φ x)) := by
  rw [eigenvalueK2]

theorem discriminantK_nonneg (φ : R2 → R2) (x : R2) : 0 ≤ discriminantK φ x := by
  rw [discriminantK_def]
  positivity

theorem eigenvalueK1_le_eigenvalueK2 (φ : R2 → R2) (x : R2) :
    eigenvalueK1 φ x ≤ eigenvalueK2 φ x := by
  rw [eigenvalueK1_def, eigenvalueK2_def]
  linarith [Real.sqrt_nonneg (discriminantK φ x)]

theorem eigenvalueK1_add_eigenvalueK2 (φ : R2 → R2) (x : R2) :
    eigenvalueK1 φ x + eigenvalueK2 φ x = k11 φ x + k22 φ x := by
  rw [eigenvalueK1_def, eigenvalueK2_def]
  ring

theorem eigenvalueK1_mul_eigenvalueK2 (φ : R2 → R2) (x : R2) :
    eigenvalueK1 φ x * eigenvalueK2 φ x = (symMatrixK φ x).det := by
  have hsq : Real.sqrt (discriminantK φ x) ^ 2 = discriminantK φ x :=
    Real.sq_sqrt (discriminantK_nonneg φ x)
  have hprod : eigenvalueK1 φ x * eigenvalueK2 φ x =
      (1 / 4 : ℝ) * ((k11 φ x + k22 φ x) ^ 2 - Real.sqrt (discriminantK φ x) ^ 2) := by
    rw [eigenvalueK1_def, eigenvalueK2_def]
    ring
  rw [hprod, hsq, discriminantK_def, Matrix.det_fin_two, symMatrixK_apply_zero_zero,
    symMatrixK_apply_one_one, symMatrixK_apply_zero_one, symMatrixK_apply_one_zero]
  ring

private theorem orthonormalBasis_fin2_inner (b : OrthonormalBasis (Fin 2) ℝ R2) :
    ⟪b 0, b 0⟫_ℝ = 1 ∧ ⟪b 1, b 1⟫_ℝ = 1 ∧ ⟪b 0, b 1⟫_ℝ = 0 ∧ ⟪b 1, b 0⟫_ℝ = 0 := by
  refine ⟨?_, ?_, b.orthonormal.2 (by decide), b.orthonormal.2 (by decide)⟩
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]

private theorem inner_symMatrix_diag {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian)
    (ζ : R2) :
    ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ =
      hM.eigenvalues 0 * ⟪hM.eigenvectorBasis 0, ζ⟫_ℝ ^ 2 +
        hM.eigenvalues 1 * ⟪hM.eigenvectorBasis 1, ζ⟫_ℝ ^ 2 := by
  set b := hM.eigenvectorBasis
  set c₀ := ⟪b 0, ζ⟫_ℝ
  set c₁ := ⟪b 1, ζ⟫_ℝ
  have hζ : ζ = c₀ • b 0 + c₁ • b 1 := by
    have hsum := b.sum_repr ζ
    rw [Fin.sum_univ_two, b.repr_apply_apply, b.repr_apply_apply] at hsum
    exact hsum.symm
  have hmv : (EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (fun i ↦ ζ i)) =
      (c₀ * hM.eigenvalues 0) • b 0 + (c₁ * hM.eigenvalues 1) • b 1 := by
    ext i
    have hζ0 : ζ 0 = c₀ * b 0 0 + c₁ * b 1 0 := by
      simpa using congrArg (fun v : R2 ↦ v 0) hζ
    have hζ1 : ζ 1 = c₀ * b 0 1 + c₁ * b 1 1 := by
      simpa using congrArg (fun v : R2 ↦ v 1) hζ
    have h0i : (M *ᵥ ⇑(b 0)) i = hM.eigenvalues 0 * b 0 i := by
      simpa using congrFun (hM.mulVec_eigenvectorBasis 0) i
    have h1i : (M *ᵥ ⇑(b 1)) i = hM.eigenvalues 1 * b 1 i := by
      simpa using congrFun (hM.mulVec_eigenvectorBasis 1) i
    change (M *ᵥ (fun j ↦ ζ j)) i = _
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0i h1i ⊢
    rw [hζ0, hζ1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination c₀ * h0i + c₁ * h1i
  rw [hmv, hζ]
  obtain ⟨h00, h11, h01, h10⟩ := orthonormalBasis_fin2_inner b
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h00, h11, h01, h10]
  ring

private theorem symm2_quad_nonvanishing_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    (∀ ζ ∈ unitCircle2,
      ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ ≠ 0) ↔
      ((0 < hM.eigenvalues 0 ∧ 0 < hM.eigenvalues 1) ∨
        (hM.eigenvalues 0 < 0 ∧ hM.eigenvalues 1 < 0)) := by
  set b := hM.eigenvectorBasis
  set μ₀ := hM.eigenvalues 0
  set μ₁ := hM.eigenvalues 1
  obtain ⟨h00, h11, h01, h10⟩ := orthonormalBasis_fin2_inner b
  have hb0_mem : b 0 ∈ unitCircle2 := by
    rw [mem_unitCircle2_iff]
    exact b.orthonormal.norm_eq_one 0
  have hb1_mem : b 1 ∈ unitCircle2 := by
    rw [mem_unitCircle2_iff]
    exact b.orthonormal.norm_eq_one 1
  have hb0_val :
      ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (fun i ↦ b 0 i)), b 0⟫_ℝ = μ₀ := by
    rw [inner_symMatrix_diag hM]
    dsimp only [b, μ₀]
    rw [h00, h10]
    ring
  have hb1_val :
      ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (fun i ↦ b 1 i)), b 1⟫_ℝ = μ₁ := by
    rw [inner_symMatrix_diag hM]
    dsimp only [b, μ₁]
    rw [h01, h11]
    ring
  constructor
  · intro hne
    have hμ₀ : μ₀ ≠ 0 := by
      have h0 := hne (b 0) hb0_mem
      rwa [hb0_val] at h0
    have hμ₁ : μ₁ ≠ 0 := by
      have h1 := hne (b 1) hb1_mem
      rwa [hb1_val] at h1
    have hprod : 0 < μ₀ * μ₁ := by
      by_contra hle
      push Not at hle
      have hneg : μ₀ * μ₁ < 0 := lt_of_le_of_ne hle (mul_ne_zero hμ₀ hμ₁)
      set s := |μ₀| + |μ₁|
      have hs : 0 < s := add_pos (abs_pos.mpr hμ₀) (abs_pos.mpr hμ₁)
      set c₀ := Real.sqrt (|μ₁| / s)
      set c₁ := Real.sqrt (|μ₀| / s)
      set ζ : R2 := c₀ • b 0 + c₁ • b 1
      have hc₀_sq : c₀ ^ 2 = |μ₁| / s := Real.sq_sqrt (by positivity)
      have hc₁_sq : c₁ ^ 2 = |μ₀| / s := Real.sq_sqrt (by positivity)
      have hζ_mem : ζ ∈ unitCircle2 := by
        rw [mem_unitCircle2_iff]
        have hnsq : ‖ζ‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [ζ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, h00, h11, h01, h10]
          calc
            c₀ * (c₀ * 1 + c₁ * 0) + c₁ * (c₀ * 0 + c₁ * 1)
                = c₀ ^ 2 + c₁ ^ 2 := by ring
            _ = |μ₁| / s + |μ₀| / s := by rw [hc₀_sq, hc₁_sq]
            _ = (|μ₀| + |μ₁|) / s := by ring
            _ = 1 := div_self hs.ne'
        nlinarith [norm_nonneg ζ]
      have hinner0 : ⟪b 0, ζ⟫_ℝ = c₀ := by
        simp [ζ, inner_add_right, inner_smul_right, h01]
      have hinner1 : ⟪b 1, ζ⟫_ℝ = c₁ := by
        simp [ζ, inner_add_right, inner_smul_right, h10]
      have hq0 :
          ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ = 0 := by
        rw [inner_symMatrix_diag hM, hinner0, hinner1, hc₀_sq, hc₁_sq]
        rcases lt_or_gt_of_ne hμ₀ with h0 | h0
        · have h1 : 0 < μ₁ := by nlinarith
          rw [abs_of_neg h0, abs_of_pos h1]
          field_simp [hs.ne']
          ring
        · have h1 : μ₁ < 0 := by nlinarith
          rw [abs_of_pos h0, abs_of_neg h1]
          field_simp [hs.ne']
          ring
      exact hne ζ hζ_mem hq0
    rcases lt_or_gt_of_ne hμ₀ with h0 | h0
    · exact Or.inr ⟨h0, by nlinarith⟩
    · exact Or.inl ⟨h0, by nlinarith⟩
  · intro hsign ζ hζ
    rw [inner_symMatrix_diag hM]
    have hsum : ⟪b 0, ζ⟫_ℝ ^ 2 + ⟪b 1, ζ⟫_ℝ ^ 2 = 1 := by
      have hp := b.sum_sq_norm_inner_right ζ
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        (mem_unitCircle2_iff ζ).mp hζ, one_pow] at hp
      exact hp
    rcases hsign with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hpos : 0 < μ₀ * ⟪b 0, ζ⟫_ℝ ^ 2 + μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2 := by
        have hm : min μ₀ μ₁ ≤ μ₀ * ⟪b 0, ζ⟫_ℝ ^ 2 + μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2 := by
          calc
            min μ₀ μ₁ = min μ₀ μ₁ * (⟪b 0, ζ⟫_ℝ ^ 2 + ⟪b 1, ζ⟫_ℝ ^ 2) := by rw [hsum, mul_one]
            _ = min μ₀ μ₁ * ⟪b 0, ζ⟫_ℝ ^ 2 + min μ₀ μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2 := by ring
            _ ≤ μ₀ * ⟪b 0, ζ⟫_ℝ ^ 2 + μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2 := by
                gcongr
                · exact min_le_left _ _
                · exact min_le_right _ _
        exact lt_of_lt_of_le (lt_min h0 h1) hm
      exact hpos.ne'
    · have hneg : μ₀ * ⟪b 0, ζ⟫_ℝ ^ 2 + μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2 < 0 := by
        have hm : μ₀ * ⟪b 0, ζ⟫_ℝ ^ 2 + μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2 ≤ max μ₀ μ₁ := by
          calc
            μ₀ * ⟪b 0, ζ⟫_ℝ ^ 2 + μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2 ≤
                max μ₀ μ₁ * ⟪b 0, ζ⟫_ℝ ^ 2 + max μ₀ μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2 := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
            _ = max μ₀ μ₁ * (⟪b 0, ζ⟫_ℝ ^ 2 + ⟪b 1, ζ⟫_ℝ ^ 2) := by ring
            _ = max μ₀ μ₁ := by rw [hsum, mul_one]
        exact lt_of_le_of_lt hm (max_lt h0 h1)
      exact hneg.ne

private theorem symm2_sInf_abs_eq_min {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian)
    (hsign : (0 < hM.eigenvalues 0 ∧ 0 < hM.eigenvalues 1) ∨
      (hM.eigenvalues 0 < 0 ∧ hM.eigenvalues 1 < 0)) :
    sInf ((fun ζ : R2 ↦
      |⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ|) '' unitCircle2) =
      min |hM.eigenvalues 0| |hM.eigenvalues 1| := by
  set b := hM.eigenvectorBasis
  set μ₀ := hM.eigenvalues 0
  set μ₁ := hM.eigenvalues 1
  set S := (fun ζ : R2 ↦
    |⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ|) '' unitCircle2
  obtain ⟨h00, h11, h01, h10⟩ := orthonormalBasis_fin2_inner b
  have hb0_mem : b 0 ∈ unitCircle2 := by
    rw [mem_unitCircle2_iff]
    exact b.orthonormal.norm_eq_one 0
  have hb1_mem : b 1 ∈ unitCircle2 := by
    rw [mem_unitCircle2_iff]
    exact b.orthonormal.norm_eq_one 1
  have hb0_val :
      |⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (fun i ↦ b 0 i)), b 0⟫_ℝ| = |μ₀| := by
    rw [inner_symMatrix_diag hM]
    dsimp only [b, μ₀]
    rw [h00, h10]
    ring_nf
  have hb1_val :
      |⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (fun i ↦ b 1 i)), b 1⟫_ℝ| = |μ₁| := by
    rw [inner_symMatrix_diag hM]
    dsimp only [b, μ₁]
    rw [h01, h11]
    ring_nf
  have hne : S.Nonempty := ⟨|μ₀|, b 0, hb0_mem, hb0_val⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨ζ, _, rfl⟩; exact abs_nonneg _⟩
  apply le_antisymm
  · apply le_min
    · exact csInf_le hbdd ⟨b 0, hb0_mem, hb0_val⟩
    · exact csInf_le hbdd ⟨b 1, hb1_mem, hb1_val⟩
  · refine le_csInf hne ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [inner_symMatrix_diag hM]
    dsimp only [μ₀, μ₁]
    have hsum : ⟪b 0, ζ⟫_ℝ ^ 2 + ⟪b 1, ζ⟫_ℝ ^ 2 = 1 := by
      have hp := b.sum_sq_norm_inner_right ζ
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        (mem_unitCircle2_iff ζ).mp hζ, one_pow] at hp
      exact hp
    have habs_eq : |μ₀ * ⟪b 0, ζ⟫_ℝ ^ 2 + μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2| =
        |μ₀| * ⟪b 0, ζ⟫_ℝ ^ 2 + |μ₁| * ⟪b 1, ζ⟫_ℝ ^ 2 := by
      rcases hsign with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hnn : 0 ≤ μ₀ * ⟪b 0, ζ⟫_ℝ ^ 2 + μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2 := by positivity
        rw [abs_of_nonneg hnn, abs_of_pos h0, abs_of_pos h1]
      · have hnp : μ₀ * ⟪b 0, ζ⟫_ℝ ^ 2 + μ₁ * ⟪b 1, ζ⟫_ℝ ^ 2 ≤ 0 := by
          nlinarith [sq_nonneg ⟪b 0, ζ⟫_ℝ, sq_nonneg ⟪b 1, ζ⟫_ℝ]
        rw [abs_of_nonpos hnp, abs_of_neg h0, abs_of_neg h1]
        ring
    rw [habs_eq]
    calc
      min |μ₀| |μ₁| = min |μ₀| |μ₁| * (⟪b 0, ζ⟫_ℝ ^ 2 + ⟪b 1, ζ⟫_ℝ ^ 2) := by rw [hsum, mul_one]
      _ = min |μ₀| |μ₁| * ⟪b 0, ζ⟫_ℝ ^ 2 + min |μ₀| |μ₁| * ⟪b 1, ζ⟫_ℝ ^ 2 := by ring
      _ ≤ |μ₀| * ⟪b 0, ζ⟫_ℝ ^ 2 + |μ₁| * ⟪b 1, ζ⟫_ℝ ^ 2 := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _

/-- Unordered equality between the Hermitian eigenvalues of `symMatrixK φ x` and the explicit
quadratic-formula eigenvalues `eigenvalueK1 φ x`, `eigenvalueK2 φ x`. -/
theorem symMatrixK_eigenvalues_pair (φ : R2 → R2) (x : R2) :
    let ev := (Matrix.isHermitian_iff_isSymm.mpr (symMatrixK_isSymm φ x)).eigenvalues
    (ev 0 = eigenvalueK1 φ x ∧ ev 1 = eigenvalueK2 φ x) ∨
      (ev 0 = eigenvalueK2 φ x ∧ ev 1 = eigenvalueK1 φ x) := by
  dsimp only
  set hK := Matrix.isHermitian_iff_isSymm.mpr (symMatrixK_isSymm φ x)
  set e₀ := hK.eigenvalues 0
  set e₁ := hK.eigenvalues 1
  set ev1 := eigenvalueK1 φ x
  set ev2 := eigenvalueK2 φ x
  have htr : e₀ + e₁ = ev1 + ev2 := by
    have ht := hK.trace_eq_sum_eigenvalues
    simp only [Fin.sum_univ_two, RCLike.ofReal_real_eq_id, id_eq] at ht
    have htrK : (symMatrixK φ x).trace = k11 φ x + k22 φ x := by
      simp [Matrix.trace, Fin.sum_univ_two, symMatrixK_apply_zero_zero, symMatrixK_apply_one_one]
    linarith [ht, htrK, eigenvalueK1_add_eigenvalueK2 φ x]
  have hdet : e₀ * e₁ = ev1 * ev2 := by
    have hd := hK.det_eq_prod_eigenvalues
    simp only [Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id_eq] at hd
    linarith [hd, eigenvalueK1_mul_eigenvalueK2 φ x]
  have hquad : (e₀ - ev1) * (e₀ - ev2) = 0 := by
    calc
      (e₀ - ev1) * (e₀ - ev2) = e₀ ^ 2 - (ev1 + ev2) * e₀ + ev1 * ev2 := by ring
      _ = e₀ ^ 2 - (e₀ + e₁) * e₀ + e₀ * e₁ := by rw [htr, hdet]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hquad with h1 | h2
  · left
    have he₀ : e₀ = ev1 := sub_eq_zero.mp h1
    exact ⟨he₀, by linarith⟩
  · right
    have he₀ : e₀ = ev2 := sub_eq_zero.mp h2
    exact ⟨he₀, by linarith⟩

/-- Lemma `\ref{elliptic point}`: if $x \in V^{a,b}$ is an elliptic point for $\varphi$, then the
two eigenvalues of $K(x)$ have the same strict sign and
$\min_{\zeta \in S^1} |Q_x(\zeta)| = \min \{ |\Lambda_1(x)|, |\Lambda_2(x)| \}$. -/
theorem elliptic_point_eigenvalues {φ : R2 → R2} {α₁ α₂ a b : ℝ} {x : R2}
    (_hx : x ∈ sectorV α₁ α₂ a b) (hφ : ContDiffAt ℝ 2 φ x) (hell : IsEllipticPoint φ x) :
    let ev := (Matrix.isHermitian_iff_isSymm.mpr (symMatrixK_isSymm φ x)).eigenvalues
    ((0 < ev 0 ∧ 0 < ev 1) ∨ (ev 0 < 0 ∧ ev 1 < 0)) ∧
      sInf ((fun ζ ↦ |quadFormQ φ x ζ|) '' unitCircle2) = min |ev 0| |ev 1| := by
  dsimp only
  set hK := Matrix.isHermitian_iff_isSymm.mpr (symMatrixK_isSymm φ x)
  have hquad_eq : ∀ ζ, quadFormQ φ x ζ =
      ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (symMatrixK φ x *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ :=
    quadFormQ_eq_inner_symMatrixK hφ
  have hsign : (0 < hK.eigenvalues 0 ∧ 0 < hK.eigenvalues 1) ∨
      (hK.eigenvalues 0 < 0 ∧ hK.eigenvalues 1 < 0) := by
    refine (symm2_quad_nonvanishing_iff hK).mp fun ζ hζ ↦ ?_
    rw [← hquad_eq]
    exact (isEllipticPoint_iff φ x).mp hell ζ hζ
  refine ⟨hsign, ?_⟩
  have himg : (fun ζ ↦ |quadFormQ φ x ζ|) '' unitCircle2 =
      (fun ζ : R2 ↦
        |⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (symMatrixK φ x *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ|) ''
          unitCircle2 := by
    ext r
    simp [hquad_eq]
  rw [himg]
  exact symm2_sInf_abs_eq_min hK hsign

/-- Corollary of Lemma `\ref{elliptic point}` stated in terms of the explicit eigenvalues
`eigenvalueK1 φ x` and `eigenvalueK2 φ x`. -/
theorem elliptic_point_eigenvalueK1_eigenvalueK2 {φ : R2 → R2} {α₁ α₂ a b : ℝ} {x : R2}
    (hx : x ∈ sectorV α₁ α₂ a b) (hφ : ContDiffAt ℝ 2 φ x) (hell : IsEllipticPoint φ x) :
    ((0 < eigenvalueK1 φ x ∧ 0 < eigenvalueK2 φ x) ∨
      (eigenvalueK1 φ x < 0 ∧ eigenvalueK2 φ x < 0)) ∧
      sInf ((fun ζ ↦ |quadFormQ φ x ζ|) '' unitCircle2) =
        min |eigenvalueK1 φ x| |eigenvalueK2 φ x| := by
  have h := elliptic_point_eigenvalues hx hφ hell
  dsimp only at h
  rcases symMatrixK_eigenvalues_pair φ x with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1] at h
    exact h
  · rw [h0, h1, min_comm] at h
    exact ⟨h.1.imp (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩), h.2⟩

/-! ### Drury–Guo ellipticity equivalence -/

/-- The $2 \times 2$ matrix $\varphi''(x) h$ whose $j$-th column is $\varphi_j''(x) h$. -/
noncomputable def druryHessianColMatrix (φ : R2 → R2) (x h : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (hessian2 (fun y ↦ φ y j) x *ᵥ (fun k ↦ h k)) i

/-- Symmetric $2 \times 2$ matrix $B(x)$ satisfying
$\langle B(x) \zeta, \zeta \rangle = \det(\varphi''(x) \zeta)$. -/
noncomputable def druryMatrixB (φ : R2 → R2) (x : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a11 := partial1 (partial1 (fun y ↦ φ y 0)) x
  let a12 := partial1 (partial2 (fun y ↦ φ y 0)) x
  let a22 := partial2 (partial2 (fun y ↦ φ y 0)) x
  let b11 := partial1 (partial1 (fun y ↦ φ y 1)) x
  let b12 := partial1 (partial2 (fun y ↦ φ y 1)) x
  let b22 := partial2 (partial2 (fun y ↦ φ y 1)) x
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a11 * b12 - b11 * a12
    | 0, 1 => (1 / 2 : ℝ) * (a11 * b22 - a22 * b11)
    | 1, 0 => (1 / 2 : ℝ) * (a11 * b22 - a22 * b11)
    | 1, 1 => a12 * b22 - b12 * a22

theorem druryMatrixB_isSymm (φ : R2 → R2) (x : R2) : (druryMatrixB φ x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [druryMatrixB]

theorem det_druryHessianColMatrix_eq_inner_druryMatrixB {φ : R2 → R2} {x : R2}
    (hφ : ContDiffAt ℝ 2 φ x) (ζ : R2) :
    (druryHessianColMatrix φ x ζ).det =
      ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (druryMatrixB φ x *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ := by
  have hφ0 : ContDiffAt ℝ 2 (fun y ↦ φ y 0) x := by
    change ContDiffAt ℝ 2 ((EuclideanSpace.proj (0 : Fin 2)) ∘ φ) x
    exact (EuclideanSpace.proj (0 : Fin 2)).contDiff.contDiffAt.comp x hφ
  have hφ1 : ContDiffAt ℝ 2 (fun y ↦ φ y 1) x := by
    change ContDiffAt ℝ 2 ((EuclideanSpace.proj (1 : Fin 2)) ∘ φ) x
    exact (EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.comp x hφ
  have hs0 : partial2 (partial1 fun y ↦ φ y 0) x = partial1 (partial2 fun y ↦ φ y 0) x :=
    partial2_partial1_eq hφ0
  have hs1 : partial2 (partial1 fun y ↦ φ y 1) x = partial1 (partial2 fun y ↦ φ y 1) x :=
    partial2_partial1_eq hφ1
  have hrhs :
      ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (druryMatrixB φ x *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ =
        ζ 0 * (druryMatrixB φ x *ᵥ (fun i ↦ ζ i)) 0 +
          ζ 1 * (druryMatrixB φ x *ᵥ (fun i ↦ ζ i)) 1 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    rfl
  rw [hrhs]
  simp only [druryHessianColMatrix, druryMatrixB, Matrix.det_fin_two, Matrix.of_apply,
    hessian2_apply_zero_zero, hessian2_apply_zero_one, hessian2_apply_one_zero,
    hessian2_apply_one_one, hs0, hs1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem det_druryMatrixB_eq_det_symMatrixK {φ : R2 → R2} {x : R2}
    (hφ : ContDiffAt ℝ 2 φ x) :
    (druryMatrixB φ x).det = (symMatrixK φ x).det := by
  have hφ0 : ContDiffAt ℝ 2 (fun y ↦ φ y 0) x := by
    change ContDiffAt ℝ 2 ((EuclideanSpace.proj (0 : Fin 2)) ∘ φ) x
    exact (EuclideanSpace.proj (0 : Fin 2)).contDiff.contDiffAt.comp x hφ
  have hφ1 : ContDiffAt ℝ 2 (fun y ↦ φ y 1) x := by
    change ContDiffAt ℝ 2 ((EuclideanSpace.proj (1 : Fin 2)) ∘ φ) x
    exact (EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.comp x hφ
  have hs0 : partial2 (partial1 fun y ↦ φ y 0) x = partial1 (partial2 fun y ↦ φ y 0) x :=
    partial2_partial1_eq hφ0
  have hs1 : partial2 (partial1 fun y ↦ φ y 1) x = partial1 (partial2 fun y ↦ φ y 1) x :=
    partial2_partial1_eq hφ1
  simp only [druryMatrixB, Matrix.det_fin_two, Matrix.of_apply, symMatrixK_apply_zero_zero,
    symMatrixK_apply_one_one, symMatrixK_apply_zero_one, symMatrixK_apply_one_zero,
    k11_def, k22_def, k12_def, hessian2_apply_zero_zero, hessian2_apply_zero_one,
    hessian2_apply_one_zero, hessian2_apply_one_one, hs0, hs1]
  ring

/-- Equivalence between ellipticity of $x$ via $Q_x(\zeta) \neq 0$ on $S^1$ and the Drury–Guo
condition $\det(\varphi''(x) h) \neq 0$ for all $h \in \mathbb{R}^2 \setminus \{0\}$. -/
theorem isEllipticPoint_iff_drury {φ : R2 → R2} {x : R2} (hφ : ContDiffAt ℝ 2 φ x) :
    IsEllipticPoint φ x ↔ ∀ h : R2, h ≠ 0 → (druryHessianColMatrix φ x h).det ≠ 0 := by
  set hK := Matrix.isHermitian_iff_isSymm.mpr (symMatrixK_isSymm φ x)
  set hB := Matrix.isHermitian_iff_isSymm.mpr (druryMatrixB_isSymm φ x)
  have hdetK : (symMatrixK φ x).det = hK.eigenvalues 0 * hK.eigenvalues 1 := by
    simpa [Fin.prod_univ_two] using hK.det_eq_prod_eigenvalues
  have hdetB : (druryMatrixB φ x).det = hB.eigenvalues 0 * hB.eigenvalues 1 := by
    simpa [Fin.prod_univ_two] using hB.det_eq_prod_eigenvalues
  have hprod_iff :
      ((0 < hK.eigenvalues 0 ∧ 0 < hK.eigenvalues 1) ∨
        (hK.eigenvalues 0 < 0 ∧ hK.eigenvalues 1 < 0)) ↔
        ((0 < hB.eigenvalues 0 ∧ 0 < hB.eigenvalues 1) ∨
          (hB.eigenvalues 0 < 0 ∧ hB.eigenvalues 1 < 0)) := by
    have heq : hK.eigenvalues 0 * hK.eigenvalues 1 = hB.eigenvalues 0 * hB.eigenvalues 1 := by
      rw [← hdetK, ← hdetB, det_druryMatrixB_eq_det_symMatrixK hφ]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · have hp : 0 < hB.eigenvalues 0 * hB.eigenvalues 1 := by nlinarith
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul hp.ne') with hb0 | hb0
        · exact Or.inr ⟨hb0, by nlinarith⟩
        · exact Or.inl ⟨hb0, by nlinarith⟩
      · have hp : 0 < hB.eigenvalues 0 * hB.eigenvalues 1 := by nlinarith
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul hp.ne') with hb0 | hb0
        · exact Or.inr ⟨hb0, by nlinarith⟩
        · exact Or.inl ⟨hb0, by nlinarith⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · have hp : 0 < hK.eigenvalues 0 * hK.eigenvalues 1 := by nlinarith
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul hp.ne') with hk0 | hk0
        · exact Or.inr ⟨hk0, by nlinarith⟩
        · exact Or.inl ⟨hk0, by nlinarith⟩
      · have hp : 0 < hK.eigenvalues 0 * hK.eigenvalues 1 := by nlinarith
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul hp.ne') with hk0 | hk0
        · exact Or.inr ⟨hk0, by nlinarith⟩
        · exact Or.inl ⟨hk0, by nlinarith⟩
  have hQ_iff : IsEllipticPoint φ x ↔
      ∀ ζ ∈ unitCircle2,
        ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (symMatrixK φ x *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ ≠ 0 := by
    simp only [isEllipticPoint_iff, quadFormQ_eq_inner_symMatrixK hφ]
  rw [hQ_iff, symm2_quad_nonvanishing_iff hK, hprod_iff, ← symm2_quad_nonvanishing_iff hB]
  constructor
  · intro hS h hh
    have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh
    set ζ : R2 := ‖h‖⁻¹ • h
    have hζ : ζ ∈ unitCircle2 := by
      rw [mem_unitCircle2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
        inv_mul_cancel₀ hnorm.ne']
    have hscale :
        ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (druryMatrixB φ x *ᵥ (fun i ↦ h i)), h⟫_ℝ =
          ‖h‖ ^ 2 *
            ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (druryMatrixB φ x *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ := by
      have hvec : (EuclideanSpace.equiv (Fin 2) ℝ).symm (druryMatrixB φ x *ᵥ (fun i ↦ h i)) =
          ‖h‖ • (EuclideanSpace.equiv (Fin 2) ℝ).symm (druryMatrixB φ x *ᵥ (fun i ↦ ζ i)) := by
        ext i
        change (druryMatrixB φ x *ᵥ (fun j ↦ h j)) i =
          ‖h‖ * (druryMatrixB φ x *ᵥ (fun j ↦ (‖h‖⁻¹ • h) j)) i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul]
        have hc : ‖h‖ * ‖h‖⁻¹ = 1 := mul_inv_cancel₀ hnorm.ne'
        calc
          druryMatrixB φ x i 0 * h 0 + druryMatrixB φ x i 1 * h 1
              = (‖h‖ * ‖h‖⁻¹) * (druryMatrixB φ x i 0 * h 0 + druryMatrixB φ x i 1 * h 1) := by
                rw [hc, one_mul]
          _ = ‖h‖ * (druryMatrixB φ x i 0 * (‖h‖⁻¹ * h 0) +
                druryMatrixB φ x i 1 * (‖h‖⁻¹ * h 1)) := by ring
      have hh_eq : h = ‖h‖ • ζ := by
        simp [ζ, smul_smul, mul_inv_cancel₀ hnorm.ne']
      conv_lhs => rw [hvec, hh_eq]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, norm_smul, Real.norm_eq_abs,
        abs_of_pos hnorm, (mem_unitCircle2_iff ζ).mp hζ, mul_one, ← mul_assoc, ← sq]
    rw [det_druryHessianColMatrix_eq_inner_druryMatrixB hφ, hscale]
    exact mul_ne_zero (pow_ne_zero 2 hnorm.ne') (hS ζ hζ)
  · intro hAll ζ hζ
    rw [← det_druryHessianColMatrix_eq_inner_druryMatrixB hφ]
    refine hAll ζ fun h0 ↦ ?_
    rw [mem_unitCircle2_iff, h0, norm_zero] at hζ
    norm_num at hζ

/-! ### Analyticity and homogeneity of $K(x)$ and Lemma `\ref{eigen functions}` -/

private noncomputable def anisoDilCLM (α₁ α₂ t : ℝ) : R2 →L[ℝ] R2 :=
  (t ^ α₁ • EuclideanSpace.proj (0 : Fin 2)).smulRight (vec2 1 0) +
    (t ^ α₂ • EuclideanSpace.proj (1 : Fin 2)).smulRight (vec2 0 1)

private theorem anisoDilCLM_apply (α₁ α₂ t : ℝ) (x : R2) :
    anisoDilCLM α₁ α₂ t x = anisoDil α₁ α₂ t x := by
  ext i
  fin_cases i <;> simp [anisoDilCLM, anisoDil_def]

private theorem partial1_contDiffOn {f : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ω f U) : ContDiffOn ℝ ω (partial1 f) U := by
  have hfd : ContDiffOn ℝ ω (fderiv ℝ f) U :=
    fun x hx ↦ ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right le_rfl).contDiffWithinAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (vec2 1 0)).contDiff.comp_contDiffOn hfd).congr
    fun x _ ↦ partial1_def f x

private theorem partial2_contDiffOn {f : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ω f U) : ContDiffOn ℝ ω (partial2 f) U := by
  have hfd : ContDiffOn ℝ ω (fderiv ℝ f) U :=
    fun x hx ↦ ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right le_rfl).contDiffWithinAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (vec2 0 1)).contDiff.comp_contDiffOn hfd).congr
    fun x _ ↦ partial2_def f x

private theorem coord0_contDiffOn {φ : R2 → R2} {U : Set R2} (hφ : ContDiffOn ℝ ω φ U) :
    ContDiffOn ℝ ω (fun y ↦ φ y 0) U :=
  (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hφ

private theorem coord1_contDiffOn {φ : R2 → R2} {U : Set R2} (hφ : ContDiffOn ℝ ω φ U) :
    ContDiffOn ℝ ω (fun y ↦ φ y 1) U :=
  (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hφ

private theorem k_entries_contDiffOn {φ : R2 → R2} {α₁ α₂ a b : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hα₁ : α₁ ≠ 0) :
    ContDiffOn ℝ ω (k11 φ) (sectorV α₁ α₂ a b) ∧
      ContDiffOn ℝ ω (k22 φ) (sectorV α₁ α₂ a b) ∧
      ContDiffOn ℝ ω (k12 φ) (sectorV α₁ α₂ a b) := by
  have hφ := (hasHypH1_iff φ α₁ α₂ a b).mp hH1
  set U := sectorV α₁ α₂ a b
  have hU : IsOpen U := isOpen_sectorV hα₁
  have hφ0 : ContDiffOn ℝ ω (fun y ↦ φ y 0) U := coord0_contDiffOn hφ
  have hφ1 : ContDiffOn ℝ ω (fun y ↦ φ y 1) U := coord1_contDiffOn hφ
  have d11_0 := partial1_contDiffOn hU (partial1_contDiffOn hU hφ0)
  have d12_0 := partial1_contDiffOn hU (partial2_contDiffOn hU hφ0)
  have d22_0 := partial2_contDiffOn hU (partial2_contDiffOn hU hφ0)
  have d11_1 := partial1_contDiffOn hU (partial1_contDiffOn hU hφ1)
  have d12_1 := partial1_contDiffOn hU (partial2_contDiffOn hU hφ1)
  have d22_1 := partial2_contDiffOn hU (partial2_contDiffOn hU hφ1)
  refine ⟨?_, ?_, ?_⟩
  · have heq : k11 φ = fun y ↦ partial1 (partial1 fun z ↦ φ z 0) y *
        partial2 (partial2 fun z ↦ φ z 0) y -
        partial1 (partial2 fun z ↦ φ z 0) y * partial2 (partial1 fun z ↦ φ z 0) y := by
      ext y
      simp [k11_def, hessian2_apply_zero_zero, hessian2_apply_zero_one,
        hessian2_apply_one_zero, hessian2_apply_one_one, Matrix.det_fin_two]
    rw [heq]
    exact (d11_0.mul d22_0).sub (d12_0.mul (partial2_contDiffOn hU (partial1_contDiffOn hU hφ0)))
  · have heq : k22 φ = fun y ↦ partial1 (partial1 fun z ↦ φ z 1) y *
        partial2 (partial2 fun z ↦ φ z 1) y -
        partial1 (partial2 fun z ↦ φ z 1) y * partial2 (partial1 fun z ↦ φ z 1) y := by
      ext y
      simp [k22_def, hessian2_apply_zero_zero, hessian2_apply_zero_one,
        hessian2_apply_one_zero, hessian2_apply_one_one, Matrix.det_fin_two]
    rw [heq]
    exact (d11_1.mul d22_1).sub (d12_1.mul (partial2_contDiffOn hU (partial1_contDiffOn hU hφ1)))
  · have heq : k12 φ = fun y ↦ (1 / 2 : ℝ) *
        (partial1 (partial1 fun z ↦ φ z 0) y * partial2 (partial2 fun z ↦ φ z 1) y +
          partial2 (partial2 fun z ↦ φ z 0) y * partial1 (partial1 fun z ↦ φ z 1) y -
          2 * partial1 (partial2 fun z ↦ φ z 0) y * partial1 (partial2 fun z ↦ φ z 1) y) := by
      ext y
      rw [k12_def]
    rw [heq]
    exact contDiffOn_const.mul
      (((d11_0.mul d22_1).add (d22_0.mul d11_1)).sub
        ((contDiffOn_const.mul d12_0).mul d12_1))

private theorem partial1_partial2_homog {g : R2 → ℝ} {α₁ α₂ a b r : ℝ}
    (hα₁ : α₁ ≠ 0) (hg : ContDiffOn ℝ 1 g (sectorV α₁ α₂ a b))
    (hhom : ∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t → g (anisoDil α₁ α₂ t x) = t ^ r * g x) :
    (∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t →
      partial1 g (anisoDil α₁ α₂ t x) = t ^ (r - α₁) * partial1 g x) ∧
      (∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t →
        partial2 g (anisoDil α₁ α₂ t x) = t ^ (r - α₂) * partial2 g x) := by
  set U := sectorV α₁ α₂ a b
  have hU : IsOpen U := isOpen_sectorV hα₁
  have hderiv : ∀ x ∈ U, ∀ t : ℝ, 0 < t →
      (fderiv ℝ g (anisoDil α₁ α₂ t x)).comp (anisoDilCLM α₁ α₂ t) =
        t ^ r • fderiv ℝ g x := by
    intro x hx t ht
    have htx : anisoDil α₁ α₂ t x ∈ U := (anisoDil_mem_sectorV_iff ht x).mpr hx
    have hdiff_x : DifferentiableAt ℝ g x :=
      (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hdiff_tx : DifferentiableAt ℝ g (anisoDil α₁ α₂ t x) :=
      (hg.contDiffAt (hU.mem_nhds htx)).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (fun y ↦ g (anisoDil α₁ α₂ t y))
        ((fderiv ℝ g (anisoDil α₁ α₂ t x)).comp (anisoDilCLM α₁ α₂ t)) x := by
      have heq_fn : (anisoDilCLM α₁ α₂ t : R2 → R2) = anisoDil α₁ α₂ t :=
        funext (anisoDilCLM_apply α₁ α₂ t)
      have hlin : HasFDerivAt (anisoDil α₁ α₂ t) (anisoDilCLM α₁ α₂ t) x :=
        heq_fn ▸ (anisoDilCLM α₁ α₂ t).hasFDerivAt
      exact hdiff_tx.hasFDerivAt.comp x hlin
    have hev : (fun y ↦ g (anisoDil α₁ α₂ t y)) =ᶠ[𝓝 x] (fun y ↦ t ^ r * g y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hhom y hy t ht
    have hcomp2 : HasFDerivAt (fun y ↦ g (anisoDil α₁ α₂ t y)) (t ^ r • fderiv ℝ g x) x :=
      (hdiff_x.hasFDerivAt.const_smul (t ^ r)).congr_of_eventuallyEq hev
    exact hcomp.unique hcomp2
  refine ⟨?_, ?_⟩
  · intro x hx t ht
    have hev := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (vec2 1 0)) (hderiv x hx t ht)
    have hvec : anisoDilCLM α₁ α₂ t (vec2 1 0) = t ^ α₁ • vec2 1 0 := by
      ext i
      fin_cases i <;> simp [anisoDilCLM_apply, anisoDil_def]
    simp only [ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul, smul_apply,
      ← partial1_def] at hev
    have hpos : t ^ α₁ ≠ 0 := (Real.rpow_pos_of_pos ht α₁).ne'
    have hsub : t ^ r = t ^ α₁ * t ^ (r - α₁) := by
      rw [← Real.rpow_add ht, add_sub_cancel]
    have hgoal : t ^ α₁ * partial1 g (anisoDil α₁ α₂ t x) =
        t ^ α₁ * (t ^ (r - α₁) * partial1 g x) := by
      calc
        t ^ α₁ * partial1 g (anisoDil α₁ α₂ t x) = t ^ r * partial1 g x := hev
        _ = t ^ α₁ * (t ^ (r - α₁) * partial1 g x) := by rw [hsub]; ring
    exact mul_left_cancel₀ hpos hgoal
  · intro x hx t ht
    have hev := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (vec2 0 1)) (hderiv x hx t ht)
    have hvec : anisoDilCLM α₁ α₂ t (vec2 0 1) = t ^ α₂ • vec2 0 1 := by
      ext i
      fin_cases i <;> simp [anisoDilCLM_apply, anisoDil_def]
    simp only [ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul, smul_apply,
      ← partial2_def] at hev
    have hpos : t ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos ht α₂).ne'
    have hsub : t ^ r = t ^ α₂ * t ^ (r - α₂) := by
      rw [← Real.rpow_add ht, add_sub_cancel]
    have hgoal : t ^ α₂ * partial2 g (anisoDil α₁ α₂ t x) =
        t ^ α₂ * (t ^ (r - α₂) * partial2 g x) := by
      calc
        t ^ α₂ * partial2 g (anisoDil α₁ α₂ t x) = t ^ r * partial2 g x := hev
        _ = t ^ α₂ * (t ^ (r - α₂) * partial2 g x) := by rw [hsub]; ring
    exact mul_left_cancel₀ hpos hgoal

private theorem k_entries_homog {φ : R2 → R2} {α₁ α₂ m a b : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b) :
    ∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t →
      k11 φ (anisoDil α₁ α₂ t x) = t ^ homDegBeta α₁ α₂ m * k11 φ x ∧
        k22 φ (anisoDil α₁ α₂ t x) = t ^ homDegBeta α₁ α₂ m * k22 φ x ∧
        k12 φ (anisoDil α₁ α₂ t x) = t ^ homDegBeta α₁ α₂ m * k12 φ x := by
  have hφ := (hasHypH1_iff φ α₁ α₂ a b).mp hH1
  rcases (hasHypH2_iff φ α₁ α₂ m a b).mp hH2 with ⟨hα₁, _, _, _, hφhom⟩
  set U := sectorV α₁ α₂ a b
  have hU : IsOpen U := isOpen_sectorV hα₁.ne'
  have hφ0 : ContDiffOn ℝ ω (fun y ↦ φ y 0) U := coord0_contDiffOn hφ
  have hφ1 : ContDiffOn ℝ ω (fun y ↦ φ y 1) U := coord1_contDiffOn hφ
  have hhom0 : ∀ x ∈ U, ∀ t : ℝ, 0 < t → φ (anisoDil α₁ α₂ t x) 0 = t ^ m * φ x 0 := by
    intro x hx t ht
    simpa using congrArg (fun v : R2 ↦ v 0) (hφhom x hx t ht)
  have hhom1 : ∀ x ∈ U, ∀ t : ℝ, 0 < t → φ (anisoDil α₁ α₂ t x) 1 = t ^ m * φ x 1 := by
    intro x hx t ht
    simpa using congrArg (fun v : R2 ↦ v 1) (hφhom x hx t ht)
  obtain ⟨hp1_0, hp2_0⟩ := partial1_partial2_homog hα₁.ne' (hφ0.of_le (by norm_num)) hhom0
  obtain ⟨hp1_1, hp2_1⟩ := partial1_partial2_homog hα₁.ne' (hφ1.of_le (by norm_num)) hhom1
  obtain ⟨hp11_0, hp21_0⟩ :=
    partial1_partial2_homog hα₁.ne' ((partial1_contDiffOn hU hφ0).of_le (by norm_num)) hp1_0
  obtain ⟨hp12_0, hp22_0⟩ :=
    partial1_partial2_homog hα₁.ne' ((partial2_contDiffOn hU hφ0).of_le (by norm_num)) hp2_0
  obtain ⟨hp11_1, hp21_1⟩ :=
    partial1_partial2_homog hα₁.ne' ((partial1_contDiffOn hU hφ1).of_le (by norm_num)) hp1_1
  obtain ⟨hp12_1, hp22_1⟩ :=
    partial1_partial2_homog hα₁.ne' ((partial2_contDiffOn hU hφ1).of_le (by norm_num)) hp2_1
  intro x hx t ht
  have he1 : t ^ (m - α₁ - α₁) * t ^ (m - α₂ - α₂) = t ^ homDegBeta α₁ α₂ m := by
    rw [← Real.rpow_add ht, homDegBeta_def]
    congr 1
    ring
  have he2 : t ^ (m - α₂ - α₁) * t ^ (m - α₁ - α₂) = t ^ homDegBeta α₁ α₂ m := by
    rw [← Real.rpow_add ht, homDegBeta_def]
    congr 1
    ring
  have he3 : t ^ (m - α₂ - α₂) * t ^ (m - α₁ - α₁) = t ^ homDegBeta α₁ α₂ m := by
    rw [mul_comm, he1]
  have he4 : t ^ (m - α₂ - α₁) * t ^ (m - α₂ - α₁) = t ^ homDegBeta α₁ α₂ m := by
    rw [← Real.rpow_add ht, homDegBeta_def]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [k11_def, hessian2_apply_zero_zero, hessian2_apply_zero_one,
      hessian2_apply_one_zero, hessian2_apply_one_one, Matrix.det_fin_two,
      hp11_0 x hx t ht, hp22_0 x hx t ht, hp12_0 x hx t ht, hp21_0 x hx t ht]
    linear_combination partial1 (partial1 fun y ↦ φ y 0) x *
      partial2 (partial2 fun y ↦ φ y 0) x * he1 -
      partial1 (partial2 fun y ↦ φ y 0) x * partial2 (partial1 fun y ↦ φ y 0) x * he2
  · simp only [k22_def, hessian2_apply_zero_zero, hessian2_apply_zero_one,
      hessian2_apply_one_zero, hessian2_apply_one_one, Matrix.det_fin_two,
      hp11_1 x hx t ht, hp22_1 x hx t ht, hp12_1 x hx t ht, hp21_1 x hx t ht]
    linear_combination partial1 (partial1 fun y ↦ φ y 1) x *
      partial2 (partial2 fun y ↦ φ y 1) x * he1 -
      partial1 (partial2 fun y ↦ φ y 1) x * partial2 (partial1 fun y ↦ φ y 1) x * he2
  · simp only [k12_def, hp11_0 x hx t ht, hp22_1 x hx t ht, hp22_0 x hx t ht, hp11_1 x hx t ht,
      hp12_0 x hx t ht, hp12_1 x hx t ht]
    linear_combination (1 / 2 : ℝ) * partial1 (partial1 fun y ↦ φ y 0) x *
      partial2 (partial2 fun y ↦ φ y 1) x * he1 +
      (1 / 2 : ℝ) * partial2 (partial2 fun y ↦ φ y 0) x *
        partial1 (partial1 fun y ↦ φ y 1) x * he3 -
      partial1 (partial2 fun y ↦ φ y 0) x * partial1 (partial2 fun y ↦ φ y 1) x * he4

private theorem min_abs_const_on_Ioo {α₁ α₂ β u v : ℝ}
    {lam₁ lam₂ : ℝ → ℝ} {Λ₁ Λ₂ : R2 → ℝ}
    (hlam₁_an : AnalyticOnNhd ℝ lam₁ (Ioo u v)) (hlam₂_an : AnalyticOnNhd ℝ lam₂ (Ioo u v))
    (hdiff_ne : ∀ s ∈ Ioo u v, lam₁ s - lam₂ s ≠ 0)
    (hsame : ∀ s ∈ Ioo u v, (0 < lam₁ s ∧ 0 < lam₂ s) ∨ (lam₁ s < 0 ∧ lam₂ s < 0))
    (hslice : ∀ {s t : ℝ}, 0 < t →
      Λ₁ (anisoDil α₁ α₂ t (vec2 1 s)) = t ^ β * lam₁ s ∧
        Λ₂ (anisoDil α₁ α₂ t (vec2 1 s)) = t ^ β * lam₂ s) :
    (∀ x ∈ sectorV α₁ α₂ u v, min |Λ₁ x| |Λ₂ x| = |Λ₁ x|) ∨
      (∀ x ∈ sectorV α₁ α₂ u v, min |Λ₁ x| |Λ₂ x| = |Λ₂ x|) := by
  set J := Ioo u v
  have hJ_cont : ContinuousOn (fun s ↦ |lam₁ s| - |lam₂ s|) J := fun s hs ↦
    ((hlam₁_an s hs).continuousAt.abs.sub (hlam₂_an s hs).continuousAt.abs).continuousWithinAt
  have habs_ne : ∀ s ∈ J, |lam₁ s| - |lam₂ s| ≠ 0 := by
    intro s hs heq
    have h0 := sub_eq_zero.mp heq
    rcases hsame s hs with ⟨p1, p2⟩ | ⟨n1, n2⟩
    · rw [abs_of_pos p1, abs_of_pos p2] at h0; exact hdiff_ne s hs (sub_eq_zero.mpr h0)
    · rw [abs_of_neg n1, abs_of_neg n2] at h0; exact hdiff_ne s hs (sub_eq_zero.mpr (by linarith))
  have hJ_sign : (∀ s ∈ J, 0 < |lam₁ s| - |lam₂ s|) ∨ (∀ s ∈ J, |lam₁ s| - |lam₂ s| < 0) := by
    by_cases hex : ∃ s₀ ∈ J, 0 < |lam₁ s₀| - |lam₂ s₀|
    · obtain ⟨s₀, hs₀, hp₀⟩ := hex
      left
      intro s hs
      by_contra hle
      push Not at hle
      have hn : |lam₁ s| - |lam₂ s| < 0 := lt_of_le_of_ne hle (habs_ne s hs)
      rcases isPreconnected_Ioo.intermediate_value hs hs₀ hJ_cont ⟨hn.le, hp₀.le⟩ with ⟨w, hw, hw0⟩
      exact habs_ne w hw hw0
    · push Not at hex
      right
      intro s hs
      exact lt_of_le_of_ne (hex s hs) (habs_ne s hs)
  rcases hJ_sign with hgt | hlt
  · right
    intro x hx
    rcases mem_sectorV_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
    have htβ : 0 ≤ t ^ β := (Real.rpow_pos_of_pos ht β).le
    have hgt_s : 0 < |lam₁ s| - |lam₂ s| := hgt s hs
    rw [(hslice ht).1, (hslice ht).2, abs_mul, abs_mul, abs_of_nonneg htβ,
      ← mul_min_of_nonneg _ _ htβ, min_eq_right (by linarith)]
  · left
    intro x hx
    rcases mem_sectorV_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
    have htβ : 0 ≤ t ^ β := (Real.rpow_pos_of_pos ht β).le
    have hlt_s : |lam₁ s| - |lam₂ s| < 0 := hlt s hs
    rw [(hslice ht).1, (hslice ht).2, abs_mul, abs_mul, abs_of_nonneg htβ,
      ← mul_min_of_nonneg _ _ htβ, min_eq_left (by linarith)]

/-- Lemma `\ref{eigen functions}` `(i)`–`(iv)`: under Hypotheses H1–H3, there exist homogeneous
real-analytic functions $\Lambda_1, \Lambda_2$ on $V^{a,b}$ of degree
$\beta = 2(m - \alpha_1 - \alpha_2)$ giving the eigenvalues of $K(x)$ and satisfying local
minimum dominance near $\sigma$, polynomial vanishing rates $|s - \sigma|^{n_1}$,
$|s - \sigma|^{n_2}$ at $\sigma$, and uniform positive lower bounds on compact subsets of
$[c, d] \setminus \{\sigma\}$. -/
theorem exists_analytic_eigenfunctions {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ) :
    ∃ Λ₁ Λ₂ : R2 → ℝ,
      AnalyticOnNhd ℝ Λ₁ (sectorV α₁ α₂ a b) ∧
      AnalyticOnNhd ℝ Λ₂ (sectorV α₁ α₂ a b) ∧
      (∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t →
        Λ₁ (anisoDil α₁ α₂ t x) = t ^ homDegBeta α₁ α₂ m * Λ₁ x ∧
          Λ₂ (anisoDil α₁ α₂ t x) = t ^ homDegBeta α₁ α₂ m * Λ₂ x) ∧
      (∀ x ∈ sectorV α₁ α₂ a b,
        (Λ₁ x = eigenvalueK1 φ x ∧ Λ₂ x = eigenvalueK2 φ x) ∨
          (Λ₁ x = eigenvalueK2 φ x ∧ Λ₂ x = eigenvalueK1 φ x)) ∧
      (c < σ → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
        (∀ x ∈ sectorV α₁ α₂ (σ - δ) σ, min |Λ₁ x| |Λ₂ x| = |Λ₁ x|) ∨
          (∀ x ∈ sectorV α₁ α₂ (σ - δ) σ, min |Λ₁ x| |Λ₂ x| = |Λ₂ x|)) ∧
      (σ < d → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
        (∀ x ∈ sectorV α₁ α₂ σ (σ + δ), min |Λ₁ x| |Λ₂ x| = |Λ₁ x|) ∨
          (∀ x ∈ sectorV α₁ α₂ σ (σ + δ), min |Λ₁ x| |Λ₂ x| = |Λ₂ x|)) ∧
      (∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ ∃ D : ℝ, 0 < D ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          (c < σ → ∀ s ∈ Ioo (σ - δ) σ, ∀ t : ℝ, 0 < t →
            D * t ^ homDegBeta α₁ α₂ m * |s - σ| ^ n₁ ≤
              min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))|) ∧
          (σ < d → ∀ s ∈ Ioo σ (σ + δ), ∀ t : ℝ, 0 < t →
            D * t ^ homDegBeta α₁ α₂ m * |s - σ| ^ n₂ ≤
              min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))|)) ∧
      (∀ I : Set ℝ, IsCompact I → I ⊆ Icc c d \ {σ} →
        ∃ D_tilde : ℝ, 0 < D_tilde ∧ ∀ s ∈ I, ∀ t : ℝ, 0 < t →
          D_tilde * t ^ homDegBeta α₁ α₂ m ≤
            min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))|) := by
  have hφ := (hasHypH1_iff φ α₁ α₂ a b).mp hH1
  obtain ⟨hα₁, hα₂, _, _, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  obtain ⟨hac, hcσ, hσd, hdb, hnonell⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  have hab : a < b := by linarith
  have hσ_ab : σ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set U := sectorV α₁ α₂ a b
  have hU : IsOpen U := isOpen_sectorV hα₁.ne'
  obtain ⟨hk11_cd, hk22_cd, hk12_cd⟩ := k_entries_contDiffOn hH1 hα₁.ne'
  have hkhom := k_entries_homog hH1 hH2
  have hslice_mem : ∀ s ∈ Ioo a b, vec2 1 s ∈ U := fun s hs ↦ by
    simpa [anisoDil_one] using anisoDil_vec2_mem_sectorV hs zero_lt_one
  have hslice_an : AnalyticOnNhd ℝ (fun s : ℝ ↦ vec2 1 s) (Ioo a b) := by
    intro s _
    have hmap : (fun u : ℝ ↦ vec2 1 u) = fun u : ℝ ↦ vec2 1 0 + u • vec2 0 1 := by
      ext u i; fin_cases i <;> simp
    rw [hmap]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  set p : ℝ → ℝ := fun s ↦ k11 φ (vec2 1 s) + k22 φ (vec2 1 s)
  set f : ℝ → ℝ := fun s ↦ discriminantK φ (vec2 1 s)
  have hp_an : AnalyticOnNhd ℝ p (Ioo a b) := fun s hs ↦
    ((hk11_cd.contDiffAt (hU.mem_nhds (hslice_mem s hs))).analyticAt.comp (hslice_an s hs)).add
      ((hk22_cd.contDiffAt (hU.mem_nhds (hslice_mem s hs))).analyticAt.comp (hslice_an s hs))
  have hf_an : AnalyticOnNhd ℝ f (Ioo a b) := fun s hs ↦
    (analyticAt_const.mul
      (((hk12_cd.contDiffAt (hU.mem_nhds (hslice_mem s hs))).analyticAt.comp
        (hslice_an s hs)).pow 2)).add
      ((((hk11_cd.contDiffAt (hU.mem_nhds (hslice_mem s hs))).analyticAt.comp
        (hslice_an s hs)).sub
        ((hk22_cd.contDiffAt (hU.mem_nhds (hslice_mem s hs))).analyticAt.comp
          (hslice_an s hs))).pow 2)
  obtain ⟨r, hr_an, hr_sq⟩ :=
    exists_analyticOnNhd_sqrt_of_nonneg hab hf_an (fun s _ ↦ discriminantK_nonneg φ (vec2 1 s))
  set lam₁ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (p s - r s)
  set lam₂ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (p s + r s)
  have hlam₁_an : AnalyticOnNhd ℝ lam₁ (Ioo a b) :=
    fun s hs ↦ analyticAt_const.mul ((hp_an s hs).sub (hr_an s hs))
  have hlam₂_an : AnalyticOnNhd ℝ lam₂ (Ioo a b) :=
    fun s hs ↦ analyticAt_const.mul ((hp_an s hs).add (hr_an s hs))
  set β := homDegBeta α₁ α₂ m
  set Λ₁ : R2 → ℝ := fun x ↦ (x 0) ^ (β / α₁) * lam₁ (x 1 / (x 0) ^ (α₂ / α₁))
  set Λ₂ : R2 → ℝ := fun x ↦ (x 0) ^ (β / α₁) * lam₂ (x 1 / (x 0) ^ (α₂ / α₁))
  have hx_coord : ∀ x ∈ U, ∃ s ∈ Ioo a b, ∃ t : ℝ, 0 < t ∧
      x = anisoDil α₁ α₂ t (vec2 1 s) ∧ x 0 = t ^ α₁ ∧ x 1 / (x 0) ^ (α₂ / α₁) = s := by
    intro x hx
    rcases mem_sectorV_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
    have h0 : anisoDil α₁ α₂ t (vec2 1 s) 0 = t ^ α₁ := by simp [anisoDil_def]
    have h1 : anisoDil α₁ α₂ t (vec2 1 s) 1 = t ^ α₂ * s := by simp [anisoDil_def]
    have hpow : (t ^ α₁) ^ (α₂ / α₁) = t ^ α₂ := by
      rw [← Real.rpow_mul ht.le, mul_div_cancel₀ _ hα₁.ne']
    refine ⟨s, hs, t, ht, rfl, h0, ?_⟩
    rw [h0, h1, hpow, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht α₂).ne']
  have hΛ_an : AnalyticOnNhd ℝ Λ₁ U ∧ AnalyticOnNhd ℝ Λ₂ U := by
    suffices hgen : ∀ {ψ : ℝ → ℝ}, AnalyticOnNhd ℝ ψ (Ioo a b) →
        AnalyticOnNhd ℝ (fun x : R2 ↦ (x 0) ^ (β / α₁) * ψ (x 1 / (x 0) ^ (α₂ / α₁))) U from
      ⟨hgen hlam₁_an, hgen hlam₂_an⟩
    intro ψ hψ x hx
    obtain ⟨s, hs, t, ht, _, hx0_eq, hs_eq⟩ := hx_coord x hx
    have hx0_pos : 0 < x 0 := by rw [hx0_eq]; exact Real.rpow_pos_of_pos ht α₁
    have hp0 : AnalyticAt ℝ (fun y : R2 ↦ y 0) x :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).analyticAt x
    have hp1 : AnalyticAt ℝ (fun y : R2 ↦ y 1) x :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).analyticAt x
    have hpow1 : AnalyticAt ℝ (fun y : R2 ↦ (y 0) ^ (β / α₁)) x :=
      AnalyticAt.comp (g := fun r : ℝ ↦ r ^ (β / α₁))
        (ContDiffAt.rpow_const_of_ne contDiffAt_id hx0_pos.ne').analyticAt hp0
    have hpow2 : AnalyticAt ℝ (fun y : R2 ↦ (y 0) ^ (α₂ / α₁)) x :=
      AnalyticAt.comp (g := fun r : ℝ ↦ r ^ (α₂ / α₁))
        (ContDiffAt.rpow_const_of_ne contDiffAt_id hx0_pos.ne').analyticAt hp0
    have hdiv : AnalyticAt ℝ (fun y : R2 ↦ y 1 / (y 0) ^ (α₂ / α₁)) x :=
      hp1.div hpow2 (Real.rpow_pos_of_pos hx0_pos _).ne'
    have hψ_at : AnalyticAt ℝ ψ (x 1 / (x 0) ^ (α₂ / α₁)) := by rw [hs_eq]; exact hψ s hs
    exact hpow1.mul
      (AnalyticAt.comp (g := ψ) (f := fun y : R2 ↦ y 1 / (y 0) ^ (α₂ / α₁)) hψ_at hdiv)
  have hΛ_slice : ∀ {s t : ℝ}, 0 < t →
      Λ₁ (anisoDil α₁ α₂ t (vec2 1 s)) = t ^ β * lam₁ s ∧
        Λ₂ (anisoDil α₁ α₂ t (vec2 1 s)) = t ^ β * lam₂ s := by
    intro s t ht
    have h0 : anisoDil α₁ α₂ t (vec2 1 s) 0 = t ^ α₁ := by simp [anisoDil_def]
    have h1 : anisoDil α₁ α₂ t (vec2 1 s) 1 = t ^ α₂ * s := by simp [anisoDil_def]
    have hpow1 : (t ^ α₁) ^ (β / α₁) = t ^ β := by
      rw [← Real.rpow_mul ht.le, mul_div_cancel₀ _ hα₁.ne']
    have hpow2 : (t ^ α₁) ^ (α₂ / α₁) = t ^ α₂ := by
      rw [← Real.rpow_mul ht.le, mul_div_cancel₀ _ hα₁.ne']
    simp only [Λ₁, Λ₂, h0, h1, hpow1, hpow2,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht α₂).ne', and_self]
  have hΛ_hom : ∀ x ∈ U, ∀ t : ℝ, 0 < t →
      Λ₁ (anisoDil α₁ α₂ t x) = t ^ β * Λ₁ x ∧ Λ₂ (anisoDil α₁ α₂ t x) = t ^ β * Λ₂ x := by
    intro x hx t ht
    obtain ⟨s, _, τ, hτ, rfl, _, _⟩ := hx_coord x hx
    rw [anisoDil_mul α₁ α₂ ht hτ, (hΛ_slice (mul_pos ht hτ)).1, (hΛ_slice (mul_pos ht hτ)).2,
      (hΛ_slice hτ).1, (hΛ_slice hτ).2, Real.mul_rpow ht.le hτ.le]
    exact ⟨by ring, by ring⟩
  have hΛ_eig : ∀ x ∈ U,
      (Λ₁ x = eigenvalueK1 φ x ∧ Λ₂ x = eigenvalueK2 φ x) ∨
        (Λ₁ x = eigenvalueK2 φ x ∧ Λ₂ x = eigenvalueK1 φ x) := by
    intro x hx
    obtain ⟨s, hs, t, ht, rfl, _, _⟩ := hx_coord x hx
    obtain ⟨hk11_h, hk22_h, hk12_h⟩ := hkhom (vec2 1 s) (hslice_mem s hs) t ht
    have hdisc_h : discriminantK φ (anisoDil α₁ α₂ t (vec2 1 s)) =
        (t ^ β) ^ 2 * discriminantK φ (vec2 1 s) := by
      simp only [discriminantK_def, hk11_h, hk22_h, hk12_h]; ring
    have htβ_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht β
    have hsqrt_h : Real.sqrt (discriminantK φ (anisoDil α₁ α₂ t (vec2 1 s))) =
        t ^ β * Real.sqrt (discriminantK φ (vec2 1 s)) := by
      rw [hdisc_h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htβ_pos.le]
    have hev1_h : eigenvalueK1 φ (anisoDil α₁ α₂ t (vec2 1 s)) =
        t ^ β * eigenvalueK1 φ (vec2 1 s) := by
      simp only [eigenvalueK1_def, hk11_h, hk22_h, hsqrt_h]; ring
    have hev2_h : eigenvalueK2 φ (anisoDil α₁ α₂ t (vec2 1 s)) =
        t ^ β * eigenvalueK2 φ (vec2 1 s) := by
      simp only [eigenvalueK2_def, hk11_h, hk22_h, hsqrt_h]; ring
    rw [(hΛ_slice ht).1, (hΛ_slice ht).2, hev1_h, hev2_h]
    have hr_sign : r s = Real.sqrt (discriminantK φ (vec2 1 s)) ∨
        r s = -Real.sqrt (discriminantK φ (vec2 1 s)) := by
      have hsq : r s ^ 2 = Real.sqrt (discriminantK φ (vec2 1 s)) ^ 2 := by
        rw [hr_sq s hs, Real.sq_sqrt (discriminantK_nonneg φ (vec2 1 s))]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hr_sign with hrp | hrn
    · left
      simp only [lam₁, lam₂, p, eigenvalueK1_def, eigenvalueK2_def, hrp, and_self]
    · right
      simp only [lam₁, lam₂, p, eigenvalueK1_def, eigenvalueK2_def, hrn]
      exact ⟨by ring, by ring⟩
  have hslice_ell : ∀ s ∈ Icc c d, s ≠ σ → IsEllipticPoint φ (vec2 1 s) := by
    intro s hs hsne
    by_contra hnot
    have hmem_closed : vec2 1 s ∈ sectorVClosed α₁ α₂ c d :=
      mem_sectorVClosed_iff.mpr ⟨s, hs, 1, zero_lt_one, (anisoDil_one α₁ α₂ (vec2 1 s)).symm⟩
    have hmem_ray : vec2 1 s ∈ {x | ∃ t : ℝ, 0 < t ∧ x = anisoDil α₁ α₂ t (vec2 1 σ)} := by
      rw [← hnonell]; exact ⟨hmem_closed, hnot⟩
    rcases hmem_ray with ⟨t, ht, heq⟩
    have h0 : (1 : ℝ) = t ^ α₁ := by
      simpa [anisoDil_def] using congrArg (fun v : R2 ↦ v 0) heq
    have ht1 : t = 1 := by
      have hpow := congrArg (fun r : ℝ ↦ r ^ (1 / α₁)) h0
      rw [Real.one_rpow, ← Real.rpow_mul ht.le, mul_one_div_cancel hα₁.ne', Real.rpow_one] at hpow
      exact hpow.symm
    have h1 : s = σ := by
      simpa [anisoDil_def, ht1] using congrArg (fun v : R2 ↦ v 1) heq
    exact hsne h1
  have hlam_slice_same : ∀ s ∈ Icc c d, s ≠ σ →
      (0 < lam₁ s ∧ 0 < lam₂ s) ∨ (lam₁ s < 0 ∧ lam₂ s < 0) := by
    intro s hs hsne
    have hs_ab : s ∈ Ioo a b := ⟨lt_of_lt_of_le hac hs.1, lt_of_le_of_lt hs.2 hdb⟩
    have hell := hslice_ell s hs hsne
    have hφ_at : ContDiffAt ℝ 2 φ (vec2 1 s) :=
      (hφ.contDiffAt (hU.mem_nhds (hslice_mem s hs_ab))).of_le (by norm_num)
    have hsign := (elliptic_point_eigenvalueK1_eigenvalueK2 (hslice_mem s hs_ab) hφ_at hell).1
    have hΛs := hΛ_eig (vec2 1 s) (hslice_mem s hs_ab)
    have hΛ1_eq : Λ₁ (vec2 1 s) = lam₁ s := by
      simpa [anisoDil_one] using (hΛ_slice zero_lt_one).1
    have hΛ2_eq : Λ₂ (vec2 1 s) = lam₂ s := by
      simpa [anisoDil_one] using (hΛ_slice zero_lt_one).2
    rw [hΛ1_eq, hΛ2_eq] at hΛs
    rcases hΛs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hsign with ⟨p1, p2⟩ | ⟨n1, n2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hlam_slice_ne : ∀ s ∈ Icc c d, s ≠ σ → lam₁ s ≠ 0 ∧ lam₂ s ≠ 0 := by
    intro s hs hsne
    rcases hlam_slice_same s hs hsne with ⟨p1, p2⟩ | ⟨n1, n2⟩
    · exact ⟨p1.ne', p2.ne'⟩
    · exact ⟨n1.ne, n2.ne⟩
  have hdiff_on : AnalyticOnNhd ℝ (fun u ↦ lam₁ u - lam₂ u) (Ioo a b) :=
    fun u hu ↦ (hlam₁_an u hu).sub (hlam₂_an u hu)
  have hdiff_an : AnalyticAt ℝ (fun s ↦ lam₁ s - lam₂ s) σ := hdiff_on σ hσ_ab
  have hdiff_zero_case : (∀ᶠ s in 𝓝 σ, lam₁ s - lam₂ s = 0) →
      ∀ x ∈ sectorV α₁ α₂ a b, min |Λ₁ x| |Λ₂ x| = |Λ₁ x| := by
    intro heq0 x hx
    rcases mem_sectorV_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
    have hdiff_all : EqOn (fun u ↦ lam₁ u - lam₂ u) 0 (Ioo a b) :=
      hdiff_on.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_Ioo hσ_ab (heq0.filter_mono nhdsWithin_le_nhds).frequently
    rw [(hΛ_slice ht).1, (hΛ_slice ht).2, sub_eq_zero.mp (hdiff_all hs), min_self]
  have hpart_ii_side : ∀ {lo hi : ℝ → ℝ} {bound : ℝ}, 0 < bound →
      (∀ δ, 0 < δ → δ ≤ bound → Ioo (lo δ) (hi δ) ⊆ Icc c d \ {σ}) →
      (∀ δ₁ > 0, ∀ δ, 0 < δ → δ ≤ min δ₁ bound → Ioo (lo δ) (hi δ) ⊆ Ioo (σ - δ₁) (σ + δ₁)) →
      ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
        (∀ x ∈ sectorV α₁ α₂ (lo δ) (hi δ), min |Λ₁ x| |Λ₂ x| = |Λ₁ x|) ∨
          (∀ x ∈ sectorV α₁ α₂ (lo δ) (hi δ), min |Λ₁ x| |Λ₂ x| = |Λ₂ x|) := by
    intro lo hi bound hb hsub_cd hsub_ball
    rcases hdiff_an.eventually_eq_zero_or_eventually_ne_zero with heq0 | hne0
    · refine ⟨bound, hb, fun δ hδ hδle ↦ Or.inl fun x hx ↦ hdiff_zero_case heq0 x ?_⟩
      rcases mem_sectorV_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
      have hs' := (hsub_cd δ hδ hδle hs).1
      exact mem_sectorV_iff.mpr
        ⟨s, ⟨lt_of_lt_of_le hac hs'.1, lt_of_le_of_lt hs'.2 hdb⟩, t, ht, rfl⟩
    · rcases Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne0) with ⟨δ₁, hδ₁, hball⟩
      rw [Real.ball_eq_Ioo] at hball
      refine ⟨min δ₁ bound, lt_min hδ₁ hb, fun δ hδ hδle ↦ ?_⟩
      have hcd_δ := hsub_cd δ hδ (le_trans hδle (min_le_right _ _))
      have hsub_ab : Ioo (lo δ) (hi δ) ⊆ Ioo a b := fun s hs ↦
        ⟨lt_of_lt_of_le hac (hcd_δ hs).1.1, lt_of_le_of_lt (hcd_δ hs).1.2 hdb⟩
      exact min_abs_const_on_Ioo (fun s hs ↦ hlam₁_an s (hsub_ab hs))
        (fun s hs ↦ hlam₂_an s (hsub_ab hs))
        (fun s hs ↦ @hball s (hsub_ball δ₁ hδ₁ δ hδ hδle hs) (hcd_δ hs).2)
        (fun s hs ↦ hlam_slice_same s (hcd_δ hs).1 (hcd_δ hs).2)
        (@hΛ_slice)
  have hpart_ii_left : c < σ → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      (∀ x ∈ sectorV α₁ α₂ (σ - δ) σ, min |Λ₁ x| |Λ₂ x| = |Λ₁ x|) ∨
        (∀ x ∈ sectorV α₁ α₂ (σ - δ) σ, min |Λ₁ x| |Λ₂ x| = |Λ₂ x|) := fun hcσ_lt ↦
    hpart_ii_side (sub_pos.mpr hcσ_lt)
      (fun _ _ hδle _ hs ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2, hσd]⟩, hs.2.ne⟩)
      (fun δ₁ hδ₁ _ _ hδle _ hs ↦
        ⟨by linarith [hs.1, min_le_left δ₁ (σ - c)], by linarith [hs.2, hδ₁]⟩)
  have hpart_ii_right : σ < d → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      (∀ x ∈ sectorV α₁ α₂ σ (σ + δ), min |Λ₁ x| |Λ₂ x| = |Λ₁ x|) ∨
        (∀ x ∈ sectorV α₁ α₂ σ (σ + δ), min |Λ₁ x| |Λ₂ x| = |Λ₂ x|) := fun hσd_lt ↦
    hpart_ii_side (sub_pos.mpr hσd_lt)
      (fun _ _ hδle _ hs ↦ ⟨⟨by linarith [hs.1, hcσ], by linarith [hs.2]⟩, hs.1.ne'⟩)
      (fun δ₁ hδ₁ _ _ hδle _ hs ↦
        ⟨by linarith [hs.1, hδ₁], by linarith [hs.2, min_le_left δ₁ (d - σ)]⟩)
  have hpart_iii : ∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ ∃ D : ℝ, 0 < D ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        (c < σ → ∀ s ∈ Ioo (σ - δ) σ, ∀ t : ℝ, 0 < t →
          D * t ^ β * |s - σ| ^ n₁ ≤
            min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))|) ∧
        (σ < d → ∀ s ∈ Ioo σ (σ + δ), ∀ t : ℝ, 0 < t →
          D * t ^ β * |s - σ| ^ n₂ ≤
            min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))|) := by
    by_cases hcd_eq : c = d
    · refine ⟨1, 1, le_rfl, le_rfl, 1, zero_lt_one, 1, zero_lt_one, fun _ _ _ ↦ ⟨?_, ?_⟩⟩
      · intro hcσ_lt
        linarith
      · intro hσd_lt
        linarith
    · have hcd : c < d := lt_of_le_of_ne (le_trans hcσ hσd) hcd_eq
      have hσ_ab : σ ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have hex_pt : ∃ s₁ ∈ Icc c d, s₁ ≠ σ := by
        rcases lt_or_eq_of_le hcσ with hlt | rfl
        · exact ⟨c, ⟨le_rfl, hcd.le⟩, hlt.ne⟩
        · exact ⟨d, ⟨hcd.le, le_rfl⟩, hcd.ne'⟩
      obtain ⟨s₁, hs₁_cd, hs₁_ne⟩ := hex_pt
      have hs₁_ab : s₁ ∈ Ioo a b := ⟨by linarith [hs₁_cd.1], by linarith [hs₁_cd.2]⟩
      obtain ⟨hlam1_s₁, hlam2_s₁⟩ := hlam_slice_ne s₁ hs₁_cd hs₁_ne
      have hlam1_nloc : ¬ ∀ᶠ s in 𝓝 σ, lam₁ s = 0 := fun hloc ↦
        hlam1_s₁ (hlam₁_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo
          hσ_ab (hloc.filter_mono nhdsWithin_le_nhds).frequently hs₁_ab)
      have hlam2_nloc : ¬ ∀ᶠ s in 𝓝 σ, lam₂ s = 0 := fun hloc ↦
        hlam2_s₁ (hlam₂_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo
          hσ_ab (hloc.filter_mono nhdsWithin_le_nhds).frequently hs₁_ab)
      obtain ⟨m₁, g₁, hg1_an, hg1₀, hg1_eq⟩ :=
        (hlam₁_an σ hσ_ab).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hlam1_nloc
      obtain ⟨m₂, g₂, hg2_an, hg2₀, hg2_eq⟩ :=
        (hlam₂_an σ hσ_ab).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hlam2_nloc
      simp only [smul_eq_mul] at hg1_eq hg2_eq
      have hg1_cont : ∀ᶠ s in 𝓝 σ, |g₁ σ| / 2 ≤ |g₁ s| :=
        (continuousAt_const.eventually_lt hg1_an.continuousAt.abs
          (half_lt_self (abs_pos.mpr hg1₀))).mono fun _ h ↦ h.le
      have hg2_cont : ∀ᶠ s in 𝓝 σ, |g₂ σ| / 2 ≤ |g₂ s| :=
        (continuousAt_const.eventually_lt hg2_an.continuousAt.abs
          (half_lt_self (abs_pos.mpr hg2₀))).mono fun _ h ↦ h.le
      rcases Metric.mem_nhds_iff.mp (hg1_eq.and (hg2_eq.and (hg1_cont.and hg2_cont))) with
        ⟨δ₁, hδ₁, hball⟩
      rw [Real.ball_eq_Ioo] at hball
      set n := max 1 (max m₁ m₂)
      set D := min (|g₁ σ| / 2) (|g₂ σ| / 2)
      set δ₀ := min δ₁ 1
      have hD : 0 < D := lt_min (half_pos (abs_pos.mpr hg1₀)) (half_pos (abs_pos.mpr hg2₀))
      have hcore : ∀ s ∈ Ioo (σ - δ₀) (σ + δ₀), ∀ t : ℝ, 0 < t →
          D * t ^ β * |s - σ| ^ n ≤
            min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))| := by
        intro s hs t ht
        have hs' : s ∈ Ioo (σ - δ₁) (σ + δ₁) :=
          ⟨by linarith [hs.1, min_le_left δ₁ 1], by linarith [hs.2, min_le_left δ₁ 1]⟩
        obtain ⟨heq1, heq2, hb1, hb2⟩ := @hball s hs'
        have habs_lt : |s - σ| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hs.1, hs.2, min_le_right δ₁ 1]
        have hpow1 : |s - σ| ^ n ≤ |s - σ| ^ m₁ := pow_le_pow_of_le_one (abs_nonneg _) habs_lt
          (le_trans (le_max_left m₁ m₂) (le_max_right 1 _))
        have hpow2 : |s - σ| ^ n ≤ |s - σ| ^ m₂ := pow_le_pow_of_le_one (abs_nonneg _) habs_lt
          (le_trans (le_max_right m₁ m₂) (le_max_right 1 _))
        have hlam1_ge : D * |s - σ| ^ n ≤ |lam₁ s| := by
          rw [heq1, abs_mul, abs_pow, mul_comm (|s - σ| ^ m₁)]
          exact le_trans (mul_le_mul (min_le_left _ _) hpow1 (pow_nonneg (abs_nonneg _) _)
            (half_pos (abs_pos.mpr hg1₀)).le)
            (mul_le_mul_of_nonneg_right hb1 (pow_nonneg (abs_nonneg _) _))
        have hlam2_ge : D * |s - σ| ^ n ≤ |lam₂ s| := by
          rw [heq2, abs_mul, abs_pow, mul_comm (|s - σ| ^ m₂)]
          exact le_trans (mul_le_mul (min_le_right _ _) hpow2 (pow_nonneg (abs_nonneg _) _)
            (half_pos (abs_pos.mpr hg2₀)).le)
            (mul_le_mul_of_nonneg_right hb2 (pow_nonneg (abs_nonneg _) _))
        have htβ : 0 ≤ t ^ β := (Real.rpow_pos_of_pos ht β).le
        rw [(hΛ_slice ht).1, (hΛ_slice ht).2, abs_mul (t ^ β) (lam₁ s), abs_mul (t ^ β) (lam₂ s),
          abs_of_nonneg htβ, ← mul_min_of_nonneg _ _ htβ]
        calc
          D * t ^ β * |s - σ| ^ n = t ^ β * (D * |s - σ| ^ n) := by ring
          _ ≤ t ^ β * min |lam₁ s| |lam₂ s| :=
            mul_le_mul_of_nonneg_left (le_min hlam1_ge hlam2_ge) htβ
      refine ⟨n, n, le_max_left 1 _, le_max_left 1 _, D, hD, δ₀, lt_min hδ₁ zero_lt_one, ?_⟩
      intro δ _ hδle
      exact ⟨fun _ s hs t ht ↦ hcore s ⟨by linarith [hs.1], by linarith [hs.2]⟩ t ht,
        fun _ s hs t ht ↦ hcore s ⟨by linarith [hs.1], by linarith [hs.2]⟩ t ht⟩
  have hpart_iv : ∀ I : Set ℝ, IsCompact I → I ⊆ Icc c d \ {σ} →
      ∃ D_tilde : ℝ, 0 < D_tilde ∧ ∀ s ∈ I, ∀ t : ℝ, 0 < t →
        D_tilde * t ^ β ≤
          min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))| := by
    intro I hI hIsub
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · exact ⟨1, zero_lt_one, by simp⟩
    · have hI_ab : I ⊆ Ioo a b := fun s hs ↦
        ⟨lt_of_lt_of_le hac (hIsub hs).1.1, lt_of_le_of_lt (hIsub hs).1.2 hdb⟩
      have hcont : ContinuousOn (fun s ↦ min |lam₁ s| |lam₂ s|) I := by
        intro s hs
        have hc : ContinuousAt (fun u ↦ min |lam₁ u| |lam₂ u|) s :=
          ((hlam₁_an s (hI_ab hs)).continuousAt.abs).min
            ((hlam₂_an s (hI_ab hs)).continuousAt.abs)
        exact hc.continuousWithinAt
      obtain ⟨s₀, hs₀, hmin⟩ := hI.exists_isMinOn hIne hcont
      obtain ⟨h1_ne, h2_ne⟩ := hlam_slice_ne s₀ (hIsub hs₀).1 (hIsub hs₀).2
      set D_tilde := min |lam₁ s₀| |lam₂ s₀|
      refine ⟨D_tilde, lt_min (abs_pos.mpr h1_ne) (abs_pos.mpr h2_ne), fun s hs t ht ↦ ?_⟩
      have htβ : 0 ≤ t ^ β := (Real.rpow_pos_of_pos ht β).le
      rw [(hΛ_slice ht).1, (hΛ_slice ht).2, abs_mul (t ^ β) (lam₁ s), abs_mul (t ^ β) (lam₂ s),
        abs_of_nonneg htβ, ← mul_min_of_nonneg _ _ htβ, mul_comm D_tilde]
      exact mul_le_mul_of_nonneg_left (hmin hs) htβ
  exact ⟨Λ₁, Λ₂, hΛ_an.1, hΛ_an.2, hΛ_hom, hΛ_eig, hpart_ii_left, hpart_ii_right,
    hpart_iii, hpart_iv⟩

end Papers.arxiv_2204_11347

end

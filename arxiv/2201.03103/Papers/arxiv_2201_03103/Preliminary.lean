module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia De Pasquale, Kevin D. Smith,
   Francesco Bullo, Maria Elena Valcher, "Dual Seminorms, Ergodic Coefficients and
   Semicontraction Theory", arXiv:2201.03103 (v3), https://arxiv.org/abs/2201.03103. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03103.SeminormCore

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Preliminary Lemmas on Induced Matrix Seminorms and Ergodicity Coefficients

Formalization of the unit-sphere characterization of generalized $\ell_p$ ergodicity coefficients
(Section II-B,  / ), the properties of induced
matrix seminorms (Section III-A, ), and prior ergodicity-coefficient
and Dobrushin span bounds for `arXiv:2201.03103v3` (*Dual Seminorms, Ergodic Coefficients and
Semicontraction Theory*) under standard Lean axioms.

Part  of  (conditional vector submultiplicativity on
`(seminormKernel s)ᗮ`) is already proved in `Papers.arxiv_2201_03103.SeminormCore` as
`inducedSeminorm_mulVec_le`.

## Main declarations

* `inducedSeminorm_mul_le_of_transpose_invariant`: left submultiplicativity
  $\seminorm{BA} \le \seminorm{B}\seminorm{A}$ under $A^\top \mathcal{K} \subseteq \mathcal{K}$,
  with $2 \times 2$ sharpness counterexample `exists_not_inducedSeminorm_mul_le_left`.
* `inducedSeminorm_eq_sSup_unconstrained`: unconstrained characterization
  $\seminorm{A} = \sup_{s(x) \le 1} s(Ax)$ under $A \mathcal{K} \subseteq \mathcal{K}$.
* `inducedSeminorm_mulVec_le_of_isKernelInvariant`: unconstrained vector
  submultiplicativity $s(Ax) \le \seminorm{A} s(x)$ under $A \mathcal{K} \subseteq \mathcal{K}$.
* `inducedSeminorm_mul_le`: right submultiplicativity
  $\seminorm{AB} \le \seminorm{A}\seminorm{B}$ under $A \mathcal{K} \subseteq \mathcal{K}$,
  with $2 \times 2$ sharpness counterexample `exists_not_inducedSeminorm_mul_le`.
* `ergodicityCoeffLpSubspace_eq_sSup_unitSphere`: equality of
  `ergodicityCoeffLpSubspace p K A` with the unit-sphere supremum when `K ≠ ⊤`.
* `ergodicityCoeffLp_le_lpMatrixNorm_transpose_sub_vecMulVec`: rank-one deflation upper bound.
* `stochErgodicityCoeffLp_one_eq`: equality of $\tau_1(A)$ with the row-variation formula and
  Dobrushin's ergodicity coefficient.
* `weightedSeminorm_infty_completeIncidence_eq_spanSeminorm`,
  `inducedSeminorm_weightedSeminorm_infty_completeIncidence_le`: identification of the
  $\ell_\infty$ $C_n^\top$-weighted seminorm with `Matrix.spanSeminorm` and the bound
  $\seminorm{A} \le \tau_1(A)$.

## Source correspondence

`main.tex` (`arXiv:2201.03103` v3):
* Section II-B (, , lines 372–389):
  `ergodicityCoeffLpSubspace_eq_sSup_unitSphere`.
* Section III-A (, parts , ,
  , , , lines 811–858):
  `inducedSeminorm_mulVec_le` (in `SeminormCore`), `inducedSeminorm_mul_le_of_transpose_invariant`,
  `inducedSeminorm_eq_sSup_unconstrained`, `inducedSeminorm_mulVec_le_of_isKernelInvariant`,
  `inducedSeminorm_mul_le`.
-/

public section

open ENNReal Matrix Set Submodule

namespace Papers.arxiv_2201_03103

/-! ### 1. Properties of induced matrix seminorms (`lem:propertiesIMS`) -/

/-- Lemma , part : if
$A^\top \mathcal{K} \subseteq \mathcal{K}$, then $\seminorm{BA} \le \seminorm{B}\seminorm{A}$. -/
theorem inducedSeminorm_mul_le_of_transpose_invariant {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ))
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAT : ∀ w ∈ seminormKernel s, Aᵀ *ᵥ w ∈ seminormKernel s) :
    inducedSeminorm s (B * A) ≤ inducedSeminorm s B * inducedSeminorm s A := by
  obtain ⟨x, hxO, hxs, hmax⟩ := exists_isMaxOn_inducedSeminorm s (B * A)
  have hAxO : A *ᵥ x ∈ orthComplement (seminormKernel s) :=
    (forall_mem_orthComplement_mulVec_iff A).mpr hAT x hxO
  calc inducedSeminorm s (B * A) = s ((B * A) *ᵥ x) := hmax
    _ = s (B *ᵥ (A *ᵥ x)) := by rw [← mulVec_mulVec]
    _ ≤ inducedSeminorm s B * s (A *ᵥ x) := inducedSeminorm_mulVec_le s B hAxO
    _ ≤ inducedSeminorm s B * (inducedSeminorm s A * s x) :=
        mul_le_mul_of_nonneg_left (inducedSeminorm_mulVec_le s A hxO) (inducedSeminorm_nonneg s B)
    _ ≤ inducedSeminorm s B * (inducedSeminorm s A * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hxs (inducedSeminorm_nonneg s A))
          (inducedSeminorm_nonneg s B)
    _ = inducedSeminorm s B * inducedSeminorm s A := by rw [mul_one]

private lemma exists_not_inducedSeminorm_mul_le_witness :
    let R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let s : Seminorm ℝ (Fin 2 → ℝ) := weightedSeminorm 1 R
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
    IsKernelInvariant s A ∧ (∀ w ∈ seminormKernel s, Bᵀ *ᵥ w ∈ seminormKernel s) ∧
      ¬ inducedSeminorm s (B * A) ≤ inducedSeminorm s B * inducedSeminorm s A := by
  intro R s A B
  have hs_apply : ∀ x : Fin 2 → ℝ, s x = |x 0| := by
    intro x
    rw [weightedSeminorm_apply, PiLp.norm_eq_of_L1]
    simp [R, mulVec, dotProduct, Real.norm_eq_abs]
  have hA_inv : IsKernelInvariant s A := by
    intro w _
    rw [mem_seminormKernel_iff, hs_apply]
    simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hBT_inv : ∀ w ∈ seminormKernel s, Bᵀ *ᵥ w ∈ seminormKernel s := by
    intro w _
    rw [mem_seminormKernel_iff, hs_apply]
    simp [B, mulVec, dotProduct, Fin.sum_univ_two]
  have hw_ker : (![(0 : ℝ), 1] : Fin 2 → ℝ) ∈ seminormKernel s := by
    rw [mem_seminormKernel_iff, hs_apply]
    simp
  have hB_zero : inducedSeminorm s B = 0 := by
    obtain ⟨x, hxO, _, hmax⟩ := exists_isMaxOn_inducedSeminorm s B
    have hx1 : x 1 = 0 := by
      have hd := (mem_orthComplement_iff.mp hxO) ![(0 : ℝ), 1] hw_ker
      simpa [dotProduct, Fin.sum_univ_two] using hd
    rw [hmax, hs_apply]
    simp [B, mulVec, dotProduct, Fin.sum_univ_two, hx1]
  have hA_zero : inducedSeminorm s A = 0 := by
    obtain ⟨x, _, _, hmax⟩ := exists_isMaxOn_inducedSeminorm s A
    rw [hmax, hs_apply]
    simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hBA_ge : 1 ≤ inducedSeminorm s (B * A) := by
    let e₀ : Fin 2 → ℝ := ![1, 0]
    have he₀O : e₀ ∈ orthComplement (seminormKernel s) := by
      rw [mem_orthComplement_iff]
      intro w hw
      have hw0 : w 0 = 0 := by
        have := mem_seminormKernel_iff.mp hw
        rw [hs_apply, abs_eq_zero] at this
        exact this
      simp [e₀, dotProduct, Fin.sum_univ_two, hw0]
    have he₀s : s e₀ ≤ 1 := by
      rw [hs_apply]
      simp [e₀]
    have hBAe₀ : s ((B * A) *ᵥ e₀) = 1 := by
      rw [hs_apply]
      simp [A, B, e₀, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    exact hBAe₀ ▸ le_inducedSeminorm he₀O he₀s
  refine ⟨hA_inv, hBT_inv, ?_⟩
  rw [hB_zero, hA_zero, mul_zero]
  linarith

/-- Explicit $2 \times 2$ sharpness counterexample for : submultiplicativity
$\seminorm{BA} \le \seminorm{B}\seminorm{A}$ can fail without $A^\top \mathcal{K} \subseteq
\mathcal{K}$, even when $A \mathcal{K} \subseteq \mathcal{K}$ and
$B^\top \mathcal{K} \subseteq \mathcal{K}$. -/
theorem exists_not_inducedSeminorm_mul_le_left :
    ∃ (n : ℕ) (s : Seminorm ℝ (Fin n → ℝ)) (A B : Matrix (Fin n) (Fin n) ℝ),
      IsKernelInvariant s A ∧ (∀ w ∈ seminormKernel s, Bᵀ *ᵥ w ∈ seminormKernel s) ∧
        ¬ inducedSeminorm s (B * A) ≤ inducedSeminorm s B * inducedSeminorm s A :=
  ⟨2, _, _, _, exists_not_inducedSeminorm_mul_le_witness⟩

/-- Lemma , part : when
$A \mathcal{K} \subseteq \mathcal{K}$, $\seminorm{Ax} \le \seminorm{A}\seminorm{x}$ holds for
all $x \in \mathbb{R}^n$ without the orthogonality constraint $x \perp \mathcal{K}$. -/
theorem inducedSeminorm_mulVec_le_of_isKernelInvariant {n : ℕ} {s : Seminorm ℝ (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsKernelInvariant s A) (x : Fin n → ℝ) :
    s (A *ᵥ x) ≤ inducedSeminorm s A * s x := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hdecomp⟩ := exists_orth_decomp (seminormKernel s) x
  have hsx₂ : s x₂ = s x := by
    rw [hdecomp, seminorm_add_eq_of_mem_kernel hx₁]
  calc s (A *ᵥ x) = s (A *ᵥ x₁ + A *ᵥ x₂) := by rw [hdecomp, mulVec_add]
    _ = s (A *ᵥ x₂) := seminorm_add_eq_of_mem_kernel (hA x₁ hx₁)
    _ ≤ inducedSeminorm s A * s x₂ := inducedSeminorm_mulVec_le s A hx₂
    _ = inducedSeminorm s A * s x := by rw [hsx₂]

/-- Lemma , part : when
$A \mathcal{K} \subseteq \mathcal{K}$, the orthogonality constraint $x \perp \mathcal{K}$ in
the definition of $\seminorm{A}$ may be dropped: $\seminorm{A} = \sup_{s(x) \le 1} s(Ax)$. -/
theorem inducedSeminorm_eq_sSup_unconstrained {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsKernelInvariant s A) :
    inducedSeminorm s A = sSup {r : ℝ | ∃ x : Fin n → ℝ, s x ≤ 1 ∧ r = s (A *ᵥ x)} := by
  let U : Set ℝ := {r : ℝ | ∃ x : Fin n → ℝ, s x ≤ 1 ∧ r = s (A *ᵥ x)}
  have hU_le : ∀ r ∈ U, r ≤ inducedSeminorm s A := by
    rintro r ⟨x, hxs, rfl⟩
    calc s (A *ᵥ x) ≤ inducedSeminorm s A * s x :=
          inducedSeminorm_mulVec_le_of_isKernelInvariant hA x
      _ ≤ inducedSeminorm s A * 1 := mul_le_mul_of_nonneg_left hxs (inducedSeminorm_nonneg s A)
      _ = inducedSeminorm s A := mul_one _
  have hbdd : BddAbove U := ⟨inducedSeminorm s A, hU_le⟩
  refine le_antisymm ?_ (csSup_le ⟨s (A *ᵥ 0), ⟨0, by simp, rfl⟩⟩ hU_le)
  obtain ⟨x, _, hxs, hmax⟩ := exists_isMaxOn_inducedSeminorm s A
  rw [hmax]
  exact le_csSup hbdd ⟨x, hxs, rfl⟩

/-- Lemma , part : when
$A \mathcal{K} \subseteq \mathcal{K}$, $\seminorm{AB} \le \seminorm{A}\seminorm{B}$. -/
theorem inducedSeminorm_mul_le {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ))
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : IsKernelInvariant s A) :
    inducedSeminorm s (A * B) ≤ inducedSeminorm s A * inducedSeminorm s B := by
  obtain ⟨x, hxO, hxs, hmax⟩ := exists_isMaxOn_inducedSeminorm s (A * B)
  obtain ⟨y₁, hy₁, y₂, hy₂, hdecomp⟩ := exists_orth_decomp (seminormKernel s) (B *ᵥ x)
  have hsy₂ : s y₂ ≤ inducedSeminorm s B := by
    calc s y₂ = s (y₁ + y₂) := (seminorm_add_eq_of_mem_kernel hy₁).symm
      _ = s (B *ᵥ x) := by rw [← hdecomp]
      _ ≤ inducedSeminorm s B * s x := inducedSeminorm_mulVec_le s B hxO
      _ ≤ inducedSeminorm s B * 1 := mul_le_mul_of_nonneg_left hxs (inducedSeminorm_nonneg s B)
      _ = inducedSeminorm s B := mul_one _
  have hAy₁ : A *ᵥ y₁ ∈ seminormKernel s := hA y₁ hy₁
  calc inducedSeminorm s (A * B) = s ((A * B) *ᵥ x) := hmax
    _ = s (A *ᵥ (B *ᵥ x)) := by rw [← mulVec_mulVec]
    _ = s (A *ᵥ (y₁ + y₂)) := by rw [hdecomp]
    _ = s (A *ᵥ y₁ + A *ᵥ y₂) := by rw [mulVec_add]
    _ = s (A *ᵥ y₂) := seminorm_add_eq_of_mem_kernel hAy₁
    _ ≤ inducedSeminorm s A * s y₂ := inducedSeminorm_mulVec_le s A hy₂
    _ ≤ inducedSeminorm s A * inducedSeminorm s B :=
        mul_le_mul_of_nonneg_left hsy₂ (inducedSeminorm_nonneg s A)

/-- Explicit $2 \times 2$ sharpness counterexample for : submultiplicativity
$\seminorm{AB} \le \seminorm{A}\seminorm{B}$ can fail without kernel invariance
$A \mathcal{K} \subseteq \mathcal{K}$. -/
theorem exists_not_inducedSeminorm_mul_le :
    ∃ (n : ℕ) (s : Seminorm ℝ (Fin n → ℝ)) (A B : Matrix (Fin n) (Fin n) ℝ),
      ¬ inducedSeminorm s (A * B) ≤ inducedSeminorm s A * inducedSeminorm s B := by
  obtain ⟨_, _, hnot⟩ := exists_not_inducedSeminorm_mul_le_witness
  exact ⟨2, _, _, _, hnot⟩

/-! ### 2. Ergodicity coefficients and weighted seminorm bounds -/

/-- Unit-sphere characterization of the generalized $\ell_p$ ergodicity coefficient: when
$\mathcal{K} \ne \mathbb{R}^m$,
$\tau_p(\mathcal{K}, A) = \sup_{\|z\|_p = 1,\, z \perp \mathcal{K}} \|A^\top z\|_p$. -/
theorem ergodicityCoeffLpSubspace_eq_sSup_unitSphere {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : Submodule ℝ (Fin m → ℝ)} (hK : K ≠ ⊤) (A : Matrix (Fin m) (Fin n) ℝ) :
    ergodicityCoeffLpSubspace p K A =
      sSup {r : ℝ | ∃ z : Fin m → ℝ,
        ‖WithLp.toLp p z‖ = 1 ∧ z ∈ orthComplement K ∧ r = ‖WithLp.toLp p (Aᵀ *ᵥ z)‖} := by
  let S_le : Set ℝ := {r : ℝ | ∃ x : Fin m → ℝ,
    ‖WithLp.toLp p x‖ ≤ 1 ∧ x ∈ orthComplement K ∧ r = ‖WithLp.toLp p (Aᵀ *ᵥ x)‖}
  let S_eq : Set ℝ := {r : ℝ | ∃ z : Fin m → ℝ,
    ‖WithLp.toLp p z‖ = 1 ∧ z ∈ orthComplement K ∧ r = ‖WithLp.toLp p (Aᵀ *ᵥ z)‖}
  have hbdd_le : BddAbove S_le := by
    refine ⟨lpMatrixNorm p Aᵀ, ?_⟩
    rintro r ⟨x, hxp, _, rfl⟩
    calc ‖WithLp.toLp p (Aᵀ *ᵥ x)‖
        ≤ lpMatrixNorm p Aᵀ * ‖WithLp.toLp p x‖ := lpMatrixNorm_apply_le p Aᵀ x
      _ ≤ lpMatrixNorm p Aᵀ * 1 := mul_le_mul_of_nonneg_left hxp (lpMatrixNorm_nonneg p Aᵀ)
      _ = lpMatrixNorm p Aᵀ := mul_one _
  have hsub : S_eq ⊆ S_le := fun r ⟨z, hz1, hzK, hr⟩ ↦ ⟨z, hz1.le, hzK, hr⟩
  have hbdd_eq : BddAbove S_eq := hbdd_le.mono hsub
  have hex : ∃ y : Fin m → ℝ, y ∉ K := by
    by_contra! h
    apply hK
    ext y
    simp [h y]
  obtain ⟨y, hy⟩ := hex
  obtain ⟨y₁, hy₁, y₂, hy₂, hdecomp⟩ := exists_orth_decomp K y
  have hy₂0 : y₂ ≠ 0 := by
    rintro rfl
    apply hy
    simpa [hdecomp] using hy₁
  have hy₂_pos : 0 < ‖WithLp.toLp p y₂‖ :=
    norm_pos_iff.mpr fun h0 ↦ hy₂0 (congrArg WithLp.ofLp h0)
  let u : Fin m → ℝ := (‖WithLp.toLp p y₂‖)⁻¹ • y₂
  have hu_norm : ‖WithLp.toLp p u‖ = 1 := by
    rw [show WithLp.toLp p u = (‖WithLp.toLp p y₂‖)⁻¹ • WithLp.toLp p y₂ from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy₂_pos),
      inv_mul_cancel₀ hy₂_pos.ne']
  have huK : u ∈ orthComplement K := (orthComplement K).smul_mem _ hy₂
  have hne_eq : S_eq.Nonempty := ⟨‖WithLp.toLp p (Aᵀ *ᵥ u)‖, u, hu_norm, huK, rfl⟩
  rw [ergodicityCoeffLpSubspace_def]
  refine le_antisymm ?_ (csSup_le_csSup hbdd_le hne_eq hsub)
  refine csSup_le ⟨0, 0, by simp, (orthComplement K).zero_mem, by simp⟩ ?_
  rintro r ⟨x, hxp, hxK, rfl⟩
  by_cases hx0 : x = 0
  · subst hx0
    simp only [mulVec_zero, WithLp.toLp_zero, norm_zero]
    exact (norm_nonneg _).trans (le_csSup hbdd_eq ⟨u, hu_norm, huK, rfl⟩)
  · have hx_pos : 0 < ‖WithLp.toLp p x‖ :=
      norm_pos_iff.mpr fun h0 ↦ hx0 (congrArg WithLp.ofLp h0)
    let z : Fin m → ℝ := (‖WithLp.toLp p x‖)⁻¹ • x
    have hz_norm : ‖WithLp.toLp p z‖ = 1 := by
      rw [show WithLp.toLp p z = (‖WithLp.toLp p x‖)⁻¹ • WithLp.toLp p x from rfl,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ hx_pos.ne']
    have hzK : z ∈ orthComplement K := (orthComplement K).smul_mem _ hxK
    have hxz : x = ‖WithLp.toLp p x‖ • z := by
      dsimp only [z]
      rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    calc ‖WithLp.toLp p (Aᵀ *ᵥ x)‖
        = ‖WithLp.toLp p (‖WithLp.toLp p x‖ • (Aᵀ *ᵥ z))‖ := by
          nth_rw 1 [hxz]
          rw [mulVec_smul]
      _ = ‖WithLp.toLp p x‖ * ‖WithLp.toLp p (Aᵀ *ᵥ z)‖ := by
          rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hx_pos.le]
      _ ≤ 1 * ‖WithLp.toLp p (Aᵀ *ᵥ z)‖ := mul_le_mul_of_nonneg_right hxp (norm_nonneg _)
      _ = ‖WithLp.toLp p (Aᵀ *ᵥ z)‖ := one_mul _
      _ ≤ sSup S_eq := le_csSup hbdd_eq ⟨z, hz_norm, hzK, rfl⟩

/-- Deflation upper bound on $\ell_p$ ergodicity coefficients:
$\tau_p(v, A) \le \|(A - v c^\top)^\top\|_p$ for every $c \in \mathbb{R}^n$. -/
theorem ergodicityCoeffLp_le_lpMatrixNorm_transpose_sub_vecMulVec {m n : ℕ}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    ergodicityCoeffLp p v A ≤ lpMatrixNorm p (A - Matrix.vecMulVec v c)ᵀ := by
  obtain ⟨x, hxp, hxv, hmax⟩ := exists_isMaxOn_ergodicityCoeffLp p v A
  have heq : (A - Matrix.vecMulVec v c)ᵀ *ᵥ x = Aᵀ *ᵥ x := by
    rw [transpose_sub, transpose_vecMulVec, sub_mulVec, vecMulVec_mulVec, hxv]
    ext i
    simp
  rw [hmax, ← heq]
  calc ‖WithLp.toLp p ((A - Matrix.vecMulVec v c)ᵀ *ᵥ x)‖
      ≤ lpMatrixNorm p (A - Matrix.vecMulVec v c)ᵀ * ‖WithLp.toLp p x‖ :=
        lpMatrixNorm_apply_le _ _ _
    _ ≤ lpMatrixNorm p (A - Matrix.vecMulVec v c)ᵀ * 1 :=
        mul_le_mul_of_nonneg_left hxp (lpMatrixNorm_nonneg _ _)
    _ = lpMatrixNorm p (A - Matrix.vecMulVec v c)ᵀ := mul_one _

private lemma min_eq_half_add_sub_abs (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith

private lemma one_sub_sum_min_eq_half_sum_abs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) (i j : Fin n) :
    1 - ∑ k : Fin n, min (A i k) (A j k) = (1 / 2 : ℝ) * ∑ k : Fin n, |A i k - A j k| := by
  have hsum : ∑ k : Fin n, min (A i k) (A j k) =
      ((∑ k : Fin n, A i k) + (∑ k : Fin n, A j k) - ∑ k : Fin n, |A i k - A j k|) / 2 := by
    simp_rw [min_eq_half_add_sub_abs, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [hsum, Matrix.sum_row_of_mem_rowStochastic hA i, Matrix.sum_row_of_mem_rowStochastic hA j]
  ring

/-- For a row-stochastic matrix $A$, $\tau_1(A)$ equals both the maximum half-$\ell_1$ row
difference and Dobrushin's ergodicity coefficient. -/
theorem stochErgodicityCoeffLp_one_eq {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) :
    stochErgodicityCoeffLp 1 A =
      (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin n × Fin n ↦ ∑ k : Fin n, |A p.1 k - A p.2 k|) ∧
      stochErgodicityCoeffLp 1 A = Matrix.dobrushinCoeff A := by
  let f : Fin n × Fin n → ℝ := fun p ↦ ∑ k : Fin n, |A p.1 k - A p.2 k|
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨p₀, hp₀⟩ := Finset.univ_nonempty (α := Fin n × Fin n)
    exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (Finset.le_sup' f hp₀)
  have hhalf_sup : (1 / 2 : ℝ) * M =
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ (1 / 2 : ℝ) * f p) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      have hMp : M = f p₀ := hp₀
      rw [hMp]
      exact Finset.le_sup' (fun p : Fin n × Fin n ↦ (1 / 2 : ℝ) * f p) (Finset.mem_univ p₀)
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ p)) (by norm_num)
  have hfirst : stochErgodicityCoeffLp 1 A = (1 / 2 : ℝ) * M := by
    rw [stochErgodicityCoeffLp_def]
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hxp, hxv, hmax⟩ := exists_isMaxOn_ergodicityCoeffLp 1 (onesVec n) A
      rw [hmax, PiLp.norm_eq_of_L1]
      simp only [Real.norm_eq_abs]
      have hx_norm : ∑ i : Fin n, |x i| ≤ 1 := by
        rw [PiLp.norm_eq_of_L1] at hxp
        simpa [Real.norm_eq_abs] using hxp
      have hx_sum : ∑ i : Fin n, x i = 0 := by
        simp only [dotProduct, onesVec_apply, one_mul] at hxv
        exact hxv
      let xp : Fin n → ℝ := fun i ↦ max (x i) 0
      let xm : Fin n → ℝ := fun i ↦ max (-x i) 0
      have hxp_nonneg : ∀ i, 0 ≤ xp i := fun i ↦ le_max_right _ _
      have hxm_nonneg : ∀ i, 0 ≤ xm i := fun i ↦ le_max_right _ _
      have hsub : ∀ i, xp i - xm i = x i := by
        intro i
        rcases le_total 0 (x i) with hi | hi
        · simp [xp, xm, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
        · simp [xp, xm, max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]
      have hadd : ∀ i, xp i + xm i = |x i| := by
        intro i
        rcases le_total 0 (x i) with hi | hi
        · simp [xp, xm, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), abs_of_nonneg hi]
        · simp [xp, xm, max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), abs_of_nonpos hi]
      let s : ℝ := ∑ i : Fin n, xp i
      have hs_eq : ∑ i : Fin n, xm i = s := by
        have h1 : (∑ i : Fin n, xp i) - (∑ i : Fin n, xm i) = 0 := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [hsub]
          exact hx_sum
        linarith
      have hs_two : 2 * s = ∑ i : Fin n, |x i| := by
        have h1 : (∑ i : Fin n, xp i) + (∑ i : Fin n, xm i) = ∑ i : Fin n, |x i| := by
          rw [← Finset.sum_add_distrib]
          simp_rw [hadd]
        linarith [hs_eq]
      have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hxp_nonneg i
      have hs_le : s ≤ 1 / 2 := by linarith
      by_cases hs0 : s = 0
      · have hxp0 : ∀ i : Fin n, xp i = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hxp_nonneg j).mp hs0 i (Finset.mem_univ i)
        have hxm0 : ∀ i : Fin n, xm i = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hxm_nonneg j).mp (hs_eq.trans hs0) i
            (Finset.mem_univ i)
        have hx0 : x = 0 := funext fun i ↦ by
          have hi := hsub i
          rw [hxp0 i, hxm0 i, sub_zero] at hi
          exact hi.symm
        simp only [hx0, mulVec_zero, Pi.zero_apply, abs_zero, Finset.sum_const_zero]
        exact mul_nonneg (by norm_num) hM_nonneg
      · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
        have hcoord : ∀ k : Fin n,
            s * (Aᵀ *ᵥ x) k = ∑ i : Fin n, ∑ j : Fin n, xp i * xm j * (A i k - A j k) := by
          intro k
          have hAx : (Aᵀ *ᵥ x) k =
              (∑ i : Fin n, xp i * A i k) - (∑ j : Fin n, xm j * A j k) := by
            simp only [mulVec, dotProduct, transpose_apply]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← hsub i]
            ring
          rw [hAx, mul_sub]
          have h1 : s * (∑ i : Fin n, xp i * A i k) =
              ∑ i : Fin n, ∑ j : Fin n, xp i * xm j * A i k := by
            rw [← hs_eq, Finset.sum_mul, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          have h2 : s * (∑ j : Fin n, xm j * A j k) =
              ∑ i : Fin n, ∑ j : Fin n, xp i * xm j * A j k := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [h1, h2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hbound : s * ∑ k : Fin n, |(Aᵀ *ᵥ x) k| ≤ s * (s * M) := by
          rw [Finset.mul_sum]
          calc ∑ k : Fin n, s * |(Aᵀ *ᵥ x) k|
              = ∑ k : Fin n, |s * (Aᵀ *ᵥ x) k| := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [abs_mul, abs_of_pos hs_pos]
            _ = ∑ k : Fin n, |∑ i : Fin n, ∑ j : Fin n, xp i * xm j * (A i k - A j k)| := by
                simp_rw [hcoord]
            _ ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                  xp i * xm j * |A i k - A j k| := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                rw [abs_mul, abs_of_nonneg (mul_nonneg (hxp_nonneg i) (hxm_nonneg j))]
            _ = ∑ i : Fin n, ∑ j : Fin n,
                  xp i * xm j * (∑ k : Fin n, |A i k - A j k|) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
            _ ≤ ∑ i : Fin n, ∑ j : Fin n, xp i * xm j * M := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                exact mul_le_mul_of_nonneg_left
                  (Finset.le_sup' f (Finset.mem_univ (i, j)))
                  (mul_nonneg (hxp_nonneg i) (hxm_nonneg j))
            _ = s * (s * M) := by
                have hsum : (∑ i : Fin n, ∑ j : Fin n, xp i * xm j) = s * s := by
                  simp_rw [← Finset.mul_sum, hs_eq, ← Finset.sum_mul]
                  rfl
                simp_rw [← Finset.sum_mul]
                rw [hsum, mul_assoc]
        have hstep : ∑ k : Fin n, |(Aᵀ *ᵥ x) k| ≤ s * M :=
          le_of_mul_le_mul_left hbound hs_pos
        exact hstep.trans (mul_le_mul_of_nonneg_right hs_le hM_nonneg)
    · rw [hhalf_sup]
      refine Finset.sup'_le _ _ fun p _ ↦ ?_
      let e₁ : Fin n → ℝ := Pi.single p.1 (1 : ℝ)
      let e₂ : Fin n → ℝ := Pi.single p.2 (1 : ℝ)
      let x : Fin n → ℝ := (1 / 2 : ℝ) • (e₁ - e₂)
      have hxp : ‖WithLp.toLp 1 x‖ ≤ 1 := by
        rw [PiLp.norm_eq_of_L1]
        simp only [Real.norm_eq_abs]
        calc ∑ i : Fin n, |x i|
            ≤ ∑ i : Fin n, (1 / 2 : ℝ) * (|e₁ i| + |e₂ i|) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simp only [x, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              exact mul_le_mul_of_nonneg_left (abs_sub (e₁ i) (e₂ i)) (by norm_num)
          _ = (1 / 2 : ℝ) * ((∑ i : Fin n, |e₁ i|) + ∑ i : Fin n, |e₂ i|) := by
              simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = 1 := by
              have h1 : ∀ q : Fin n, ∑ i : Fin n, |(Pi.single q (1 : ℝ) : Fin n → ℝ) i| = 1 := by
                intro q
                simp [Pi.single_apply, apply_ite abs]
              rw [h1 p.1, h1 p.2]
              norm_num
      have hxv : dotProduct (onesVec n) x = 0 := by
        simp only [x, dotProduct, onesVec_apply, one_mul, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have h1 : ∀ q : Fin n, ∑ i : Fin n, (Pi.single q (1 : ℝ) : Fin n → ℝ) i = 1 := by
          intro q
          simp [Pi.single_apply]
        rw [h1 p.1, h1 p.2]
        ring
      have hval : ‖WithLp.toLp 1 (Aᵀ *ᵥ x)‖ = (1 / 2 : ℝ) * ∑ k : Fin n, |A p.1 k - A p.2 k| := by
        rw [PiLp.norm_eq_of_L1]
        simp only [Real.norm_eq_abs]
        have hcoord : ∀ k : Fin n, (Aᵀ *ᵥ x) k = (1 / 2 : ℝ) * (A p.1 k - A p.2 k) := by
          intro k
          simp only [x, mulVec, dotProduct, transpose_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul]
          have h1 : ∀ q : Fin n,
              ∑ i : Fin n, A i k * (Pi.single q (1 : ℝ) : Fin n → ℝ) i = A q k := by
            intro q
            simp [Pi.single_apply]
          have hterm : ∀ i : Fin n, A i k * ((1 / 2 : ℝ) * (e₁ i - e₂ i)) =
              (1 / 2 : ℝ) * (A i k * e₁ i - A i k * e₂ i) := fun i ↦ by ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
          dsimp only [e₁, e₂]
          rw [h1 p.1, h1 p.2]
        simp_rw [hcoord, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Finset.mul_sum]
      exact hval ▸ le_ergodicityCoeffLp 1 hxp hxv
  refine ⟨hfirst, hfirst.trans ?_⟩
  rw [hhalf_sup, Matrix.dobrushinCoeff_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) (Finset.sup'_le _ _ fun p _ ↦ ?_)
  · rw [← one_sub_sum_min_eq_half_sum_abs hA p.1 p.2]
    exact Finset.le_sup' (fun xy : Fin n × Fin n ↦ 1 - ∑ z : Fin n, min (A xy.1 z) (A xy.2 z))
      (Finset.mem_univ p)
  · rw [one_sub_sum_min_eq_half_sum_abs hA p.1 p.2]
    exact Finset.le_sup' (fun p : Fin n × Fin n ↦ (1 / 2 : ℝ) * f p) (Finset.mem_univ p)

/-- The $\ell_\infty$ $C_n^\top$-weighted seminorm equals `Matrix.spanSeminorm`. -/
theorem weightedSeminorm_infty_completeIncidence_eq_spanSeminorm {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) :
    weightedSeminorm ∞ (completeIncidenceMatrix n)ᵀ x = Matrix.spanSeminorm x := by
  rw [weightedSeminorm_apply, PiLp.norm_eq_ciSup]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun e ↦ ?_
    change ‖((completeIncidenceMatrix n)ᵀ *ᵥ x) e‖ ≤ Matrix.spanSeminorm x
    rw [transpose_completeIncidenceMatrix_mulVec, Real.norm_eq_abs]
    exact Matrix.abs_sub_le_spanSeminorm x e.1 e.2
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    rw [Matrix.spanSeminorm_def, hi, hj]
    have h1 : ‖((completeIncidenceMatrix n)ᵀ *ᵥ x) (i, j)‖ = |x i - x j| := by
      rw [transpose_completeIncidenceMatrix_mulVec, Real.norm_eq_abs]
    have hle : |x i - x j| ≤
        ⨆ e : Fin n × Fin n, ‖(WithLp.toLp ∞ ((completeIncidenceMatrix n)ᵀ *ᵥ x)) e‖ := by
      rw [← h1]
      exact le_ciSup
        (Finite.bddAbove_range
          (f := fun e : Fin n × Fin n ↦ ‖(WithLp.toLp ∞ ((completeIncidenceMatrix n)ᵀ *ᵥ x)) e‖))
        (i, j)
    exact (le_abs_self (x i - x j)).trans hle

/-- For a row-stochastic matrix $A$, the $C_n^\top$-weighted $\ell_\infty$ induced seminorm is
bounded above by Dobrushin's ergodicity coefficient $\tau_1(A)$. -/
theorem inducedSeminorm_weightedSeminorm_infty_completeIncidence_le {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) :
    inducedSeminorm (weightedSeminorm ∞ (completeIncidenceMatrix n)ᵀ) A ≤
      Matrix.dobrushinCoeff A := by
  obtain ⟨x, _, hxs, hmax⟩ :=
    exists_isMaxOn_inducedSeminorm (weightedSeminorm ∞ (completeIncidenceMatrix n)ᵀ) A
  rw [hmax, weightedSeminorm_infty_completeIncidence_eq_spanSeminorm]
  rw [weightedSeminorm_infty_completeIncidence_eq_spanSeminorm] at hxs
  calc Matrix.spanSeminorm (A *ᵥ x)
      ≤ Matrix.dobrushinCoeff A * Matrix.spanSeminorm x :=
        Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul hA x
    _ ≤ Matrix.dobrushinCoeff A * 1 :=
        mul_le_mul_of_nonneg_left hxs (Matrix.dobrushinCoeff_nonneg hA)
    _ = Matrix.dobrushinCoeff A := mul_one _

end Papers.arxiv_2201_03103

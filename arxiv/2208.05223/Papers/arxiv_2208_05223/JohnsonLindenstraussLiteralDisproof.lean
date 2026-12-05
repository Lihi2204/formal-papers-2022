module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Modular Bourgain-Tzafriri Restricted Invertibility Conjectures and Johnson-Lindenstrauss
   Flattening Conjecture", arXiv:2208.05223 (v1), https://arxiv.org/abs/2208.05223. Original
   paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2208_05223.ModularJohnsonLindenstrauss

/-!
# Literal Upper-Bound Disproof for Modular Johnson–Lindenstrauss

This module analyzes the literal $(1 - \varepsilon)$ upper bound printed in Problem 2.5 and
Conjecture 2.6 of K. Mahesh Krishna, *Modular Bourgain-Tzafriri Restricted Invertibility
Conjectures and Johnson-Lindenstrauss Flattening Conjecture* (`arXiv:2208.05223v1`):

- By partial-order antisymmetry in a unital $C^*$-algebra, imposing $(1 - \varepsilon)$ on both
  sides forces exact scaled isometry on all pairwise differences
  (`isLiteralModularJLMatrix_iff_eq`).
- At $\mathcal{A} = \mathbb{C}$ on $\{0, e_1, \dots, e_N\} \subseteq \mathbb{C}^N$, real
  orthogonality forces $N \le 2 m$ (`le_two_mul_of_isLiteralModularJLMatrix_complex`), refuting the
  literal $(1 - \varepsilon)$ conjecture even at $\mathcal{A} = \mathbb{C}$
  (`not_literalModularJohnsonLindenstraussConjectureFor_complex`,
  `not_literalModularJohnsonLindenstraussConjecture`) and forcing a linear lower bound
  $M \le 2 m + 1$ for any admissible rate in Problem 2.5
  (`linear_lower_bound_of_isLiteralModularJLRateFor_complex`,
  `not_isLiteralModularJLRateFor_log_complex`).

## Main declarations

- `Papers.«arxiv-2208.05223».IsLiteralModularJLMatrix`,
  `Papers.«arxiv-2208.05223».isLiteralModularJLMatrix_def`,
  `Papers.«arxiv-2208.05223».isLiteralModularJLMatrix_iff_eq`,
  `Papers.«arxiv-2208.05223».IsLiteralModularJLRateFor`,
  `Papers.«arxiv-2208.05223».LiteralModularJohnsonLindenstraussConjectureFor`,
  `Papers.«arxiv-2208.05223».LiteralModularJohnsonLindenstraussConjectureForMulVec`,
  `Papers.«arxiv-2208.05223».LiteralModularJohnsonLindenstraussConjecture`,
  `Papers.«arxiv-2208.05223».le_two_mul_of_isLiteralModularJLMatrix_complex`,
  `Papers.«arxiv-2208.05223».not_literalModularJohnsonLindenstraussConjectureFor_complex`,
  `Papers.«arxiv-2208.05223».not_literalModularJohnsonLindenstraussConjectureForMulVec_complex`,
  `Papers.«arxiv-2208.05223».not_literalModularJohnsonLindenstraussConjecture`,
  `Papers.«arxiv-2208.05223».not_isLiteralModularJLRateFor_log_complex`,
  `Papers.«arxiv-2208.05223».linear_lower_bound_of_isLiteralModularJLRateFor_complex`.

## Source correspondence

`RESTRICTED.tex` (`arXiv:2208.05223v1`), Section 2:
- Problem 2.5 (`\label{MODULARPROBLEM}`, lines 198–207):
  `IsLiteralModularJLRateFor`, `not_isLiteralModularJLRateFor_log_complex`,
  `linear_lower_bound_of_isLiteralModularJLRateFor_complex`.
- Conjecture 2.6 (`\label{MJLC}`, lines 209–219):
  `LiteralModularJohnsonLindenstraussConjectureFor`,
  `LiteralModularJohnsonLindenstraussConjecture`,
  `le_two_mul_of_isLiteralModularJLMatrix_complex`,
  `not_literalModularJohnsonLindenstraussConjectureFor_complex`.

## Formalization notes

In `RESTRICTED.tex` (`arXiv:2208.05223v1`), Problem 2.5 (line 205)
and Conjecture 2.6 (line 217) print $(1 - \varepsilon)$ on both the lower and upper sides of the
modular inner-product distortion inequality instead of $(1 + \varepsilon)$ on the upper side. See
`Papers/arxiv-2208.05223/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix NNReal WithCStarModule

namespace Papers.arxiv_2208_05223

universe u

section LiteralBounds

/-- Literal `(1 - ε)` two-sided modular inner-product bounds (with `1 - ε` appearing on both the
lower and upper sides). -/
def IsLiteralModularJLMatrix {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {M N m : ℕ} (ε : ℝ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A))
    (B : Matrix (Fin m) (Fin N) A) : Prop :=
  ∀ j k : Fin M,
    (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
        modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) ∧
      modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) ≤
        (1 - ε) • modularInner (x j - x k) (x j - x k)

theorem isLiteralModularJLMatrix_def {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {M N m : ℕ} (ε : ℝ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A))
    (B : Matrix (Fin m) (Fin N) A) :
    IsLiteralModularJLMatrix ε x B =
      ∀ j k : Fin M,
        (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
            modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) ∧
          modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) ≤
            (1 - ε) • modularInner (x j - x k) (x j - x k) :=
  rfl

/-- By partial-order antisymmetry, `IsLiteralModularJLMatrix ε x B` collapses to exact `(1 - ε)`
scaling of every pairwise modular self-inner-product. -/
theorem isLiteralModularJLMatrix_iff_eq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {M N m : ℕ} {ε : ℝ} {x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)}
    {B : Matrix (Fin m) (Fin N) A} :
    IsLiteralModularJLMatrix ε x B ↔
      ∀ j k : Fin M,
        modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) =
          (1 - ε) • modularInner (x j - x k) (x j - x k) := by
  simp only [isLiteralModularJLMatrix_def]
  exact forall_congr' fun j ↦ forall_congr' fun k ↦
    ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Literal `(1 - ε)` upper-bound rate predicate for a unital `C*`-algebra `A`. -/
def IsLiteralModularJLRateFor (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ψ : ℝ → ℕ → ℝ) : Prop :=
  (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {M : ℕ}, 2 ≤ M → 0 < ψ ε M) ∧
    ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
        C * ψ ε M < (m : ℝ) →
        ∃ B : Matrix (Fin m) (Fin N) A, IsLiteralModularJLMatrix ε x B

theorem isLiteralModularJLRateFor_def (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ψ : ℝ → ℕ → ℝ) :
    IsLiteralModularJLRateFor A ψ =
      ((∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {M : ℕ}, 2 ≤ M → 0 < ψ ε M) ∧
        ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
          ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
            C * ψ ε M < (m : ℝ) →
            ∃ B : Matrix (Fin m) (Fin N) A, IsLiteralModularJLMatrix ε x B) :=
  rfl

/-- Literal `(1 - ε)` upper-bound modular Johnson–Lindenstrauss conjecture for a fixed unital
`C*`-algebra `A` (`matrixModHom` form). -/
def LiteralModularJohnsonLindenstraussConjectureFor (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
      C / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) →
      ∃ B : Matrix (Fin m) (Fin N) A, IsLiteralModularJLMatrix ε x B

theorem literalModularJohnsonLindenstraussConjectureFor_def (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    LiteralModularJohnsonLindenstraussConjectureFor A =
      ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
          C / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) →
          ∃ B : Matrix (Fin m) (Fin N) A, IsLiteralModularJLMatrix ε x B :=
  rfl

/-- Literal `(1 - ε)` upper-bound modular Johnson–Lindenstrauss conjecture (`matrixMulVecCLM`
form). -/
def LiteralModularJohnsonLindenstraussConjectureForMulVec (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
      C / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) →
      ∃ B : Matrix (Fin m) (Fin N) A,
        ∀ j k : Fin M,
          (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
              modularInner (matrixMulVecCLM B (x j - x k)) (matrixMulVecCLM B (x j - x k)) ∧
            modularInner (matrixMulVecCLM B (x j - x k)) (matrixMulVecCLM B (x j - x k)) ≤
              (1 - ε) • modularInner (x j - x k) (x j - x k)

theorem literalModularJohnsonLindenstraussConjectureForMulVec_def (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    LiteralModularJohnsonLindenstraussConjectureForMulVec A =
      ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
          C / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) →
          ∃ B : Matrix (Fin m) (Fin N) A,
            ∀ j k : Fin M,
              (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
                  modularInner (matrixMulVecCLM B (x j - x k))
                    (matrixMulVecCLM B (x j - x k)) ∧
                modularInner (matrixMulVecCLM B (x j - x k))
                    (matrixMulVecCLM B (x j - x k)) ≤
                  (1 - ε) • modularInner (x j - x k) (x j - x k) :=
  rfl

/-- Universe-polymorphic literal `(1 - ε)` upper-bound conjecture across all unital `C*`-algebras
in `Type u`. -/
def LiteralModularJohnsonLindenstraussConjecture : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    LiteralModularJohnsonLindenstraussConjectureFor A

theorem literalModularJohnsonLindenstraussConjecture_def :
    LiteralModularJohnsonLindenstraussConjecture.{u} =
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
        LiteralModularJohnsonLindenstraussConjectureFor A :=
  rfl

private lemma bessel_real_part_le_norm_sq {N m : ℕ}
    (u : Fin N → EuclideanSpace ℂ (Fin m))
    (hu_norm : ∀ r : Fin N, ‖u r‖ ^ 2 = 1)
    (hu_orth : ∀ r s : Fin N, r ≠ s → (⟪u r, u s⟫_ℂ).re = 0)
    (v : EuclideanSpace ℂ (Fin m)) :
    ∑ r : Fin N, (⟪v, u r⟫_ℂ).re ^ 2 ≤ ‖v‖ ^ 2 := by
  let a : Fin N → ℝ := fun r ↦ (⟪v, u r⟫_ℂ).re
  let w : EuclideanSpace ℂ (Fin m) := ∑ r : Fin N, (a r : ℂ) • u r
  have hre_self : ∀ z : EuclideanSpace ℂ (Fin m), (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hvw : (⟪v, w⟫_ℂ).re = ∑ r : Fin N, a r ^ 2 := by
    rw [show ⟪v, w⟫_ℂ = ∑ r : Fin N, (a r : ℂ) * ⟪v, u r⟫_ℂ by
      simp only [w, inner_sum, inner_smul_right (𝕜 := ℂ)]]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hww : ‖w‖ ^ 2 = ∑ r : Fin N, a r ^ 2 := by
    rw [← hre_self w]
    have hexp_w : ⟪w, w⟫_ℂ =
        ∑ r : Fin N, ∑ s : Fin N, (a s : ℂ) * (starRingEnd ℂ (a r : ℂ) * ⟪u r, u s⟫_ℂ) := by
      change ⟪∑ r : Fin N, (a r : ℂ) • u r, ∑ s : Fin N, (a s : ℂ) • u s⟫_ℂ = _
      rw [sum_inner]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [inner_smul_right (𝕜 := ℂ) ((a r : ℂ) • u r) (u s) (a s : ℂ),
        inner_smul_left (𝕜 := ℂ) (u r) (u s) (a r : ℂ)]
    rw [hexp_w, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.re_sum, Finset.sum_eq_single r]
    · simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hre_self (u r), hu_norm r]
      ring
    · intro s _ hsr
      have horth : (⟪u r, u s⟫_ℂ).re = 0 := hu_orth r s hsr.symm
      simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, horth, mul_zero]
    · intro hr
      exact (hr (Finset.mem_univ r)).elim
  have hsub : 0 ≤ ‖v - w‖ ^ 2 := sq_nonneg _
  have hexpand : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * (⟪v, w⟫_ℂ).re + ‖w‖ ^ 2 := by
    simpa using norm_sub_sq (𝕜 := ℂ) v w
  linarith

/-- **Dimension obstruction for the literal `(1 - ε)` upper bound at `A = ℂ`**: on the `(N + 1)`
points `Fin.cons 0 (stdBasis ℂ)` in `C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)`, if `ε < 1` and there exists a
matrix `B : Matrix (Fin m) (Fin N) ℂ` satisfying `IsLiteralModularJLMatrix ε x B`, then
`N ≤ 2 * m`. -/
theorem le_two_mul_of_isLiteralModularJLMatrix_complex {N m : ℕ} {ε : ℝ}
    (hε1 : ε < 1) {B : Matrix (Fin m) (Fin N) ℂ}
    (hB : IsLiteralModularJLMatrix ε
      (Fin.cons (0 : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) (fun r : Fin N ↦ stdBasis ℂ r)) B) :
    N ≤ 2 * m := by
  rw [isLiteralModularJLMatrix_iff_eq] at hB
  set c : ℝ := 1 - ε
  have hc_pos : 0 < c := sub_pos.mpr hε1
  let z : Fin N → EuclideanSpace ℂ (Fin m) :=
    fun r ↦ stdModComplexEquiv m (matrixModHom B (stdBasis ℂ r))
  have hsmul_real : ∀ (r : ℝ) (t : ℝ), r • ((t : ℝ) : ℂ) = ((r * t : ℝ) : ℂ) := fun r t ↦ by
    rw [Complex.real_smul]
    push_cast
    rfl
  have hz_norm : ∀ r : Fin N, ‖z r‖ ^ 2 = c := fun r ↦ by
    have h0 := hB r.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, sub_zero, modularInner_stdBasis_self] at h0
    rw [modularInner_self_eq_norm_sq_complex] at h0
    have h1 : (1 : ℂ) = ((1 : ℝ) : ℂ) := by norm_cast
    rw [h1, hsmul_real, mul_one] at h0
    exact_mod_cast h0
  have hz_sub : ∀ r s : Fin N, r ≠ s → ‖z r - z s‖ ^ 2 = 2 * c := fun r s hrs ↦ by
    have h1 := hB r.succ s.succ
    simp only [Fin.cons_succ] at h1
    have hbasis : modularInner (stdBasis ℂ r - stdBasis ℂ s) (stdBasis ℂ r - stdBasis ℂ s) =
        ((2 : ℝ) : ℂ) := by
      rw [modularInner_sub_left, modularInner_sub_right, modularInner_sub_right,
        modularInner_stdBasis_self, modularInner_stdBasis_self,
        modularInner_stdBasis_of_ne hrs, modularInner_stdBasis_of_ne hrs.symm]
      norm_num
    rw [hbasis, hsmul_real, map_sub, modularInner_self_eq_norm_sq_complex, map_sub] at h1
    have h2 : ‖z r - z s‖ ^ 2 = c * 2 := by exact_mod_cast h1
    linarith
  let scale : ℝ := (√c)⁻¹
  let u : Fin N → EuclideanSpace ℂ (Fin m) := fun r ↦ (scale : ℂ) • z r
  have hscale_sq : scale ^ 2 * c = 1 := by
    dsimp [scale]
    rw [inv_pow, Real.sq_sqrt hc_pos.le, inv_mul_cancel₀ hc_pos.ne']
  have hu_norm : ∀ r : Fin N, ‖u r‖ ^ 2 = 1 := fun r ↦ by
    simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hz_norm r,
      hscale_sq]
  have hu_orth : ∀ r s : Fin N, r ≠ s → (⟪u r, u s⟫_ℂ).re = 0 := fun r s hrs ↦ by
    have hzr : (⟪z r, z s⟫_ℂ).re = 0 := by
      have hexp : ‖z r - z s‖ ^ 2 = ‖z r‖ ^ 2 - 2 * (⟪z r, z s⟫_ℂ).re + ‖z s‖ ^ 2 := by
        simpa using norm_sub_sq (𝕜 := ℂ) (z r) (z s)
      linarith [hz_norm r, hz_norm s, hz_sub r s hrs]
    change (⟪(scale : ℂ) • z r, (scale : ℂ) • z s⟫_ℂ).re = 0
    rw [inner_smul_left (𝕜 := ℂ) (z r) ((scale : ℂ) • z s) (scale : ℂ),
      inner_smul_right (𝕜 := ℂ) (z r) (z s) (scale : ℂ)]
    simp [Complex.mul_re, hzr]
  have hcoord_re : ∀ i : Fin m, ∑ r : Fin N, (u r i).re ^ 2 ≤ 1 := fun i ↦ by
    let v : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single i 1
    have hv_norm : ‖v‖ ^ 2 = 1 := by simp [v]
    have hv_inner : ∀ r : Fin N, (⟪v, u r⟫_ℂ).re = (u r i).re := fun r ↦ by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hji
        simp [v, hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    simpa only [hv_norm, hv_inner] using bessel_real_part_le_norm_sq u hu_norm hu_orth v
  have hcoord_im : ∀ i : Fin m, ∑ r : Fin N, (u r i).im ^ 2 ≤ 1 := fun i ↦ by
    let v : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single i Complex.I
    have hv_norm : ‖v‖ ^ 2 = 1 := by simp [v]
    have hv_inner : ∀ r : Fin N, (⟪v, u r⟫_ℂ).re = (u r i).im := fun r ↦ by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [v, Complex.mul_re]
      · intro j _ hji
        simp [v, hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    simpa only [hv_norm, hv_inner] using bessel_real_part_le_norm_sq u hu_norm hu_orth v
  have hN_real : (N : ℝ) ≤ 2 * (m : ℝ) := by
    calc (N : ℝ) = ∑ r : Fin N, (1 : ℝ) := by simp
      _ = ∑ r : Fin N, ‖u r‖ ^ 2 := Finset.sum_congr rfl fun r _ ↦ (hu_norm r).symm
      _ = ∑ r : Fin N, ∑ i : Fin m, ((u r i).re ^ 2 + (u r i).im ^ 2) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
      _ = ∑ i : Fin m, (∑ r : Fin N, (u r i).re ^ 2 + ∑ r : Fin N, (u r i).im ^ 2) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
      _ ≤ ∑ _i : Fin m, ((1 : ℝ) + 1) :=
          Finset.sum_le_sum fun i _ ↦ add_le_add (hcoord_re i) (hcoord_im i)
      _ = 2 * (m : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact_mod_cast hN_real

private lemma exists_dim_gt_const_mul_log {C : ℝ} (hC : 0 < C) :
    ∃ m : ℕ, C * Real.log ((2 * m + 2 : ℕ) : ℝ) < (m : ℝ) := by
  let K : ℕ := max 2 ⌈8 * C⌉₊
  refine ⟨K ^ 2, ?_⟩
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left 2 ⌈8 * C⌉₊
  have h8C : 8 * C ≤ (K : ℝ) :=
    (Nat.le_ceil (8 * C)).trans (by exact_mod_cast le_max_right 2 ⌈8 * C⌉₊)
  set M_real : ℝ := ((2 * K ^ 2 + 2 : ℕ) : ℝ)
  have hM_pos : 0 < M_real := by positivity
  have hsqrt_pos : 0 < √M_real := Real.sqrt_pos.mpr hM_pos
  have hM_le : M_real ≤ (2 * (K : ℝ)) ^ 2 := by
    have hcast : M_real = 2 * (K : ℝ) ^ 2 + 2 := by dsimp [M_real]; push_cast; ring
    nlinarith
  have hsqrt_le : √M_real ≤ 2 * (K : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (K : ℝ))]
    exact Real.sqrt_le_sqrt hM_le
  have hlog_lt : Real.log M_real < 4 * (K : ℝ) := by
    have hsq : √M_real ^ 2 = M_real := Real.sq_sqrt hM_pos.le
    have hlog_eq : Real.log M_real = 2 * Real.log √M_real := by
      conv_lhs => rw [← hsq]
      rw [Real.log_pow]
      push_cast
      ring
    have hsub := Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hmul : C * Real.log M_real < C * (4 * (K : ℝ)) :=
    mul_lt_mul_of_pos_left hlog_lt hC
  have hbound : C * (4 * (K : ℝ)) ≤ (K : ℝ) ^ 2 / 2 := by nlinarith
  have hcast_m : ((K ^ 2 : ℕ) : ℝ) = (K : ℝ) ^ 2 := by push_cast; ring
  rw [hcast_m]
  nlinarith

/-- The literal `(1 - ε)` upper-bound version of the modular Johnson–Lindenstrauss flattening
conjecture is false even for the ground algebra `A = ℂ`. -/
theorem not_literalModularJohnsonLindenstraussConjectureFor_complex :
    ¬ LiteralModularJohnsonLindenstraussConjectureFor ℂ := by
  rintro ⟨C, hC, hConj⟩
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hC' : 0 < C / (1 / 2 : ℝ) ^ 2 := by positivity
  obtain ⟨m, hm⟩ := exists_dim_gt_const_mul_log hC'
  obtain ⟨B, hB⟩ := hConj hε0 hε1 (2 * m + 2) (2 * m + 1)
    (Fin.cons 0 (fun r : Fin (2 * m + 1) ↦ stdBasis ℂ r)) hm
  have hle := le_two_mul_of_isLiteralModularJLMatrix_complex hε1 hB
  omega

/-- The `matrixMulVecCLM` literal `(1 - ε)` upper-bound conjecture is likewise false at `A = ℂ`. -/
theorem not_literalModularJohnsonLindenstraussConjectureForMulVec_complex :
    ¬ LiteralModularJohnsonLindenstraussConjectureForMulVec ℂ := by
  intro h
  apply not_literalModularJohnsonLindenstraussConjectureFor_complex
  obtain ⟨C, hC, hConj⟩ := h
  refine ⟨C, hC, fun {ε} hε0 hε1 M N x {m} hm ↦ ?_⟩
  obtain ⟨B, hB⟩ := hConj hε0 hε1 M N x hm
  refine ⟨B, fun j k ↦ ?_⟩
  simpa only [matrixMulVecCLM_eq_matrixModHom] using hB j k

/-- The universe-polymorphic literal `(1 - ε)` upper-bound modular Johnson–Lindenstrauss conjecture
is false in `Type` (`u = 0`). -/
theorem not_literalModularJohnsonLindenstraussConjecture :
    ¬ LiteralModularJohnsonLindenstraussConjecture.{0} := fun h ↦
  not_literalModularJohnsonLindenstraussConjectureFor_complex (h ℂ)

/-- Under the literal `(1 - ε)` upper bound, the logarithmic rate `(ε, M) ↦ log M / ε ^ 2` is not
admissible even at `A = ℂ`. -/
theorem not_isLiteralModularJLRateFor_log_complex :
    ¬ IsLiteralModularJLRateFor ℂ (fun ε M ↦ Real.log (M : ℝ) / ε ^ 2) := by
  rintro ⟨_, C, hC, h⟩
  refine not_literalModularJohnsonLindenstraussConjectureFor_complex
    ⟨C, hC, fun {ε} hε0 hε1 M N x {m} hm ↦ h hε0 hε1 M N x ?_⟩
  have heq : C * (Real.log (M : ℝ) / ε ^ 2) = C / ε ^ 2 * Real.log (M : ℝ) := by ring
  rwa [heq]

/-- **Linear lower bound under the literal `(1 - ε)` upper bound at `A = ℂ`**: if
`IsLiteralModularJLRateFor ℂ ψ`, then there exists `C > 0` such that for every `0 < ε < 1`,
`M : ℕ` with `2 ≤ M`, and `m : ℕ` satisfying `C * ψ ε M < (m : ℝ)`, we have `M ≤ 2 * m + 1`.
In particular, the literal `(1 - ε)` upper bound in Problem 2.5 rules out every sublinear rate
`o(M)`. -/
theorem linear_lower_bound_of_isLiteralModularJLRateFor_complex {ψ : ℝ → ℕ → ℝ}
    (hψ : IsLiteralModularJLRateFor ℂ ψ) :
    ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {M : ℕ}, 2 ≤ M → ∀ {m : ℕ},
      C * ψ ε M < (m : ℝ) → M ≤ 2 * m + 1 := by
  obtain ⟨_, C, hC, hRate⟩ := hψ
  refine ⟨C, hC, fun {ε} hε0 hε1 {M} hM {m} hm ↦ ?_⟩
  have hM1 : M - 1 + 1 = M := by omega
  obtain ⟨B, hB⟩ := hRate hε0 hε1 (M - 1 + 1) (M - 1)
    (Fin.cons (0 : C⋆ᵐᵒᵈ(ℂ, Fin (M - 1) → ℂ)) (fun r : Fin (M - 1) ↦ stdBasis ℂ r))
    (by rwa [hM1])
  have hle := le_two_mul_of_isLiteralModularJLMatrix_complex hε1 hB
  omega

end LiteralBounds

end Papers.arxiv_2208_05223

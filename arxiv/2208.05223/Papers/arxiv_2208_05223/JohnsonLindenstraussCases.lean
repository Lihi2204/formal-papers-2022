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

public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2208_05223.JohnsonLindenstraussLiteralDisproof

import PaperLib.Probability.Concentration.JohnsonLindenstrauss

/-!
# Unconditional Positive Cases and Structural Permanence for Modular Johnson–Lindenstrauss

This module proves unconditional positive cases and structural closure properties for Section 2 of
K. Mahesh Krishna, *Modular Bourgain-Tzafriri Restricted Invertibility Conjectures and
Johnson-Lindenstrauss Flattening Conjecture* (`arXiv:2208.05223v1`), and re-exports the literal
`(1 - \varepsilon)` disproof from
`Papers/arxiv-2208.05223/JohnsonLindenstraussLiteralDisproof.lean`.

## Main declarations

- `Papers.«arxiv-2208.05223».modularJohnsonLindenstraussConjectureFor_complex`,
  `Papers.«arxiv-2208.05223».modularJohnsonLindenstraussConjectureForMulVec_complex`,
  `Papers.«arxiv-2208.05223».isModularJLRateFor_complex`,
  `Papers.«arxiv-2208.05223».isPosModularJLRateFor_complex`,
  `Papers.«arxiv-2208.05223».exists_optimalModularJLRateFor_complex`,
  `Papers.«arxiv-2208.05223».wstarAlgebra_and_modularJL_complex`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjectureFor.pi`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjectureForMulVec.pi`,
  `Papers.«arxiv-2208.05223».modularJohnsonLindenstraussConjectureFor_pi_complex`,
  `Papers.«arxiv-2208.05223».invariantBasisNumber_and_modularJL_pi_complex`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjectureFor.prod`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjectureForMulVec.prod`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjectureFor.iff_of_starAlgEquiv`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjectureForMulVec.iff_of_starAlgEquiv`,
  `Papers.«arxiv-2208.05223».exists_nontrivial_modularJL_witness`.

## Source correspondence

`RESTRICTED.tex` (`arXiv:2208.05223v1`), Section 2:
- Problem 2.5 (`\label{MODULARPROBLEM}`, lines 198–207): `isModularJLRateFor_complex`,
  `isPosModularJLRateFor_complex`.
- Conjecture 2.6 (`\label{MJLC}`, lines 209–219):
  `modularJohnsonLindenstraussConjectureFor_complex`, `ModularJohnsonLindenstraussConjectureFor.pi`,
  `modularJohnsonLindenstraussConjectureFor_pi_complex`,
  `ModularJohnsonLindenstraussConjectureFor.prod`,
  `ModularJohnsonLindenstraussConjectureFor.iff_of_starAlgEquiv`,
  `exists_nontrivial_modularJL_witness`.
- Remark 2.7(i) (lines 220–222): `invariantBasisNumber_and_modularJL_pi_complex`,
  `wstarAlgebra_and_modularJL_complex`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix NNReal WithCStarModule

namespace Papers.arxiv_2208_05223

section ComplexAndProducts

private noncomputable def complexRealEmbed {N : ℕ}
    (u : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) : EuclideanSpace ℝ (Fin (2 * N)) :=
  WithLp.toLp 2 fun p : Fin (2 * N) ↦
    let q := finProdFinEquiv.symm p
    if q.1 = 0 then (u q.2).re else (u q.2).im

private lemma complexRealEmbed_add {N : ℕ} (u v : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) :
    complexRealEmbed (u + v) = complexRealEmbed u + complexRealEmbed v := by
  ext p
  simp only [complexRealEmbed, PiLp.add_apply, PiLp.toLp_apply, WithCStarModule.add_apply]
  split_ifs <;> simp

private lemma complexRealEmbed_sub {N : ℕ} (u v : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) :
    complexRealEmbed (u - v) = complexRealEmbed u - complexRealEmbed v := by
  ext p
  simp only [complexRealEmbed, PiLp.sub_apply, PiLp.toLp_apply, WithCStarModule.sub_apply]
  split_ifs <;> simp

private lemma complexRealEmbed_neg {N : ℕ} (u : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) :
    complexRealEmbed (-u) = -complexRealEmbed u := by
  ext p
  simp only [complexRealEmbed, PiLp.neg_apply, PiLp.toLp_apply, WithCStarModule.neg_apply]
  split_ifs <;> simp

private lemma complexRealEmbed_smul_real {N : ℕ} (a : ℝ) (u : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) :
    complexRealEmbed ((a : ℂ) • u) = a • complexRealEmbed u := by
  ext p
  simp only [complexRealEmbed, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
    WithCStarModule.smul_apply]
  split_ifs <;> simp

private lemma norm_sq_complexRealEmbed {N : ℕ} (u : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) :
    ‖complexRealEmbed u‖ ^ 2 = ‖stdModComplexEquiv N u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsum : (∑ p : Fin (2 * N), ‖complexRealEmbed u p‖ ^ 2) =
      ∑ q : Fin 2 × Fin N, ‖complexRealEmbed u (finProdFinEquiv q)‖ ^ 2 :=
    (Equiv.sum_comp finProdFinEquiv fun p ↦ ‖complexRealEmbed u p‖ ^ 2).symm
  rw [hsum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, stdModComplexEquiv_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h0 : complexRealEmbed u (finProdFinEquiv (0, j)) = (u j).re := by
    simp only [complexRealEmbed, PiLp.toLp_apply, Equiv.symm_apply_apply, ↓reduceIte]
  have h1 : complexRealEmbed u (finProdFinEquiv (1, j)) = (u j).im := by
    simp only [complexRealEmbed, PiLp.toLp_apply, Equiv.symm_apply_apply, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, ↓reduceIte]
  rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

private lemma exists_modularJL_complex_fortyEight {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) {m : ℕ}
    (hm : (48 : ℝ) / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ)) :
    ∃ B : Matrix (Fin m) (Fin N) ℂ, IsModularJLFlatteningMatrix ε x B := by
  by_cases hM : 2 ≤ M
  · have h2M : 2 ≤ 2 * M := by omega
    have hlog2M : Real.log ((2 * M : ℕ) : ℝ) ≤ 2 * Real.log (M : ℝ) := by
      have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
      rw [hcast, Real.log_mul two_ne_zero (by positivity)]
      linarith [Real.log_le_log two_pos hM_ge2]
    have hm_dg : 4 * Real.log ((2 * M : ℕ) : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ (m : ℝ) := by
      have hsq6 : ε ^ 2 / 6 ≤ ε ^ 2 / 2 - ε ^ 3 / 3 := by
        have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε; nlinarith
      have hM1 : (1 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * M by omega)
      have hlog_pos : 0 ≤ 4 * Real.log ((2 * M : ℕ) : ℝ) := by positivity [Real.log_pos hM1]
      calc 4 * Real.log ((2 * M : ℕ) : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3)
          ≤ 4 * Real.log ((2 * M : ℕ) : ℝ) / (ε ^ 2 / 6) :=
            div_le_div_of_nonneg_left hlog_pos (by positivity) hsq6
        _ = 24 / ε ^ 2 * Real.log ((2 * M : ℕ) : ℝ) := by ring
        _ ≤ 24 / ε ^ 2 * (2 * Real.log (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2M (by positivity)
        _ = 48 / ε ^ 2 * Real.log (M : ℝ) := by ring
        _ ≤ (m : ℝ) := hm.le
    let y : Fin (2 * M) → EuclideanSpace ℝ (Fin (2 * N)) := fun s ↦
      let q := finProdFinEquiv.symm s
      if q.1 = 0 then complexRealEmbed (x q.2) else complexRealEmbed (Complex.I • x q.2)
    obtain ⟨φ, hφ⟩ :=
      ProbabilityTheory.exists_linearMap_johnsonLindenstrauss h2M hε0 hε1 hm_dg y
    let Ψ : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ) → Fin m → ℂ := fun v r ↦
      ((1 / √2 : ℝ) : ℂ) *
        ((φ (complexRealEmbed v) r : ℂ) - Complex.I * (φ (complexRealEmbed (Complex.I • v)) r : ℂ))
    let B : Matrix (Fin m) (Fin N) ℂ := fun r l ↦ Ψ (stdBasis ℂ l) r
    have hΨ_add : ∀ u v r, Ψ (u + v) r = Ψ u r + Ψ v r := fun u v r ↦ by
      simp only [Ψ, smul_add, complexRealEmbed_add, map_add, PiLp.add_apply, Complex.ofReal_add]
      ring
    have hΨ_I : ∀ v r, Ψ (Complex.I • v) r = Complex.I * Ψ v r := fun v r ↦ by
      have hII : Complex.I • (Complex.I • v) = -v := by
        rw [← mul_smul, Complex.I_mul_I, neg_one_smul]
      simp only [Ψ, hII, complexRealEmbed_neg, map_neg, PiLp.neg_apply, Complex.ofReal_neg]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination
        ((1 / √2 : ℝ) : ℂ) * (φ (complexRealEmbed (Complex.I • v)) r : ℂ) * hI2
    have hΨ_smul : ∀ (c : ℂ) v r, Ψ (c • v) r = c * Ψ v r := fun c v r ↦ by
      have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
      conv_lhs => rw [hc, add_smul, mul_smul]
      conv_rhs => rw [hc]
      rw [hΨ_add]
      have hreal : ∀ (a : ℝ) (w : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)), Ψ ((a : ℂ) • w) r = (a : ℂ) * Ψ w r :=
        fun a w ↦ by
          have hcomm : Complex.I • ((a : ℂ) • w) = (a : ℂ) • (Complex.I • w) := by
            rw [← mul_smul, ← mul_smul, mul_comm]
          simp only [Ψ, hcomm, complexRealEmbed_smul_real, map_smul, PiLp.smul_apply, smul_eq_mul,
            Complex.ofReal_mul]
          ring
      rw [hreal c.re v, hreal c.im (Complex.I • v), hΨ_I]; ring
    have hΨ_sum : ∀ (s : Finset (Fin N)) (f : Fin N → C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) (r : Fin m),
        Ψ (∑ l ∈ s, f l) r = ∑ l ∈ s, Ψ (f l) r := fun s f r ↦ by
      induction s using Finset.induction_on with
      | empty =>
        have h0 : Ψ 0 r = 0 := by simpa using hΨ_smul 0 0 r
        simp [h0]
      | @insert l s hl ih => rw [Finset.sum_insert hl, hΨ_add, ih, Finset.sum_insert hl]
    have hB_eq : ∀ (v : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) (r : Fin m), matrixModHom B v r = Ψ v r :=
      fun v r ↦ by
        conv_rhs => rw [eq_sum_smul_stdBasis v]
        rw [hΨ_sum, matrixModHom_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsmul_eq : (v l • stdBasis ℂ l : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) =
            (v l : ℂ) • stdBasis ℂ l := rfl
        rw [hsmul_eq, hΨ_smul]
    have hnorm_Ψ : ∀ v : C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ),
        ‖stdModComplexEquiv m (matrixModHom B v)‖ ^ 2 =
          (‖φ (complexRealEmbed v)‖ ^ 2 + ‖φ (complexRealEmbed (Complex.I • v))‖ ^ 2) / 2 :=
      fun v ↦ by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [stdModComplexEquiv_apply, hB_eq v r]
        set a : ℝ := φ (complexRealEmbed v) r
        set b : ℝ := φ (complexRealEmbed (Complex.I • v)) r
        change ‖((1 / √2 : ℝ) : ℂ) * ((a : ℂ) - Complex.I * (b : ℂ))‖ ^ 2 =
          (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
        have hw : (a : ℂ) - Complex.I * (b : ℂ) = ⟨a, -b⟩ := by apply Complex.ext <;> simp
        rw [hw, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs]; ring
    refine ⟨B, fun j k ↦ ?_⟩
    set v := x j - x k
    have hy0 : ∀ i : Fin M, y (finProdFinEquiv (0, i)) = complexRealEmbed (x i) := fun i ↦ by
      simp only [y, Equiv.symm_apply_apply, ↓reduceIte]
    have hy1 : ∀ i : Fin M, y (finProdFinEquiv (1, i)) =
        complexRealEmbed (Complex.I • x i) := fun i ↦ by
      simp only [y, Equiv.symm_apply_apply, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    have h0_bounds := hφ (finProdFinEquiv (0, j)) (finProdFinEquiv (0, k))
    rw [hy0 j, hy0 k, ← map_sub, ← complexRealEmbed_sub, norm_sq_complexRealEmbed] at h0_bounds
    have h1_bounds := hφ (finProdFinEquiv (1, j)) (finProdFinEquiv (1, k))
    have hI_sub : Complex.I • x j - Complex.I • x k = Complex.I • v := (smul_sub _ _ _).symm
    have hnorm_Iv : ‖stdModComplexEquiv N (Complex.I • v)‖ ^ 2 =
        ‖stdModComplexEquiv N v‖ ^ 2 := by
      rw [map_smul, norm_smul, Complex.norm_I, one_mul]
    rw [hy1 j, hy1 k, ← map_sub, ← complexRealEmbed_sub, hI_sub,
      norm_sq_complexRealEmbed, hnorm_Iv] at h1_bounds
    have hreal_lo : (1 - ε) * ‖stdModComplexEquiv N v‖ ^ 2 ≤
        ‖stdModComplexEquiv m (matrixModHom B v)‖ ^ 2 := by
      rw [hnorm_Ψ v]; linarith [h0_bounds.1, h1_bounds.1]
    have hreal_hi : ‖stdModComplexEquiv m (matrixModHom B v)‖ ^ 2 ≤
        (1 + ε) * ‖stdModComplexEquiv N v‖ ^ 2 := by
      rw [hnorm_Ψ v]; linarith [h0_bounds.2, h1_bounds.2]
    have hsmul_c : ∀ (r t : ℝ), r • ((t : ℝ) : ℂ) = ((r * t : ℝ) : ℂ) := fun r t ↦ by
      rw [Complex.real_smul]; push_cast; rfl
    rw [modularInner_self_eq_norm_sq_complex, modularInner_self_eq_norm_sq_complex,
      hsmul_c, hsmul_c]
    exact ⟨Complex.real_le_real.mpr hreal_lo, Complex.real_le_real.mpr hreal_hi⟩
  · refine ⟨0, fun j k ↦ ?_⟩
    have hjk : j = k := Fin.ext (by omega); subst hjk; simp

/-- **Unconditional Modular Johnson–Lindenstrauss Flattening Theorem at `A = ℂ`**: the repaired
`(1 + ε)` modular Johnson–Lindenstrauss flattening conjecture holds unconditionally over `ℂ` (with
explicit universal constant `C = 48`). -/
theorem modularJohnsonLindenstraussConjectureFor_complex :
    ModularJohnsonLindenstraussConjectureFor ℂ :=
  ⟨48, by positivity, fun {_} hε0 hε1 M N x {_} hm ↦
    exists_modularJL_complex_fortyEight hε0 hε1 M N x hm⟩

/-- Unconditional validity of `ModularJohnsonLindenstraussConjectureForMulVec ℂ`. -/
theorem modularJohnsonLindenstraussConjectureForMulVec_complex :
    ModularJohnsonLindenstraussConjectureForMulVec ℂ :=
  modularJohnsonLindenstraussConjectureForMulVec_iff_modHom.mpr
    modularJohnsonLindenstraussConjectureFor_complex

/-- The logarithmic rate `(ε, M) ↦ log M / ε ^ 2` is unconditionally admissible for `ℂ` in the
repaired modular Johnson–Lindenstrauss flattening problem. -/
theorem isModularJLRateFor_complex :
    IsModularJLRateFor ℂ (fun ε M ↦ Real.log (M : ℝ) / ε ^ 2) :=
  (isModularJLRateFor_log_div_sq_iff ℂ).mpr modularJohnsonLindenstraussConjectureFor_complex

/-- The strictly positive logarithmic rate `(ε, M) ↦ log (max M 2) / ε ^ 2` is unconditionally
admissible for `ℂ` in Problem 2.5. -/
theorem isPosModularJLRateFor_complex :
    IsPosModularJLRateFor ℂ (fun ε M ↦ Real.log (max M 2 : ℝ) / ε ^ 2) :=
  (isPosModularJLRateFor_log_max_two_div_sq_iff ℂ).mpr
    modularJohnsonLindenstraussConjectureFor_complex

/-- **Non-vacuity of Problem 2.5 optimality at `A = ℂ`**: `ℂ` unconditionally admits an
optimal strictly positive modular Johnson–Lindenstrauss rate function under standard Lean
axioms. -/
theorem exists_optimalModularJLRateFor_complex :
    ∃ φ : ℝ → ℕ → ℝ, IsOptimalModularJLRateFor ℂ φ :=
  exists_optimalModularJLRateFor_of_isPosModularJLRateFor isPosModularJLRateFor_complex

/-- `ℂ` simultaneously satisfies `WStarAlgebra ℂ` (with self-predual via `InnerProductSpace.toDual`)
and `ModularJohnsonLindenstraussConjectureFor ℂ`. -/
theorem wstarAlgebra_and_modularJL_complex :
    WStarAlgebra ℂ ∧ ModularJohnsonLindenstraussConjectureFor ℂ :=
  ⟨⟨⟨ℂ, inferInstance, inferInstance, inferInstance, ⟨(InnerProductSpace.toDual ℂ ℂ).symm⟩⟩⟩,
    modularJohnsonLindenstraussConjectureFor_complex⟩

private def HasJLOpConj {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (op : ∀ (m N : ℕ), Matrix (Fin m) (Fin N) A → C⋆ᵐᵒᵈ(A, Fin N → A) → C⋆ᵐᵒᵈ(A, Fin m → A)) :
    Prop :=
  ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
      C / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) →
      ∃ B : Matrix (Fin m) (Fin N) A,
        ∀ j k : Fin M,
          (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
              modularInner (op m N B (x j - x k)) (op m N B (x j - x k)) ∧
            modularInner (op m N B (x j - x k)) (op m N B (x j - x k)) ≤
              (1 + ε) • modularInner (x j - x k) (x j - x k)

private lemma jlOpConj_pi {ι : Type*} [Fintype ι] {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {opA : ∀ (m N : ℕ), Matrix (Fin m) (Fin N) A → C⋆ᵐᵒᵈ(A, Fin N → A) → C⋆ᵐᵒᵈ(A, Fin m → A)}
    {opPi : ∀ (m N : ℕ),
      Matrix (Fin m) (Fin N) (ι → A) → C⋆ᵐᵒᵈ(ι → A, Fin N → ι → A) → C⋆ᵐᵒᵈ(ι → A, Fin m → ι → A)}
    (hop : ∀ (s : ι) (m N : ℕ) (B : Matrix (Fin m) (Fin N) (ι → A))
      (Bs : Matrix (Fin m) (Fin N) A), (∀ r l, Bs r l = B r l s) →
      ∀ (v : C⋆ᵐᵒᵈ(ι → A, Fin N → ι → A)) (r : Fin m),
        opPi m N B v r s =
          opA m N Bs ((WithCStarModule.equiv A (Fin N → A)).symm (fun l ↦ v l s)) r)
    (hA : HasJLOpConj opA) : HasJLOpConj opPi := by
  obtain ⟨C, hC, hConj⟩ := hA
  refine ⟨C, hC, fun {ε} hε0 hε1 M N x {m} hm ↦ ?_⟩
  let xs : ι → Fin M → C⋆ᵐᵒᵈ(A, Fin N → A) := fun s j ↦
    (WithCStarModule.equiv A (Fin N → A)).symm (fun l ↦ x j l s)
  choose Bs hBs using fun s : ι ↦ hConj hε0 hε1 M N (xs s) hm
  let B : Matrix (Fin m) (Fin N) (ι → A) := fun r l s ↦ Bs s r l
  refine ⟨B, fun j k ↦ ?_⟩
  have horig : ∀ s : ι,
      modularInner (x j - x k) (x j - x k) s =
        modularInner (xs s j - xs s k) (xs s j - xs s k) := fun s ↦ by
    rw [modularInner_eq_sum, modularInner_eq_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [xs, WithCStarModule.equiv_symm_pi_apply]
  have himg : ∀ s : ι,
      modularInner (opPi m N B (x j - x k)) (opPi m N B (x j - x k)) s =
        modularInner (opA m N (Bs s) (xs s j - xs s k))
          (opA m N (Bs s) (xs s j - xs s k)) := fun s ↦ by
    rw [modularInner_eq_sum, modularInner_eq_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hv : (WithCStarModule.equiv A (Fin N → A)).symm (fun l ↦ (x j - x k) l s) =
        xs s j - xs s k := by ext l; simp [xs, WithCStarModule.equiv_symm_pi_apply]
    simp only [Pi.mul_apply, Pi.star_apply, hop s m N B (Bs s) (fun _ _ ↦ rfl) (x j - x k) r, hv]
  rw [Pi.le_def, Pi.le_def]
  exact ⟨fun s ↦ by simpa only [Pi.smul_apply, horig s, himg s] using (hBs s j k).1,
    fun s ↦ by simpa only [Pi.smul_apply, horig s, himg s] using (hBs s j k).2⟩

private lemma jlOpConj_prod {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {opA : ∀ (m N : ℕ), Matrix (Fin m) (Fin N) A → C⋆ᵐᵒᵈ(A, Fin N → A) → C⋆ᵐᵒᵈ(A, Fin m → A)}
    {opB : ∀ (m N : ℕ), Matrix (Fin m) (Fin N) B → C⋆ᵐᵒᵈ(B, Fin N → B) → C⋆ᵐᵒᵈ(B, Fin m → B)}
    {opP : ∀ (m N : ℕ),
      Matrix (Fin m) (Fin N) (A × B) → C⋆ᵐᵒᵈ(A × B, Fin N → A × B) → C⋆ᵐᵒᵈ(A × B, Fin m → A × B)}
    (hop1 : ∀ (m N : ℕ) (MAB : Matrix (Fin m) (Fin N) (A × B))
      (MA : Matrix (Fin m) (Fin N) A), (∀ r l, MA r l = (MAB r l).1) →
      ∀ (v : C⋆ᵐᵒᵈ(A × B, Fin N → A × B)) (r : Fin m),
        (opP m N MAB v r).1 =
          opA m N MA ((WithCStarModule.equiv A (Fin N → A)).symm (fun l ↦ (v l).1)) r)
    (hop2 : ∀ (m N : ℕ) (MAB : Matrix (Fin m) (Fin N) (A × B))
      (MB : Matrix (Fin m) (Fin N) B), (∀ r l, MB r l = (MAB r l).2) →
      ∀ (v : C⋆ᵐᵒᵈ(A × B, Fin N → A × B)) (r : Fin m),
        (opP m N MAB v r).2 =
          opB m N MB ((WithCStarModule.equiv B (Fin N → B)).symm (fun l ↦ (v l).2)) r)
    (hA : HasJLOpConj opA) (hB : HasJLOpConj opB) : HasJLOpConj opP := by
  obtain ⟨CA, hCA, hConjA⟩ := hA
  obtain ⟨CB, hCB, hConjB⟩ := hB
  refine ⟨max CA CB, lt_max_of_lt_left hCA, fun {ε} hε0 hε1 M N x {m} hm ↦ ?_⟩
  have hlog_nonneg : 0 ≤ Real.log (M : ℝ) / ε ^ 2 :=
    div_nonneg (Real.log_natCast_nonneg M) (sq_nonneg ε)
  have hmA : CA / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) := by
    have hle := mul_le_mul_of_nonneg_right (le_max_left CA CB) hlog_nonneg
    linarith [show CA / ε ^ 2 * Real.log (M : ℝ) = CA * (Real.log (M : ℝ) / ε ^ 2) by ring,
      show max CA CB / ε ^ 2 * Real.log (M : ℝ) = max CA CB * (Real.log (M : ℝ) / ε ^ 2) by ring]
  have hmB : CB / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) := by
    have hle := mul_le_mul_of_nonneg_right (le_max_right CA CB) hlog_nonneg
    linarith [show CB / ε ^ 2 * Real.log (M : ℝ) = CB * (Real.log (M : ℝ) / ε ^ 2) by ring,
      show max CA CB / ε ^ 2 * Real.log (M : ℝ) = max CA CB * (Real.log (M : ℝ) / ε ^ 2) by ring]
  let xA : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A) := fun j ↦
    (WithCStarModule.equiv A (Fin N → A)).symm (fun l ↦ (x j l).1)
  let xB : Fin M → C⋆ᵐᵒᵈ(B, Fin N → B) := fun j ↦
    (WithCStarModule.equiv B (Fin N → B)).symm (fun l ↦ (x j l).2)
  obtain ⟨MA, hMA⟩ := hConjA hε0 hε1 M N xA hmA
  obtain ⟨MB, hMB⟩ := hConjB hε0 hε1 M N xB hmB
  let MAB : Matrix (Fin m) (Fin N) (A × B) := fun r l ↦ (MA r l, MB r l)
  refine ⟨MAB, fun j k ↦ ?_⟩
  have h1o : (modularInner (x j - x k) (x j - x k)).1 =
      modularInner (xA j - xA k) (xA j - xA k) := by
    rw [modularInner_eq_sum, modularInner_eq_sum, Prod.fst_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [xA, WithCStarModule.equiv_symm_pi_apply]
  have h2o : (modularInner (x j - x k) (x j - x k)).2 =
      modularInner (xB j - xB k) (xB j - xB k) := by
    rw [modularInner_eq_sum, modularInner_eq_sum, Prod.snd_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [xB, WithCStarModule.equiv_symm_pi_apply]
  have hvA : (WithCStarModule.equiv A (Fin N → A)).symm (fun l ↦ ((x j - x k) l).1) =
      xA j - xA k := by ext l; simp [xA, WithCStarModule.equiv_symm_pi_apply]
  have hvB : (WithCStarModule.equiv B (Fin N → B)).symm (fun l ↦ ((x j - x k) l).2) =
      xB j - xB k := by ext l; simp [xB, WithCStarModule.equiv_symm_pi_apply]
  have h1i : (modularInner (opP m N MAB (x j - x k)) (opP m N MAB (x j - x k))).1 =
      modularInner (opA m N MA (xA j - xA k)) (opA m N MA (xA j - xA k)) := by
    rw [modularInner_eq_sum, modularInner_eq_sum, Prod.fst_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [Prod.fst_mul, Prod.fst_star, hop1 m N MAB MA (fun _ _ ↦ rfl) (x j - x k) r, hvA]
  have h2i : (modularInner (opP m N MAB (x j - x k)) (opP m N MAB (x j - x k))).2 =
      modularInner (opB m N MB (xB j - xB k)) (opB m N MB (xB j - xB k)) := by
    rw [modularInner_eq_sum, modularInner_eq_sum, Prod.snd_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [Prod.snd_mul, Prod.snd_star, hop2 m N MAB MB (fun _ _ ↦ rfl) (x j - x k) r, hvB]
  rw [Prod.le_def, Prod.le_def]
  exact ⟨⟨by simpa only [Prod.smul_fst, h1o, h1i] using (hMA j k).1,
      by simpa only [Prod.smul_snd, h2o, h2i] using (hMB j k).1⟩,
    ⟨by simpa only [Prod.smul_fst, h1o, h1i] using (hMA j k).2,
      by simpa only [Prod.smul_snd, h2o, h2i] using (hMB j k).2⟩⟩

private lemma jlOpConj_of_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {opA : ∀ (m N : ℕ), Matrix (Fin m) (Fin N) A → C⋆ᵐᵒᵈ(A, Fin N → A) → C⋆ᵐᵒᵈ(A, Fin m → A)}
    {opB : ∀ (m N : ℕ), Matrix (Fin m) (Fin N) B → C⋆ᵐᵒᵈ(B, Fin N → B) → C⋆ᵐᵒᵈ(B, Fin m → B)}
    (e : A ≃⋆ₐ[ℝ] B)
    (hop : ∀ (m N : ℕ) (MA : Matrix (Fin m) (Fin N) A) (MB : Matrix (Fin m) (Fin N) B),
      (∀ r l, MB r l = e (MA r l)) →
      ∀ (v : C⋆ᵐᵒᵈ(B, Fin N → B)) (r : Fin m),
        e (opA m N MA ((WithCStarModule.equiv A (Fin N → A)).symm (fun l ↦ e.symm (v l))) r) =
          opB m N MB v r)
    (hA : HasJLOpConj opA) : HasJLOpConj opB := by
  obtain ⟨C, hC, hConj⟩ := hA
  refine ⟨C, hC, fun {ε} hε0 hε1 M N x {m} hm ↦ ?_⟩
  let xA : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A) := fun j ↦
    (WithCStarModule.equiv A (Fin N → A)).symm (fun l ↦ e.symm (x j l))
  obtain ⟨MA, hMA⟩ := hConj hε0 hε1 M N xA hm
  let MB : Matrix (Fin m) (Fin N) B := fun r l ↦ e (MA r l)
  refine ⟨MB, fun j k ↦ ?_⟩
  have horig : e (modularInner (xA j - xA k) (xA j - xA k)) =
      modularInner (x j - x k) (x j - x k) := by
    rw [modularInner_eq_sum, modularInner_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp [xA, WithCStarModule.equiv_symm_pi_apply, map_mul, map_star, map_sub]
  have hv : (WithCStarModule.equiv A (Fin N → A)).symm (fun l ↦ e.symm ((x j - x k) l)) =
      xA j - xA k := by ext l; simp [xA, WithCStarModule.equiv_symm_pi_apply, map_sub]
  have himg : e (modularInner (opA m N MA (xA j - xA k)) (opA m N MA (xA j - xA k))) =
      modularInner (opB m N MB (x j - x k)) (opB m N MB (x j - x k)) := by
    rw [modularInner_eq_sum, modularInner_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [map_mul, map_star, ← hv, hop m N MA MB (fun _ _ ↦ rfl) (x j - x k) r]
  obtain ⟨hlo, hhi⟩ := hMA j k
  have hlo' := OrderHomClass.mono e hlo
  have hhi' := OrderHomClass.mono e hhi
  rw [map_smul, horig, himg] at hlo' hhi'
  exact ⟨hlo', hhi'⟩

/-- **Finite-product permanence**: if `ModularJohnsonLindenstraussConjectureFor A` holds for a
unital `C*`-algebra `A`, then `ModularJohnsonLindenstraussConjectureFor (ι → A)` holds for every
finite index type `ι` with the same universal constant `C`. -/
theorem ModularJohnsonLindenstraussConjectureFor.pi {ι : Type*} [Fintype ι] {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : ModularJohnsonLindenstraussConjectureFor A) :
    ModularJohnsonLindenstraussConjectureFor (ι → A) :=
  jlOpConj_pi (fun s m N B Bs hB v r ↦ by
    rw [matrixModHom_apply, matrixModHom_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [WithCStarModule.equiv_symm_pi_apply, hB]) hA

/-- **Finite-product permanence (`matrixMulVecCLM` form)**: if
`ModularJohnsonLindenstraussConjectureForMulVec A` holds, then it also holds for `ι → A` for
every finite index type `ι`. -/
theorem ModularJohnsonLindenstraussConjectureForMulVec.pi {ι : Type*} [Fintype ι] {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : ModularJohnsonLindenstraussConjectureForMulVec A) :
    ModularJohnsonLindenstraussConjectureForMulVec (ι → A) :=
  jlOpConj_pi (fun s m N B Bs hB v r ↦ by
    rw [matrixMulVecCLM_apply, matrixMulVecCLM_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [WithCStarModule.equiv_symm_pi_apply, hB]) hA

/-- Every finite product `ι → ℂ` (every finite-dimensional commutative unital `C*`-algebra model)
unconditionally satisfies `ModularJohnsonLindenstraussConjectureFor (ι → ℂ)`. -/
theorem modularJohnsonLindenstraussConjectureFor_pi_complex (ι : Type*) [Fintype ι] :
    ModularJohnsonLindenstraussConjectureFor (ι → ℂ) :=
  modularJohnsonLindenstraussConjectureFor_complex.pi

/-- Every nonempty finite product `ι → ℂ` simultaneously satisfies `InvariantBasisNumber (ι → ℂ)`
and `ModularJohnsonLindenstraussConjectureFor (ι → ℂ)`. -/
theorem invariantBasisNumber_and_modularJL_pi_complex (ι : Type*) [Fintype ι] [Nonempty ι] :
    InvariantBasisNumber (ι → ℂ) ∧ ModularJohnsonLindenstraussConjectureFor (ι → ℂ) :=
  ⟨inferInstance, modularJohnsonLindenstraussConjectureFor_pi_complex ι⟩

/-- **Binary-product permanence**: `ModularJohnsonLindenstraussConjectureFor` is closed under
binary direct products `A × B` of unital `C*`-algebras. -/
theorem ModularJohnsonLindenstraussConjectureFor.prod {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : ModularJohnsonLindenstraussConjectureFor A)
    (hB : ModularJohnsonLindenstraussConjectureFor B) :
    ModularJohnsonLindenstraussConjectureFor (A × B) :=
  jlOpConj_prod
    (fun m N MAB MA hM v r ↦ by
      rw [matrixModHom_apply, matrixModHom_apply, Prod.fst_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [WithCStarModule.equiv_symm_pi_apply, hM])
    (fun m N MAB MB hM v r ↦ by
      rw [matrixModHom_apply, matrixModHom_apply, Prod.snd_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [WithCStarModule.equiv_symm_pi_apply, hM])
    hA hB

/-- **Binary-product permanence (`matrixMulVecCLM` form)**:
`ModularJohnsonLindenstraussConjectureForMulVec` is closed under binary products `A × B`. -/
theorem ModularJohnsonLindenstraussConjectureForMulVec.prod {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : ModularJohnsonLindenstraussConjectureForMulVec A)
    (hB : ModularJohnsonLindenstraussConjectureForMulVec B) :
    ModularJohnsonLindenstraussConjectureForMulVec (A × B) :=
  jlOpConj_prod
    (fun m N MAB MA hM v r ↦ by
      rw [matrixMulVecCLM_apply, matrixMulVecCLM_apply, Prod.fst_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [WithCStarModule.equiv_symm_pi_apply, hM])
    (fun m N MAB MB hM v r ↦ by
      rw [matrixMulVecCLM_apply, matrixMulVecCLM_apply, Prod.snd_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [WithCStarModule.equiv_symm_pi_apply, hM])
    hA hB

/-- **Invariance under `ℝ`-linear `*`-algebra isomorphisms**: any `e : A ≃⋆ₐ[ℝ] B` (and in
particular any `ℂ`-linear `*`-isomorphism `A ≃⋆ₐ[ℂ] B` via `StarAlgEquiv.restrictScalars ℝ`)
preserves `ModularJohnsonLindenstraussConjectureFor`. -/
theorem ModularJohnsonLindenstraussConjectureFor.iff_of_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℝ] B) :
    ModularJohnsonLindenstraussConjectureFor A ↔ ModularJohnsonLindenstraussConjectureFor B :=
  ⟨jlOpConj_of_starAlgEquiv e (fun m N MA MB hM v r ↦ by
    rw [matrixModHom_apply, matrixModHom_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [WithCStarModule.equiv_symm_pi_apply, map_mul,
      hM]),
   jlOpConj_of_starAlgEquiv e.symm (fun m N MB MA hM v r ↦ by
    rw [matrixModHom_apply, matrixModHom_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp [WithCStarModule.equiv_symm_pi_apply, map_mul, hM])⟩

/-- **Invariance under `ℝ`-linear `*`-algebra isomorphisms (`matrixMulVecCLM` form)**: any
`e : A ≃⋆ₐ[ℝ] B` preserves `ModularJohnsonLindenstraussConjectureForMulVec`. -/
theorem ModularJohnsonLindenstraussConjectureForMulVec.iff_of_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℝ] B) :
    ModularJohnsonLindenstraussConjectureForMulVec A ↔
      ModularJohnsonLindenstraussConjectureForMulVec B :=
  ⟨jlOpConj_of_starAlgEquiv e (fun m N MA MB hM v r ↦ by
    rw [matrixMulVecCLM_apply, matrixMulVecCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [WithCStarModule.equiv_symm_pi_apply, map_mul,
      hM]),
   jlOpConj_of_starAlgEquiv e.symm (fun m N MB MA hM v r ↦ by
    rw [matrixMulVecCLM_apply, matrixMulVecCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp [WithCStarModule.equiv_symm_pi_apply, map_mul, hM])⟩

/-- **Concrete dimension-reducing modular JL witness**: there exist `2 ≤ M`, `m < N`, `0 < ε < 1`,
distinct points `x : Fin M → C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)`, and a flattening matrix
`B : Matrix (Fin m) (Fin N) ℂ` satisfying `IsModularJLFlatteningMatrix ε x B` (specifically
`M = 2`, `m = 134`, `N = 200`, `ε = 1 / 2`). -/
theorem exists_nontrivial_modularJL_witness :
    ∃ (M N m : ℕ) (ε : ℝ) (x : Fin M → C⋆ᵐᵒᵈ(ℂ, Fin N → ℂ)) (B : Matrix (Fin m) (Fin N) ℂ),
      2 ≤ M ∧ m < N ∧ 0 < ε ∧ ε < 1 ∧ (∃ j k : Fin M, x j ≠ x k) ∧
        IsModularJLFlatteningMatrix ε x B := by
  let x : Fin 2 → C⋆ᵐᵒᵈ(ℂ, Fin 200 → ℂ) := ![0, stdBasis ℂ ⟨0, by omega⟩]
  have hlog2 : Real.log 2 < 134 / 192 := by
    have hpow : (2 : ℝ) ≤ (201 / 200 : ℝ) ^ 139 := by norm_num
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 201 / 200)
    linarith
  have hm : (48 : ℝ) / (1 / 2 : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ) < ((134 : ℕ) : ℝ) := by
    push_cast; linarith
  obtain ⟨B, hB⟩ := exists_modularJL_complex_fortyEight
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 2 200 x hm
  refine ⟨2, 200, 134, 1 / 2, x, B, by omega, by omega, by norm_num, by norm_num, ?_, hB⟩
  refine ⟨0, 1, fun h ↦ ?_⟩
  have h0 := congr_fun (congr_arg (WithCStarModule.equiv ℂ (Fin 200 → ℂ)) h) ⟨0, by omega⟩
  simp [x, stdBasis_apply] at h0

end ComplexAndProducts

end Papers.arxiv_2208_05223

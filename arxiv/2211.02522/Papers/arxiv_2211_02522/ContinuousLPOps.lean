module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "Duality theory and
   characterizations of optimal solutions for a class of conic linear problems",
   arXiv:2211.02522 (v1), https://arxiv.org/abs/2211.02522. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02522.MainDuality
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Linear Programming $L^\infty([0, T])$ Spaces and Volterra Integral Operators

This module formalizes the functional-analytic and Volterra-operator foundations of Section 5 of
`arXiv:2211.02522v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_02522.intervalMeasure`, `Papers.arxiv_2211_02522.LInfSpace`,
  `Papers.arxiv_2211_02522.LInfVec`, `Papers.arxiv_2211_02522.lpOfBound`,
  `Papers.arxiv_2211_02522.lpVecOfBound`: restricted Lebesgue measure on $[0, T]$ and finite
  products of $L^\infty([0, T])$ spaces.
- `Papers.arxiv_2211_02522.nonnegLInfCone`, `Papers.arxiv_2211_02522.continuousBilin`,
  `Papers.arxiv_2211_02522.continuousLP_F1`, `Papers.arxiv_2211_02522.continuousLP_F2`,
  `Papers.arxiv_2211_02522.continuousLP_F4`,
  `Papers.arxiv_2211_02522.mem_posDualCone_nonnegLInfCone_iff`: positive orthant cone
  $(L^\infty_+[0, T])^m$, integral bilinear pairing, cone solidity, positive-definiteness,
  complement-cone scaling, and positive dual cone identification.
- `Papers.arxiv_2211_02522.continuousLPPrimalOp`,
  `Papers.arxiv_2211_02522.continuousLPDualOp`,
  `Papers.arxiv_2211_02522.continuousLP_adjoint`: primal and dual Volterra linear operators and
  their Fubini adjoint identity.

## Source correspondence

- Section 5 setup, Volterra operators, Fubini adjoint identity, and hypotheses `(F1)`, `(F2)`,
  `(F4)` (`arXiv:2211.02522v2`, `main.tex` lines 452–504): `intervalMeasure`, `LInfSpace`,
  `LInfVec`, `nonnegLInfCone`, `continuousBilin`, `continuousLP_F1`, `continuousLP_F2`,
  `continuousLP_F4`, `continuousLPPrimalOp`, `continuousLPDualOp`, `continuousLP_adjoint`.

## Formalization Notes

- In `(D^*)`, the kernel support convention, the dual operator formula, the displayed Fubini
  identity, and `Theorem 5.2` (`main.tex` lines 468, 474, 496, 500, 510), the dual Volterra
  integral and zero-extension rule are printed with reversed kernel arguments
  ($\int_0^t K(s, t) y(s)\,ds$ and "$K(s, t) = 0$ for $s > t$", instead of
  $\int_0^t K(t, s) y(s)\,ds$ and $K(t, s) = 0$ for $s > t$ as in Grinold 1970 and Levinson 1966).
  Interchanging the order of integration over $\{0 \le t \le s \le T\}$ sends $(t, s)$ to $(s, t)$,
  so the genuine adjoint of
  $(A x)(t) = x(t) B(t) - \int_t^T x(s) K(s, t)\,ds$ is
  $(A^T y)(t) = B(t) y(t) - \int_0^t K(t, s) y(s)\,ds$ (`continuousLPDualOp`,
  `continuousLP_adjoint`), defined here by explicit restriction to $t \le s$ and $s \le t$ for
  arbitrary bounded measurable $K$ on $[0, T]^2$ (see `continuousLP_errata_untransposed_adjoint` in
  `ContinuousLP.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2211_02522

section LInfSetup

/-- Lebesgue measure restricted to `[0, T]`. -/
noncomputable def intervalMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc 0 T)

lemma intervalMeasure_def (T : ℝ) : intervalMeasure T = volume.restrict (Set.Icc 0 T) := rfl

lemma intervalMeasure_Icc (T : ℝ) :
    intervalMeasure T (Set.Icc 0 T) = ENNReal.ofReal T := by
  simp [intervalMeasure]

instance instIsFiniteMeasureIntervalMeasure (T : ℝ) : IsFiniteMeasure (intervalMeasure T) :=
  ⟨by simp [intervalMeasure]⟩

/-- Real `L^∞([0, T])` space with respect to `intervalMeasure T`. -/
abbrev LInfSpace (T : ℝ) : Type :=
  MeasureTheory.Lp ℝ ⊤ (intervalMeasure T)

/-- Finite product `Fin m → L^∞([0, T])` carrying the continuous LP primal/dual variables. -/
abbrev LInfVec (m : ℕ) (T : ℝ) : Type :=
  Fin m → LInfSpace T

lemma lpTop_ae_bound {T : ℝ} (f : LInfSpace T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂(intervalMeasure T), |(f : ℝ → ℝ) t| ≤ C := by
  refine ⟨(eLpNormEssSup (f : ℝ → ℝ) (intervalMeasure T)).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hlt : eLpNorm (f : ℝ → ℝ) ⊤ (intervalMeasure T) < ⊤ := Lp.eLpNorm_lt_top f
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hlt
  have hae : ∀ᵐ t ∂(intervalMeasure T),
      ‖(f : ℝ → ℝ) t‖ₑ ≤ eLpNormEssSup (f : ℝ → ℝ) (intervalMeasure T) := ae_le_eLpNormEssSup
  filter_upwards [hae] with t ht
  rw [Real.eNorm_eq_ofReal_abs] at ht
  exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm.trans_le (ENNReal.toReal_mono hlt.ne ht)

lemma lpTop_mul_integrable {T : ℝ} (f g : LInfSpace T) :
    Integrable (fun t ↦ (f : ℝ → ℝ) t * (g : ℝ → ℝ) t) (intervalMeasure T) := by
  obtain ⟨Cf, _, hfC⟩ := lpTop_ae_bound f
  obtain ⟨Cg, _, hgC⟩ := lpTop_ae_bound g
  refine Integrable.of_bound
    ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)) (Cf * Cg) ?_
  filter_upwards [hfC, hgC] with t hft hgt
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hft hgt (abs_nonneg _) (by positivity)

/-- Construct an element of `LInfSpace T` from a measurable function bounded on `Icc 0 T`. -/
noncomputable def lpOfBound {T : ℝ} (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (intervalMeasure T))
    (hf_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, |f t| ≤ C) : LInfSpace T :=
  MemLp.toLp f (memLp_top_of_bound hf_meas hf_bdd.choose (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    exact hf_bdd.choose_spec t ht))

lemma lpOfBound_ae {T : ℝ} (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (intervalMeasure T))
    (hf_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, |f t| ≤ C) :
    (lpOfBound f hf_meas hf_bdd : ℝ → ℝ) =ᵐ[intervalMeasure T] f :=
  MemLp.coeFn_toLp _

/-- Construct an `LInfVec m T` from coordinate functions bounded on `Icc 0 T`. -/
noncomputable def lpVecOfBound {m : ℕ} {T : ℝ} (f : Fin m → ℝ → ℝ)
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) (intervalMeasure T))
    (hf_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i, |f i t| ≤ C) : LInfVec m T :=
  fun i ↦ lpOfBound (f i) (hf_meas i) ⟨hf_bdd.choose, fun t ht ↦ hf_bdd.choose_spec t ht i⟩

lemma lpVecOfBound_ae {m : ℕ} {T : ℝ} (f : Fin m → ℝ → ℝ)
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) (intervalMeasure T))
    (hf_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i, |f i t| ≤ C) (i : Fin m) :
    (lpVecOfBound f hf_meas hf_bdd i : ℝ → ℝ) =ᵐ[intervalMeasure T] f i :=
  lpOfBound_ae _ _ _

/-- Positive orthant cone `(L^∞_+[0, T])^m` of functions nonnegative almost everywhere on
`[0, T]`. -/
def nonnegLInfCone (m : ℕ) (T : ℝ) : PointedCone ℝ (LInfVec m T) where
  carrier := {x : LInfVec m T | ∀ i, 0 ≤ᵐ[intervalMeasure T] (x i : ℝ → ℝ)}
  zero_mem' i := by
    filter_upwards [Lp.coeFn_zero ℝ ⊤ (intervalMeasure T)] with t ht
    simp only [Pi.zero_apply] at ht ⊢
    linarith
  add_mem' {x y} hx hy i := by
    filter_upwards [hx i, hy i, Lp.coeFn_add (x i) (y i)] with t hxt hyt hadd
    simp only [Pi.add_apply, Pi.zero_apply] at hxt hyt hadd ⊢
    linarith
  smul_mem' c {x} hx i := by
    change ∀ᵐ t ∂(intervalMeasure T), 0 ≤ ((c.1 • x i : LInfSpace T) : ℝ → ℝ) t
    filter_upwards [hx i, Lp.coeFn_smul c.1 (x i)] with t hxt hsmul
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hxt hsmul
    rw [hsmul]
    exact mul_nonneg c.2 hxt

lemma nonnegLInfCone_def (m : ℕ) (T : ℝ) :
    (nonnegLInfCone m T : Set (LInfVec m T)) =
      {x : LInfVec m T | ∀ i, 0 ≤ᵐ[intervalMeasure T] (x i : ℝ → ℝ)} := rfl

@[simp, grind =]
lemma mem_nonnegLInfCone_iff {m : ℕ} {T : ℝ} {x : LInfVec m T} :
    x ∈ nonnegLInfCone m T ↔ ∀ i, 0 ≤ᵐ[intervalMeasure T] (x i : ℝ → ℝ) := .rfl

/-- Symmetric `L^2` integral pairing `⟨x, y⟩ = ∑ i, ∫ t in Icc 0 T, x_i(t) y_i(t) dt` on
`LInfVec m T`. -/
noncomputable def continuousBilin (m : ℕ) (T : ℝ) : LinearMap.BilinForm ℝ (LInfVec m T) where
  toFun x :=
    { toFun := fun y ↦ ∑ i : Fin m, ∫ t, (x i : ℝ → ℝ) t * (y i : ℝ → ℝ) t ∂(intervalMeasure T)
      map_add' := fun y₁ y₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
        have hae : (fun t ↦ (x i : ℝ → ℝ) t * ((y₁ + y₂) i : ℝ → ℝ) t) =ᵐ[intervalMeasure T]
            fun t ↦ (x i : ℝ → ℝ) t * (y₁ i : ℝ → ℝ) t + (x i : ℝ → ℝ) t * (y₂ i : ℝ → ℝ) t := by
          filter_upwards [Lp.coeFn_add (y₁ i) (y₂ i)] with t ht
          simp only [Pi.add_apply] at ht ⊢
          rw [ht, mul_add]
        rw [integral_congr_ae hae,
          integral_add (lpTop_mul_integrable (x i) (y₁ i)) (lpTop_mul_integrable (x i) (y₂ i))]
      map_smul' := fun r y ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
        have hae : (fun t ↦ (x i : ℝ → ℝ) t * ((r • y) i : ℝ → ℝ) t) =ᵐ[intervalMeasure T]
            fun t ↦ r * ((x i : ℝ → ℝ) t * (y i : ℝ → ℝ) t) := by
          filter_upwards [Lp.coeFn_smul r (y i)] with t ht
          simp only [Pi.smul_apply, smul_eq_mul] at ht ⊢
          rw [ht]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
    have hae : (fun t ↦ ((x₁ + x₂) i : ℝ → ℝ) t * (y i : ℝ → ℝ) t) =ᵐ[intervalMeasure T]
        fun t ↦ (x₁ i : ℝ → ℝ) t * (y i : ℝ → ℝ) t + (x₂ i : ℝ → ℝ) t * (y i : ℝ → ℝ) t := by
      filter_upwards [Lp.coeFn_add (x₁ i) (x₂ i)] with t ht
      simp only [Pi.add_apply] at ht ⊢
      rw [ht, add_mul]
    rw [integral_congr_ae hae,
      integral_add (lpTop_mul_integrable (x₁ i) (y i)) (lpTop_mul_integrable (x₂ i) (y i))]
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
    have hae : (fun t ↦ ((r • x) i : ℝ → ℝ) t * (y i : ℝ → ℝ) t) =ᵐ[intervalMeasure T]
        fun t ↦ r * ((x i : ℝ → ℝ) t * (y i : ℝ → ℝ) t) := by
      filter_upwards [Lp.coeFn_smul r (x i)] with t ht
      simp only [Pi.smul_apply, smul_eq_mul] at ht ⊢
      rw [ht]; ring
    rw [integral_congr_ae hae, integral_const_mul]

@[simp]
lemma continuousBilin_apply (m : ℕ) (T : ℝ) (x y : LInfVec m T) :
    continuousBilin m T x y =
      ∑ i : Fin m, ∫ t, (x i : ℝ → ℝ) t * (y i : ℝ → ℝ) t ∂(intervalMeasure T) := rfl

/-- Symmetry of `continuousBilin`. -/
theorem continuousBilin_isSymm (m : ℕ) (T : ℝ) : (continuousBilin m T).IsSymm :=
  ⟨fun x y ↦ by
    simp only [continuousBilin_apply]
    exact Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦
      integral_congr_ae (Eventually.of_forall fun t ↦ mul_comm _ _)⟩

/-- Positive-definiteness of `continuousBilin` on `LInfVec m T`. -/
theorem continuousBilin_pos_of_ne_zero (m : ℕ) (T : ℝ) {x : LInfVec m T} (hx : x ≠ 0) :
    0 < continuousBilin m T x x := by
  rw [continuousBilin_apply]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (0 : ℝ) ≤ ∫ t, (x i : ℝ → ℝ) t * (x i : ℝ → ℝ) t ∂(intervalMeasure T) :=
    fun i _ ↦ integral_nonneg fun t ↦ mul_self_nonneg _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, x i₀ ≠ 0 := Function.ne_iff.mp hx
  have hpos : 0 < ∫ t, (x i₀ : ℝ → ℝ) t * (x i₀ : ℝ → ℝ) t ∂(intervalMeasure T) := by
    rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t ↦ mul_self_nonneg _)
      (lpTop_mul_integrable (x i₀) (x i₀))]
    by_contra hle
    have h0 :
        intervalMeasure T (Function.support fun t ↦ (x i₀ : ℝ → ℝ) t * (x i₀ : ℝ → ℝ) t) = 0 :=
      le_antisymm (not_lt.mp hle) bot_le
    have hae0 : (x i₀ : ℝ → ℝ) =ᵐ[intervalMeasure T] (0 : ℝ → ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      convert h0 using 2
      ext t
      simp
    exact hi₀ (Lp.ext (hae0.trans (Lp.coeFn_zero ℝ ⊤ (intervalMeasure T)).symm))
  exact Finset.sum_pos' (M := ℝ) hnn ⟨i₀, Finset.mem_univ i₀, hpos⟩

/-- Positive-definiteness of `continuousBilin m T` on any subset `K` of `LInfVec m T`. -/
theorem continuousLP_F2 (m : ℕ) (T : ℝ) (K : Set (LInfVec m T)) :
    IsBilinPosDefOn (continuousBilin m T) K :=
  fun _ _ hz ↦ continuousBilin_pos_of_ne_zero m T hz

/-- Sufficient condition for membership in the $L^\infty$-norm interior of `nonnegLInfCone m T`:
essential infimum bounded below by some `ε > 0`. -/
theorem mem_interior_nonnegLInfCone_of_ae_pos_const {m : ℕ} {T : ℝ} {x : LInfVec m T}
    (hε : ∃ ε > 0, ∀ i, ∀ᵐ t ∂(intervalMeasure T), ε ≤ (x i : ℝ → ℝ) t) :
    x ∈ interior (nonnegLInfCone m T : Set (LInfVec m T)) := by
  obtain ⟨ε, hε_pos, hxε⟩ := hε
  refine mem_interior.mpr ⟨Metric.ball x ε, fun y hy i ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hε_pos⟩
  have hlt : ‖y i - x i‖ < ε := (norm_le_pi_norm (y - x) i).trans_lt (mem_ball_iff_norm.mp hy)
  have hbound : ∀ᵐ t ∂(intervalMeasure T), |(y i - x i : LInfSpace T) t| ≤ ‖y i - x i‖ := by
    have hlt_top : eLpNorm ((y i - x i : LInfSpace T) : ℝ → ℝ) ⊤ (intervalMeasure T) < ⊤ :=
      Lp.eLpNorm_lt_top (y i - x i)
    have hnorm_eq : (eLpNormEssSup ((y i - x i : LInfSpace T) : ℝ → ℝ)
        (intervalMeasure T)).toReal = ‖y i - x i‖ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (y i - x i)), ← Lp.norm_def]
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (y i - x i))] at hlt_top
    have hae : ∀ᵐ t ∂(intervalMeasure T), ‖((y i - x i : LInfSpace T) : ℝ → ℝ) t‖ₑ ≤
        eLpNormEssSup ((y i - x i : LInfSpace T) : ℝ → ℝ) (intervalMeasure T) :=
      ae_le_eLpNormEssSup
    filter_upwards [hae] with t ht
    rw [Real.eNorm_eq_ofReal_abs] at ht
    rw [← hnorm_eq]
    exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm.trans_le (ENNReal.toReal_mono hlt_top.ne ht)
  filter_upwards [hxε i, hbound, Lp.coeFn_sub (y i) (x i)] with t hxt hbt hsub
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
  rw [hsub] at hbt
  linarith [(abs_le.mp hbt).1]

/-- Both `nonnegLInfCone m T` and `nonnegLInfCone n T` have nonempty $L^\infty$-norm interior. -/
theorem continuousLP_F1 (m n : ℕ) (T : ℝ) :
    IsSolidConePair (nonnegLInfCone m T) (nonnegLInfCone n T) := by
  refine ⟨?_, ?_⟩
  · let x₀ : LInfVec m T := lpVecOfBound (fun _ _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const)
      ⟨1, fun _ _ _ ↦ by norm_num⟩
    refine ⟨x₀, mem_interior_nonnegLInfCone_of_ae_pos_const ⟨1, zero_lt_one, fun i ↦ ?_⟩⟩
    filter_upwards [lpVecOfBound_ae (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ aestronglyMeasurable_const)
      ⟨1, fun _ _ _ ↦ by norm_num⟩ i] with t ht
    linarith
  · let y₀ : LInfVec n T := lpVecOfBound (fun _ _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const)
      ⟨1, fun _ _ _ ↦ by norm_num⟩
    refine ⟨y₀, mem_interior_nonnegLInfCone_of_ae_pos_const ⟨1, zero_lt_one, fun j ↦ ?_⟩⟩
    filter_upwards [lpVecOfBound_ae (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ aestronglyMeasurable_const)
      ⟨1, fun _ _ _ ↦ by norm_num⟩ j] with t ht
    linarith

/-- The complement `(interior (nonnegLInfCone m T))ᶜ` in `LInfVec m T` is closed under nonnegative
real scalar multiplication. -/
theorem continuousLP_F4 (m : ℕ) (T : ℝ) :
    IsComplementCone (nonnegLInfCone m T : Set (LInfVec m T)) := by
  intro x hx r hr
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [zero_smul]
    by_cases hm : m = 0
    · subst hm
      exfalso
      apply hx
      have huniv : (nonnegLInfCone 0 T : Set (LInfVec 0 T)) = Set.univ := by
        ext z; simp
      rw [huniv, interior_univ]
      exact Set.mem_univ _
    · by_cases hT : 0 < T
      · intro h0_int
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0_int
        have hneg_eps : -(ε / 2) < 0 := by linarith
        let z : LInfVec m T := lpVecOfBound (fun _ _ ↦ -(ε / 2))
          (fun _ ↦ aestronglyMeasurable_const)
          ⟨ε / 2, fun _ _ _ ↦ by rw [abs_of_neg hneg_eps]; linarith⟩
        have hz_norm : ‖z‖ ≤ ε / 2 := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          have hle : eLpNormEssSup ((z i : LInfSpace T) : ℝ → ℝ) (intervalMeasure T) ≤
              ENNReal.ofReal (ε / 2) := by
            refine eLpNormEssSup_le_of_ae_bound ?_
            filter_upwards [lpVecOfBound_ae (fun _ _ ↦ -(ε / 2))
              (fun _ ↦ aestronglyMeasurable_const)
              ⟨ε / 2, fun _ _ _ ↦ by rw [abs_of_neg hneg_eps]; linarith⟩ i] with t ht
            rw [Real.norm_eq_abs, ht, abs_of_neg hneg_eps]
            linarith
          rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (z i))]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        have hz_mem : z ∈ nonnegLInfCone m T :=
          interior_subset (hball (mem_ball_zero_iff.mpr (lt_of_le_of_lt hz_norm (by linarith))))
        have hi₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
        have hae : ∀ᵐ t ∂(intervalMeasure T), False := by
          filter_upwards [hz_mem hi₀, lpVecOfBound_ae (fun _ _ ↦ -(ε / 2))
            (fun _ ↦ aestronglyMeasurable_const)
            ⟨ε / 2, fun _ _ _ ↦ by rw [abs_of_neg hneg_eps]; linarith⟩ hi₀] with t h1 h2
          simp only [Pi.zero_apply] at h1
          linarith
        have hmeas0 : intervalMeasure T (Set.Icc 0 T) = 0 := by
          have huniv0 : intervalMeasure T Set.univ = 0 := by
            have := ae_iff.mp hae
            simpa using this
          exact measure_mono_null (Set.subset_univ _) huniv0
        have hpos_meas : 0 < intervalMeasure T (Set.Icc 0 T) := by
          simp [intervalMeasure, hT]
        exact hpos_meas.ne' hmeas0
      · exfalso
        apply hx
        have hle : T ≤ 0 := not_lt.mp hT
        have hμ0 : intervalMeasure T = 0 := by
          rw [intervalMeasure, Measure.restrict_eq_zero]
          simp [Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (by linarith)]
        have huniv : (nonnegLInfCone m T : Set (LInfVec m T)) = Set.univ := by
          ext z
          simp only [SetLike.mem_coe, mem_nonnegLInfCone_iff, hμ0, Filter.EventuallyLE, ae_zero,
            Filter.eventually_bot, implies_true, Set.mem_univ]
        rw [huniv, interior_univ]
        exact Set.mem_univ _
  · intro hrx
    apply hx
    have himg : (fun z : LInfVec m T ↦ r⁻¹ • z) ''
        interior (nonnegLInfCone m T : Set (LInfVec m T)) ⊆
        (nonnegLInfCone m T : Set (LInfVec m T)) := by
      rintro _ ⟨z, hz, rfl⟩
      exact (nonnegLInfCone m T).smul_mem (inv_nonneg.mpr hr_pos.le) (interior_subset hz)
    have hopen : IsOpen ((fun z : LInfVec m T ↦ r⁻¹ • z) ''
        interior (nonnegLInfCone m T : Set (LInfVec m T))) :=
      (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr_pos.ne')).isOpen_image.mpr isOpen_interior
    have hx_eq : x = r⁻¹ • (r • x) := by rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    rw [hx_eq]
    exact interior_maximal himg hopen ⟨r • x, hrx, rfl⟩

end LInfSetup

section VolterraOperators

lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun t ↦ ∑ i ∈ s, f i t) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun t ↦ by simp [Finset.sum_insert ha])

lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ t, (∑ i ∈ s, f i t) ∂μ) = ∑ i ∈ s, ∫ t, f i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun t ↦ ∑ i ∈ s, f i t) μ :=
      integrable_finset_sum_fun s f μ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma volterra_primal_integrable {m n : ℕ} {T : ℝ}
    {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (x : LInfVec m T) (j : Fin n) :
    Integrable (fun p : ℝ × ℝ ↦
      if p.1 ≤ p.2 then ∑ i : Fin m, (x i : ℝ → ℝ) p.2 * K p.2 p.1 i j else 0)
      ((intervalMeasure T).prod (intervalMeasure T)) := by
  obtain ⟨M_K, hMK⟩ := hK_bdd
  choose Cx hCx_nn hCx using fun i ↦ lpTop_ae_bound (x i)
  have hmeas_sum : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ∑ i : Fin m, (x i : ℝ → ℝ) p.2 * K p.2 p.1 i j)
      ((intervalMeasure T).prod (intervalMeasure T)) := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hx_snd : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (x i : ℝ → ℝ) p.2)
        ((intervalMeasure T).prod (intervalMeasure T)) :=
      (Lp.aestronglyMeasurable (x i)).comp_snd
    have hK_swap : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.2 p.1 i j)
        ((intervalMeasure T).prod (intervalMeasure T)) :=
      (hK_meas i j).comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving
    exact hx_snd.mul hK_swap
  have hmeas_ind : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then
        ∑ i : Fin m, (x i : ℝ → ℝ) p.2 * K p.2 p.1 i j else 0)
      ((intervalMeasure T).prod (intervalMeasure T)) := by
    have heq : (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then
        ∑ i : Fin m, (x i : ℝ → ℝ) p.2 * K p.2 p.1 i j else 0) =
        Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
          (fun p : ℝ × ℝ ↦ ∑ i : Fin m, (x i : ℝ → ℝ) p.2 * K p.2 p.1 i j) := by
      ext p; simp [Set.indicator]
    rw [heq]
    exact hmeas_sum.indicator (measurableSet_le measurable_fst measurable_snd)
  refine Integrable.of_bound hmeas_ind (∑ i : Fin m, Cx i * max M_K 0) ?_
  have hs_mem : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)), p.2 ∈ Set.Icc 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have ht_mem : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)), p.1 ∈ Set.Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hx_ae : ∀ i, ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
      |(x i : ℝ → ℝ) p.2| ≤ Cx i :=
    fun i ↦ Measure.quasiMeasurePreserving_snd.ae (hCx i)
  rw [← ae_all_iff] at hx_ae
  filter_upwards [hs_mem, ht_mem, hx_ae] with p hs ht hxp
  rw [Real.norm_eq_abs]
  split_ifs
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (hxp i) ((hMK p.2 hs p.1 ht i j).trans (le_max_left _ _))
      (abs_nonneg _) (hCx_nn i)
  · rw [abs_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hCx_nn i) (le_max_right _ _)

private lemma volterra_dual_integrable {m n : ℕ} {T : ℝ}
    {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (y : LInfVec n T) (i : Fin m) :
    Integrable (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then ∑ j : Fin n, K p.1 p.2 i j * (y j : ℝ → ℝ) p.2 else 0)
      ((intervalMeasure T).prod (intervalMeasure T)) := by
  obtain ⟨M_K, hMK⟩ := hK_bdd
  choose Cy hCy_nn hCy using fun j ↦ lpTop_ae_bound (y j)
  have hmeas_sum : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ∑ j : Fin n, K p.1 p.2 i j * (y j : ℝ → ℝ) p.2)
      ((intervalMeasure T).prod (intervalMeasure T)) := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact (hK_meas i j).mul ((Lp.aestronglyMeasurable (y j)).comp_snd)
  have hmeas_ind : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then
        ∑ j : Fin n, K p.1 p.2 i j * (y j : ℝ → ℝ) p.2 else 0)
      ((intervalMeasure T).prod (intervalMeasure T)) := by
    have heq : (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then
        ∑ j : Fin n, K p.1 p.2 i j * (y j : ℝ → ℝ) p.2 else 0) =
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
          (fun p : ℝ × ℝ ↦ ∑ j : Fin n, K p.1 p.2 i j * (y j : ℝ → ℝ) p.2) := by
      ext p; simp [Set.indicator]
    rw [heq]
    exact hmeas_sum.indicator (measurableSet_le measurable_snd measurable_fst)
  refine Integrable.of_bound hmeas_ind (∑ j : Fin n, max M_K 0 * Cy j) ?_
  have ht_mem : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)), p.1 ∈ Set.Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hs_mem : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)), p.2 ∈ Set.Icc 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hy_ae : ∀ j, ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
      |(y j : ℝ → ℝ) p.2| ≤ Cy j :=
    fun j ↦ Measure.quasiMeasurePreserving_snd.ae (hCy j)
  rw [← ae_all_iff] at hy_ae
  filter_upwards [ht_mem, hs_mem, hy_ae] with p ht hs hyp
  rw [Real.norm_eq_abs]
  split_ifs
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul ((hMK p.1 ht p.2 hs i j).trans (le_max_left _ _)) (hyp j)
      (abs_nonneg _) (le_max_right _ _)
  · rw [abs_zero]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_max_right _ _) (hCy_nn j)

/-- Pointwise raw formula for the continuous LP Volterra primal operator. -/
noncomputable def continuousLPPrimalRaw {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (x : LInfVec m T) (j : Fin n) (t : ℝ) : ℝ :=
  (∑ i : Fin m, (x i : ℝ → ℝ) t * B t i j) -
    ∫ s, (if t ≤ s then ∑ i : Fin m, (x i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T)

lemma continuousLPPrimalRaw_meas {m n : ℕ} {T : ℝ}
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (x : LInfVec m T) (j : Fin n) :
    AEStronglyMeasurable (continuousLPPrimalRaw B K x j) (intervalMeasure T) := by
  have h1 : AEStronglyMeasurable (fun t ↦ ∑ i : Fin m, (x i : ℝ → ℝ) t * B t i j)
      (intervalMeasure T) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable (x i)).mul (hB_meas i j)
  have h2 : AEStronglyMeasurable
      (fun t ↦ ∫ s, (if t ≤ s then
        ∑ i : Fin m, (x i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T))
      (intervalMeasure T) :=
    (volterra_primal_integrable hK_meas hK_bdd x j).aestronglyMeasurable.integral_prod_right'
  exact h1.sub h2

lemma continuousLPPrimalRaw_bdd {m n : ℕ} {T : ℝ}
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (x : LInfVec m T) (j : Fin n) :
    ∃ C : ℝ, ∀ᵐ t ∂(intervalMeasure T), |continuousLPPrimalRaw B K x j t| ≤ C := by
  obtain ⟨M_B, hMB⟩ := hB_bdd
  obtain ⟨M_K, hMK⟩ := hK_bdd
  choose Cx hCx_nn hCx using fun i ↦ lpTop_ae_bound (x i)
  have hx_all : ∀ᵐ t ∂(intervalMeasure T), ∀ i, |(x i : ℝ → ℝ) t| ≤ Cx i :=
    ae_all_iff.mpr hCx
  let C1 : ℝ := ∑ i : Fin m, Cx i * max M_B 0
  let C2 : ℝ := (intervalMeasure T Set.univ).toReal * (∑ i : Fin m, Cx i * max M_K 0)
  refine ⟨C1 + C2, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hx_all] with t ht hxt
  have habs1 : |∑ i : Fin m, (x i : ℝ → ℝ) t * B t i j| ≤ C1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (hxt i) ((hMB t ht i j).trans (le_max_left _ _))
      (abs_nonneg _) (hCx_nn i)
  have habs2 : |∫ s, (if t ≤ s then
      ∑ i : Fin m, (x i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T)| ≤ C2 := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hint_le : (∫ s,
        |if t ≤ s then ∑ i : Fin m, (x i : ℝ → ℝ) s * K s t i j else 0| ∂(intervalMeasure T)) ≤
        ∫ _ : ℝ, (∑ i : Fin m, Cx i * max M_K 0) ∂(intervalMeasure T) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hx_all] with s hs hxs
      split_ifs
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul (hxs i) ((hMK s hs t ht i j).trans (le_max_left _ _))
          (abs_nonneg _) (hCx_nn i)
      · rw [abs_zero]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hCx_nn i) (le_max_right _ _)
    rw [integral_const, smul_eq_mul, Measure.real_def] at hint_le
    simpa [C2] using hint_le
  exact (abs_sub _ _).trans (add_le_add habs1 habs2)

lemma continuousLPPrimalRaw_memLp {m n : ℕ} {T : ℝ}
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (x : LInfVec m T) (j : Fin n) :
    MemLp (continuousLPPrimalRaw B K x j) ⊤ (intervalMeasure T) :=
  memLp_top_of_bound (continuousLPPrimalRaw_meas hB_meas hK_meas hK_bdd x j)
    (continuousLPPrimalRaw_bdd hB_bdd hK_bdd x j).choose
    (by
      filter_upwards [(continuousLPPrimalRaw_bdd hB_bdd hK_bdd x j).choose_spec] with t ht
      rwa [Real.norm_eq_abs])

/-- Continuous LP Volterra primal operator
`(A x)_j(t) = ∑_i x_i(t) B_{i j}(t) - ∫_t^T ∑_i x_i(s) K_{i j}(s, t) ds` on `LInfVec m T`. -/
noncomputable def continuousLPPrimalOp {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K) :
    LInfVec m T →ₗ[ℝ] LInfVec n T where
  toFun x j :=
    MemLp.toLp (continuousLPPrimalRaw B K x j)
      (continuousLPPrimalRaw_memLp hB_meas hB_bdd hK_meas hK_bdd x j)
  map_add' x y := by
    funext j
    refine Lp.ext ?_
    set fxj : LInfSpace T := MemLp.toLp (continuousLPPrimalRaw B K x j)
      (continuousLPPrimalRaw_memLp hB_meas hB_bdd hK_meas hK_bdd x j)
    set fyj : LInfSpace T := MemLp.toLp (continuousLPPrimalRaw B K y j)
      (continuousLPPrimalRaw_memLp hB_meas hB_bdd hK_meas hK_bdd y j)
    have h1 := MemLp.coeFn_toLp
      (continuousLPPrimalRaw_memLp hB_meas hB_bdd hK_meas hK_bdd (x + y) j)
    have h2 : (fxj : ℝ → ℝ) =ᵐ[intervalMeasure T] continuousLPPrimalRaw B K x j :=
      MemLp.coeFn_toLp _
    have h3 : (fyj : ℝ → ℝ) =ᵐ[intervalMeasure T] continuousLPPrimalRaw B K y j :=
      MemLp.coeFn_toLp _
    have hintx : ∀ᵐ t ∂(intervalMeasure T), Integrable
        (fun s ↦ if t ≤ s then ∑ i : Fin m, (x i : ℝ → ℝ) s * K s t i j else 0)
        (intervalMeasure T) :=
      (volterra_primal_integrable hK_meas hK_bdd x j).prod_right_ae
    have hinty : ∀ᵐ t ∂(intervalMeasure T), Integrable
        (fun s ↦ if t ≤ s then ∑ i : Fin m, (y i : ℝ → ℝ) s * K s t i j else 0)
        (intervalMeasure T) :=
      (volterra_primal_integrable hK_meas hK_bdd y j).prod_right_ae
    have hadd_all : ∀ᵐ t ∂(intervalMeasure T),
        ∀ i, ((x + y) i : ℝ → ℝ) t = (x i : ℝ → ℝ) t + (y i : ℝ → ℝ) t :=
      ae_all_iff.mpr fun i ↦ Lp.coeFn_add (x i) (y i)
    have hint_eq : ∀ᵐ t ∂(intervalMeasure T),
        (∫ s, (if t ≤ s then
          ∑ i : Fin m, ((x + y) i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T)) =
        (∫ s, (if t ≤ s then
          ∑ i : Fin m, (x i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T)) +
        (∫ s, (if t ≤ s then
          ∑ i : Fin m, (y i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T)) := by
      filter_upwards [hintx, hinty] with t htx hty
      rw [← integral_add htx hty]
      refine integral_congr_ae ?_
      filter_upwards [hadd_all] with s hs
      split_ifs
      · simp only [hs, add_mul, Finset.sum_add_distrib]
      · simp
    filter_upwards [h1, h2, h3, Lp.coeFn_add fxj fyj, hadd_all, hint_eq] with
        t ht1 ht2 ht3 htadd hxy hint
    have hsum : (∑ i : Fin m, ((x + y) i : ℝ → ℝ) t * B t i j) =
        (∑ i : Fin m, (x i : ℝ → ℝ) t * B t i j) +
          ∑ i : Fin m, (y i : ℝ → ℝ) t * B t i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
      rw [hxy i, add_mul]
    change (MemLp.toLp (continuousLPPrimalRaw B K (x + y) j) _ : ℝ → ℝ) t =
      ((fxj + fyj : LInfSpace T) : ℝ → ℝ) t
    rw [ht1, htadd, Pi.add_apply, ht2, ht3]
    rw [continuousLPPrimalRaw, continuousLPPrimalRaw, continuousLPPrimalRaw, hsum, hint]
    ring
  map_smul' r x := by
    funext j
    refine Lp.ext ?_
    set fxj : LInfSpace T := MemLp.toLp (continuousLPPrimalRaw B K x j)
      (continuousLPPrimalRaw_memLp hB_meas hB_bdd hK_meas hK_bdd x j)
    have h1 := MemLp.coeFn_toLp
      (continuousLPPrimalRaw_memLp hB_meas hB_bdd hK_meas hK_bdd (r • x) j)
    have h2 : (fxj : ℝ → ℝ) =ᵐ[intervalMeasure T] continuousLPPrimalRaw B K x j :=
      MemLp.coeFn_toLp _
    have hsmul_all : ∀ᵐ t ∂(intervalMeasure T),
        ∀ i, ((r • x) i : ℝ → ℝ) t = r * (x i : ℝ → ℝ) t :=
      ae_all_iff.mpr fun i ↦ Lp.coeFn_smul r (x i)
    have hint_eq : ∀ᵐ t ∂(intervalMeasure T),
        (∫ s, (if t ≤ s then
          ∑ i : Fin m, ((r • x) i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T)) =
        r * ∫ s, (if t ≤ s then
          ∑ i : Fin m, (x i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T) := by
      filter_upwards with t
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hsmul_all] with s hs
      split_ifs
      · simp only [hs, mul_assoc, Finset.mul_sum]
      · simp
    filter_upwards [h1, h2, Lp.coeFn_smul r fxj, hsmul_all, hint_eq] with
        t ht1 ht2 htsmul hrx hint
    have hsum : (∑ i : Fin m, ((r • x) i : ℝ → ℝ) t * B t i j) =
        r * ∑ i : Fin m, (x i : ℝ → ℝ) t * B t i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
      rw [hrx i, mul_assoc]
    rw [RingHom.id_apply]
    change (MemLp.toLp (continuousLPPrimalRaw B K (r • x) j) _ : ℝ → ℝ) t =
      ((r • fxj : LInfSpace T) : ℝ → ℝ) t
    rw [ht1, htsmul, Pi.smul_apply, smul_eq_mul, ht2]
    dsimp [continuousLPPrimalRaw]
    simp only [Pi.smul_apply] at hsum hint
    rw [hsum, hint]
    ring

/-- Almost-everywhere evaluation formula for `continuousLPPrimalOp`. -/
lemma continuousLPPrimalOp_ae {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (x : LInfVec m T) (j : Fin n) :
    ∀ᵐ t ∂(intervalMeasure T),
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x j : ℝ → ℝ) t =
        (∑ i : Fin m, (x i : ℝ → ℝ) t * B t i j) -
          ∫ s, (if t ≤ s then
            ∑ i : Fin m, (x i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T) :=
  MemLp.coeFn_toLp (continuousLPPrimalRaw_memLp hB_meas hB_bdd hK_meas hK_bdd x j)

/-- Pointwise raw formula for the continuous LP Volterra adjoint operator. -/
noncomputable def continuousLPDualRaw {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (y : LInfVec n T) (i : Fin m) (t : ℝ) : ℝ :=
  (∑ j : Fin n, B t i j * (y j : ℝ → ℝ) t) -
    ∫ s, (if s ≤ t then ∑ j : Fin n, K t s i j * (y j : ℝ → ℝ) s else 0) ∂(intervalMeasure T)

lemma continuousLPDualRaw_meas {m n : ℕ} {T : ℝ}
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (y : LInfVec n T) (i : Fin m) :
    AEStronglyMeasurable (continuousLPDualRaw B K y i) (intervalMeasure T) := by
  have h1 : AEStronglyMeasurable (fun t ↦ ∑ j : Fin n, B t i j * (y j : ℝ → ℝ) t)
      (intervalMeasure T) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hB_meas i j).mul (Lp.aestronglyMeasurable (y j))
  have h2 : AEStronglyMeasurable
      (fun t ↦ ∫ s, (if s ≤ t then
        ∑ j : Fin n, K t s i j * (y j : ℝ → ℝ) s else 0) ∂(intervalMeasure T))
      (intervalMeasure T) :=
    (volterra_dual_integrable hK_meas hK_bdd y i).aestronglyMeasurable.integral_prod_right'
  exact h1.sub h2

lemma continuousLPDualRaw_bdd {m n : ℕ} {T : ℝ}
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (y : LInfVec n T) (i : Fin m) :
    ∃ C : ℝ, ∀ᵐ t ∂(intervalMeasure T), |continuousLPDualRaw B K y i t| ≤ C := by
  obtain ⟨M_B, hMB⟩ := hB_bdd
  obtain ⟨M_K, hMK⟩ := hK_bdd
  choose Cy hCy_nn hCy using fun j ↦ lpTop_ae_bound (y j)
  have hy_all : ∀ᵐ t ∂(intervalMeasure T), ∀ j, |(y j : ℝ → ℝ) t| ≤ Cy j :=
    ae_all_iff.mpr hCy
  let C1 : ℝ := ∑ j : Fin n, max M_B 0 * Cy j
  let C2 : ℝ := (intervalMeasure T Set.univ).toReal * (∑ j : Fin n, max M_K 0 * Cy j)
  refine ⟨C1 + C2, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hy_all] with t ht hyt
  have habs1 : |∑ j : Fin n, B t i j * (y j : ℝ → ℝ) t| ≤ C1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul ((hMB t ht i j).trans (le_max_left _ _)) (hyt j)
      (abs_nonneg _) (le_max_right _ _)
  have habs2 : |∫ s, (if s ≤ t then
      ∑ j : Fin n, K t s i j * (y j : ℝ → ℝ) s else 0) ∂(intervalMeasure T)| ≤ C2 := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hint_le : (∫ s,
        |if s ≤ t then ∑ j : Fin n, K t s i j * (y j : ℝ → ℝ) s else 0| ∂(intervalMeasure T)) ≤
        ∫ _ : ℝ, (∑ j : Fin n, max M_K 0 * Cy j) ∂(intervalMeasure T) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hy_all] with s hs hys
      split_ifs
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul ((hMK t ht s hs i j).trans (le_max_left _ _)) (hys j)
          (abs_nonneg _) (le_max_right _ _)
      · rw [abs_zero]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_max_right _ _) (hCy_nn j)
    rw [integral_const, smul_eq_mul, Measure.real_def] at hint_le
    simpa [C2] using hint_le
  exact (abs_sub _ _).trans (add_le_add habs1 habs2)

lemma continuousLPDualRaw_memLp {m n : ℕ} {T : ℝ}
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (y : LInfVec n T) (i : Fin m) :
    MemLp (continuousLPDualRaw B K y i) ⊤ (intervalMeasure T) :=
  memLp_top_of_bound (continuousLPDualRaw_meas hB_meas hK_meas hK_bdd y i)
    (continuousLPDualRaw_bdd hB_bdd hK_bdd y i).choose
    (by
      filter_upwards [(continuousLPDualRaw_bdd hB_bdd hK_bdd y i).choose_spec] with t ht
      rwa [Real.norm_eq_abs])

/-- Continuous LP Volterra adjoint operator
`(A^T y)_i(t) = ∑_j B_{i j}(t) y_j(t) - ∫_0^t ∑_j K_{i j}(t, s) y_j(s) ds` on `LInfVec n T`
(with the corrected kernel transpose `K(t, s)` required by Fubini's theorem). -/
noncomputable def continuousLPDualOp {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K) :
    LInfVec n T →ₗ[ℝ] LInfVec m T where
  toFun y i :=
    MemLp.toLp (continuousLPDualRaw B K y i)
      (continuousLPDualRaw_memLp hB_meas hB_bdd hK_meas hK_bdd y i)
  map_add' y₁ y₂ := by
    funext i
    refine Lp.ext ?_
    set fy1i : LInfSpace T := MemLp.toLp (continuousLPDualRaw B K y₁ i)
      (continuousLPDualRaw_memLp hB_meas hB_bdd hK_meas hK_bdd y₁ i)
    set fy2i : LInfSpace T := MemLp.toLp (continuousLPDualRaw B K y₂ i)
      (continuousLPDualRaw_memLp hB_meas hB_bdd hK_meas hK_bdd y₂ i)
    have h1 := MemLp.coeFn_toLp
      (continuousLPDualRaw_memLp hB_meas hB_bdd hK_meas hK_bdd (y₁ + y₂) i)
    have h2 : (fy1i : ℝ → ℝ) =ᵐ[intervalMeasure T] continuousLPDualRaw B K y₁ i :=
      MemLp.coeFn_toLp _
    have h3 : (fy2i : ℝ → ℝ) =ᵐ[intervalMeasure T] continuousLPDualRaw B K y₂ i :=
      MemLp.coeFn_toLp _
    have hint1 : ∀ᵐ t ∂(intervalMeasure T), Integrable
        (fun s ↦ if s ≤ t then ∑ j : Fin n, K t s i j * (y₁ j : ℝ → ℝ) s else 0)
        (intervalMeasure T) :=
      (volterra_dual_integrable hK_meas hK_bdd y₁ i).prod_right_ae
    have hint2 : ∀ᵐ t ∂(intervalMeasure T), Integrable
        (fun s ↦ if s ≤ t then ∑ j : Fin n, K t s i j * (y₂ j : ℝ → ℝ) s else 0)
        (intervalMeasure T) :=
      (volterra_dual_integrable hK_meas hK_bdd y₂ i).prod_right_ae
    have hadd_all : ∀ᵐ t ∂(intervalMeasure T),
        ∀ j, ((y₁ + y₂) j : ℝ → ℝ) t = (y₁ j : ℝ → ℝ) t + (y₂ j : ℝ → ℝ) t :=
      ae_all_iff.mpr fun j ↦ Lp.coeFn_add (y₁ j) (y₂ j)
    have hint_eq : ∀ᵐ t ∂(intervalMeasure T),
        (∫ s, (if s ≤ t then
          ∑ j : Fin n, K t s i j * ((y₁ + y₂) j : ℝ → ℝ) s else 0) ∂(intervalMeasure T)) =
        (∫ s, (if s ≤ t then
          ∑ j : Fin n, K t s i j * (y₁ j : ℝ → ℝ) s else 0) ∂(intervalMeasure T)) +
        (∫ s, (if s ≤ t then
          ∑ j : Fin n, K t s i j * (y₂ j : ℝ → ℝ) s else 0) ∂(intervalMeasure T)) := by
      filter_upwards [hint1, hint2] with t ht1 ht2
      rw [← integral_add ht1 ht2]
      refine integral_congr_ae ?_
      filter_upwards [hadd_all] with s hs
      split_ifs
      · simp only [hs, mul_add, Finset.sum_add_distrib]
      · simp
    filter_upwards [h1, h2, h3, Lp.coeFn_add fy1i fy2i, hadd_all, hint_eq] with
        t ht1 ht2 ht3 htadd hy hint
    have hsum : (∑ j : Fin n, B t i j * ((y₁ + y₂) j : ℝ → ℝ) t) =
        (∑ j : Fin n, B t i j * (y₁ j : ℝ → ℝ) t) +
          ∑ j : Fin n, B t i j * (y₂ j : ℝ → ℝ) t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun j _ ↦ ?_
      rw [hy j, mul_add]
    change (MemLp.toLp (continuousLPDualRaw B K (y₁ + y₂) i) _ : ℝ → ℝ) t =
      ((fy1i + fy2i : LInfSpace T) : ℝ → ℝ) t
    rw [ht1, htadd, Pi.add_apply, ht2, ht3]
    rw [continuousLPDualRaw, continuousLPDualRaw, continuousLPDualRaw, hsum, hint]
    ring
  map_smul' r y := by
    funext i
    refine Lp.ext ?_
    set fyi : LInfSpace T := MemLp.toLp (continuousLPDualRaw B K y i)
      (continuousLPDualRaw_memLp hB_meas hB_bdd hK_meas hK_bdd y i)
    have h1 := MemLp.coeFn_toLp
      (continuousLPDualRaw_memLp hB_meas hB_bdd hK_meas hK_bdd (r • y) i)
    have h2 : (fyi : ℝ → ℝ) =ᵐ[intervalMeasure T] continuousLPDualRaw B K y i :=
      MemLp.coeFn_toLp _
    have hsmul_all : ∀ᵐ t ∂(intervalMeasure T),
        ∀ j, ((r • y) j : ℝ → ℝ) t = r * (y j : ℝ → ℝ) t :=
      ae_all_iff.mpr fun j ↦ Lp.coeFn_smul r (y j)
    have hint_eq : ∀ᵐ t ∂(intervalMeasure T),
        (∫ s, (if s ≤ t then
          ∑ j : Fin n, K t s i j * ((r • y) j : ℝ → ℝ) s else 0) ∂(intervalMeasure T)) =
        r * ∫ s, (if s ≤ t then
          ∑ j : Fin n, K t s i j * (y j : ℝ → ℝ) s else 0) ∂(intervalMeasure T) := by
      filter_upwards with t
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hsmul_all] with s hs
      split_ifs
      · simp only [hs, mul_left_comm, Finset.mul_sum]
      · simp
    filter_upwards [h1, h2, Lp.coeFn_smul r fyi, hsmul_all, hint_eq] with
        t ht1 ht2 htsmul hry hint
    have hsum : (∑ j : Fin n, B t i j * ((r • y) j : ℝ → ℝ) t) =
        r * ∑ j : Fin n, B t i j * (y j : ℝ → ℝ) t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr (Eq.refl Finset.univ) fun j _ ↦ ?_
      rw [hry j, mul_left_comm]
    rw [RingHom.id_apply]
    change (MemLp.toLp (continuousLPDualRaw B K (r • y) i) _ : ℝ → ℝ) t =
      ((r • fyi : LInfSpace T) : ℝ → ℝ) t
    rw [ht1, htsmul, Pi.smul_apply, smul_eq_mul, ht2]
    dsimp [continuousLPDualRaw]
    simp only [Pi.smul_apply] at hsum hint
    rw [hsum, hint]
    ring

/-- Almost-everywhere evaluation formula for `continuousLPDualOp`. -/
lemma continuousLPDualOp_ae {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (y : LInfVec n T) (i : Fin m) :
    ∀ᵐ t ∂(intervalMeasure T),
      (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y i : ℝ → ℝ) t =
        (∑ j : Fin n, B t i j * (y j : ℝ → ℝ) t) -
          ∫ s, (if s ≤ t then
            ∑ j : Fin n, K t s i j * (y j : ℝ → ℝ) s else 0) ∂(intervalMeasure T) :=
  MemLp.coeFn_toLp (continuousLPDualRaw_memLp hB_meas hB_bdd hK_meas hK_bdd y i)

/-- Fubini adjoint identity for the continuous linear programming Volterra operators:
`continuousBilin n T (continuousLPPrimalOp B K ... x) y =
  continuousBilin m T x (continuousLPDualOp B K ... y)`. -/
theorem continuousLP_adjoint {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (x : LInfVec m T) (y : LInfVec n T) :
    continuousBilin n T (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x) y =
      continuousBilin m T x (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y) := by
  obtain ⟨M_B, hMB⟩ := hB_bdd
  obtain ⟨M_K, hMK⟩ := hK_bdd
  choose Cx hCx_nn hCx using fun i ↦ lpTop_ae_bound (x i)
  choose Cy hCy_nn hCy using fun j ↦ lpTop_ae_bound (y j)
  have hB_prod_int : ∀ i j, Integrable (fun t ↦ (x i : ℝ → ℝ) t * B t i j * (y j : ℝ → ℝ) t)
      (intervalMeasure T) := fun i j ↦ by
    refine Integrable.of_bound
      (((Lp.aestronglyMeasurable (x i)).mul (hB_meas i j)).mul (Lp.aestronglyMeasurable (y j)))
      (Cx i * max M_B 0 * Cy j) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hCx i, hCy j] with t ht hxt hyt
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hxt ((hMB t ht i j).trans (le_max_left _ _))
      (abs_nonneg _) (hCx_nn i)) hyt (abs_nonneg _) (mul_nonneg (hCx_nn i) (le_max_right _ _))
  have hV_prod_int : ∀ i j, Integrable
      (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then (x i : ℝ → ℝ) p.2 * K p.2 p.1 i j * (y j : ℝ → ℝ) p.1
        else 0)
      ((intervalMeasure T).prod (intervalMeasure T)) := fun i j ↦ by
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (x i : ℝ → ℝ) p.2 * K p.2 p.1 i j * (y j : ℝ → ℝ) p.1)
        ((intervalMeasure T).prod (intervalMeasure T)) :=
      (((Lp.aestronglyMeasurable (x i)).comp_snd).mul
        ((hK_meas i j).comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving)).mul
        ((Lp.aestronglyMeasurable (y j)).comp_fst)
    have him : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then
          (x i : ℝ → ℝ) p.2 * K p.2 p.1 i j * (y j : ℝ → ℝ) p.1 else 0)
        ((intervalMeasure T).prod (intervalMeasure T)) := by
      have heq : (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then
          (x i : ℝ → ℝ) p.2 * K p.2 p.1 i j * (y j : ℝ → ℝ) p.1 else 0) =
          Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
            (fun p : ℝ × ℝ ↦ (x i : ℝ → ℝ) p.2 * K p.2 p.1 i j * (y j : ℝ → ℝ) p.1) := by
        ext p; simp [Set.indicator]
      rw [heq]
      exact hm.indicator (measurableSet_le measurable_fst measurable_snd)
    refine Integrable.of_bound him (Cx i * max M_K 0 * Cy j) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (hCx i),
      Measure.quasiMeasurePreserving_fst.ae (hCy j)] with p ht hs hxs hyt
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hxs ((hMK p.2 hs p.1 ht i j).trans (le_max_left _ _))
        (abs_nonneg _) (hCx_nn i)) hyt (abs_nonneg _)
        (mul_nonneg (hCx_nn i) (le_max_right _ _))
    · rw [abs_zero]
      exact mul_nonneg (mul_nonneg (hCx_nn i) (le_max_right _ _)) (hCy_nn j)
  have hLHS : continuousBilin n T
      (continuousLPPrimalOp B K hB_meas ⟨M_B, hMB⟩ hK_meas ⟨M_K, hMK⟩ x) y =
      (∑ j : Fin n, ∑ i : Fin m,
        ∫ t, (x i : ℝ → ℝ) t * B t i j * (y j : ℝ → ℝ) t ∂(intervalMeasure T)) -
      (∑ j : Fin n, ∑ i : Fin m, ∫ t, (∫ s,
        (if t ≤ s then (x i : ℝ → ℝ) s * K s t i j * (y j : ℝ → ℝ) t else 0)
        ∂(intervalMeasure T)) ∂(intervalMeasure T)) := by
    rw [continuousBilin_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr (Eq.refl Finset.univ) fun j _ ↦ ?_
    have h1 : Integrable (fun t ↦ ∑ i : Fin m, (x i : ℝ → ℝ) t * B t i j * (y j : ℝ → ℝ) t)
        (intervalMeasure T) :=
      integrable_finset_sum_fun Finset.univ _ (intervalMeasure T) fun i _ ↦ hB_prod_int i j
    have h2 : Integrable (fun t ↦ ∑ i : Fin m, ∫ s,
        (if t ≤ s then (x i : ℝ → ℝ) s * K s t i j * (y j : ℝ → ℝ) t else 0)
        ∂(intervalMeasure T)) (intervalMeasure T) :=
      integrable_finset_sum_fun Finset.univ _ (intervalMeasure T)
        fun i _ ↦ (hV_prod_int i j).integral_prod_left
    have hae : (fun t ↦ (continuousLPPrimalOp B K hB_meas ⟨M_B, hMB⟩ hK_meas ⟨M_K, hMK⟩ x j :
        ℝ → ℝ) t * (y j : ℝ → ℝ) t) =ᵐ[intervalMeasure T]
        fun t ↦ (∑ i : Fin m, (x i : ℝ → ℝ) t * B t i j * (y j : ℝ → ℝ) t) -
          (∑ i : Fin m, ∫ s,
            (if t ≤ s then (x i : ℝ → ℝ) s * K s t i j * (y j : ℝ → ℝ) t else 0)
            ∂(intervalMeasure T)) := by
      have hint_s : ∀ᵐ t ∂(intervalMeasure T), ∀ i, Integrable
          (fun s ↦ if t ≤ s then (x i : ℝ → ℝ) s * K s t i j * (y j : ℝ → ℝ) t else 0)
          (intervalMeasure T) :=
        ae_all_iff.mpr fun i ↦ (hV_prod_int i j).prod_right_ae
      filter_upwards [continuousLPPrimalOp_ae B K hB_meas ⟨M_B, hMB⟩ hK_meas ⟨M_K, hMK⟩ x j,
        hint_s] with t ht hts
      rw [ht, sub_mul, Finset.sum_mul, ← integral_mul_const]
      congr 1
      rw [← integral_finset_sum_fun Finset.univ _ (intervalMeasure T) fun i _ ↦ hts i]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      split_ifs with hts_le
      · simp [Finset.sum_mul]
      · simp
    rw [integral_congr_ae hae, integral_sub h1 h2,
      integral_finset_sum_fun Finset.univ _ (intervalMeasure T) fun i _ ↦ hB_prod_int i j,
      integral_finset_sum_fun Finset.univ _ (intervalMeasure T)
        fun i _ ↦ (hV_prod_int i j).integral_prod_left]
  have hRHS : continuousBilin m T x
      (continuousLPDualOp B K hB_meas ⟨M_B, hMB⟩ hK_meas ⟨M_K, hMK⟩ y) =
      (∑ i : Fin m, ∑ j : Fin n,
        ∫ t, (x i : ℝ → ℝ) t * B t i j * (y j : ℝ → ℝ) t ∂(intervalMeasure T)) -
      (∑ i : Fin m, ∑ j : Fin n, ∫ t, (∫ s,
        (if s ≤ t then (x i : ℝ → ℝ) t * K t s i j * (y j : ℝ → ℝ) s else 0)
        ∂(intervalMeasure T)) ∂(intervalMeasure T)) := by
    rw [continuousBilin_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦ ?_
    have h1 : Integrable (fun t ↦ ∑ j : Fin n, (x i : ℝ → ℝ) t * B t i j * (y j : ℝ → ℝ) t)
        (intervalMeasure T) :=
      integrable_finset_sum_fun Finset.univ _ (intervalMeasure T) fun j _ ↦ hB_prod_int i j
    have hV2 : ∀ j, Integrable (fun p : ℝ × ℝ ↦
        if p.2 ≤ p.1 then (x i : ℝ → ℝ) p.1 * K p.1 p.2 i j * (y j : ℝ → ℝ) p.2 else 0)
        ((intervalMeasure T).prod (intervalMeasure T)) :=
      fun j ↦ (hV_prod_int i j).swap
    have h2 : Integrable (fun t ↦ ∑ j : Fin n, ∫ s,
        (if s ≤ t then (x i : ℝ → ℝ) t * K t s i j * (y j : ℝ → ℝ) s else 0)
        ∂(intervalMeasure T)) (intervalMeasure T) :=
      integrable_finset_sum_fun Finset.univ _ (intervalMeasure T)
        fun j _ ↦ (hV2 j).integral_prod_left
    have hae : (fun t ↦ (x i : ℝ → ℝ) t *
        (continuousLPDualOp B K hB_meas ⟨M_B, hMB⟩ hK_meas ⟨M_K, hMK⟩ y i : ℝ → ℝ) t) =ᵐ[
        intervalMeasure T]
        fun t ↦ (∑ j : Fin n, (x i : ℝ → ℝ) t * B t i j * (y j : ℝ → ℝ) t) -
          (∑ j : Fin n, ∫ s,
            (if s ≤ t then (x i : ℝ → ℝ) t * K t s i j * (y j : ℝ → ℝ) s else 0)
            ∂(intervalMeasure T)) := by
      have hint_s : ∀ᵐ t ∂(intervalMeasure T), ∀ j, Integrable
          (fun s ↦ if s ≤ t then (x i : ℝ → ℝ) t * K t s i j * (y j : ℝ → ℝ) s else 0)
          (intervalMeasure T) :=
        ae_all_iff.mpr fun j ↦ (hV2 j).prod_right_ae
      filter_upwards [continuousLPDualOp_ae B K hB_meas ⟨M_B, hMB⟩ hK_meas ⟨M_K, hMK⟩ y i,
        hint_s] with t ht hts
      rw [ht, mul_sub, Finset.mul_sum, ← integral_const_mul]
      congr 1
      · refine Finset.sum_congr (Eq.refl Finset.univ) fun j _ ↦ by ring
      · rw [← integral_finset_sum_fun Finset.univ _ (intervalMeasure T) fun j _ ↦ hts j]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        split_ifs
        · simp only [Finset.mul_sum]
          refine Finset.sum_congr (Eq.refl Finset.univ) fun j _ ↦ by ring
        · simp
    rw [integral_congr_ae hae, integral_sub h1 h2,
      integral_finset_sum_fun Finset.univ _ (intervalMeasure T) fun j _ ↦ hB_prod_int i j,
      integral_finset_sum_fun Finset.univ _ (intervalMeasure T)
        fun j _ ↦ (hV2 j).integral_prod_left]
  rw [hLHS, hRHS]
  congr 1
  · exact Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr (Eq.refl Finset.univ) fun i _ ↦
      Finset.sum_congr (Eq.refl Finset.univ) fun j _ ↦ ?_
    exact integral_integral_swap (hV_prod_int i j)

/-- Bridge identifying `posDualCone (continuousBilin m T) (nonnegLInfCone m T)` with
coordinatewise almost-everywhere nonnegativity. -/
lemma mem_posDualCone_nonnegLInfCone_iff {m : ℕ} {T : ℝ} {w : LInfVec m T} :
    w ∈ posDualCone (continuousBilin m T) (nonnegLInfCone m T : Set (LInfVec m T)) ↔
      ∀ i, 0 ≤ᵐ[intervalMeasure T] (w i : ℝ → ℝ) := by
  constructor
  · intro hw i
    by_contra hnot
    let g : ℝ → ℝ := (Lp.aestronglyMeasurable (w i)).mk (w i : ℝ → ℝ)
    have hg_meas : Measurable g := (Lp.aestronglyMeasurable (w i)).stronglyMeasurable_mk.measurable
    have hg_ae : (w i : ℝ → ℝ) =ᵐ[intervalMeasure T] g :=
      (Lp.aestronglyMeasurable (w i)).ae_eq_mk
    let s : Set ℝ := {t : ℝ | g t < 0}
    have hs_meas : MeasurableSet s := measurableSet_lt hg_meas measurable_const
    have hs_pos : 0 < intervalMeasure T s := by
      by_contra hle
      have hs0 : intervalMeasure T s = 0 :=
        le_antisymm (not_lt.mp hle) bot_le
      apply hnot
      have hg_nn : 0 ≤ᵐ[intervalMeasure T] g := by
        rw [Filter.EventuallyLE, ae_iff]
        convert hs0 using 2
        ext t; simp [s]
      filter_upwards [hg_ae, hg_nn] with t ht1 ht2
      simp only [Pi.zero_apply] at ht2 ⊢
      linarith
    let f : Fin m → ℝ → ℝ := fun k t ↦ if k = i then (if g t < 0 then (1 : ℝ) else 0) else 0
    have hf_meas : ∀ k, AEStronglyMeasurable (f k) (intervalMeasure T) := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [f, ↓reduceIte]
        exact (Measurable.ite hs_meas measurable_const measurable_const).aestronglyMeasurable
      · simp only [f, hk, ↓reduceIte]; exact aestronglyMeasurable_const
    have hf_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ k, |f k t| ≤ C :=
      ⟨1, fun t _ k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [f, ↓reduceIte]
          split_ifs <;> norm_num
        · simp [f, hk]⟩
    let u : LInfVec m T := lpVecOfBound f hf_meas hf_bdd
    have hu_cone : u ∈ nonnegLInfCone m T := fun k ↦ by
      filter_upwards [lpVecOfBound_ae f hf_meas hf_bdd k] with t ht
      simp only [Pi.zero_apply]
      rw [ht]
      by_cases hk : k = i
      · subst hk; simp only [f, ↓reduceIte]; split_ifs <;> norm_num
      · simp [f, hk]
    have hnonneg : 0 ≤ continuousBilin m T w u := hw u hu_cone
    have hval : continuousBilin m T w u =
        -(∫ t, -(g t * (if g t < 0 then (1 : ℝ) else 0)) ∂(intervalMeasure T)) := by
      rw [continuousBilin_apply]
      have hterm : ∀ k : Fin m,
          (∫ t, (w k : ℝ → ℝ) t * (u k : ℝ → ℝ) t ∂(intervalMeasure T)) =
          if k = i then -(∫ t, -(g t * (if g t < 0 then (1 : ℝ) else 0)) ∂(intervalMeasure T))
          else 0 := fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [↓reduceIte, integral_neg, neg_neg]
          refine integral_congr_ae ?_
          filter_upwards [hg_ae, lpVecOfBound_ae f hf_meas hf_bdd k] with t hgt hut
          rw [hgt, hut]
          simp [f]
        · simp only [hk, ↓reduceIte]
          have hae : (fun t ↦ (w k : ℝ → ℝ) t * (u k : ℝ → ℝ) t) =ᵐ[intervalMeasure T]
              fun _ ↦ 0 := by
            filter_upwards [lpVecOfBound_ae f hf_meas hf_bdd k] with t ht
            rw [ht]
            simp [f, hk]
          rw [integral_congr_ae hae, integral_zero]
      rw [Finset.sum_eq_single i
        (fun k _ hk ↦ by rw [hterm k]; split_ifs <;> [contradiction; rfl])
        (fun h ↦ False.elim (h (Finset.mem_univ i))), hterm i]
      split_ifs <;> [rfl; contradiction]
    have hint_neg : Integrable (fun t ↦ -(g t * (if g t < 0 then (1 : ℝ) else 0)))
        (intervalMeasure T) := by
      obtain ⟨Cw, _, hCw⟩ := lpTop_ae_bound (w i)
      have hm : AEStronglyMeasurable (fun t ↦ -(g t * (if g t < 0 then (1 : ℝ) else 0)))
          (intervalMeasure T) :=
        (hg_meas.mul
          (Measurable.ite hs_meas measurable_const measurable_const)).neg.aestronglyMeasurable
      refine Integrable.of_bound hm Cw ?_
      filter_upwards [hg_ae, hCw] with t hgt hwt
      rw [Real.norm_eq_abs, abs_neg, abs_mul, ← hgt]
      split_ifs <;> simp [hwt, le_trans (abs_nonneg _) hwt]
    have hpos_int : 0 < ∫ t, -(g t * (if g t < 0 then (1 : ℝ) else 0)) ∂(intervalMeasure T) := by
      rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t ↦ ?_) hint_neg]
      · have hsupp : (Function.support fun t ↦ -(g t * (if g t < 0 then (1 : ℝ) else 0))) = s := by
          ext t
          simp only [Function.mem_support, ne_eq, neg_eq_zero, mul_ite, mul_one, mul_zero, s,
            Set.mem_ofPred_eq]
          split_ifs with hlt
          · exact ⟨fun _ ↦ hlt, fun _ ↦ hlt.ne⟩
          · exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (hlt h)⟩
        rwa [hsupp]
      · simp only [Pi.zero_apply]
        split_ifs with hlt
        · linarith
        · simp
    linarith
  · intro hw u hu
    rw [continuousBilin_apply]
    refine Finset.sum_nonneg fun i _ ↦ integral_nonneg_of_ae ?_
    filter_upwards [hw i, hu i] with t hwt hut
    simp only [Pi.zero_apply] at hwt hut
    exact mul_nonneg hwt hut

end VolterraOperators

end Papers.arxiv_2211_02522

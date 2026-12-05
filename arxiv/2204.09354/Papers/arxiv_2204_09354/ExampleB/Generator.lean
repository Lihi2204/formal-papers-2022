module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.FellerSemigroup
public import Papers.arxiv_2204_09354.ExampleB.Carrier

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Example B Generators: Boundary Functionals, Domains, Density, and PMP

Defines the general Feller boundary functionals `exaBF1` and `exaBF2` (`\eqref{exa2:1}`),
the Brownian diffusion generator `exaBGenerator` (`A`) on `C(IntervalI r, ℝ)`, and the
auxiliary concatenated generator `exaBConcatGenerator` (`A^{co}`, `\eqref{exa2:4}`) on
`C(IntervalI r ⊕ Fin 2, ℝ)`, and proves domain density (`dense_exaBDomain`,
`dense_exaBConcatDomain`) and the positive maximum principle
(`positiveMaximumPrinciple_exaBGenerator`, `positiveMaximumPrinciple_exaBConcatGenerator`)
for Section 6.2 (, , `konkusarchiv.tex`, ll. 885–930) of
Adam Bobrowski, *Concatenation of dishonest Feller processes, exit laws, and limit theorems on
graphs*, `arXiv:2204.09354`.
-/

@[expose] public section

noncomputable section

open Filter Set ProbabilityTheory
open scoped Polynomial Topology

namespace Papers.arxiv_2204_09354

section GeneratorsAndPMP

/-- Left boundary functional `F_1(f) = p f''(0) - (1 - p) f'(0) + c f(0)`. -/
def exaBF1 (r : ℝ) (hr : 0 < r) (p c : ℝ) (f : C(IntervalI r, ℝ)) : ℝ :=
  p * intervalDeriv2 r hr f (intervalZero r hr) -
    (1 - p) * intervalDeriv r hr f (intervalZero r hr) + c * f (intervalZero r hr)

theorem exaBF1_def (r : ℝ) (hr : 0 < r) (p c : ℝ) (f : C(IntervalI r, ℝ)) :
    exaBF1 r hr p c f = p * intervalDeriv2 r hr f (intervalZero r hr) -
      (1 - p) * intervalDeriv r hr f (intervalZero r hr) + c * f (intervalZero r hr) := rfl

/-- Right boundary functional `F_2(f) = q f''(r) + (1 - q) f'(r) + d f(r)`. -/
def exaBF2 (r : ℝ) (hr : 0 < r) (q d : ℝ) (f : C(IntervalI r, ℝ)) : ℝ :=
  q * intervalDeriv2 r hr f (intervalRight r hr) +
    (1 - q) * intervalDeriv r hr f (intervalRight r hr) + d * f (intervalRight r hr)

theorem exaBF2_def (r : ℝ) (hr : 0 < r) (q d : ℝ) (f : C(IntervalI r, ℝ)) :
    exaBF2 r hr q d f = q * intervalDeriv2 r hr f (intervalRight r hr) +
      (1 - q) * intervalDeriv r hr f (intervalRight r hr) + d * f (intervalRight r hr) := rfl

theorem exaBF1_add {r : ℝ} {hr : 0 < r} (p c : ℝ) {f g : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (hg : HasContinuousSecondDeriv r hr g) :
    exaBF1 r hr p c (f + g) = exaBF1 r hr p c f + exaBF1 r hr p c g := by
  simp only [exaBF1_def, intervalDeriv_add hf hg, intervalDeriv2_add hf hg,
    ContinuousMap.add_apply]; ring

theorem exaBF1_smul {r : ℝ} {hr : 0 < r} (p c a : ℝ) {f : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) :
    exaBF1 r hr p c (a • f) = a * exaBF1 r hr p c f := by
  simp only [exaBF1_def, intervalDeriv_smul a hf, intervalDeriv2_smul a hf,
    ContinuousMap.smul_apply, smul_eq_mul]; ring

theorem exaBF1_sub {r : ℝ} {hr : 0 < r} (p c : ℝ) {f g : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (hg : HasContinuousSecondDeriv r hr g) :
    exaBF1 r hr p c (f - g) = exaBF1 r hr p c f - exaBF1 r hr p c g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g,
    exaBF1_add p c hf (hasContinuousSecondDeriv_smul (-1) hg),
    exaBF1_smul p c (-1) hg]; ring

theorem exaBF2_add {r : ℝ} {hr : 0 < r} (q d : ℝ) {f g : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (hg : HasContinuousSecondDeriv r hr g) :
    exaBF2 r hr q d (f + g) = exaBF2 r hr q d f + exaBF2 r hr q d g := by
  simp only [exaBF2_def, intervalDeriv_add hf hg, intervalDeriv2_add hf hg,
    ContinuousMap.add_apply]; ring

theorem exaBF2_smul {r : ℝ} {hr : 0 < r} (q d a : ℝ) {f : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) :
    exaBF2 r hr q d (a • f) = a * exaBF2 r hr q d f := by
  simp only [exaBF2_def, intervalDeriv_smul a hf, intervalDeriv2_smul a hf,
    ContinuousMap.smul_apply, smul_eq_mul]; ring

theorem exaBF2_sub {r : ℝ} {hr : 0 < r} (q d : ℝ) {f g : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (hg : HasContinuousSecondDeriv r hr g) :
    exaBF2 r hr q d (f - g) = exaBF2 r hr q d f - exaBF2 r hr q d g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g,
    exaBF2_add q d hf (hasContinuousSecondDeriv_smul (-1) hg),
    exaBF2_smul q d (-1) hg]; ring

/-- Domain of the generator on `C(IntervalI r, ℝ)`. -/
def exaBDomain (r : ℝ) (hr : 0 < r) (p c q d : ℝ) : Submodule ℝ C(IntervalI r, ℝ) where
  carrier := { f : C(IntervalI r, ℝ) |
    HasContinuousSecondDeriv r hr f ∧ exaBF1 r hr p c f = 0 ∧ exaBF2 r hr q d f = 0 }
  add_mem' := by
    rintro f g ⟨hf, hf1, hf2⟩ ⟨hg, hg1, hg2⟩
    exact ⟨hasContinuousSecondDeriv_add hf hg,
      by rw [exaBF1_add p c hf hg, hf1, hg1, add_zero],
      by rw [exaBF2_add q d hf hg, hf2, hg2, add_zero]⟩
  zero_mem' := ⟨hasContinuousSecondDeriv_zero r hr,
    by simp [exaBF1_def, intervalDeriv_zero, intervalDeriv2_zero],
    by simp [exaBF2_def, intervalDeriv_zero, intervalDeriv2_zero]⟩
  smul_mem' := by
    rintro a f ⟨hf, hf1, hf2⟩
    exact ⟨hasContinuousSecondDeriv_smul a hf,
      by rw [exaBF1_smul p c a hf, hf1, mul_zero],
      by rw [exaBF2_smul q d a hf, hf2, mul_zero]⟩

theorem exaBDomain_def (r : ℝ) (hr : 0 < r) (p c q d : ℝ) :
    (exaBDomain r hr p c q d : Set C(IntervalI r, ℝ)) = { f : C(IntervalI r, ℝ) |
      HasContinuousSecondDeriv r hr f ∧ exaBF1 r hr p c f = 0 ∧ exaBF2 r hr q d f = 0 } := rfl

@[simp, grind =] theorem mem_exaBDomain_iff {r : ℝ} {hr : 0 < r} {p c q d : ℝ}
    {f : C(IntervalI r, ℝ)} : f ∈ exaBDomain r hr p c q d ↔
      HasContinuousSecondDeriv r hr f ∧ exaBF1 r hr p c f = 0 ∧ exaBF2 r hr q d f = 0 := Iff.rfl

/-- Unbounded diffusion generator `A f = (1 / 2) f''` on `C(IntervalI r, ℝ)`. -/
def exaBGenerator (r : ℝ) (hr : 0 < r) (p c q d : ℝ) :
    C(IntervalI r, ℝ) →ₗ.[ℝ] C(IntervalI r, ℝ) where
  domain := exaBDomain r hr p c q d
  toFun :=
    { toFun := fun f ↦ ⟨fun x ↦ (1 / 2 : ℝ) * intervalDeriv2 r hr (f : C(IntervalI r, ℝ)) x,
        continuous_const.mul (continuous_intervalDeriv2 f.2.1)⟩
      map_add' := fun f g ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, Submodule.coe_add]
        rw [intervalDeriv2_add f.2.1 g.2.1 x]; ring
      map_smul' := fun a f ↦ by
        ext x; simp only [RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul, Submodule.coe_smul]
        rw [intervalDeriv2_smul a f.2.1 x]; ring }

@[simp] theorem exaBGenerator_domain (r : ℝ) (hr : 0 < r) (p c q d : ℝ) :
    (exaBGenerator r hr p c q d).domain = exaBDomain r hr p c q d := rfl

@[simp] theorem exaBGenerator_apply_apply (r : ℝ) (hr : 0 < r) (p c q d : ℝ)
    (f : (exaBGenerator r hr p c q d).domain) (x : IntervalI r) :
    exaBGenerator r hr p c q d f x =
      (1 / 2 : ℝ) * intervalDeriv2 r hr (f : C(IntervalI r, ℝ)) x := rfl

/-- Restriction of `f : C(IntervalI r ⊕ Fin 2, ℝ)` to `C(IntervalI r, ℝ)`. -/
def exaBInlRestrict (r : ℝ) : C(IntervalI r ⊕ Fin 2, ℝ) →L[ℝ] C(IntervalI r, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp ⟨Sum.inl, continuous_inl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1
    (fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le_iff_abs_le (norm_nonneg f)]
      intro x; simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (Sum.inl x))

@[simp] theorem exaBInlRestrict_apply (r : ℝ) (f : C(IntervalI r ⊕ Fin 2, ℝ))
    (x : IntervalI r) : exaBInlRestrict r f x = f (Sum.inl x) := rfl

/-- Zero extension of `f : C(IntervalI r, ℝ)` to `C(IntervalI r ⊕ Fin 2, ℝ)`. -/
def exaBInlExtend (r : ℝ) : C(IntervalI r, ℝ) →L[ℝ] C(IntervalI r ⊕ Fin 2, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨Sum.elim f (fun _ ↦ 0), f.continuous.sumElim continuous_const⟩
      map_add' := fun f g ↦ by ext z; cases z <;> simp
      map_smul' := fun c f ↦ by ext z; cases z <;> simp } 1
    (fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le_iff_abs_le (norm_nonneg f)]
      rintro (x | k)
      · simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
      · simp [norm_nonneg])

@[simp] theorem exaBInlExtend_apply_inl (r : ℝ) (f : C(IntervalI r, ℝ)) (x : IntervalI r) :
    exaBInlExtend r f (Sum.inl x) = f x := rfl

@[simp] theorem exaBInlExtend_apply_inr (r : ℝ) (f : C(IntervalI r, ℝ)) (k : Fin 2) :
    exaBInlExtend r f (Sum.inr k) = 0 := rfl

/-- Domain of the auxiliary concatenated generator on `IntervalI r ⊕ Fin 2`. -/
def exaBConcatDomain (r : ℝ) (hr : 0 < r) (p c c' q d d' : ℝ) :
    Submodule ℝ C(IntervalI r ⊕ Fin 2, ℝ) where
  carrier := { f : C(IntervalI r ⊕ Fin 2, ℝ) |
    HasContinuousSecondDeriv r hr (exaBInlRestrict r f) ∧
      exaBF1 r hr p c (exaBInlRestrict r f) = c' * f (Sum.inr 0) ∧
      exaBF2 r hr q d (exaBInlRestrict r f) = d' * f (Sum.inr 1) }
  add_mem' := by
    rintro f g ⟨hf, hf1, hf2⟩ ⟨hg, hg1, hg2⟩
    refine ⟨hasContinuousSecondDeriv_add hf hg, ?_, ?_⟩
    · rw [map_add, exaBF1_add p c hf hg, hf1, hg1]; simp [mul_add]
    · rw [map_add, exaBF2_add q d hf hg, hf2, hg2]; simp [mul_add]
  zero_mem' := ⟨hasContinuousSecondDeriv_zero r hr,
    by simp [exaBF1_def, intervalDeriv_zero, intervalDeriv2_zero],
    by simp [exaBF2_def, intervalDeriv_zero, intervalDeriv2_zero]⟩
  smul_mem' := by
    rintro a f ⟨hf, hf1, hf2⟩
    refine ⟨hasContinuousSecondDeriv_smul a hf, ?_, ?_⟩
    · rw [map_smul, exaBF1_smul p c a hf, hf1]; simp; ring
    · rw [map_smul, exaBF2_smul q d a hf, hf2]; simp; ring

theorem exaBConcatDomain_def (r : ℝ) (hr : 0 < r) (p c c' q d d' : ℝ) :
    (exaBConcatDomain r hr p c c' q d d' : Set C(IntervalI r ⊕ Fin 2, ℝ)) =
      { f : C(IntervalI r ⊕ Fin 2, ℝ) |
        HasContinuousSecondDeriv r hr (exaBInlRestrict r f) ∧
          exaBF1 r hr p c (exaBInlRestrict r f) = c' * f (Sum.inr 0) ∧
          exaBF2 r hr q d (exaBInlRestrict r f) = d' * f (Sum.inr 1) } := rfl

@[simp, grind =] theorem mem_exaBConcatDomain_iff {r : ℝ} {hr : 0 < r} {p c c' q d d' : ℝ}
    {f : C(IntervalI r ⊕ Fin 2, ℝ)} :
    f ∈ exaBConcatDomain r hr p c c' q d d' ↔
      HasContinuousSecondDeriv r hr (exaBInlRestrict r f) ∧
        exaBF1 r hr p c (exaBInlRestrict r f) = c' * f (Sum.inr 0) ∧
        exaBF2 r hr q d (exaBInlRestrict r f) = d' * f (Sum.inr 1) := Iff.rfl

/-- Auxiliary concatenated generator on `C(IntervalI r ⊕ Fin 2, ℝ)`. -/
def exaBConcatGenerator (r : ℝ) (hr : 0 < r) (p c c' q d d' : ℝ) :
    C(IntervalI r ⊕ Fin 2, ℝ) →ₗ.[ℝ] C(IntervalI r ⊕ Fin 2, ℝ) where
  domain := exaBConcatDomain r hr p c c' q d d'
  toFun :=
    { toFun := fun f ↦ exaBInlExtend r
        ⟨fun x ↦ (1 / 2 : ℝ) * intervalDeriv2 r hr (exaBInlRestrict r (f : _)) x,
          continuous_const.mul (continuous_intervalDeriv2 f.2.1)⟩
      map_add' := fun f g ↦ by
        ext (x | k)
        · simp only [exaBInlExtend_apply_inl, ContinuousMap.coe_mk, ContinuousMap.add_apply,
            Submodule.coe_add, map_add]
          rw [intervalDeriv2_add f.2.1 g.2.1 x]; ring
        · simp
      map_smul' := fun a f ↦ by
        ext (x | k)
        · simp only [RingHom.id_apply, exaBInlExtend_apply_inl, ContinuousMap.coe_mk,
            ContinuousMap.smul_apply, smul_eq_mul, Submodule.coe_smul, map_smul]
          rw [intervalDeriv2_smul a f.2.1 x]; ring
        · simp }

@[simp] theorem exaBConcatGenerator_domain (r : ℝ) (hr : 0 < r) (p c c' q d d' : ℝ) :
    (exaBConcatGenerator r hr p c c' q d d').domain =
      exaBConcatDomain r hr p c c' q d d' := rfl

@[simp] theorem exaBConcatGenerator_apply_inl (r : ℝ) (hr : 0 < r) (p c c' q d d' : ℝ)
    (f : (exaBConcatGenerator r hr p c c' q d d').domain) (x : IntervalI r) :
    exaBConcatGenerator r hr p c c' q d d' f (Sum.inl x) =
      (1 / 2 : ℝ) * intervalDeriv2 r hr (exaBInlRestrict r (f : _)) x := rfl

@[simp] theorem exaBConcatGenerator_apply_inr (r : ℝ) (hr : 0 < r) (p c c' q d d' : ℝ)
    (f : (exaBConcatGenerator r hr p c c' q d d').domain) (k : Fin 2) :
    exaBConcatGenerator r hr p c c' q d d' f (Sum.inr k) = 0 := rfl

lemma exists_hasContinuousSecondDeriv_near_with_bcs {r : ℝ} (hr : 0 < r)
    {p c q d : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (f : C(IntervalI r, ℝ)) (t₁ t₂ ε : ℝ) (hε : 0 < ε) :
    ∃ u : C(IntervalI r, ℝ), HasContinuousSecondDeriv r hr u ∧
      exaBF1 r hr p c u = t₁ ∧ exaBF2 r hr q d u = t₂ ∧ ‖u - f‖ < ε := by
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 r f (ε / 2) (half_pos hε)
  let PC : C(IntervalI r, ℝ) := P.toContinuousMapOn (Set.Icc 0 r)
  have hPC_c2 : HasContinuousSecondDeriv r hr PC := by
    convert (hasContinuousSecondDeriv_of_hasDerivAt (hr := hr)
      (fun x ↦ P.hasDerivAt x) (fun x ↦ P.derivative.hasDerivAt x)
      P.derivative.derivative.continuous).1 using 1
    ext x; rfl
  let M : ℝ := |t₁ - exaBF1 r hr p c PC| + |t₂ - exaBF2 r hr q d PC| + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min (min 1 (r / 2)) (ε / M)
  have hδ0 : 0 < δ := lt_min (lt_min one_pos (half_pos hr)) (div_pos hε hM)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδM : δ ≤ ε / M := min_le_right _ _
  obtain ⟨hL_c2, hL_norm, hL0, hL0', hL0'', hLr, hLr', hLr'',
    hR_c2, hR_norm, hR0, hR0', hR0'', hRr, hRr', hRr''⟩ := collar_spec hr hδ0 hδr
  have hinv_le : 1 / δ ≤ 1 / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ0 (pow_pos hδ0 2), one_mul, one_mul, sq]; nlinarith
  have h36 : 3 / δ ≤ 6 / δ ^ 2 := by
    have hpos2 : 0 < 1 / δ ^ 2 := div_pos zero_lt_one (pow_pos hδ0 2)
    rw [show (3 : ℝ) / δ = 3 * (1 / δ) by ring, show (6 : ℝ) / δ ^ 2 = 6 * (1 / δ ^ 2) by ring]
    linarith
  have hF1L : 3 / δ ≤ exaBF1 r hr p c (collarLeft r δ) := by
    have h6 : 3 / δ * p ≤ 6 / δ ^ 2 * p := mul_le_mul_of_nonneg_right h36 hp.1
    rw [exaBF1_def, hL0, hL0', hL0'']; nlinarith [hp.1, hp.2, hc, h6]
  have hF2R : 3 / δ ≤ exaBF2 r hr q d (collarRight r δ) := by
    have h6 : 3 / δ * q ≤ 6 / δ ^ 2 * q := mul_le_mul_of_nonneg_right h36 hq.1
    rw [exaBF2_def, hRr, hRr', hRr'']; nlinarith [hq.1, hq.2, hd, h6]
  have hF1L_pos : 0 < exaBF1 r hr p c (collarLeft r δ) :=
    lt_of_lt_of_le (div_pos (by norm_num) hδ0) hF1L
  have hF2R_pos : 0 < exaBF2 r hr q d (collarRight r δ) :=
    lt_of_lt_of_le (div_pos (by norm_num) hδ0) hF2R
  have hF1R : exaBF1 r hr p c (collarRight r δ) = 0 := by
    rw [exaBF1_def, hR0, hR0', hR0'']; ring
  have hF2L : exaBF2 r hr q d (collarLeft r δ) = 0 := by
    rw [exaBF2_def, hLr, hLr', hLr'']; ring
  let s₁ := (t₁ - exaBF1 r hr p c PC) / exaBF1 r hr p c (collarLeft r δ)
  let s₂ := (t₂ - exaBF2 r hr q d PC) / exaBF2 r hr q d (collarRight r δ)
  let u := PC + s₁ • collarLeft r δ + s₂ • collarRight r δ
  have hu_c2_left := hasContinuousSecondDeriv_add hPC_c2 (hasContinuousSecondDeriv_smul s₁ hL_c2)
  refine ⟨u, hasContinuousSecondDeriv_add hu_c2_left (hasContinuousSecondDeriv_smul s₂ hR_c2),
    ?_, ?_, ?_⟩
  · dsimp only [u]
    rw [exaBF1_add p c hu_c2_left (hasContinuousSecondDeriv_smul s₂ hR_c2),
      exaBF1_add p c hPC_c2 (hasContinuousSecondDeriv_smul s₁ hL_c2),
      exaBF1_smul p c s₁ hL_c2, exaBF1_smul p c s₂ hR_c2, hF1R, mul_zero, add_zero]
    dsimp [s₁]; field_simp [hF1L_pos.ne']; ring
  · dsimp only [u]
    rw [exaBF2_add q d hu_c2_left (hasContinuousSecondDeriv_smul s₂ hR_c2),
      exaBF2_add q d hPC_c2 (hasContinuousSecondDeriv_smul s₁ hL_c2),
      exaBF2_smul q d s₁ hL_c2, exaBF2_smul q d s₂ hR_c2, hF2L, mul_zero, add_zero]
    dsimp [s₂]; field_simp [hF2R_pos.ne']; ring
  · have hs1 : |s₁| ≤ |t₁ - exaBF1 r hr p c PC| * (δ / 3) := by
      rw [abs_div, abs_of_pos hF1L_pos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        ((inv_anti₀ (div_pos (by norm_num) hδ0) hF1L).trans_eq (inv_div _ _)) (abs_nonneg _)
    have hs2 : |s₂| ≤ |t₂ - exaBF2 r hr q d PC| * (δ / 3) := by
      rw [abs_div, abs_of_pos hF2R_pos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        ((inv_anti₀ (div_pos (by norm_num) hδ0) hF2R).trans_eq (inv_div _ _)) (abs_nonneg _)
    have hsplit : u - f = (PC - f) + (s₁ • collarLeft r δ + s₂ • collarRight r δ) := by
      dsimp [u]; abel
    have hpert : ‖s₁ • collarLeft r δ + s₂ • collarRight r δ‖ ≤ ε / 2 := by
      calc ‖s₁ • collarLeft r δ + s₂ • collarRight r δ‖
          ≤ ‖s₁ • collarLeft r δ‖ + ‖s₂ • collarRight r δ‖ := norm_add_le _ _
        _ = |s₁| * ‖collarLeft r δ‖ + |s₂| * ‖collarRight r δ‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ |s₁| * 1 + |s₂| * 1 := by gcongr
        _ ≤ M * (δ / 3) := by linarith
        _ ≤ M * ((ε / M) / 3) := by gcongr
        _ = ε / 3 := by field_simp [hM.ne']
        _ ≤ ε / 2 := by linarith
    rw [hsplit]; exact (norm_add_le _ _).trans_lt (by linarith)

/-- Density of `exaBDomain r hr p c q d` in `C(IntervalI r, ℝ)`. -/
theorem dense_exaBDomain {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Dense (exaBDomain r hr p c q d : Set C(IntervalI r, ℝ)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨u, hu_c2, hu1, hu2, hdist⟩ :=
    exists_hasContinuousSecondDeriv_near_with_bcs hr hp hq hc hd f 0 0 ε hε
  refine ⟨u, ?_, hu_c2, hu1, hu2⟩
  simpa [dist_eq_norm, norm_sub_rev] using hdist

/-- Density of `exaBConcatDomain r hr p c c' q d d'` in `C(IntervalI r ⊕ Fin 2, ℝ)`. -/
theorem dense_exaBConcatDomain {r : ℝ} (hr : 0 < r) {p c c' q d d' : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Dense (exaBConcatDomain r hr p c c' q d d' : Set C(IntervalI r ⊕ Fin 2, ℝ)) := by
  rw [Metric.dense_iff]
  intro g ε hε
  obtain ⟨u, hu_c2, hu1, hu2, hdist⟩ :=
    exists_hasContinuousSecondDeriv_near_with_bcs hr hp hq hc hd (exaBInlRestrict r g)
      (c' * g (Sum.inr 0)) (d' * g (Sum.inr 1)) (ε / 2) (half_pos hε)
  let v : C(IntervalI r ⊕ Fin 2, ℝ) :=
    ⟨Sum.elim u (fun k ↦ g (Sum.inr k)),
      u.continuous.sumElim continuous_of_discreteTopology⟩
  refine ⟨v, ?_, hu_c2, hu1, hu2⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
  rintro (x | k)
  · calc ‖(v - g) (Sum.inl x)‖ = |(u - exaBInlRestrict r g) x| := rfl
      _ ≤ ‖u - exaBInlRestrict r g‖ := (u - exaBInlRestrict r g).norm_coe_le_norm x
      _ ≤ ε / 2 := hdist.le
  · simpa [v] using (half_pos hε).le

lemma interval_deriv2_nonpos_of_bcs {r : ℝ} (hr : 0 < r) {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) {f : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f)
    {x₀ : IntervalI r} (hmax : ∀ x : IntervalI r, f x ≤ f x₀)
    {R₁ R₂ : ℝ} (hR₁ : x₀ = intervalZero r hr → 0 ≤ R₁)
    (hR₂ : x₀ = intervalRight r hr → 0 ≤ R₂)
    (hbc1 : p * intervalDeriv2 r hr f (intervalZero r hr) -
      (1 - p) * intervalDeriv r hr f (intervalZero r hr) + R₁ = 0)
    (hbc2 : q * intervalDeriv2 r hr f (intervalRight r hr) +
      (1 - q) * intervalDeriv r hr f (intervalRight r hr) + R₂ = 0) :
    intervalDeriv2 r hr f x₀ ≤ 0 := by
  by_cases h0 : (x₀ : ℝ) = 0
  · have hx0 : x₀ = intervalZero r hr := Subtype.ext h0
    have hR₁' : 0 ≤ R₁ := hR₁ hx0
    subst hx0
    have hf'0 := intervalDeriv_nonpos_of_isMax_zero hf hmax
    rcases (hp.1 : 0 ≤ p).eq_or_lt with hp0 | hp_pos
    · have hf'0_eq : intervalDeriv r hr f (intervalZero r hr) = 0 := by
        have h1 : intervalDeriv r hr f (intervalZero r hr) = R₁ := by
          rw [← hp0] at hbc1; linarith
        linarith
      exact intervalDeriv2_nonpos_of_isMax_right_step hf hr hmax hf'0_eq.ge
    · have hp_mul : p * intervalDeriv2 r hr f (intervalZero r hr) ≤ 0 := by
        nlinarith [hp.2]
      exact nonpos_of_mul_nonpos_right hp_mul hp_pos
  · by_cases hr_eq : (x₀ : ℝ) = r
    · have hxr : x₀ = intervalRight r hr := Subtype.ext hr_eq
      have hR₂' : 0 ≤ R₂ := hR₂ hxr
      subst hxr
      have hf'r := intervalDeriv_nonneg_of_isMax_right hf hmax
      rcases (hq.1 : 0 ≤ q).eq_or_lt with hq0 | hq_pos
      · have hf'r_eq : intervalDeriv r hr f (intervalRight r hr) = 0 := by
          have h1 : intervalDeriv r hr f (intervalRight r hr) = -R₂ := by
            rw [← hq0] at hbc2; linarith
          linarith
        exact intervalDeriv2_nonpos_of_isMax_left_step hf hr hmax hf'r_eq.le
      · have hq_mul : q * intervalDeriv2 r hr f (intervalRight r hr) ≤ 0 := by
          nlinarith [hq.2]
        exact nonpos_of_mul_nonpos_right hq_mul hq_pos
    · exact (intervalDeriv_eq_zero_and_deriv2_nonpos_of_isMax_interior hf
        (lt_of_le_of_ne x₀.2.1 (Ne.symm h0)) (lt_of_le_of_ne x₀.2.2 hr_eq) hmax).2

/-- Positive maximum principle for `exaBGenerator`. -/
theorem positiveMaximumPrinciple_exaBGenerator {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    PositiveMaximumPrinciple (exaBGenerator r hr p c q d) := by
  intro f x₀ hx₀ hmax
  obtain ⟨hf, hbc1, hbc2⟩ := f.2
  have h2 := interval_deriv2_nonpos_of_bcs hr hp hq hf hmax
    (fun h ↦ mul_nonneg hc (h ▸ hx₀)) (fun h ↦ mul_nonneg hd (h ▸ hx₀)) hbc1 hbc2
  rw [exaBGenerator_apply_apply]; linarith

/-- Positive maximum principle for `exaBConcatGenerator`. -/
theorem positiveMaximumPrinciple_exaBConcatGenerator {r : ℝ} (hr : 0 < r)
    {p c c' q d d' : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hc'0 : 0 ≤ c') (hc'c : c' ≤ c) (hd'0 : 0 ≤ d') (hd'd : d' ≤ d) :
    PositiveMaximumPrinciple (exaBConcatGenerator r hr p c c' q d d') := by
  rintro f (x₀ | k) hx₀ hmax
  · obtain ⟨hf, hbc1, hbc2⟩ := f.2
    let F : C(IntervalI r ⊕ Fin 2, ℝ) := (f : C(IntervalI r ⊕ Fin 2, ℝ))
    let g := exaBInlRestrict r F
    have hgmax : ∀ x : IntervalI r, g x ≤ g x₀ := fun x ↦ hmax (Sum.inl x)
    have hR₁ : x₀ = intervalZero r hr →
        0 ≤ c * g (intervalZero r hr) - c' * F (Sum.inr 0) := fun h0 ↦ by
      have h0_nn : 0 ≤ g (intervalZero r hr) := h0 ▸ hx₀
      have ho_le : F (Sum.inr 0) ≤ g (intervalZero r hr) := h0 ▸ hmax (Sum.inr 0)
      nlinarith [mul_le_mul_of_nonneg_left ho_le hc'0,
        mul_le_mul_of_nonneg_right hc'c h0_nn]
    have hR₂ : x₀ = intervalRight r hr →
        0 ≤ d * g (intervalRight r hr) - d' * F (Sum.inr 1) := fun hr0 ↦ by
      have hr_nn : 0 ≤ g (intervalRight r hr) := hr0 ▸ hx₀
      have ho_le : F (Sum.inr 1) ≤ g (intervalRight r hr) := hr0 ▸ hmax (Sum.inr 1)
      nlinarith [mul_le_mul_of_nonneg_left ho_le hd'0,
        mul_le_mul_of_nonneg_right hd'd hr_nn]
    have hbc1' : p * intervalDeriv2 r hr g (intervalZero r hr) -
        (1 - p) * intervalDeriv r hr g (intervalZero r hr) +
        (c * g (intervalZero r hr) - c' * F (Sum.inr 0)) = 0 := by
      rw [exaBF1_def] at hbc1; change _ = _ at hbc1; linarith
    have hbc2' : q * intervalDeriv2 r hr g (intervalRight r hr) +
        (1 - q) * intervalDeriv r hr g (intervalRight r hr) +
        (d * g (intervalRight r hr) - d' * F (Sum.inr 1)) = 0 := by
      rw [exaBF2_def] at hbc2; change _ = _ at hbc2; linarith
    have h2 := interval_deriv2_nonpos_of_bcs hr hp hq hf hgmax hR₁ hR₂ hbc1' hbc2'
    rw [exaBConcatGenerator_apply_inl]; linarith
  · simp

lemma eq_zero_of_smul_sub_eq_zero {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hpmp : PositiveMaximumPrinciple A)
    {lam : ℝ} (hlam : 0 < lam) {u : A.domain} (hu : lam • (u : C(S, ℝ)) - A u = 0) :
    (u : C(S, ℝ)) = 0 := by
  have h1 : 0 ≤ (u : C(S, ℝ)) := hpmp.nonneg_of_smul_sub_nonneg hlam (by rw [hu])
  have h2_sub : 0 ≤ lam • ((-u : A.domain) : C(S, ℝ)) - A (-u) := by
    rw [Submodule.coe_neg, A.map_neg, smul_neg, sub_neg_eq_add, add_comm, ← sub_neg_eq_add]
    have : -(lam • (u : C(S, ℝ)) - A u) = 0 := by rw [hu, neg_zero]
    rw [← this]; exact le_of_eq (by abel)
  have h2 : 0 ≤ ((-u : A.domain) : C(S, ℝ)) := hpmp.nonneg_of_smul_sub_nonneg hlam h2_sub
  ext x
  exact le_antisymm (neg_nonneg.mp (h2 x)) (h1 x)

end GeneratorsAndPMP

end Papers.arxiv_2204_09354

end

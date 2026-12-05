module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei A. Belyaev, Andrei A. Shkalikov,
   "Multipliers in the scale of periodic Bessel potential spaces with smoothness indices of
   different signs", arXiv:2212.05681, https://arxiv.org/abs/2212.05681. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05681.MultiplierSpace

import PaperLib.Analysis.Sobolev.PeriodicKatoPonce
import Mathlib.Analysis.PSeries

/-!
# Multiplicative Estimate and Main Multiplier Description Theorem

Formalizes Proposition `main_multiplicative_estimate` (Section 5) and Theorem
`periodic_multipliers_description` (Section 6) of `arXiv:2212.05681v1` (Alexei A. Belyaev and
Andrei A. Shkalikov) completely under standard Lean axioms:

- **Proposition `main_multiplicative_estimate`**: for `1 < p, q < ∞`, `0 ≤ t ≤ s`, `s > n / p`,
  and either `(p ≤ q ∧ s - n / p ≥ t - n / q)` or `p ≥ q`, there exists `C > 0` such that
  `‖f · 𝐠‖_{H^t_q(𝕋ⁿ)} ≤ C · ‖𝐟‖_{H^s_p(𝕋ⁿ)} · ‖𝐠‖_{H^t_q(𝕋ⁿ)}` for all `f, g ∈ 𝓓(𝕋ⁿ)`
  (proved unconditionally via `UnitAddTorus.strichartzRunstSickel_periodic`).
- **Intersection space `PeriodicBesselInter`**: `H^{s₁}_{p₁}(𝕋ⁿ) ∩ H^{s₂}_{p₂}(𝕋ⁿ)` endowed with
  the exact maximum norm `‖u‖ = max(‖u‖_{H^{s₁}_{p₁}}, ‖u‖_{H^{s₂}_{p₂}})`.
- **Theorem `periodic_multipliers_description`**: under the Strichartz-type index conditions on
  `s, t ≥ 0` and `1 < p, q < ∞`, `M_π[H^s_p(𝕋ⁿ) → H^{-t}_q(𝕋ⁿ)] = H^{-t}_q(𝕋ⁿ) ∩ H^{-s}_{p'}(𝕋ⁿ)`
  with equivalent norms (realized as a `ContinuousLinearEquiv` `periodicMultipliersEquiv`
  preserving underlying periodic distributions, together with both the sharper disjunction form
  `periodic_multipliers_description_disj` and the exact compiled-source implication form
  `periodic_multipliers_description`).
- **Intended-domain singular witness**: the periodic Dirac delta `δ₀ ∈ H^{-1}_2(𝕋¹) \ L²(𝕋¹)`
  witnesses non-vacuity of `periodic_multipliers_description` at `n = 1, s = 2, t = 1, p = q = 2`.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2212_05681

variable {n : ℕ}

/-! ### Section 1: Proposition `main_multiplicative_estimate` -/

private theorem equivUnitAddTorusSmooth_coe (f : SmoothTorus n) :
    (equivUnitAddTorusSmooth n f : UnitAddTorus (Fin n) → ℂ) =
      f ∘ (torusEquivUnitAddTorus n).symm :=
  funext (equivUnitAddTorusSmooth_apply f)

private theorem equivUnitAddTorusSmooth_mul (f g : SmoothTorus n) :
    equivUnitAddTorusSmooth n (f * g) =
      UnitAddTorus.smoothMul (equivUnitAddTorusSmooth n f) (equivUnitAddTorusSmooth n g) := by
  apply Subtype.ext
  funext z
  simp [equivUnitAddTorusSmooth_apply, UnitAddTorus.coe_smoothMul]

private theorem equivUnitAddTorusSmooth_smoothPeriodicJ (s : ℝ) (f : SmoothTorus n) :
    equivUnitAddTorusSmooth n (smoothPeriodicJ s f) =
      UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) := by
  apply Subtype.ext
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (equivUnitAddTorusSmooth n (smoothPeriodicJ s f)).2
    (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f)).2 fun k ↦ ?_
  have hpi : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne'
  apply mul_left_cancel₀ hpi
  have h1 : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      UnitAddTorus.mFourierCoeff
        (equivUnitAddTorusSmooth n (smoothPeriodicJ s f) : UnitAddTorus (Fin n) → ℂ) k =
      fourierCoeff (smoothPeriodicJ s f) k := by
    rw [equivUnitAddTorusSmooth_coe]
    exact (fourierCoeff_eq_unitAddTorus (smoothPeriodicJ s f) k).symm
  have h2 : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      UnitAddTorus.mFourierCoeff
        (equivUnitAddTorusSmooth n f : UnitAddTorus (Fin n) → ℂ) k =
      fourierCoeff f k := by
    rw [equivUnitAddTorusSmooth_coe]
    exact (fourierCoeff_eq_unitAddTorus f k).symm
  rw [h1, UnitAddTorus.mFourierCoeff_besselPotentialSmooth, ← mul_assoc,
    mul_comm (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ), mul_assoc, h2,
    fourierCoeff_smoothPeriodicJ, UnitAddTorus.besselFreqSq_def, freqNormSq_def]

private theorem eLpNorm_smoothPeriodicJ_eq_unitAddTorus (s : ℝ) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (f : SmoothTorus n) :
    eLpNorm (smoothPeriodicJ s f) p (torusMeasure n) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / p.toReal)) *
        eLpNorm (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
          UnitAddTorus (Fin n) → ℂ) p volume := by
  have hbridge : (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
      UnitAddTorus (Fin n) → ℂ) = smoothPeriodicJ s f ∘ (torusEquivUnitAddTorus n).symm := by
    rw [← equivUnitAddTorusSmooth_smoothPeriodicJ s f, equivUnitAddTorusSmooth_coe]
  rw [hbridge, torusMeasure_def,
    (torusEquivUnitAddTorus n).symm.measurableEmbedding.eLpNorm_map_measure,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hp_top, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ n)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    one_div, ENNReal.toReal_inv, div_eq_mul_inv]

/-- **Proposition `main_multiplicative_estimate`**: for `p, q ∈ (1, ∞)`, `s ≥ t ≥ 0`, `s > n / p`,
and either `(p ≤ q ∧ s - n / p ≥ t - n / q)` or `p ≥ q`, there exists `C > 0` such that
`‖f · 𝐠‖_{H^t_q(𝕋ⁿ)} ≤ C · ‖𝐟‖_{H^s_p(𝕋ⁿ)} · ‖𝐠‖_{H^t_q(𝕋ⁿ)}` for all `f, g ∈ 𝓓(𝕋ⁿ)`. -/
theorem main_multiplicative_estimate {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : (n : ℝ) / p.toReal < s)
    (hcond : (p ≤ q ∧ t - (n : ℝ) / q.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : SmoothTorus n,
      ‖ofSmooth t q (f * g)‖ ≤ C * ‖ofSmooth s p f‖ * ‖ofSmooth t q g‖ := by
  obtain ⟨C₀, hC₀⟩ := UnitAddTorus.strichartzRunstSickel_periodic n ht hts hp hp_top hq hq_top hs
    hcond
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  let α : ℝ := (2 * Real.pi) ^ ((n : ℝ) / q.toReal)
  let β : ℝ := (2 * Real.pi) ^ ((n : ℝ) / p.toReal)
  have hα : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  have hβ : 0 < β := Real.rpow_pos_of_pos (by positivity) _
  let C : ℝ := (C₀ : ℝ) * β⁻¹ + 1
  refine ⟨C, by positivity, fun f g ↦ ?_⟩
  rw [norm_ofSmooth_eq, norm_ofSmooth_eq, norm_ofSmooth_eq,
    eLpNorm_smoothPeriodicJ_eq_unitAddTorus t hq0 hq_top (f * g),
    eLpNorm_smoothPeriodicJ_eq_unitAddTorus s hp0 hp_top f,
    eLpNorm_smoothPeriodicJ_eq_unitAddTorus t hq0 hq_top g,
    equivUnitAddTorusSmooth_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hα.le, ENNReal.toReal_ofReal hβ.le]
  have hfin_f : eLpNorm (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
      UnitAddTorus (Fin n) → ℂ) p volume < ⊤ :=
    ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f)).2
      ).memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_lt_top
  have hfin_g : eLpNorm (UnitAddTorus.besselPotentialSmooth n t (equivUnitAddTorusSmooth n g) :
      UnitAddTorus (Fin n) → ℂ) q volume < ⊤ :=
    ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (UnitAddTorus.besselPotentialSmooth n t (equivUnitAddTorusSmooth n g)).2
      ).memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_lt_top
  have hne : (C₀ : ℝ≥0∞) *
      eLpNorm (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
        UnitAddTorus (Fin n) → ℂ) p volume *
      eLpNorm (UnitAddTorus.besselPotentialSmooth n t (equivUnitAddTorusSmooth n g) :
        UnitAddTorus (Fin n) → ℂ) q volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin_f.ne) hfin_g.ne
  have hC₀_real : (eLpNorm (UnitAddTorus.besselPotentialSmooth n t
        (UnitAddTorus.smoothMul (equivUnitAddTorusSmooth n f) (equivUnitAddTorusSmooth n g)) :
        UnitAddTorus (Fin n) → ℂ) q volume).toReal ≤
      (C₀ : ℝ) *
        (eLpNorm (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
          UnitAddTorus (Fin n) → ℂ) p volume).toReal *
        (eLpNorm (UnitAddTorus.besselPotentialSmooth n t (equivUnitAddTorusSmooth n g) :
          UnitAddTorus (Fin n) → ℂ) q volume).toReal := by
    simpa [ENNReal.toReal_mul] using
      ENNReal.toReal_mono hne (hC₀ (equivUnitAddTorusSmooth n f) (equivUnitAddTorusSmooth n g))
  set A := (eLpNorm (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
      UnitAddTorus (Fin n) → ℂ) p volume).toReal
  set B := (eLpNorm (UnitAddTorus.besselPotentialSmooth n t (equivUnitAddTorusSmooth n g) :
      UnitAddTorus (Fin n) → ℂ) q volume).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  calc α * (eLpNorm (UnitAddTorus.besselPotentialSmooth n t
          (UnitAddTorus.smoothMul (equivUnitAddTorusSmooth n f) (equivUnitAddTorusSmooth n g)) :
          UnitAddTorus (Fin n) → ℂ) q volume).toReal
      ≤ α * ((C₀ : ℝ) * A * B) := mul_le_mul_of_nonneg_left hC₀_real hα.le
    _ = ((C₀ : ℝ) * β⁻¹) * (β * A) * (α * B) := by field_simp [hβ.ne']
    _ ≤ C * (β * A) * (α * B) := by
        have hC_ge : (C₀ : ℝ) * β⁻¹ ≤ C := by dsimp only [C]; linarith
        have hprod : 0 ≤ (β * A) * (α * B) := by positivity
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hC_ge hprod

/-! ### Section 2: Intersection space `H^{s₁}_{p₁}(𝕋ⁿ) ∩ H^{s₂}_{p₂}(𝕋ⁿ)` with maximum norm -/

/-- Membership predicate for the intersection `H^{s₁}_{p₁}(𝕋ⁿ) ∩ H^{s₂}_{p₂}(𝕋ⁿ)`. -/
def MemHspInter (s₁ s₂ : ℝ) (p₁ p₂ : ℝ≥0∞) [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (u : PeriodicDist n) : Prop :=
  MemHsp s₁ p₁ u ∧ MemHsp s₂ p₂ u

/-- Definitional characterization of `MemHspInter`. -/
theorem memHspInter_def (s₁ s₂ : ℝ) (p₁ p₂ : ℝ≥0∞) [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (u : PeriodicDist n) :
    MemHspInter s₁ s₂ p₁ p₂ u = (MemHsp s₁ p₁ u ∧ MemHsp s₂ p₂ u) := (rfl)

/-- Equivalence form of `MemHspInter`. -/
@[simp] theorem memHspInter_iff {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {u : PeriodicDist n} :
    MemHspInter s₁ s₂ p₁ p₂ u ↔ MemHsp s₁ p₁ u ∧ MemHsp s₂ p₂ u := Iff.rfl

/-- The intersection space `H^{s₁}_{p₁}(𝕋ⁿ) ∩ H^{s₂}_{p₂}(𝕋ⁿ)` as a normed `ℂ`-vector space
equipped with the exact maximum norm `‖u‖ = max(‖u‖_{H^{s₁}_{p₁}}, ‖u‖_{H^{s₂}_{p₂}})`. -/
@[ext]
structure PeriodicBesselInter (n : ℕ) (s₁ s₂ : ℝ) (p₁ p₂ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] where
  /-- Underlying periodic distribution in `𝓓'(𝕋ⁿ)`. -/
  toDist : PeriodicDist n
  /-- Proof that `toDist` belongs to both `H^{s₁}_{p₁}(𝕋ⁿ)` and `H^{s₂}_{p₂}(𝕋ⁿ)`. -/
  mem : MemHspInter s₁ s₂ p₁ p₂ toDist

/-- Construct an element of `PeriodicBesselInter` from a membership proof. -/
def PeriodicBesselInter.ofMem {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {u : PeriodicDist n} (hu : MemHspInter s₁ s₂ p₁ p₂ u) :
    PeriodicBesselInter n s₁ s₂ p₁ p₂ :=
  ⟨u, hu⟩

@[simp] theorem PeriodicBesselInter.toDist_ofMem {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] {u : PeriodicDist n} (hu : MemHspInter s₁ s₂ p₁ p₂ u) :
    (PeriodicBesselInter.ofMem hu).toDist = u := (rfl)

/-- Projection of `H^{s₁}_{p₁}(𝕋ⁿ) ∩ H^{s₂}_{p₂}(𝕋ⁿ)` into `H^{s₁}_{p₁}(𝕋ⁿ)`. -/
def PeriodicBesselInter.toLeft {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (u : PeriodicBesselInter n s₁ s₂ p₁ p₂) : PeriodicBesselSpace n s₁ p₁ :=
  PeriodicBesselSpace.ofMem (memHspInter_iff.1 u.mem).1

/-- Projection of `H^{s₁}_{p₁}(𝕋ⁿ) ∩ H^{s₂}_{p₂}(𝕋ⁿ)` into `H^{s₂}_{p₂}(𝕋ⁿ)`. -/
def PeriodicBesselInter.toRight {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (u : PeriodicBesselInter n s₁ s₂ p₁ p₂) : PeriodicBesselSpace n s₂ p₂ :=
  PeriodicBesselSpace.ofMem (memHspInter_iff.1 u.mem).2

@[simp] theorem PeriodicBesselInter.toDist_toLeft {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (u : PeriodicBesselInter n s₁ s₂ p₁ p₂) :
    u.toLeft.toDist = u.toDist := PeriodicBesselSpace.toDist_ofMem _

@[simp] theorem PeriodicBesselInter.toDist_toRight {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (u : PeriodicBesselInter n s₁ s₂ p₁ p₂) :
    u.toRight.toDist = u.toDist := PeriodicBesselSpace.toDist_ofMem _

instance instZeroPeriodicBesselInter {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] : Zero (PeriodicBesselInter n s₁ s₂ p₁ p₂) :=
  ⟨⟨0, memHspInter_iff.2 ⟨memHsp_zero s₁ p₁, memHsp_zero s₂ p₂⟩⟩⟩

instance instAddPeriodicBesselInter {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] : Add (PeriodicBesselInter n s₁ s₂ p₁ p₂) :=
  ⟨fun u v ↦ ⟨u.toDist + v.toDist,
    memHspInter_iff.2 ⟨memHsp_add (memHspInter_iff.1 u.mem).1 (memHspInter_iff.1 v.mem).1,
      memHsp_add (memHspInter_iff.1 u.mem).2 (memHspInter_iff.1 v.mem).2⟩⟩⟩

instance instNegPeriodicBesselInter {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] : Neg (PeriodicBesselInter n s₁ s₂ p₁ p₂) :=
  ⟨fun u ↦ ⟨-u.toDist,
    memHspInter_iff.2 ⟨by rw [← neg_one_smul ℂ]; exact memHsp_smul (-1) (memHspInter_iff.1 u.mem).1,
      by rw [← neg_one_smul ℂ]; exact memHsp_smul (-1) (memHspInter_iff.1 u.mem).2⟩⟩⟩

instance instSubPeriodicBesselInter {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] : Sub (PeriodicBesselInter n s₁ s₂ p₁ p₂) :=
  ⟨fun u v ↦ ⟨u.toDist - v.toDist,
    memHspInter_iff.2 ⟨
      by rw [sub_eq_add_neg, ← neg_one_smul ℂ]
         exact memHsp_add (memHspInter_iff.1 u.mem).1
           (memHsp_smul (-1) (memHspInter_iff.1 v.mem).1),
      by rw [sub_eq_add_neg, ← neg_one_smul ℂ]
         exact memHsp_add (memHspInter_iff.1 u.mem).2
           (memHsp_smul (-1) (memHspInter_iff.1 v.mem).2)⟩⟩⟩

instance instSMulComplexPeriodicBesselInter {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] : SMul ℂ (PeriodicBesselInter n s₁ s₂ p₁ p₂) :=
  ⟨fun c u ↦ ⟨c • u.toDist,
    memHspInter_iff.2 ⟨memHsp_smul c (memHspInter_iff.1 u.mem).1,
      memHsp_smul c (memHspInter_iff.1 u.mem).2⟩⟩⟩

@[simp] theorem PeriodicBesselInter.toDist_zero {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] :
    (0 : PeriodicBesselInter n s₁ s₂ p₁ p₂).toDist = 0 := (rfl)

@[simp] theorem PeriodicBesselInter.toDist_add {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (u v : PeriodicBesselInter n s₁ s₂ p₁ p₂) :
    (u + v).toDist = u.toDist + v.toDist := (rfl)

@[simp] theorem PeriodicBesselInter.toDist_neg {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (u : PeriodicBesselInter n s₁ s₂ p₁ p₂) :
    (-u).toDist = -u.toDist := (rfl)

@[simp] theorem PeriodicBesselInter.toDist_sub {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (u v : PeriodicBesselInter n s₁ s₂ p₁ p₂) :
    (u - v).toDist = u.toDist - v.toDist := (rfl)

@[simp] theorem PeriodicBesselInter.toDist_smul {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (c : ℂ) (u : PeriodicBesselInter n s₁ s₂ p₁ p₂) :
    (c • u).toDist = c • u.toDist := (rfl)

instance instAddCommGroupPeriodicBesselInter {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] : AddCommGroup (PeriodicBesselInter n s₁ s₂ p₁ p₂) where
  add_assoc a b c := PeriodicBesselInter.ext (add_assoc a.toDist b.toDist c.toDist)
  zero_add a := PeriodicBesselInter.ext (zero_add a.toDist)
  add_zero a := PeriodicBesselInter.ext (add_zero a.toDist)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := PeriodicBesselInter.ext (neg_add_cancel a.toDist)
  add_comm a b := PeriodicBesselInter.ext (add_comm a.toDist b.toDist)
  sub_eq_add_neg a b := PeriodicBesselInter.ext (sub_eq_add_neg a.toDist b.toDist)

instance instModuleComplexPeriodicBesselInter {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] : Module ℂ (PeriodicBesselInter n s₁ s₂ p₁ p₂) where
  one_smul a := PeriodicBesselInter.ext (one_smul ℂ a.toDist)
  mul_smul c d a := PeriodicBesselInter.ext (mul_smul c d a.toDist)
  smul_zero c := PeriodicBesselInter.ext (by simp)
  smul_add c a b := PeriodicBesselInter.ext (smul_add c a.toDist b.toDist)
  add_smul c d a := PeriodicBesselInter.ext (add_smul c d a.toDist)
  zero_smul a := PeriodicBesselInter.ext (zero_smul ℂ a.toDist)

/-- Embedding of `PeriodicBesselInter` into the product `H^{s₁}_{p₁}(𝕋ⁿ) × H^{s₂}_{p₂}(𝕋ⁿ)`. -/
def PeriodicBesselInter.toProdLM {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] :
    PeriodicBesselInter n s₁ s₂ p₁ p₂ →ₗ[ℂ]
      PeriodicBesselSpace n s₁ p₁ × PeriodicBesselSpace n s₂ p₂ where
  toFun u := (u.toLeft, u.toRight)
  map_add' u v := Prod.ext
    (PeriodicBesselSpace.ext (by simp))
    (PeriodicBesselSpace.ext (by simp))
  map_smul' c u := Prod.ext
    (PeriodicBesselSpace.ext (by simp))
    (PeriodicBesselSpace.ext (by simp))

/-- Injectivity of `PeriodicBesselInter.toProdLM`. -/
theorem PeriodicBesselInter.toProdLM_injective {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] :
    Function.Injective (PeriodicBesselInter.toProdLM (n := n) (s₁ := s₁) (s₂ := s₂)
      (p₁ := p₁) (p₂ := p₂)) := by
  intro u v h
  have h1 : u.toLeft.toDist = v.toLeft.toDist := congrArg (fun x ↦ x.1.toDist) h
  rw [PeriodicBesselInter.toDist_toLeft, PeriodicBesselInter.toDist_toLeft] at h1
  exact PeriodicBesselInter.ext h1

instance instNormedAddCommGroupPeriodicBesselInter {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] :
    NormedAddCommGroup (PeriodicBesselInter n s₁ s₂ p₁ p₂) :=
  NormedAddCommGroup.induced (PeriodicBesselInter n s₁ s₂ p₁ p₂)
    (PeriodicBesselSpace n s₁ p₁ × PeriodicBesselSpace n s₂ p₂)
    PeriodicBesselInter.toProdLM.toAddMonoidHom PeriodicBesselInter.toProdLM_injective

instance instNormedSpaceComplexPeriodicBesselInter {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] :
    NormedSpace ℂ (PeriodicBesselInter n s₁ s₂ p₁ p₂) where
  norm_smul_le c u := by
    change ‖PeriodicBesselInter.toProdLM (c • u)‖ ≤ ‖c‖ * ‖PeriodicBesselInter.toProdLM u‖
    rw [map_smul]
    exact norm_smul_le c (PeriodicBesselInter.toProdLM u)

/-- Exact maximum-norm formula on `PeriodicBesselInter`:
`‖u‖_{H^{s₁}_{p₁} ∩ H^{s₂}_{p₂}} = max(‖u‖_{H^{s₁}_{p₁}}, ‖u‖_{H^{s₂}_{p₂}})`. -/
theorem PeriodicBesselInter.norm_eq_max {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (u : PeriodicBesselInter n s₁ s₂ p₁ p₂) :
    ‖u‖ = max ‖u.toLeft‖ ‖u.toRight‖ := (rfl)

/-! ### Section 3: Theorem `periodic_multipliers_description` -/

private theorem holderConjugate_ne_top_right {p p' : ℝ≥0∞} [hp_conj : p.HolderConjugate p']
    (hp : 1 < p) : p' ≠ ∞ := by
  intro htop
  have hinv := hp_conj.inv_add_inv_eq_one
  rw [htop, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hinv
  exact hp.ne' hinv

private theorem holderConjugate_one_lt_right {p p' : ℝ≥0∞} [hp_conj : p.HolderConjugate p']
    (hp_top : p ≠ ∞) : 1 < p' := by
  have h1 : 1 ≤ p' := ENNReal.HolderConjugate.one_le p' p
  refine lt_of_le_of_ne h1 ?_
  intro h1eq
  have hinv := hp_conj.inv_add_inv_eq_one
  rw [← h1eq, inv_one, add_comm] at hinv
  have hinv' : (1 : ℝ≥0∞) + p⁻¹ = 1 + 0 := by simpa using hinv
  have hp_inv0 : p⁻¹ = 0 := (ENNReal.add_right_inj ENNReal.one_ne_top).1 hinv'
  exact hp_top (ENNReal.inv_eq_zero.1 hp_inv0)

private theorem holder_order_and_gap {p p' q q' : ℝ≥0∞}
    [hp_conj : p.HolderConjugate p'] [hq_conj : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) {s t : ℝ}
    (hcond : (p ≤ q' ∧ t - (n : ℝ) / q'.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q' ≤ p) (hts : t ≤ s) :
    (q ≤ p' ∧ -s - (n : ℝ) / p'.toReal ≤ -t - (n : ℝ) / q.toReal) ∨ (p' ≤ q ∧ -s ≤ -t) := by
  have hp_r : 0 < p.toReal := by
    have : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
    linarith
  have hq_r : 0 < q.toReal := by
    have : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq
    linarith
  have hp'_top : p' ≠ ∞ := holderConjugate_ne_top_right hp
  have hq'_top : q' ≠ ∞ := holderConjugate_ne_top_right hq
  have hp'_gt : 1 < p' := holderConjugate_one_lt_right hp_top
  have hq'_gt : 1 < q' := holderConjugate_one_lt_right hq_top
  have hp'_r : 0 < p'.toReal := by
    have : 1 < p'.toReal := by simpa using ENNReal.toReal_strict_mono hp'_top hp'_gt
    linarith
  have hq'_r : 0 < q'.toReal := by
    have : 1 < q'.toReal := by simpa using ENNReal.toReal_strict_mono hq'_top hq'_gt
    linarith
  have hp_sum : 1 / p.toReal + 1 / p'.toReal = 1 := by
    have hinv := hp_conj.inv_add_inv_eq_one
    have h1 := congrArg ENNReal.toReal hinv
    rw [ENNReal.toReal_add (by simp [(zero_lt_one.trans hp).ne'])
      (by simp [(zero_lt_one.trans hp'_gt).ne']), ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_one] at h1
    simpa [one_div] using h1
  have hq_sum : 1 / q.toReal + 1 / q'.toReal = 1 := by
    have hinv := hq_conj.inv_add_inv_eq_one
    have h1 := congrArg ENNReal.toReal hinv
    rw [ENNReal.toReal_add (by simp [(zero_lt_one.trans hq).ne'])
      (by simp [(zero_lt_one.trans hq'_gt).ne']), ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_one] at h1
    simpa [one_div] using h1
  have hdiff : (n : ℝ) / p'.toReal - (n : ℝ) / q.toReal =
      (n : ℝ) / q'.toReal - (n : ℝ) / p.toReal := by
    have h1 : 1 / p'.toReal - 1 / q.toReal = 1 / q'.toReal - 1 / p.toReal := by linarith
    have h2 := congrArg ((n : ℝ) * ·) h1
    simpa [mul_sub, div_eq_mul_inv] using h2
  rcases hcond with ⟨hpq', hgap⟩ | hq'p
  · refine Or.inl ⟨?_, by linarith⟩
    have h1 : p.toReal ≤ q'.toReal := (ENNReal.toReal_le_toReal hp_top hq'_top).2 hpq'
    have h2 : 1 / q'.toReal ≤ 1 / p.toReal := one_div_le_one_div_of_le hp_r h1
    have h3 : 1 / p'.toReal ≤ 1 / q.toReal := by linarith
    have h4 : q.toReal ≤ p'.toReal := by
      have := one_div_le_one_div_of_le (by positivity : 0 < 1 / p'.toReal) h3
      simpa using this
    exact (ENNReal.toReal_le_toReal hq_top hp'_top).1 h4
  · refine Or.inr ⟨?_, by linarith⟩
    have h1 : q'.toReal ≤ p.toReal := (ENNReal.toReal_le_toReal hq'_top hp_top).2 hq'p
    have h2 : 1 / p.toReal ≤ 1 / q'.toReal := one_div_le_one_div_of_le hq'_r h1
    have h3 : 1 / q.toReal ≤ 1 / p'.toReal := by linarith
    have h4 : p'.toReal ≤ q.toReal := by
      have := one_div_le_one_div_of_le (by positivity : 0 < 1 / q.toReal) h3
      simpa using this
    exact (ENNReal.toReal_le_toReal hp'_top hq_top).1 h4

/-- **Case `s ≥ t` of Theorem `periodic_multipliers_description`**: under `0 ≤ t ≤ s`,
`s > n / p`, and `(p ≤ q' ∧ s - n / p ≥ t - n / q') ∨ p ≥ q'`, a distribution `u ∈ 𝓓'(𝕋ⁿ)` is a
multiplier from `H^s_p(𝕋ⁿ)` to `H^{-t}_q(𝕋ⁿ)` if and only if `u ∈ H^{-t}_q(𝕋ⁿ)`, with equivalent
norms realized as a continuous linear equivalence preserving `toDist`. -/
def periodicMultipliersEquivOfGe {p q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ q')] [hq_conj : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : (n : ℝ) / p.toReal < s)
    (hcond : (p ≤ q' ∧ t - (n : ℝ) / q'.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q' ≤ p) :
    MultiplierSpace n s (-t) p q ≃L[ℂ] PeriodicBesselSpace n (-t) q :=
  have : q'.HolderConjugate q := hq_conj.symm
  let hq' : 1 < q' := holderConjugate_one_lt_right hq_top
  let hq'_top : q' ≠ ∞ := holderConjugate_ne_top_right hq
  let fwd : MultiplierSpace n s (-t) p q →L[ℂ] PeriodicBesselSpace n (-t) q :=
    toPeriodicBesselSpaceCLM s (-t) p q
  have hinv_ex : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u : PeriodicBesselSpace n (-t) q,
      ∃ hu : IsMultiplier s (-t) p q u.toDist,
        ‖MultiplierSpace.ofMem hu‖ ≤ C₀ * ‖u‖ := by
    obtain ⟨C₀, hC₀_pos, hmult⟩ :=
      main_multiplicative_estimate (n := n) hp hp_top hq' hq'_top ht hts hs hcond
    refine ⟨C₀, hC₀_pos, fun u ↦ ?_⟩
    have hbd_all : ∀ f g : SmoothTorus n,
        ‖(smulSmooth f u.toDist) g‖ ≤ (C₀ * ‖u‖ * ‖ofSmooth s p f‖) * ‖ofSmooth t q' g‖ := by
      intro f g
      have h1 : (smulSmooth f u.toDist) g = u.toDist (f * g) := smulSmooth_apply f u.toDist g
      have h2 : ‖u.toDist (f * g)‖ ≤ ‖u‖ * ‖ofSmooth t q' (f * g)‖ := by
        simpa [neg_neg] using
          norm_apply_le_norm_hsp (n := n) (p := q') (p' := q) t u (f * g)
      have h3 := hmult f g
      calc ‖(smulSmooth f u.toDist) g‖
          = ‖u.toDist (f * g)‖ := by rw [h1]
        _ ≤ ‖u‖ * ‖ofSmooth t q' (f * g)‖ := h2
        _ ≤ ‖u‖ * (C₀ * ‖ofSmooth s p f‖ * ‖ofSmooth t q' g‖) :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg u)
        _ = (C₀ * ‖u‖ * ‖ofSmooth s p f‖) * ‖ofSmooth t q' g‖ := by ring
    have hloc : MemHspLoc (-t) q u.toDist := memHspLoc_iff.2 fun f ↦
      (exists_memHsp_norm_le_of_forall_norm_le (n := n) (p := q') (p' := q)
        t hq' hq'_top (smulSmooth f u.toDist) (by positivity) (hbd_all f)).1
    have hnorm : ∀ f : SmoothTorus n,
        ‖PeriodicBesselSpace.ofMem (hloc.apply f)‖ ≤ (C₀ * ‖u‖) * ‖ofSmooth s p f‖ := by
      intro f
      have hres := (exists_memHsp_norm_le_of_forall_norm_le (n := n) (p := q') (p' := q)
        t hq' hq'_top (smulSmooth f u.toDist) (by positivity) (hbd_all f)).2
      simpa [mul_assoc] using hres
    have hu : IsMultiplier s (-t) p q u.toDist :=
      isMultiplier_iff.2 ⟨hloc, C₀ * ‖u‖, by positivity, hnorm⟩
    refine ⟨hu, ?_⟩
    rw [MultiplierSpace.norm_eq_multiplierNorm, multiplierNorm_le_iff _ (by positivity)]
    intro f
    have heq : (MultiplierSpace.ofMem hu).smulBessel f = PeriodicBesselSpace.ofMem (hloc.apply f) :=
      PeriodicBesselSpace.ext (by simp)
    rw [heq]
    exact hnorm f
  let invL : PeriodicBesselSpace n (-t) q →ₗ[ℂ] MultiplierSpace n s (-t) p q :=
    { toFun := fun u ↦ MultiplierSpace.ofMem (hinv_ex.choose_spec.2 u).choose
      map_add' := fun _ _ ↦ MultiplierSpace.ext (by simp)
      map_smul' := fun _ _ ↦ MultiplierSpace.ext (by simp) }
  let invCLM : PeriodicBesselSpace n (-t) q →L[ℂ] MultiplierSpace n s (-t) p q :=
    invL.mkContinuous hinv_ex.choose fun u ↦ (hinv_ex.choose_spec.2 u).choose_spec
  ContinuousLinearEquiv.equivOfInverse fwd invCLM
    (fun u ↦ MultiplierSpace.ext (by
      change ((invL (fwd u)).toDist) = u.toDist
      simp [invL, fwd]))
    (fun u ↦ PeriodicBesselSpace.ext (by
      change (fwd (invL u)).toDist = u.toDist
      simp [invL, fwd]))

@[simp] theorem toDist_periodicMultipliersEquivOfGe {p q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ q')] [q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : (n : ℝ) / p.toReal < s)
    (hcond : (p ≤ q' ∧ t - (n : ℝ) / q'.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q' ≤ p)
    (u : MultiplierSpace n s (-t) p q) :
    (periodicMultipliersEquivOfGe (q' := q') hp hp_top hq hq_top ht hts hs hcond u).toDist =
      u.toDist := toDist_toPeriodicBesselSpaceCLM s (-t) p q u

@[simp] theorem toDist_periodicMultipliersEquivOfGe_symm {p q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ q')] [q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : (n : ℝ) / p.toReal < s)
    (hcond : (p ≤ q' ∧ t - (n : ℝ) / q'.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q' ≤ p)
    (u : PeriodicBesselSpace n (-t) q) :
    ((periodicMultipliersEquivOfGe (q' := q') hp hp_top hq hq_top ht hts hs hcond).symm u).toDist =
      u.toDist := MultiplierSpace.toDist_ofMem _

private def interEquivLeftOfEmbedding {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (emb : PeriodicBesselSpace n s₁ p₁ →L[ℂ] PeriodicBesselSpace n s₂ p₂)
    (hemb : ∀ u, (emb u).toDist = u.toDist) :
    PeriodicBesselSpace n s₁ p₁ ≃L[ℂ] PeriodicBesselInter n s₁ s₂ p₁ p₂ :=
  let fwdL : PeriodicBesselSpace n s₁ p₁ →ₗ[ℂ] PeriodicBesselInter n s₁ s₂ p₁ p₂ :=
    { toFun := fun u ↦ ⟨u.toDist, memHspInter_iff.2 ⟨u.mem_hsp, hemb u ▸ (emb u).mem_hsp⟩⟩
      map_add' := fun _ _ ↦ PeriodicBesselInter.ext rfl
      map_smul' := fun _ _ ↦ PeriodicBesselInter.ext rfl }
  let fwd : PeriodicBesselSpace n s₁ p₁ →L[ℂ] PeriodicBesselInter n s₁ s₂ p₁ p₂ :=
    fwdL.mkContinuous (max 1 ‖emb‖) fun u ↦ by
      rw [PeriodicBesselInter.norm_eq_max]
      have hleft : ‖(fwdL u).toLeft‖ = ‖u‖ := by
        congr 1; exact PeriodicBesselSpace.ext (PeriodicBesselInter.toDist_toLeft _)
      have hright : ‖(fwdL u).toRight‖ = ‖emb u‖ := by
        congr 1
        exact PeriodicBesselSpace.ext ((PeriodicBesselInter.toDist_toRight _).trans (hemb u).symm)
      rw [hleft, hright]
      refine max_le ?_ ?_
      · calc ‖u‖ = 1 * ‖u‖ := (one_mul _).symm
          _ ≤ max 1 ‖emb‖ * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)
      · calc ‖emb u‖ ≤ ‖emb‖ * ‖u‖ := emb.le_opNorm u
          _ ≤ max 1 ‖emb‖ * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)
  let bwdL : PeriodicBesselInter n s₁ s₂ p₁ p₂ →ₗ[ℂ] PeriodicBesselSpace n s₁ p₁ :=
    { toFun := PeriodicBesselInter.toLeft
      map_add' := fun _ _ ↦ PeriodicBesselSpace.ext (by simp)
      map_smul' := fun _ _ ↦ PeriodicBesselSpace.ext (by simp) }
  let bwd : PeriodicBesselInter n s₁ s₂ p₁ p₂ →L[ℂ] PeriodicBesselSpace n s₁ p₁ :=
    bwdL.mkContinuous 1 fun u ↦ by
      rw [one_mul, PeriodicBesselInter.norm_eq_max]
      exact le_max_left ‖u.toLeft‖ ‖u.toRight‖
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun u ↦ PeriodicBesselSpace.ext (by
      change (fwdL u).toLeft.toDist = u.toDist
      rw [PeriodicBesselInter.toDist_toLeft]; rfl))
    (fun u ↦ PeriodicBesselInter.ext (by
      change (bwdL u).toDist = u.toDist
      exact PeriodicBesselInter.toDist_toLeft u))

private theorem toDist_interEquivLeftOfEmbedding {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (emb : PeriodicBesselSpace n s₁ p₁ →L[ℂ] PeriodicBesselSpace n s₂ p₂)
    (hemb : ∀ u, (emb u).toDist = u.toDist) (u : PeriodicBesselSpace n s₁ p₁) :
    (interEquivLeftOfEmbedding emb hemb u).toDist = u.toDist := rfl

private theorem toDist_interEquivLeftOfEmbedding_symm {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (emb : PeriodicBesselSpace n s₁ p₁ →L[ℂ] PeriodicBesselSpace n s₂ p₂)
    (hemb : ∀ u, (emb u).toDist = u.toDist) (v : PeriodicBesselInter n s₁ s₂ p₁ p₂) :
    ((interEquivLeftOfEmbedding emb hemb).symm v).toDist = v.toDist :=
  PeriodicBesselInter.toDist_toLeft v

private def interEquivRightOfEmbedding {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (emb : PeriodicBesselSpace n s₂ p₂ →L[ℂ] PeriodicBesselSpace n s₁ p₁)
    (hemb : ∀ u, (emb u).toDist = u.toDist) :
    PeriodicBesselSpace n s₂ p₂ ≃L[ℂ] PeriodicBesselInter n s₁ s₂ p₁ p₂ :=
  let fwdL : PeriodicBesselSpace n s₂ p₂ →ₗ[ℂ] PeriodicBesselInter n s₁ s₂ p₁ p₂ :=
    { toFun := fun u ↦ ⟨u.toDist, memHspInter_iff.2 ⟨hemb u ▸ (emb u).mem_hsp, u.mem_hsp⟩⟩
      map_add' := fun _ _ ↦ PeriodicBesselInter.ext rfl
      map_smul' := fun _ _ ↦ PeriodicBesselInter.ext rfl }
  let fwd : PeriodicBesselSpace n s₂ p₂ →L[ℂ] PeriodicBesselInter n s₁ s₂ p₁ p₂ :=
    fwdL.mkContinuous (max 1 ‖emb‖) fun u ↦ by
      rw [PeriodicBesselInter.norm_eq_max]
      have hleft : ‖(fwdL u).toLeft‖ = ‖emb u‖ := by
        congr 1
        exact PeriodicBesselSpace.ext ((PeriodicBesselInter.toDist_toLeft _).trans (hemb u).symm)
      have hright : ‖(fwdL u).toRight‖ = ‖u‖ := by
        congr 1; exact PeriodicBesselSpace.ext (PeriodicBesselInter.toDist_toRight _)
      rw [hleft, hright]
      refine max_le ?_ ?_
      · calc ‖emb u‖ ≤ ‖emb‖ * ‖u‖ := emb.le_opNorm u
          _ ≤ max 1 ‖emb‖ * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)
      · calc ‖u‖ = 1 * ‖u‖ := (one_mul _).symm
          _ ≤ max 1 ‖emb‖ * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)
  let bwdL : PeriodicBesselInter n s₁ s₂ p₁ p₂ →ₗ[ℂ] PeriodicBesselSpace n s₂ p₂ :=
    { toFun := PeriodicBesselInter.toRight
      map_add' := fun _ _ ↦ PeriodicBesselSpace.ext (by simp)
      map_smul' := fun _ _ ↦ PeriodicBesselSpace.ext (by simp) }
  let bwd : PeriodicBesselInter n s₁ s₂ p₁ p₂ →L[ℂ] PeriodicBesselSpace n s₂ p₂ :=
    bwdL.mkContinuous 1 fun u ↦ by
      rw [one_mul, PeriodicBesselInter.norm_eq_max]
      exact le_max_right ‖u.toLeft‖ ‖u.toRight‖
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun u ↦ PeriodicBesselSpace.ext (by
      change (fwdL u).toRight.toDist = u.toDist
      rw [PeriodicBesselInter.toDist_toRight]; rfl))
    (fun u ↦ PeriodicBesselInter.ext (by
      change (bwdL u).toDist = u.toDist
      exact PeriodicBesselInter.toDist_toRight u))

private theorem toDist_interEquivRightOfEmbedding {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (emb : PeriodicBesselSpace n s₂ p₂ →L[ℂ] PeriodicBesselSpace n s₁ p₁)
    (hemb : ∀ u, (emb u).toDist = u.toDist) (u : PeriodicBesselSpace n s₂ p₂) :
    (interEquivRightOfEmbedding emb hemb u).toDist = u.toDist := rfl

private theorem toDist_interEquivRightOfEmbedding_symm {s₁ s₂ : ℝ} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (emb : PeriodicBesselSpace n s₂ p₂ →L[ℂ] PeriodicBesselSpace n s₁ p₁)
    (hemb : ∀ u, (emb u).toDist = u.toDist) (v : PeriodicBesselInter n s₁ s₂ p₁ p₂) :
    ((interEquivRightOfEmbedding emb hemb).symm v).toDist = v.toDist :=
  PeriodicBesselInter.toDist_toRight v

/-- **Case `t ≥ s` of Theorem `periodic_multipliers_description`**: proved by applying Theorem
`multipliers_indices_symmetry` (`multiplierSymmetryEquiv`) to `periodicMultipliersEquivOfGe`,
matching Section 6 of `arXiv:2212.05681v1`. -/
def periodicMultipliersEquivOfLe {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hp_conj : p.HolderConjugate p'] [hq_conj : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : (n : ℝ) / q'.toReal < t)
    (hcond : (q' ≤ p ∧ s - (n : ℝ) / p.toReal ≤ t - (n : ℝ) / q'.toReal) ∨ p ≤ q') :
    MultiplierSpace n s (-t) p q ≃L[ℂ] PeriodicBesselSpace n (-s) p' :=
  have : p'.HolderConjugate p := hp_conj.symm
  have : q'.HolderConjugate q := hq_conj.symm
  have hp' : 1 < p' := holderConjugate_one_lt_right hp_top
  have hp'_top : p' ≠ ∞ := holderConjugate_ne_top_right hp
  have hq' : 1 < q' := holderConjugate_one_lt_right hq_top
  have hq'_top : q' ≠ ∞ := holderConjugate_ne_top_right hq
  let eSym : MultiplierSpace n s (-t) p q ≃L[ℂ] MultiplierSpace n (-(-t)) (-s) q' p' :=
    (multiplierSymmetryEquiv (n := n) (s := s) (t := -t) (p := p) (p' := p') (q := q) (q' := q')
      hp hp_top hq hq_top).toContinuousLinearEquiv
  let eCast : MultiplierSpace n (-(-t)) (-s) q' p' ≃L[ℂ] MultiplierSpace n t (-s) q' p' :=
    let L1 : MultiplierSpace n (-(-t)) (-s) q' p' →ₗ[ℂ] MultiplierSpace n t (-s) q' p' :=
      { toFun := fun u ↦ ⟨u.toDist, by simpa [neg_neg] using u.mem_multiplier⟩
        map_add' := fun _ _ ↦ MultiplierSpace.ext rfl
        map_smul' := fun _ _ ↦ MultiplierSpace.ext rfl }
    let L2 : MultiplierSpace n t (-s) q' p' →ₗ[ℂ] MultiplierSpace n (-(-t)) (-s) q' p' :=
      { toFun := fun u ↦ ⟨u.toDist, by simpa [neg_neg] using u.mem_multiplier⟩
        map_add' := fun _ _ ↦ MultiplierSpace.ext rfl
        map_smul' := fun _ _ ↦ MultiplierSpace.ext rfl }
    ContinuousLinearEquiv.equivOfInverse
      (L1.mkContinuous 1 fun u ↦ by
        rw [one_mul, MultiplierSpace.norm_eq_multiplierNorm, MultiplierSpace.norm_eq_multiplierNorm,
          multiplierNorm_le_iff (L1 u) (multiplierNorm_nonneg u)]
        intro f
        have h := norm_smulBessel_le_multiplierNorm u f
        have h1 : (L1 u).smulBessel f = u.smulBessel f := PeriodicBesselSpace.ext (by simp [L1])
        rw [h1]
        simpa [neg_neg, norm_ofSmooth_eq] using h)
      (L2.mkContinuous 1 fun u ↦ by
        rw [one_mul, MultiplierSpace.norm_eq_multiplierNorm, MultiplierSpace.norm_eq_multiplierNorm,
          multiplierNorm_le_iff (L2 u) (multiplierNorm_nonneg u)]
        intro f
        have h := norm_smulBessel_le_multiplierNorm u f
        have h1 : (L2 u).smulBessel f = u.smulBessel f := PeriodicBesselSpace.ext (by simp [L2])
        rw [h1]
        simpa [neg_neg, norm_ofSmooth_eq] using h)
      (fun _ ↦ MultiplierSpace.ext rfl) (fun _ ↦ MultiplierSpace.ext rfl)
  let eGe : MultiplierSpace n t (-s) q' p' ≃L[ℂ] PeriodicBesselSpace n (-s) p' :=
    periodicMultipliersEquivOfGe (n := n) (p := q') (q := p') (q' := p)
      hq' hq'_top hp' hp'_top hs hst ht hcond
  (eSym.trans eCast).trans eGe

@[simp] theorem toDist_periodicMultipliersEquivOfLe {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : (n : ℝ) / q'.toReal < t)
    (hcond : (q' ≤ p ∧ s - (n : ℝ) / p.toReal ≤ t - (n : ℝ) / q'.toReal) ∨ p ≤ q')
    (u : MultiplierSpace n s (-t) p q) :
    (periodicMultipliersEquivOfLe (p' := p') (q' := q') hp hp_top hq hq_top hs hst ht hcond u
      ).toDist = u.toDist := by
  unfold periodicMultipliersEquivOfLe
  dsimp only [ContinuousLinearEquiv.trans_apply]
  rw [toDist_periodicMultipliersEquivOfGe]
  exact toDist_multiplierSymmetryEquiv s (-t) hp hp_top hq hq_top u

@[simp] theorem toDist_periodicMultipliersEquivOfLe_symm {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : (n : ℝ) / q'.toReal < t)
    (hcond : (q' ≤ p ∧ s - (n : ℝ) / p.toReal ≤ t - (n : ℝ) / q'.toReal) ∨ p ≤ q')
    (u : PeriodicBesselSpace n (-s) p') :
    ((periodicMultipliersEquivOfLe (p' := p') (q' := q') hp hp_top hq hq_top hs hst ht hcond
      ).symm u).toDist = u.toDist := by
  unfold periodicMultipliersEquivOfLe
  dsimp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.trans_apply]
  rw [show (multiplierSymmetryEquiv (n := n) s (-t) (p' := p') (q' := q') hp hp_top hq hq_top
      ).toContinuousLinearEquiv.symm =
      (multiplierSymmetryEquiv (n := n) s (-t) (p' := p') (q' := q') hp hp_top hq hq_top
      ).symm.toContinuousLinearEquiv from rfl]
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    toDist_multiplierSymmetryEquiv_symm s (-t) hp hp_top hq hq_top]
  change ((periodicMultipliersEquivOfGe (p := q') (q := p') (q' := p)
    _ _ _ _ hs hst ht hcond).symm u).toDist = u.toDist
  exact toDist_periodicMultipliersEquivOfGe_symm (p := q') (q := p') (q' := p)
    _ _ _ _ hs hst ht hcond u

/-- **Continuous linear equivalence for Theorem `periodic_multipliers_description`** (disjunction
form): `M_π[H^s_p(𝕋ⁿ) → H^{-t}_q(𝕋ⁿ)] ≃L[ℂ] H^{-t}_q(𝕋ⁿ) ∩ H^{-s}_{p'}(𝕋ⁿ)`, preserving the
underlying periodic distribution `toDist`. -/
def periodicMultipliersEquiv {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hp_conj : p.HolderConjugate p'] [hq_conj : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hstrich :
      (t ≤ s ∧ (n : ℝ) / p.toReal < s ∧
        ((p ≤ q' ∧ t - (n : ℝ) / q'.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q' ≤ p)) ∨
      (s ≤ t ∧ (n : ℝ) / q'.toReal < t ∧
        ((q' ≤ p ∧ s - (n : ℝ) / p.toReal ≤ t - (n : ℝ) / q'.toReal) ∨ p ≤ q'))) :
    MultiplierSpace n s (-t) p q ≃L[ℂ] PeriodicBesselInter n (-t) (-s) q p' :=
  have hp' : 1 < p' := holderConjugate_one_lt_right hp_top
  have hp'_top : p' ≠ ∞ := holderConjugate_ne_top_right hp
  have hq' : 1 < q' := holderConjugate_one_lt_right hq_top
  have hq'_top : q' ≠ ∞ := holderConjugate_ne_top_right hq
  if h1 : t ≤ s ∧ (n : ℝ) / p.toReal < s ∧
      ((p ≤ q' ∧ t - (n : ℝ) / q'.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q' ≤ p) then
    let e1 := periodicMultipliersEquivOfGe (n := n) (q' := q') hp hp_top hq hq_top
      ht0 h1.1 h1.2.1 h1.2.2
    let emb := periodicEmbeddingCLM (n := n) hq hq_top hp' hp'_top
      (holder_order_and_gap (n := n) hp hp_top hq hq_top h1.2.2 h1.1)
    let e2 := interEquivLeftOfEmbedding emb (toDist_periodicEmbeddingCLM hq hq_top hp' hp'_top _)
    e1.trans e2
  else
    have h2 : s ≤ t ∧ (n : ℝ) / q'.toReal < t ∧
        ((q' ≤ p ∧ s - (n : ℝ) / p.toReal ≤ t - (n : ℝ) / q'.toReal) ∨ p ≤ q') :=
      hstrich.resolve_left h1
    have : p'.HolderConjugate p := hp_conj.symm
    have : q'.HolderConjugate q := hq_conj.symm
    let e1 := periodicMultipliersEquivOfLe (n := n) (p' := p') (q' := q') hp hp_top hq hq_top
      hs0 h2.1 h2.2.1 h2.2.2
    let emb := periodicEmbeddingCLM (n := n) hp' hp'_top hq hq_top
      (holder_order_and_gap (n := n) (p := q') (p' := q) (q := p') (q' := p)
        hq' hq'_top hp' hp'_top h2.2.2 h2.1)
    let e2 := interEquivRightOfEmbedding emb (toDist_periodicEmbeddingCLM hp' hp'_top hq hq_top _)
    e1.trans e2

@[simp] theorem toDist_periodicMultipliersEquiv {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hstrich :
      (t ≤ s ∧ (n : ℝ) / p.toReal < s ∧
        ((p ≤ q' ∧ t - (n : ℝ) / q'.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q' ≤ p)) ∨
      (s ≤ t ∧ (n : ℝ) / q'.toReal < t ∧
        ((q' ≤ p ∧ s - (n : ℝ) / p.toReal ≤ t - (n : ℝ) / q'.toReal) ∨ p ≤ q')))
    (u : MultiplierSpace n s (-t) p q) :
    (periodicMultipliersEquiv (p' := p') (q' := q') hp hp_top hq hq_top hs0 ht0 hstrich u).toDist =
      u.toDist := by
  unfold periodicMultipliersEquiv
  split_ifs with h1
  · dsimp only [ContinuousLinearEquiv.trans_apply]
    rw [toDist_interEquivLeftOfEmbedding]
    exact toDist_periodicMultipliersEquivOfGe (q' := q') hp hp_top hq hq_top
      ht0 h1.1 h1.2.1 h1.2.2 u
  · dsimp only [ContinuousLinearEquiv.trans_apply]
    rw [toDist_interEquivRightOfEmbedding]
    exact toDist_periodicMultipliersEquivOfLe (p' := p') (q' := q') hp hp_top hq hq_top
      hs0 _ _ _ u

@[simp] theorem toDist_periodicMultipliersEquiv_symm {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hstrich :
      (t ≤ s ∧ (n : ℝ) / p.toReal < s ∧
        ((p ≤ q' ∧ t - (n : ℝ) / q'.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q' ≤ p)) ∨
      (s ≤ t ∧ (n : ℝ) / q'.toReal < t ∧
        ((q' ≤ p ∧ s - (n : ℝ) / p.toReal ≤ t - (n : ℝ) / q'.toReal) ∨ p ≤ q')))
    (v : PeriodicBesselInter n (-t) (-s) q p') :
    ((periodicMultipliersEquiv (p' := p') (q' := q') hp hp_top hq hq_top hs0 ht0 hstrich).symm v
      ).toDist = v.toDist := by
  unfold periodicMultipliersEquiv
  split_ifs with h1
  · dsimp only [ContinuousLinearEquiv.symm_trans_apply]
    rw [toDist_periodicMultipliersEquivOfGe_symm, toDist_interEquivLeftOfEmbedding_symm]
  · dsimp only [ContinuousLinearEquiv.symm_trans_apply]
    rw [toDist_periodicMultipliersEquivOfLe_symm, toDist_interEquivRightOfEmbedding_symm]

/-- **Theorem `periodic_multipliers_description` (sharper disjunction form)**: under the
Strichartz-type conditions `(t ≤ s ∧ ...) ∨ (s ≤ t ∧ ...)`, the multiplier space equals the
intersection `H^{-t}_q(𝕋ⁿ) ∩ H^{-s}_{p'}(𝕋ⁿ)` both set-theoretically and up to equivalent norms. -/
theorem periodic_multipliers_description_disj {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hstrich :
      (t ≤ s ∧ (n : ℝ) / p.toReal < s ∧
        ((p ≤ q' ∧ t - (n : ℝ) / q'.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q' ≤ p)) ∨
      (s ≤ t ∧ (n : ℝ) / q'.toReal < t ∧
        ((q' ≤ p ∧ s - (n : ℝ) / p.toReal ≤ t - (n : ℝ) / q'.toReal) ∨ p ≤ q'))) :
    (∀ u : PeriodicDist n, IsMultiplier s (-t) p q u ↔ MemHspInter (-t) (-s) q p' u) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (u : MultiplierSpace n s (-t) p q) (v : PeriodicBesselInter n (-t) (-s) q p'),
        u.toDist = v.toDist → C₁ * ‖v‖ ≤ ‖u‖ ∧ ‖u‖ ≤ C₂ * ‖v‖) := by
  let e := periodicMultipliersEquiv (n := n) (p := p) (p' := p') (q := q) (q' := q')
    hp hp_top hq hq_top hs0 ht0 hstrich
  constructor
  · intro u
    constructor
    · intro hu
      have h := (e (MultiplierSpace.ofMem hu)).mem
      rwa [toDist_periodicMultipliersEquiv, MultiplierSpace.toDist_ofMem] at h
    · intro hv
      have h := (e.symm (PeriodicBesselInter.ofMem hv)).mem_multiplier
      rwa [toDist_periodicMultipliersEquiv_symm, PeriodicBesselInter.toDist_ofMem] at h
  · let eFwd : MultiplierSpace n s (-t) p q →L[ℂ] PeriodicBesselInter n (-t) (-s) q p' :=
      e.toContinuousLinearMap
    let eBwd : PeriodicBesselInter n (-t) (-s) q p' →L[ℂ] MultiplierSpace n s (-t) p q :=
      e.symm.toContinuousLinearMap
    let A : ℝ := ‖eFwd‖ + 1
    let B : ℝ := ‖eBwd‖ + 1
    have hA : 0 < A := by dsimp only [A]; positivity
    have hB : 0 < B := by dsimp only [B]; positivity
    refine ⟨A⁻¹, B, inv_pos.2 hA, hB, fun u v huv ↦ ?_⟩
    have heu : e u = v := PeriodicBesselInter.ext (by rw [toDist_periodicMultipliersEquiv, huv])
    have hsymmv : e.symm v = u := MultiplierSpace.ext (by
      rw [toDist_periodicMultipliersEquiv_symm, huv])
    constructor
    · have h1 : ‖v‖ ≤ A * ‖u‖ := by
        rw [← heu]
        calc ‖eFwd u‖ ≤ ‖eFwd‖ * ‖u‖ := eFwd.le_opNorm u
          _ ≤ A * ‖u‖ := mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (norm_nonneg u)
      calc A⁻¹ * ‖v‖ ≤ A⁻¹ * (A * ‖u‖) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hA.le)
        _ = ‖u‖ := by field_simp [hA.ne']
    · rw [← hsymmv]
      calc ‖eBwd v‖ ≤ ‖eBwd‖ * ‖v‖ := eBwd.le_opNorm v
        _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (norm_nonneg v)

/-- **Theorem `periodic_multipliers_description` (exact compiled-source statement)**:
for `s, t ∈ [0, ∞)` and `p, q ∈ (1, ∞)` satisfying:
- if `s ≥ t`, then `s > n / p` and either `(p ≤ q' ∧ s - n / p ≥ t - n / q')` or `p ≥ q'`;
- if `t ≥ s`, then `t > n / q'` and either `(q' ≤ p ∧ t - n / q' ≥ s - n / p)` or `q' ≥ p`;
the multiplier space `M_π[H^s_p(𝕋ⁿ) → H^{-t}_q(𝕋ⁿ)]` coincides set-theoretically and up to
equivalent norms with `H^{-t}_q(𝕋ⁿ) ∩ H^{-s}_{p'}(𝕋ⁿ)` equipped with the maximum norm. -/
theorem periodic_multipliers_description {p p' q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hge : t ≤ s → (n : ℝ) / p.toReal < s ∧
      ((p ≤ q' ∧ t - (n : ℝ) / q'.toReal ≤ s - (n : ℝ) / p.toReal) ∨ q' ≤ p))
    (hle : s ≤ t → (n : ℝ) / q'.toReal < t ∧
      ((q' ≤ p ∧ s - (n : ℝ) / p.toReal ≤ t - (n : ℝ) / q'.toReal) ∨ p ≤ q')) :
    (∀ u : PeriodicDist n, IsMultiplier s (-t) p q u ↔ MemHspInter (-t) (-s) q p' u) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (u : MultiplierSpace n s (-t) p q) (v : PeriodicBesselInter n (-t) (-s) q p'),
        u.toDist = v.toDist → C₁ * ‖v‖ ≤ ‖u‖ ∧ ‖u‖ ≤ C₂ * ‖v‖) :=
  periodic_multipliers_description_disj (p' := p') (q' := q') hp hp_top hq hq_top hs0 ht0
    (match le_total t s with
      | Or.inl hts => Or.inl ⟨hts, (hge hts).1, (hge hts).2⟩
      | Or.inr hst => Or.inr ⟨hst, (hle hst).1, (hle hst).2⟩)

/-! ### Section 4: Joint intended-domain non-vacuity witness (periodic Dirac delta `δ₀`) -/

private theorem hasPolyGrowth_dirac1 :
    HasPolyGrowth (fun _ : Fin 1 → ℤ ↦ (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) := by
  have hc_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  refine hasPolyGrowth_iff.2 ⟨0, (2 * Real.pi) ^ (-(1 : ℝ) / 2), hc_pos, fun k ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le, pow_zero, mul_one]

/-- The periodic Dirac delta distribution `δ₀ ∈ 𝓓'(𝕋¹)` with constant Fourier coefficients
`c_k(δ₀) = (2π)^{-1/2}` (obtained via Proposition `periodic_distribution_Fourier_coefficients`). -/
def periodicDiracDelta1 : PeriodicDist 1 :=
  (exists_periodicDist_of_hasPolyGrowth hasPolyGrowth_dirac1).choose

/-- Every Fourier coefficient of `periodicDiracDelta1` equals `(2π)^{-1/2}`. -/
@[simp] theorem distFourierCoeff_periodicDiracDelta1 (k : Fin 1 → ℤ) :
    distFourierCoeff periodicDiracDelta1 k = (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) :=
  (exists_periodicDist_of_hasPolyGrowth hasPolyGrowth_dirac1).choose_spec.1.2 k

/-- **Joint intended-domain non-vacuity witness for Theorem `periodic_multipliers_description`**:
at `n = 1, s = 2, t = 1, p = q = 2`, the periodic Dirac delta `δ₀ ∈ 𝓓'(𝕋¹)` is nonzero, fails to
belong to `L²(𝕋¹) = H⁰_2(𝕋¹)` (a genuinely singular distribution), belongs to
`H^{-1}_2(𝕋¹) ∩ H^{-2}_2(𝕋¹)`, and is a bounded multiplier in `M_π[H²_2(𝕋¹) → H^{-1}_2(𝕋¹)]`. -/
theorem periodic_multipliers_description_dirac_witness :
    periodicDiracDelta1 ≠ 0 ∧
      ¬ MemH0p 2 periodicDiracDelta1 ∧
      MemHspInter (-1) (-2) 2 2 periodicDiracDelta1 ∧
      IsMultiplier 2 (-1) 2 2 periodicDiracDelta1 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos h2pi_pos _
  have hc_norm : ∀ k : Fin 1 → ℤ,
      ‖distFourierCoeff periodicDiracDelta1 k‖ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := fun k ↦ by
    rw [distFourierCoeff_periodicDiracDelta1, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  have hne : periodicDiracDelta1 ≠ 0 := by
    intro h0
    have h := hc_norm 0
    rw [h0, distFourierCoeff_zero, norm_zero] at h
    exact hc_pos.ne h
  have hnotL2 : ¬ MemH0p 2 periodicDiracDelta1 := by
    intro hL2
    have h0 : MemHsp 0 2 periodicDiracDelta1 := by
      simpa [memHsp_iff, periodicJ_zero_apply] using hL2
    have hsum := (memHsp_two_iff_summable 0 periodicDiracDelta1).1 h0
    have hconst : Summable (fun _ : Fin 1 → ℤ ↦ ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2) := by
      refine hsum.congr fun k ↦ ?_
      rw [hc_norm k]; simp
    have hzero := hconst.tendsto_cofinite_zero
    have hconst_tend : Tendsto (fun _ : Fin 1 → ℤ ↦ ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2)
        cofinite (𝓝 (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2)) := tendsto_const_nhds
    have hle : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 = 0 :=
      tendsto_nhds_unique hconst_tend hzero
    exact (sq_pos_of_pos hc_pos).ne' hle
  have hHneg1 : MemHsp (-1) 2 periodicDiracDelta1 := by
    rw [memHsp_two_iff_summable]
    have hnat : Summable (fun m : ℕ ↦ (1 + (m : ℝ) ^ 2)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
        (((Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2)).comp_injective
          Nat.succ_injective).mul_left (4 : ℝ))
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      have hsq : (((m + 1 : ℕ) : ℝ) ^ (2 : ℝ)) = ((m : ℝ) + 1) ^ 2 := by
        rw [Real.rpow_two]; push_cast; ring
      rw [hsq, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hint : Summable (fun m : ℤ ↦ (1 + (m : ℝ) ^ 2)⁻¹) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hnat, hnat.congr fun m ↦ by simp⟩
    have hfin : Summable (fun k : Fin 1 → ℤ ↦ (1 + freqNormSq k)⁻¹) := by
      have heq := (Equiv.funUnique (Fin 1) ℤ).summable_iff.2 hint
      refine heq.congr fun k ↦ ?_
      simp [freqNormSq_def]
    refine (hfin.mul_right (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2)).congr fun k ↦ ?_
    rw [hc_norm k, Real.rpow_neg_one, mul_comm]
  have hmain := periodic_multipliers_description (n := 1) (p := 2) (p' := 2) (q := 2) (q' := 2)
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num) (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
    (s := 2) (t := 1) (by norm_num) (by norm_num)
    (fun _ ↦ ⟨by norm_num, Or.inl ⟨le_rfl, by norm_num⟩⟩)
    (fun h ↦ by linarith)
  have hmul : IsMultiplier 2 (-1) 2 2 periodicDiracDelta1 := by
    let e := periodicMultipliersEquivOfGe (n := 1) (p := 2) (q := 2) (q' := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      (Or.inl ⟨le_rfl, by norm_num⟩)
    have h := (e.symm (PeriodicBesselSpace.ofMem hHneg1)).mem_multiplier
    rwa [toDist_periodicMultipliersEquivOfGe_symm, PeriodicBesselSpace.toDist_ofMem] at h
  have hinter : MemHspInter (-1) (-2) 2 2 periodicDiracDelta1 :=
    (hmain.1 periodicDiracDelta1).1 hmul
  exact ⟨hne, hnotL2, hinter, hmul⟩

end Papers.arxiv_2212_05681

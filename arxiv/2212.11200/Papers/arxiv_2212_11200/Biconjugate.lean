module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, "A simplified
   counterexample to the integral representation of the relaxation of double integrals",
   arXiv:2212.11200, https://arxiv.org/abs/2212.11200, DOI: https://doi.org/10.5802/crmath.558.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11200.Defs
public import TauCeti.Analysis.Convex.Conjugate

/-!
# Extended essential extrema, Fenchel biconjugate, and the $F_0$ oscillation bound

This module defines extended-real essential extrema `essInfEReal` and `essSupEReal` on `L¹(0, 1)`,
computes the Fenchel conjugate `braidesIntegrandConjugate` and biconjugate
`braidesIntegrandBiconjugate` (verifying that `braidesIntegrandBiconjugate` is the greatest
lower-semicontinuous convex minorant of `braidesIntegrand`), constructs the biconjugate
double-integral lower bound `braidesLowerFunctional` (`F_0`), and proves that finite relaxed energy
forces `u ∈ L^∞(0, 1)` with essential oscillation `essSupEReal u - essInfEReal u ≤ 1`.

## Main declarations

* Extended essential extrema: `essInfEReal`, `essSupEReal`, `essInfEReal_def`, `essSupEReal_def`,
  `ae_essInfEReal_le`, `ae_le_essSupEReal`, `le_essInfEReal_of_ae_le`, `essSupEReal_le_of_ae_le`,
  `essInfEReal_lt_top`, `bot_lt_essSupEReal`, `essInfEReal_le_essSupEReal`, `essInfEReal_const`,
  `essSupEReal_const`, `essSupEReal_sub_essInfEReal_le_iff`,
  `essSupEReal_sub_essInfEReal_le_iff_ae_mem_Icc`, `essSupEReal_sub_essInfEReal_le_iff_ae_sub_le`.
* Fenchel biconjugate and convex LSC envelope: `braidesIntegrandConjugate`,
  `braidesIntegrandConjugate_def`, `braidesIntegrandConjugate_eq`, `braidesIntegrandBiconjugate`,
  `braidesIntegrandBiconjugate_def`, `braidesIntegrandBiconjugate_eq`,
  `isGreatest_braidesIntegrandBiconjugate`.
* Biconjugate functional `F_0` and essential oscillation bound: `braidesLowerFunctional`,
  `braidesLowerFunctional_def`, `braidesLowerFunctional_eq_ite`,
  `braidesLowerFunctional_le_braidesEnergy`, `lowerSemicontinuous_weakSpace_braidesLowerFunctional`,
  `braidesLowerFunctional_le_weakLscEnvelope`,
  `essSupEReal_sub_essInfEReal_le_of_weakLscEnvelope_lt_top`, `memLp_top_of_essOsc_le`,
  `memLp_top_of_weakLscEnvelope_lt_top`.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2212.11200`):
  - Lines 78–95 and `\eqref{esssupinf}`: `braidesIntegrandConjugate`,
    `braidesIntegrandBiconjugate`, `isGreatest_braidesIntegrandBiconjugate`,
    `braidesLowerFunctional`, `braidesLowerFunctional_eq_ite`,
    `braidesLowerFunctional_le_weakLscEnvelope`,
    `essSupEReal_sub_essInfEReal_le_of_weakLscEnvelope_lt_top`,
    `memLp_top_of_weakLscEnvelope_lt_top`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### Extended essential extrema -/

/-- The essential infimum of `u ∈ L¹(0, 1)` valued in `EReal`. -/
def essInfEReal (u : Lp ℝ 1 unitLebesgue) : EReal :=
  essInf (fun x ↦ (u x : EReal)) unitLebesgue

/-- The essential supremum of `u ∈ L¹(0, 1)` valued in `EReal`. -/
def essSupEReal (u : Lp ℝ 1 unitLebesgue) : EReal :=
  essSup (fun x ↦ (u x : EReal)) unitLebesgue

/-- Definitional unfolding of `essInfEReal`. -/
theorem essInfEReal_def (u : Lp ℝ 1 unitLebesgue) :
    essInfEReal u = essInf (fun x ↦ (u x : EReal)) unitLebesgue := by rfl

/-- Definitional unfolding of `essSupEReal`. -/
theorem essSupEReal_def (u : Lp ℝ 1 unitLebesgue) :
    essSupEReal u = essSup (fun x ↦ (u x : EReal)) unitLebesgue := by rfl

/-- Almost everywhere under `unitLebesgue`, `essInfEReal u ≤ (u x : EReal)`. -/
theorem ae_essInfEReal_le (u : Lp ℝ 1 unitLebesgue) :
    ∀ᵐ x ∂unitLebesgue, essInfEReal u ≤ (u x : EReal) :=
  ae_essInf_le

/-- Almost everywhere under `unitLebesgue`, `(u x : EReal) ≤ essSupEReal u`. -/
theorem ae_le_essSupEReal (u : Lp ℝ 1 unitLebesgue) :
    ∀ᵐ x ∂unitLebesgue, (u x : EReal) ≤ essSupEReal u :=
  ae_le_essSup

/-- An a.e. lower bound `a ≤ (u x : EReal)` implies `a ≤ essInfEReal u`. -/
theorem le_essInfEReal_of_ae_le {u : Lp ℝ 1 unitLebesgue} {a : EReal}
    (ha : ∀ᵐ x ∂unitLebesgue, a ≤ (u x : EReal)) : a ≤ essInfEReal u :=
  le_essInf_of_ae_le a ha

/-- An a.e. upper bound `(u x : EReal) ≤ a` implies `essSupEReal u ≤ a`. -/
theorem essSupEReal_le_of_ae_le {u : Lp ℝ 1 unitLebesgue} {a : EReal}
    (ha : ∀ᵐ x ∂unitLebesgue, (u x : EReal) ≤ a) : essSupEReal u ≤ a :=
  essSup_le_of_ae_le a ha

private lemma exists_ae_essInf_le_and_le_essSup (u : Lp ℝ 1 unitLebesgue) :
    ∃ x : ℝ, essInfEReal u ≤ (u x : EReal) ∧ (u x : EReal) ≤ essSupEReal u :=
  ((ae_essInfEReal_le u).and (ae_le_essSupEReal u)).exists

/-- The essential infimum `essInfEReal u` is strictly below `⊤`. -/
theorem essInfEReal_lt_top (u : Lp ℝ 1 unitLebesgue) : essInfEReal u < ⊤ := by
  obtain ⟨x, hx, -⟩ := exists_ae_essInf_le_and_le_essSup u
  exact hx.trans_lt (EReal.coe_lt_top (u x))

/-- The essential supremum `essSupEReal u` is strictly above `⊥`. -/
theorem bot_lt_essSupEReal (u : Lp ℝ 1 unitLebesgue) : ⊥ < essSupEReal u := by
  obtain ⟨x, -, hx⟩ := exists_ae_essInf_le_and_le_essSup u
  exact (EReal.bot_lt_coe (u x)).trans_le hx

/-- For every `u ∈ L¹(0, 1)`, `essInfEReal u ≤ essSupEReal u`. -/
theorem essInfEReal_le_essSupEReal (u : Lp ℝ 1 unitLebesgue) :
    essInfEReal u ≤ essSupEReal u := by
  obtain ⟨x, h1, h2⟩ := exists_ae_essInf_le_and_le_essSup u
  exact h1.trans h2

/-- Evaluation of `essInfEReal` on a constant `L¹` function. -/
@[simp, grind =]
theorem essInfEReal_const (c : ℝ) :
    essInfEReal (Lp.const 1 unitLebesgue c) = (c : EReal) := by
  have hae : (fun x ↦ ((Lp.const 1 unitLebesgue c : Lp ℝ 1 unitLebesgue) x : EReal))
      =ᵐ[unitLebesgue] fun _ ↦ (c : EReal) :=
    (Lp.coeFn_const 1 unitLebesgue c).mono fun x hx ↦ congrArg ((↑) : ℝ → EReal) hx
  rw [essInfEReal_def, essInf_congr_ae hae, essInf_const _ (IsProbabilityMeasure.ne_zero _)]

/-- Evaluation of `essSupEReal` on a constant `L¹` function. -/
@[simp, grind =]
theorem essSupEReal_const (c : ℝ) :
    essSupEReal (Lp.const 1 unitLebesgue c) = (c : EReal) := by
  have hae : (fun x ↦ ((Lp.const 1 unitLebesgue c : Lp ℝ 1 unitLebesgue) x : EReal))
      =ᵐ[unitLebesgue] fun _ ↦ (c : EReal) :=
    (Lp.coeFn_const 1 unitLebesgue c).mono fun x hx ↦ congrArg ((↑) : ℝ → EReal) hx
  rw [essSupEReal_def, essSup_congr_ae hae, essSup_const _ (IsProbabilityMeasure.ne_zero _)]

/-- Essential oscillation bound `essSupEReal u - essInfEReal u ≤ r` characterized by an interval
enclosure `a ≤ essInfEReal u` and `essSupEReal u ≤ a + r`. -/
theorem essSupEReal_sub_essInfEReal_le_iff {u : Lp ℝ 1 unitLebesgue} {r : ℝ} :
    essSupEReal u - essInfEReal u ≤ (r : EReal) ↔
      ∃ a : ℝ, (a : EReal) ≤ essInfEReal u ∧ essSupEReal u ≤ ((a + r : ℝ) : EReal) := by
  constructor
  · intro h
    have hsup_ne_top : essSupEReal u ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_sub (essInfEReal_lt_top u).ne] at h
      exact (EReal.coe_lt_top r).not_ge h
    have hinf_ne_bot : essInfEReal u ≠ ⊥ := fun hbot ↦ by
      rw [hbot, EReal.sub_bot (bot_lt_essSupEReal u).ne'] at h
      exact (EReal.coe_lt_top r).not_ge h
    let a : ℝ := (essInfEReal u).toReal
    let b : ℝ := (essSupEReal u).toReal
    have ha : (a : EReal) = essInfEReal u := EReal.coe_toReal (essInfEReal_lt_top u).ne hinf_ne_bot
    have hb : (b : EReal) = essSupEReal u := EReal.coe_toReal hsup_ne_top (bot_lt_essSupEReal u).ne'
    rw [← ha, ← hb, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    refine ⟨a, ha.le, ?_⟩
    rw [← hb, EReal.coe_le_coe_iff]
    linarith
  · rintro ⟨a, ha, hb⟩
    calc
      essSupEReal u - essInfEReal u ≤ ((a + r : ℝ) : EReal) - (a : EReal) :=
        EReal.sub_le_sub hb ha
      _ = (r : EReal) := by rw [← EReal.coe_sub]; simp

/-- Essential oscillation bound `essSupEReal u - essInfEReal u ≤ r` characterized by a.e.
membership in `[a, a + r]`. -/
theorem essSupEReal_sub_essInfEReal_le_iff_ae_mem_Icc
    {u : Lp ℝ 1 unitLebesgue} {r : ℝ} :
    essSupEReal u - essInfEReal u ≤ (r : EReal) ↔
      ∃ a : ℝ, ∀ᵐ x ∂unitLebesgue, u x ∈ Set.Icc a (a + r) := by
  rw [essSupEReal_sub_essInfEReal_le_iff]
  refine exists_congr fun a ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [ae_essInfEReal_le u, ae_le_essSupEReal u] with x hx1 hx2
    exact ⟨EReal.coe_le_coe_iff.mp (h1.trans hx1), EReal.coe_le_coe_iff.mp (hx2.trans h2)⟩
  · exact ⟨le_essInfEReal_of_ae_le (h.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx.1),
      essSupEReal_le_of_ae_le (h.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx.2)⟩

/-- Essential oscillation bound `essSupEReal u - essInfEReal u ≤ r` characterized by the product
a.e. difference bound `u x - u y ≤ r`. -/
theorem essSupEReal_sub_essInfEReal_le_iff_ae_sub_le
    {u : Lp ℝ 1 unitLebesgue} {r : ℝ} :
    essSupEReal u - essInfEReal u ≤ (r : EReal) ↔
      ∀ᵐ p : ℝ × ℝ ∂(unitLebesgue.prod unitLebesgue), u p.1 - u p.2 ≤ r := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := essSupEReal_sub_essInfEReal_le_iff_ae_mem_Icc.mp h
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
      Measure.quasiMeasurePreserving_snd.ae ha] with p hp1 hp2
    linarith [hp1.2, hp2.1]
  · intro h
    have hxy : ∀ᵐ x ∂unitLebesgue, ∀ᵐ y ∂unitLebesgue, u x - u y ≤ r :=
      Measure.ae_ae_of_ae_prod h
    obtain ⟨x₀, hx₀⟩ := hxy.exists
    have hinf_ne_bot : essInfEReal u ≠ ⊥ := by
      have hge : ((u x₀ - r : ℝ) : EReal) ≤ essInfEReal u :=
        le_essInfEReal_of_ae_le (hx₀.mono fun y hy ↦ EReal.coe_le_coe_iff.mpr (by linarith))
      exact ((EReal.bot_lt_coe _).trans_le hge).ne'
    let a : ℝ := (essInfEReal u).toReal
    have ha : (a : EReal) = essInfEReal u := EReal.coe_toReal (essInfEReal_lt_top u).ne hinf_ne_bot
    refine essSupEReal_sub_essInfEReal_le_iff.mpr ⟨a, ha.le, essSupEReal_le_of_ae_le ?_⟩
    filter_upwards [hxy] with x hx
    have hx_le : ((u x - r : ℝ) : EReal) ≤ essInfEReal u :=
      le_essInfEReal_of_ae_le (hx.mono fun y hy ↦ EReal.coe_le_coe_iff.mpr (by linarith))
    rw [← ha, EReal.coe_le_coe_iff] at hx_le
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-! ### Fenchel conjugate, biconjugate, and convex LSC envelope -/

/-- Fenchel conjugate of `braidesIntegrand` on `ℝ`. -/
def braidesIntegrandConjugate : ℝ → EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun z ↦ (braidesIntegrand z : EReal))

/-- Definitional unfolding of `braidesIntegrandConjugate`. -/
theorem braidesIntegrandConjugate_def :
    braidesIntegrandConjugate =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun z ↦ (braidesIntegrand z : EReal)) := by
  rfl

/-- Fenchel biconjugate of `braidesIntegrand` on `ℝ`. -/
def braidesIntegrandBiconjugate : ℝ → EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ).flip braidesIntegrandConjugate

/-- Definitional unfolding of `braidesIntegrandBiconjugate`. -/
theorem braidesIntegrandBiconjugate_def :
    braidesIntegrandBiconjugate =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ).flip braidesIntegrandConjugate := by
  rfl

/-- Explicit evaluation of `braidesIntegrandConjugate`: `f*(y) = |y|`. -/
@[simp, grind =]
theorem braidesIntegrandConjugate_eq (y : ℝ) :
    braidesIntegrandConjugate y = ((|y| : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun z ↦ ?_
    change ((z * y : ℝ) : EReal) - (braidesIntegrand z : EReal) ≤ ((|y| : ℝ) : EReal)
    by_cases h0 : z = 0
    · subst h0
      simp only [zero_mul, EReal.coe_zero, braidesIntegrand_zero, EReal.coe_ennreal_one]
      rw [← EReal.coe_zero, ← EReal.coe_one, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [abs_nonneg y]
    · by_cases h1 : z = 1
      · subst h1
        simp only [one_mul, braidesIntegrand_one, EReal.coe_ennreal_zero]
        rw [← EReal.coe_zero, ← EReal.coe_sub, sub_zero, EReal.coe_le_coe_iff]
        exact le_abs_self y
      · by_cases hn1 : z = -1
        · subst hn1
          simp only [neg_one_mul, braidesIntegrand_neg_one, EReal.coe_ennreal_zero]
          rw [← EReal.coe_zero, ← EReal.coe_sub, sub_zero, EReal.coe_le_coe_iff]
          exact neg_le_abs y
        · rw [braidesIntegrand_of_ne h0 h1 hn1, EReal.coe_ennreal_top, EReal.sub_top]
          exact bot_le
  · have hpos : (y : EReal) ≤ braidesIntegrandConjugate y := by
      simpa [braidesIntegrandConjugate_def] using TauCeti.sub_le_fenchelConjugate
        (LinearMap.mul ℝ ℝ) (fun z ↦ (braidesIntegrand z : EReal)) 1 y
    have hneg : ((-y : ℝ) : EReal) ≤ braidesIntegrandConjugate y := by
      simpa [braidesIntegrandConjugate_def] using TauCeti.sub_le_fenchelConjugate
        (LinearMap.mul ℝ ℝ) (fun z ↦ (braidesIntegrand z : EReal)) (-1) y
    rcases le_total 0 y with hy | hy
    · simpa [abs_of_nonneg hy] using hpos
    · simpa [abs_of_nonpos hy] using hneg

/-- Explicit evaluation of `braidesIntegrandBiconjugate`: `f**(z) = 0` on `[-1, 1]` and `⊤`
outside `[-1, 1]`. -/
@[grind =]
theorem braidesIntegrandBiconjugate_eq (z : ℝ) :
    braidesIntegrandBiconjugate z = if z ∈ Set.Icc (-1 : ℝ) 1 then 0 else ⊤ := by
  by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
  · simp only [hz, ↓reduceIte]
    have habs : |z| ≤ 1 := abs_le.mpr hz
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ).flip fun y ↦ ?_
      rw [LinearMap.flip_apply, LinearMap.mul_apply', braidesIntegrandConjugate_eq,
        ← EReal.coe_sub, EReal.coe_nonpos]
      have hmul : z * y ≤ |z| * |y| := (le_abs_self (z * y)).trans_eq (abs_mul z y)
      have hle : |z| * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right habs (abs_nonneg y)
      linarith
    · simpa [braidesIntegrandBiconjugate_def, braidesIntegrandConjugate_eq] using
        TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ).flip braidesIntegrandConjugate 0 z
  · simp only [hz, ↓reduceIte]
    have hgt : 1 < |z| := lt_of_not_ge fun hle ↦ hz (abs_le.mp hle)
    by_contra hne
    obtain ⟨M, hM, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hne)
    let s : ℝ := if 0 ≤ z then 1 else -1
    let y : ℝ := ((max M 0 + 1) / (|z| - 1)) * s
    have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ).flip
      braidesIntegrandConjugate y z
    have hterm : (M : EReal) <
        (((LinearMap.mul ℝ ℝ).flip y z : ℝ) : EReal) - braidesIntegrandConjugate y := by
      rw [LinearMap.flip_apply, LinearMap.mul_apply', braidesIntegrandConjugate_eq,
        ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      have hs_abs : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
      have hzs : z * s = |z| := by
        simp only [s]
        split_ifs with hz0
        · rw [mul_one, abs_of_nonneg hz0]
        · rw [mul_neg_one, abs_of_neg (not_le.mp hz0)]
      have hy_abs : |y| = (max M 0 + 1) / (|z| - 1) := by
        rw [abs_mul, hs_abs, mul_one, abs_of_pos (div_pos (by positivity) (sub_pos.mpr hgt))]
      have hcalc : z * y - |y| = max M 0 + 1 := by
        rw [hy_abs]
        calc
          z * (((max M 0 + 1) / (|z| - 1)) * s) - (max M 0 + 1) / (|z| - 1) =
              ((max M 0 + 1) / (|z| - 1)) * (z * s - 1) := by ring
          _ = ((max M 0 + 1) / (|z| - 1)) * (|z| - 1) := by rw [hzs]
          _ = max M 0 + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')
      linarith [le_max_left M 0]
    exact hM.not_ge (hterm.trans_le hle).le

/-- `braidesIntegrandBiconjugate` is the greatest lower-semicontinuous convex-epigraph minorant of
`braidesIntegrand` (its lower-semicontinuous convex envelope). -/
theorem isGreatest_braidesIntegrandBiconjugate :
    IsGreatest
      {h : ℝ → EReal | LowerSemicontinuous h ∧
        Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
        ∀ z, h z ≤ (braidesIntegrand z : EReal)}
      braidesIntegrandBiconjugate := by
  refine ⟨⟨?_, ?_, fun z ↦ TauCeti.fenchelConjugate_flip_fenchelConjugate_le
      (LinearMap.mul ℝ ℝ) (fun w ↦ (braidesIntegrand w : EReal)) z⟩, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    induction c with
    | top =>
      have huniv : braidesIntegrandBiconjugate ⁻¹' Iic ⊤ = Set.univ := by ext z; simp
      exact huniv ▸ isClosed_univ
    | bot =>
      have hempty : braidesIntegrandBiconjugate ⁻¹' Iic ⊥ = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, braidesIntegrandBiconjugate_eq,
          Set.mem_empty_iff_false, iff_false]
        split_ifs <;> simp
      exact hempty ▸ isClosed_empty
    | coe r =>
      by_cases hr : 0 ≤ r
      · have heq : braidesIntegrandBiconjugate ⁻¹' Iic (r : EReal) = Set.Icc (-1 : ℝ) 1 := by
          ext z
          simp only [Set.mem_preimage, Set.mem_Iic, braidesIntegrandBiconjugate_eq]
          split_ifs with hz
          · simpa [hz] using EReal.coe_nonneg.mpr hr
          · simp [hz]
        exact heq ▸ isClosed_Icc
      · have hempty : braidesIntegrandBiconjugate ⁻¹' Iic (r : EReal) = ∅ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_Iic, braidesIntegrandBiconjugate_eq,
            Set.mem_empty_iff_false, iff_false]
          split_ifs
          · exact not_le_of_gt (EReal.coe_lt_coe_iff.mpr (not_le.mp hr))
          · exact not_le_of_gt (EReal.coe_lt_top r)
        exact hempty ▸ isClosed_empty
  · rintro ⟨z₁, r₁⟩ hp₁ ⟨z₂, r₂⟩ hp₂ a b ha hb hab
    dsimp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
    have hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1 := by
      by_contra hnot
      simp only [braidesIntegrandBiconjugate_eq, hnot, ↓reduceIte] at hp₁
      exact (EReal.coe_lt_top r₁).not_ge hp₁
    have hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1 := by
      by_contra hnot
      simp only [braidesIntegrandBiconjugate_eq, hnot, ↓reduceIte] at hp₂
      exact (EReal.coe_lt_top r₂).not_ge hp₂
    simp only [braidesIntegrandBiconjugate_eq, hz₁, ↓reduceIte, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hp₁
    simp only [braidesIntegrandBiconjugate_eq, hz₂, ↓reduceIte, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hp₂
    have hz_comb : a * z₁ + b * z₂ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [hz₁.1, hz₂.1], by nlinarith [hz₁.2, hz₂.2]⟩
    change braidesIntegrandBiconjugate (a * z₁ + b * z₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    simp only [braidesIntegrandBiconjugate_eq, hz_comb, ↓reduceIte, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    nlinarith
  · rintro h ⟨_, hconv, hle⟩ z
    rw [braidesIntegrandBiconjugate_eq]
    split_ifs with hz
    · have hm1 : ((-1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)} := by
        simpa [braidesIntegrand_neg_one] using hle (-1)
      have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)} := by
        simpa [braidesIntegrand_one] using hle 1
      have hcomb := hconv hm1 hp1 (a := (1 - z) / 2) (b := (1 + z) / 2)
        (by linarith [hz.2]) (by linarith [hz.1]) (by ring)
      dsimp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
      have hz_eq : (1 - z) / 2 * (-1) + (1 + z) / 2 * 1 = z := by ring
      have h0_eq : (1 - z) / 2 * (0 : ℝ) + (1 + z) / 2 * 0 = 0 := by ring
      rw [hz_eq, h0_eq, EReal.coe_zero] at hcomb
      exact hcomb
    · exact le_top

/-! ### Biconjugate double-integral functional `F_0` and essential oscillation bound -/

/-- The biconjugate double-integral lower bound `F_0(u) = ∫ f**(u(x) - u(y)) dx dy`. -/
def braidesLowerFunctional (u : Lp ℝ 1 unitLebesgue) : EReal :=
  doubleIntegral (fun z ↦ (braidesIntegrandBiconjugate z).toENNReal) u

/-- Definitional unfolding of `braidesLowerFunctional`. -/
theorem braidesLowerFunctional_def (u : Lp ℝ 1 unitLebesgue) :
    braidesLowerFunctional u =
      doubleIntegral (fun z ↦ (braidesIntegrandBiconjugate z).toENNReal) u := by rfl

/-- `F_0(u) = 0` when `essSupEReal u - essInfEReal u ≤ 1`, and `⊤` otherwise. -/
@[simp, grind =]
theorem braidesLowerFunctional_eq_ite (u : Lp ℝ 1 unitLebesgue) :
    braidesLowerFunctional u = if essSupEReal u - essInfEReal u ≤ 1 then 0 else ⊤ := by
  let g : ℝ → ℝ≥0∞ := fun z ↦ (braidesIntegrandBiconjugate z).toENNReal
  have hg_eq (z : ℝ) : g z = if z ∈ Set.Icc (-1 : ℝ) 1 then 0 else ⊤ := by
    simp only [g, braidesIntegrandBiconjugate_eq]
    split_ifs <;> simp
  by_cases hosc : essSupEReal u - essInfEReal u ≤ 1
  · simp only [hosc, ↓reduceIte, braidesLowerFunctional_def, doubleIntegral_eq_coe_lintegral]
    have hsub : ∀ᵐ p : ℝ × ℝ ∂(unitLebesgue.prod unitLebesgue), u p.1 - u p.2 ≤ 1 :=
      essSupEReal_sub_essInfEReal_le_iff_ae_sub_le.mp hosc
    have hsub_swap : ∀ᵐ p : ℝ × ℝ ∂(unitLebesgue.prod unitLebesgue), u p.2 - u p.1 ≤ 1 :=
      (Measure.measurePreserving_swap
        (μ := unitLebesgue) (ν := unitLebesgue)).quasiMeasurePreserving.ae hsub
    have hae_zero : ∀ᵐ p : ℝ × ℝ ∂(unitLebesgue.prod unitLebesgue), g (u p.1 - u p.2) = 0 := by
      filter_upwards [hsub, hsub_swap] with p hp1 hp2
      simp only [hg_eq, Set.mem_Icc, ite_eq_left_iff, not_and, not_le]
      intro hnot
      exact False.elim (not_lt_of_ge hp1 (hnot (by linarith)))
    rw [lintegral_congr_ae hae_zero, lintegral_zero, EReal.coe_ennreal_zero]
  · simp only [hosc, ↓reduceIte, braidesLowerFunctional_def, doubleIntegral_eq_coe_lintegral]
    by_contra hne
    have hlt_top : ∫⁻ p : ℝ × ℝ, g (u p.1 - u p.2) ∂(unitLebesgue.prod unitLebesgue) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      exact hne (by rw [htop, EReal.coe_ennreal_top])
    have hg_meas : Measurable g := by
      have hfun : g = fun z ↦ if z ∈ Set.Icc (-1 : ℝ) 1 then (0 : ℝ≥0∞) else ⊤ := funext hg_eq
      rw [hfun]
      exact Measurable.ite measurableSet_Icc measurable_const measurable_const
    have hu_aem : AEMeasurable (fun p : ℝ × ℝ ↦ u p.1 - u p.2)
        (unitLebesgue.prod unitLebesgue) :=
      ((Lp.aestronglyMeasurable u).aemeasurable.comp_fst).sub
        ((Lp.aestronglyMeasurable u).aemeasurable.comp_snd)
    have hae_lt : ∀ᵐ p : ℝ × ℝ ∂(unitLebesgue.prod unitLebesgue), g (u p.1 - u p.2) < ⊤ :=
      ae_lt_top' (hg_meas.comp_aemeasurable hu_aem) hlt_top.ne
    refine hosc (essSupEReal_sub_essInfEReal_le_iff_ae_sub_le.mpr ?_)
    filter_upwards [hae_lt] with p hp
    rw [hg_eq] at hp
    by_contra hnot
    simp only [Set.mem_Icc, hnot, and_false, ↓reduceIte] at hp
    exact lt_irrefl (⊤ : ℝ≥0∞) hp

/-- Pointwise lower bound `F_0 ≤ F`. -/
theorem braidesLowerFunctional_le_braidesEnergy (u : Lp ℝ 1 unitLebesgue) :
    braidesLowerFunctional u ≤ braidesEnergy u := by
  rw [braidesLowerFunctional_def, braidesEnergy_eq_doubleIntegral]
  refine doubleIntegral_mono (fun z ↦ ?_) u
  have hb : braidesIntegrandBiconjugate z ≤ (braidesIntegrand z : EReal) :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_le (LinearMap.mul ℝ ℝ)
      (fun w ↦ (braidesIntegrand w : EReal)) z
  simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hb

/-- `braidesLowerFunctional` is lower semicontinuous in the weak topology of `L¹(0, 1)`. -/
theorem lowerSemicontinuous_weakSpace_braidesLowerFunctional :
    LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ 1 unitLebesgue) ↦
      braidesLowerFunctional ((toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)).symm w)) := by
  let e := toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)
  let S : Set (Lp ℝ 1 unitLebesgue) := {u | essSupEReal u - essInfEReal u ≤ 1}
  have hS_conv : Convex ℝ S := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    obtain ⟨m₁, hm₁⟩ := essSupEReal_sub_essInfEReal_le_iff_ae_mem_Icc.mp hu₁
    obtain ⟨m₂, hm₂⟩ := essSupEReal_sub_essInfEReal_le_iff_ae_mem_Icc.mp hu₂
    refine essSupEReal_sub_essInfEReal_le_iff_ae_mem_Icc.mpr ⟨a * m₁ + b * m₂, ?_⟩
    filter_upwards [Lp.coeFn_add (a • u₁) (b • u₂), Lp.coeFn_smul a u₁,
      Lp.coeFn_smul b u₂, hm₁, hm₂] with x hadd hsm1 hsm2 hx1 hx2
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact ⟨by nlinarith [hx1.1, hx2.1], by nlinarith [hx1.2, hx2.2]⟩
  have hS_closed : IsClosed S := by
    refine isSeqClosed_iff_isClosed.mp fun v u hv hlim ↦ ?_
    obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hprod_lim : ∀ᵐ p : ℝ × ℝ ∂(unitLebesgue.prod unitLebesgue),
        Tendsto (fun k ↦ v (φ k) p.1 - v (φ k) p.2) atTop (𝓝 (u p.1 - u p.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hφ_ae,
        Measure.quasiMeasurePreserving_snd.ae hφ_ae] with p hp1 hp2
      exact hp1.sub hp2
    have hprod_le : ∀ᵐ p : ℝ × ℝ ∂(unitLebesgue.prod unitLebesgue),
        ∀ k, v (φ k) p.1 - v (φ k) p.2 ≤ 1 :=
      ae_all_iff.mpr fun k ↦ essSupEReal_sub_essInfEReal_le_iff_ae_sub_le.mp (hv (φ k))
    refine essSupEReal_sub_essInfEReal_le_iff_ae_sub_le.mpr ?_
    filter_upwards [hprod_lim, hprod_le] with p hlim_p hle_p
    exact le_of_tendsto hlim_p (Eventually.of_forall hle_p)
  have heS_closed : IsClosed (e '' S) := by
    rw [← hS_closed.closure_eq, hS_conv.toWeakSpace_closure ℝ]
    exact isClosed_closure
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  induction c with
  | top =>
    have huniv : (fun w ↦ braidesLowerFunctional (e.symm w)) ⁻¹' Iic ⊤ = Set.univ := by
      ext w; simp
    exact huniv ▸ isClosed_univ
  | bot =>
    have hempty : (fun w ↦ braidesLowerFunctional (e.symm w)) ⁻¹' Iic ⊥ = ∅ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, braidesLowerFunctional_eq_ite,
        Set.mem_empty_iff_false, iff_false]
      split_ifs <;> simp
    exact hempty ▸ isClosed_empty
  | coe r =>
    by_cases hr : 0 ≤ r
    · have hpre : (fun w ↦ braidesLowerFunctional (e.symm w)) ⁻¹' Iic (r : EReal) = e '' S := by
        ext w
        simp only [Set.mem_preimage, Set.mem_Iic, braidesLowerFunctional_eq_ite, Set.mem_image,
          Set.mem_ofPred_eq, S]
        constructor
        · intro hw
          refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hw
          exact (EReal.coe_lt_top r).not_ge hw
        · rintro ⟨u, hu, rfl⟩
          simpa [e, hu] using EReal.coe_nonneg.mpr hr
      exact hpre ▸ heS_closed
    · have hempty : (fun w ↦ braidesLowerFunctional (e.symm w)) ⁻¹' Iic (r : EReal) = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_Iic, braidesLowerFunctional_eq_ite,
          Set.mem_empty_iff_false, iff_false]
        split_ifs
        · exact not_le_of_gt (EReal.coe_lt_coe_iff.mpr (not_le.mp hr))
        · exact not_le_of_gt (EReal.coe_lt_top r)
      exact hempty ▸ isClosed_empty

/-- `F_0 ≤ \overline{F}` on `L¹(0, 1)`. -/
theorem braidesLowerFunctional_le_weakLscEnvelope (u : Lp ℝ 1 unitLebesgue) :
    braidesLowerFunctional u ≤ weakLscEnvelope braidesEnergy u :=
  le_weakLscEnvelope_of_lowerSemicontinuous lowerSemicontinuous_weakSpace_braidesLowerFunctional
    braidesLowerFunctional_le_braidesEnergy u

/-- Finite weak-$L^1$ relaxed energy forces `essSupEReal u - essInfEReal u ≤ 1`. -/
theorem essSupEReal_sub_essInfEReal_le_of_weakLscEnvelope_lt_top {u : Lp ℝ 1 unitLebesgue}
    (hu : weakLscEnvelope braidesEnergy u < ⊤) :
    essSupEReal u - essInfEReal u ≤ 1 := by
  have hlt : braidesLowerFunctional u < ⊤ :=
    (braidesLowerFunctional_le_weakLscEnvelope u).trans_lt hu
  rw [braidesLowerFunctional_eq_ite] at hlt
  by_contra hnot
  simp only [hnot, ↓reduceIte, lt_self_iff_false] at hlt

/-- Any `u ∈ L¹(0, 1)` with finite essential oscillation bound `essSupEReal u - essInfEReal u ≤ r`
belongs to `L^∞(0, 1)`. -/
theorem memLp_top_of_essOsc_le {u : Lp ℝ 1 unitLebesgue} {r : ℝ}
    (hu : essSupEReal u - essInfEReal u ≤ (r : EReal)) :
    MemLp u ∞ unitLebesgue := by
  obtain ⟨a, ha⟩ := essSupEReal_sub_essInfEReal_le_iff_ae_mem_Icc.mp hu
  refine MemLp.of_bound (Lp.aestronglyMeasurable u) (max |a| |a + r|) (ha.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_of_abs_le (le_max_left _ _)).trans hx.1,
    hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Finite weak-$L^1$ relaxed energy forces `u ∈ L^∞(0, 1)` (`MemLp u ∞ unitLebesgue`). -/
theorem memLp_top_of_weakLscEnvelope_lt_top {u : Lp ℝ 1 unitLebesgue}
    (hu : weakLscEnvelope braidesEnergy u < ⊤) :
    MemLp u ∞ unitLebesgue := by
  refine memLp_top_of_essOsc_le (r := 1) ?_
  rw [EReal.coe_one]
  exact essSupEReal_sub_essInfEReal_le_of_weakLscEnvelope_lt_top hu

end Papers.arxiv_2212_11200

end

end

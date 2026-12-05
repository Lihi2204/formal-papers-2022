module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02128.LagrangianDuality
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Fenchel Conjugate Bridges, Dual Feasibility, and Dual Attainment (`Lemma 6`)

Bridges to canonical `TauCeti.fenchelConjugate`, $p$-almost-everywhere dual feasible domains and
weak duality, conjugate measurability, decomposable supremum–integral interchange, equality-
constrained Slater minimax, and optimal dual multiplier attainment for regularized
$\varphi$-divergence maximization (`exists_optimal_lemma6_dual_nonneg`) from Section 3 and
Appendix B of *Distributionally Robust Bayesian Optimization with $\varphi$-divergences*
(`arXiv:2203.02128v1`), proved under standard Lean axioms. Strong duality theorems for Lemma 6
and Theorem 1, finite-context counterexamples, and continuous-context non-vacuity live in
`StrongDualityDRBO.lean`.

## Main declarations

* **Canonical `TauCeti.fenchelConjugate` bridges**: `phiExtendedReal`, `phiExtendedNonneg`,
  `fenchelConjEReal_eq_tauCeti`, `fenchelConjNonnegEReal_eq_tauCeti`.
* **Dual feasible domains and $p$-a.e. weak duality**: `lemma6DualFeasible`, `drboDualFeasible`,
  `signedLemma6DualFeasible`, `signedDrboDualFeasible`, `lemma6_weak_duality_nonneg_ae`,
  `lemma6_weak_duality_signed_ae`, `theorem1_weak_duality_nonneg_ae`,
  `theorem1_weak_duality_signed_ae`, `fDivSubgrad_spec_nonneg`,
  `bddAbove_nonnegConj_of_le_subgrad`, `fenchelConjNonnegReal_bounds_of_le_subgrad`,
  `bddAbove_nonnegConj_mono`, `monotoneOn_fenchelConjNonnegReal`,
  `convexOn_fenchelConjNonnegReal`, `measurable_fenchelConjNonnegReal`, `convexOn_fenchelConjReal`,
  `measurable_fenchelConjReal`, `lemma6DualFeasible_nonempty`, `drboDualFeasible_nonempty`.
* **Optimal dual attainment**: `exists_optimal_lemma6_dual_nonneg`.

## Source correspondence

* Section 3 (`content/theory.tex:18-27`): `drboDualFeasible`, `theorem1_weak_duality_nonneg_ae`.
* Appendix B (`content/appendix_August.tex:70-102`): `lemma6DualFeasible`,
  `exists_optimal_lemma6_dual_nonneg`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2203_02128

/-! ### 1. Bridges to canonical `TauCeti.fenchelConjugate` -/

section TauCetiBridges

/-- Extended-real lift `x ↦ (φ x : EReal)` on all of `ℝ`. -/
def phiExtendedReal (φ : ℝ → ℝ) (x : ℝ) : EReal := (φ x : EReal)

theorem phiExtendedReal_def (φ : ℝ → ℝ) :
    phiExtendedReal φ = fun x : ℝ ↦ (φ x : EReal) := by rfl

@[simp, grind =]
theorem phiExtendedReal_apply (φ : ℝ → ℝ) (x : ℝ) :
    phiExtendedReal φ x = (φ x : EReal) := by rfl

/-- Extended-real lift of `φ` restricted to `[0, ∞)`, equal to `⊤` on `(-∞, 0)`. -/
def phiExtendedNonneg (φ : ℝ → ℝ) (x : ℝ) : EReal :=
  if 0 ≤ x then (φ x : EReal) else ⊤

theorem phiExtendedNonneg_def (φ : ℝ → ℝ) :
    phiExtendedNonneg φ = fun x : ℝ ↦ if 0 ≤ x then (φ x : EReal) else ⊤ := by rfl

@[simp, grind =]
theorem phiExtendedNonneg_apply (φ : ℝ → ℝ) (x : ℝ) :
    phiExtendedNonneg φ x = if 0 ≤ x then (φ x : EReal) else ⊤ := by rfl

/-- Exact bridge between `fenchelConjEReal` and `TauCeti.fenchelConjugate` under scalar
multiplication pairing `LinearMap.mul ℝ ℝ`. -/
theorem fenchelConjEReal_eq_tauCeti (φ : ℝ → ℝ) (y : ℝ) :
    fenchelConjEReal φ y = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (phiExtendedReal φ) y := by
  rw [fenchelConjEReal_def, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  simp [phiExtendedReal_apply, EReal.coe_sub]

/-- Exact bridge between `fenchelConjNonnegEReal` and `TauCeti.fenchelConjugate` applied to the
indicator-extended generator `phiExtendedNonneg φ`. -/
theorem fenchelConjNonnegEReal_eq_tauCeti (φ : ℝ → ℝ) (y : ℝ) :
    fenchelConjNonnegEReal φ y =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (phiExtendedNonneg φ) y := by
  rw [fenchelConjNonnegEReal_def, TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ le_iSup_of_le x.1 ?_
    have hx : 0 ≤ x.1 := x.2
    simp [phiExtendedNonneg_apply, hx, EReal.coe_sub]
  · refine iSup_le fun x ↦ ?_
    rcases le_or_gt 0 x with hx | hx
    · refine le_iSup_of_le ⟨x, hx⟩ ?_
      simp [phiExtendedNonneg_apply, hx, EReal.coe_sub]
    · simp [phiExtendedNonneg_apply, not_le_of_gt hx]

end TauCetiBridges

/-! ### 2. Dual feasible domains, conjugate measurability, and $p$-a.e. weak duality -/

section DualFeasibleAndWeakDuality

/-- Dual feasible multipliers `b ∈ ℝ` for regularized $\varphi$-divergence maximization at scale
`lam`: for $p$-a.e. `c`, `(b + h c) / lam` lies in the effective domain of `fenchelConjNonnegReal`
and the resulting conjugate composition is $p$-integrable. -/
def lemma6DualFeasible {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (h : C → ℝ) (lam : ℝ) : Set ℝ :=
  {b : ℝ | (∀ᵐ c ∂p, BddAbove ((fun x : ℝ ↦ x * ((b + h c) / lam) - φ x) '' Set.Ici 0)) ∧
    Integrable (fun c ↦ fenchelConjNonnegReal φ ((b + h c) / lam)) p}

theorem lemma6DualFeasible_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (h : C → ℝ) (lam : ℝ) :
    lemma6DualFeasible φ p h lam =
      {b : ℝ | (∀ᵐ c ∂p, BddAbove ((fun x : ℝ ↦ x * ((b + h c) / lam) - φ x) '' Set.Ici 0)) ∧
        Integrable (fun c ↦ fenchelConjNonnegReal φ ((b + h c) / lam)) p} := by rfl

@[simp]
theorem mem_lemma6DualFeasible_iff {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (h : C → ℝ) (lam b : ℝ) :
    b ∈ lemma6DualFeasible φ p h lam ↔
      (∀ᵐ c ∂p, BddAbove ((fun x : ℝ ↦ x * ((b + h c) / lam) - φ x) '' Set.Ici 0)) ∧
        Integrable (fun c ↦ fenchelConjNonnegReal φ ((b + h c) / lam)) p := Iff.rfl

/-- Dual feasible pairs `(lam, b) ∈ ℝ × ℝ` for the $\varphi$-divergence DRBO inner dual objective:
`0 < lam`, $p$-a.e. effective-domain membership of `(b - g c) / lam`, and $p$-integrability. -/
def drboDualFeasible {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (g : C → ℝ) : Set (ℝ × ℝ) :=
  {lb : ℝ × ℝ | 0 < lb.1 ∧
    (∀ᵐ c ∂p, BddAbove ((fun x : ℝ ↦ x * ((lb.2 - g c) / lb.1) - φ x) '' Set.Ici 0)) ∧
    Integrable (fun c ↦ fenchelConjNonnegReal φ ((lb.2 - g c) / lb.1)) p}

theorem drboDualFeasible_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (g : C → ℝ) :
    drboDualFeasible φ p g =
      {lb : ℝ × ℝ | 0 < lb.1 ∧
        (∀ᵐ c ∂p, BddAbove ((fun x : ℝ ↦ x * ((lb.2 - g c) / lb.1) - φ x) '' Set.Ici 0)) ∧
        Integrable (fun c ↦ fenchelConjNonnegReal φ ((lb.2 - g c) / lb.1)) p} := by rfl

@[simp]
theorem mem_drboDualFeasible_iff {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (g : C → ℝ) (lb : ℝ × ℝ) :
    lb ∈ drboDualFeasible φ p g ↔
      0 < lb.1 ∧
        (∀ᵐ c ∂p, BddAbove ((fun x : ℝ ↦ x * ((lb.2 - g c) / lb.1) - φ x) '' Set.Ici 0)) ∧
        Integrable (fun c ↦ fenchelConjNonnegReal φ ((lb.2 - g c) / lb.1)) p := Iff.rfl

theorem mem_drboDualFeasible_iff_lemma6DualFeasible {C : Type*} [MeasurableSpace C]
    (φ : ℝ → ℝ) (p : Measure C) (g : C → ℝ) (lam b : ℝ) :
    (lam, b) ∈ drboDualFeasible φ p g ↔
      0 < lam ∧ b ∈ lemma6DualFeasible φ p (fun c ↦ -g c) lam := by
  simp only [mem_drboDualFeasible_iff, mem_lemma6DualFeasible_iff, sub_eq_add_neg]

/-- Signed-density dual feasible multipliers `b ∈ ℝ` using the unrestricted conjugate
`fenchelConjReal`. -/
def signedLemma6DualFeasible {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (h : C → ℝ) (lam : ℝ) : Set ℝ :=
  {b : ℝ | (∀ᵐ c ∂p, BddAbove (Set.range fun x : ℝ ↦ x * ((b + h c) / lam) - φ x)) ∧
    Integrable (fun c ↦ fenchelConjReal φ ((b + h c) / lam)) p}

theorem signedLemma6DualFeasible_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (h : C → ℝ) (lam : ℝ) :
    signedLemma6DualFeasible φ p h lam =
      {b : ℝ | (∀ᵐ c ∂p, BddAbove (Set.range fun x : ℝ ↦ x * ((b + h c) / lam) - φ x)) ∧
        Integrable (fun c ↦ fenchelConjReal φ ((b + h c) / lam)) p} := by rfl

@[simp]
theorem mem_signedLemma6DualFeasible_iff {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ)
    (p : Measure C) (h : C → ℝ) (lam b : ℝ) :
    b ∈ signedLemma6DualFeasible φ p h lam ↔
      (∀ᵐ c ∂p, BddAbove (Set.range fun x : ℝ ↦ x * ((b + h c) / lam) - φ x)) ∧
        Integrable (fun c ↦ fenchelConjReal φ ((b + h c) / lam)) p := Iff.rfl

/-- Signed-density dual feasible pairs `(lam, b) ∈ ℝ × ℝ` using `fenchelConjReal`. -/
def signedDrboDualFeasible {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (g : C → ℝ) : Set (ℝ × ℝ) :=
  {lb : ℝ × ℝ | 0 < lb.1 ∧
    (∀ᵐ c ∂p, BddAbove (Set.range fun x : ℝ ↦ x * ((lb.2 - g c) / lb.1) - φ x)) ∧
    Integrable (fun c ↦ fenchelConjReal φ ((lb.2 - g c) / lb.1)) p}

theorem signedDrboDualFeasible_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (g : C → ℝ) :
    signedDrboDualFeasible φ p g =
      {lb : ℝ × ℝ | 0 < lb.1 ∧
        (∀ᵐ c ∂p, BddAbove (Set.range fun x : ℝ ↦ x * ((lb.2 - g c) / lb.1) - φ x)) ∧
        Integrable (fun c ↦ fenchelConjReal φ ((lb.2 - g c) / lb.1)) p} := by rfl

@[simp]
theorem mem_signedDrboDualFeasible_iff {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ)
    (p : Measure C) (g : C → ℝ) (lb : ℝ × ℝ) :
    lb ∈ signedDrboDualFeasible φ p g ↔
      0 < lb.1 ∧
        (∀ᵐ c ∂p, BddAbove (Set.range fun x : ℝ ↦ x * ((lb.2 - g c) / lb.1) - φ x)) ∧
        Integrable (fun c ↦ fenchelConjReal φ ((lb.2 - g c) / lb.1)) p := Iff.rfl

private lemma weak_duality_ae_aux {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {h r conj : C → ℝ} {lam b : ℝ} (hlam : 0 < lam)
    (hr_int : Integrable r p) (hr_sum : ∫ c, r c ∂p = 1)
    (hφ_int : Integrable (fun c ↦ φ (r c)) p) (hrh_int : Integrable (fun c ↦ r c * h c) p)
    (hconj_int : Integrable conj p)
    (hfy : ∀ᵐ c ∂p, r c * ((b + h c) / lam) - φ (r c) ≤ conj c) :
    ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r ≤ lam * ∫ c, conj c ∂p - b := by
  have hpt : ∀ᵐ c ∂p, r c * (b + h c) - lam * φ (r c) ≤ lam * conj c := by
    filter_upwards [hfy] with c hc
    have hmul := mul_le_mul_of_nonneg_left hc hlam.le
    have hdiv : lam * (r c * ((b + h c) / lam) - φ (r c)) = r c * (b + h c) - lam * φ (r c) := by
      field_simp [hlam.ne']
    linarith
  have hint_rbh : Integrable (fun c ↦ r c * (b + h c)) p :=
    ((hr_int.mul_const b).add hrh_int).congr
      (Filter.Eventually.of_forall fun c ↦ by simp only [Pi.add_apply]; ring)
  have hint_l : Integrable (fun c ↦ r c * (b + h c) - lam * φ (r c)) p :=
    hint_rbh.sub (hφ_int.const_mul lam)
  have hint_mono := integral_mono_ae hint_l (hconj_int.const_mul lam) hpt
  rw [integral_sub hint_rbh (hφ_int.const_mul lam),
    integral_congr_ae (Filter.Eventually.of_forall fun c ↦
      show r c * (b + h c) = r c * b + r c * h c by ring),
    integral_add (hr_int.mul_const b) hrh_int, integral_mul_const, hr_sum, one_mul,
    integral_const_mul, integral_const_mul] at hint_mono
  rw [signedPhiDiv_def]
  linarith

/-- $p$-almost-everywhere weak duality for regularized $\varphi$-divergence maximization over
nonnegative unit-mass densities. -/
theorem lemma6_weak_duality_nonneg_ae {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {h r : C → ℝ} {lam b : ℝ} (hlam : 0 < lam)
    (hr_nn : ∀ᵐ c ∂p, 0 ≤ r c) (hr_int : Integrable r p) (hr_sum : ∫ c, r c ∂p = 1)
    (hφ_int : Integrable (fun c ↦ φ (r c)) p) (hrh_int : Integrable (fun c ↦ r c * h c) p)
    (hb : b ∈ lemma6DualFeasible φ p h lam) :
    ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r ≤
      lam * ∫ c, fenchelConjNonnegReal φ ((b + h c) / lam) ∂p - b := by
  rw [mem_lemma6DualFeasible_iff] at hb
  refine weak_duality_ae_aux hlam hr_int hr_sum hφ_int hrh_int hb.2 ?_
  filter_upwards [hr_nn, hb.1] with c hc_nn hc_bdd
  exact mul_sub_le_fenchelConjNonnegReal hc_bdd hc_nn

/-- $p$-almost-everywhere weak duality for signed unit-mass densities. -/
theorem lemma6_weak_duality_signed_ae {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {h r : C → ℝ} {lam b : ℝ} (hlam : 0 < lam)
    (hr_int : Integrable r p) (hr_sum : ∫ c, r c ∂p = 1)
    (hφ_int : Integrable (fun c ↦ φ (r c)) p) (hrh_int : Integrable (fun c ↦ r c * h c) p)
    (hb : b ∈ signedLemma6DualFeasible φ p h lam) :
    ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r ≤
      lam * ∫ c, fenchelConjReal φ ((b + h c) / lam) ∂p - b := by
  rw [mem_signedLemma6DualFeasible_iff] at hb
  refine weak_duality_ae_aux hlam hr_int hr_sum hφ_int hrh_int hb.2 ?_
  filter_upwards [hb.1] with c hc_bdd
  exact mul_sub_le_fenchelConjReal hc_bdd (r c)

/-- $p$-almost-everywhere weak duality for the $\varphi$-divergence DRBO inner problem on
`nonnegPhiDroBall`. -/
theorem theorem1_weak_duality_nonneg_ae {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {ε lam b : ℝ} {g r : C → ℝ}
    (hr : r ∈ nonnegPhiDroBall φ p ε) (hrg_int : Integrable (fun c ↦ r c * g c) p)
    (hlb : (lam, b) ∈ drboDualFeasible φ p g) :
    drboDualTerm φ p ε g lam b ≤ ∫ c, r c * g c ∂p := by
  rw [mem_drboDualFeasible_iff_lemma6DualFeasible] at hlb
  rw [mem_nonnegPhiDroBall_iff, mem_signedPhiDroBall_iff] at hr
  have hneg := lemma6_weak_duality_nonneg_ae hlb.1 (Filter.Eventually.of_forall hr.1) hr.2.1
    hr.2.2.2.1 hr.2.2.1
    (hrg_int.neg.congr (Filter.Eventually.of_forall fun c ↦ by simp only [Pi.neg_apply]; ring))
    hlb.2
  have h_eq : ∫ c, r c * (-g c) ∂p = -(∫ c, r c * g c ∂p) := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun c ↦ by ring)
  simp_rw [← sub_eq_add_neg] at hneg
  rw [h_eq] at hneg
  have heps : lam * signedPhiDiv φ p r ≤ lam * ε := mul_le_mul_of_nonneg_left hr.2.2.2.2 hlb.1.le
  rw [drboDualTerm_def]
  linarith

/-- $p$-almost-everywhere weak duality for the signed-density DRBO inner problem on
`signedPhiDroBall`. -/
theorem theorem1_weak_duality_signed_ae {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {ε lam b : ℝ} {g r : C → ℝ}
    (hr : r ∈ signedPhiDroBall φ p ε) (hrg_int : Integrable (fun c ↦ r c * g c) p)
    (hlb : (lam, b) ∈ signedDrboDualFeasible φ p g) :
    b - lam * ε - lam * ∫ c, fenchelConjReal φ ((b - g c) / lam) ∂p ≤ ∫ c, r c * g c ∂p := by
  rw [mem_signedDrboDualFeasible_iff] at hlb
  rw [mem_signedPhiDroBall_iff] at hr
  have hb_neg : b ∈ signedLemma6DualFeasible φ p (fun c ↦ -g c) lam := by
    simpa only [mem_signedLemma6DualFeasible_iff, ← sub_eq_add_neg] using hlb.2
  have hneg := lemma6_weak_duality_signed_ae hlb.1 hr.1 hr.2.2.1 hr.2.1
    (hrg_int.neg.congr (Filter.Eventually.of_forall fun c ↦ by simp only [Pi.neg_apply]; ring))
    hb_neg
  have h_eq : ∫ c, r c * (-g c) ∂p = -(∫ c, r c * g c ∂p) := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun c ↦ by ring)
  simp_rw [← sub_eq_add_neg] at hneg
  rw [h_eq] at hneg
  have heps : lam * signedPhiDiv φ p r ≤ lam * ε := mul_le_mul_of_nonneg_left hr.2.2.2 hlb.1.le
  linarith

/-- Subgradient inequality `fDivSubgrad φ * (t - 1) ≤ φ t` extended to all `t ≥ 0` for
`ConvexOn ℝ (Set.Ici 0) φ` with `φ 1 = 0`. -/
theorem fDivSubgrad_spec_nonneg {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    {t : ℝ} (ht : 0 ≤ t) : fDivSubgrad φ * (t - 1) ≤ φ t := by
  have hcvx_ioi : ConvexOn ℝ (Set.Ioi 0) φ := hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hhalf : φ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ 1 := by
      simpa [smul_eq_mul, show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1 = 1 / 2 by norm_num] using
        hcvx.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hs := fDivSubgrad_spec hcvx_ioi h1 (t := 1 / 2) (by norm_num)
    rw [h1, mul_zero, add_zero] at hhalf
    linarith
  · exact fDivSubgrad_spec hcvx_ioi h1 hpos

/-- Every `y ≤ fDivSubgrad φ` belongs to the effective domain of `fenchelConjNonnegReal φ`. -/
theorem bddAbove_nonnegConj_of_le_subgrad {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ)
    (h1 : φ 1 = 0) {y : ℝ} (hy : y ≤ fDivSubgrad φ) :
    BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ici 0) := by
  refine ⟨fDivSubgrad φ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hsub := fDivSubgrad_spec_nonneg hcvx h1 hx0
  have hmul : x * y ≤ x * fDivSubgrad φ := mul_le_mul_of_nonneg_left hy hx0
  linarith

/-- Two-sided bounds `y ≤ fenchelConjNonnegReal φ y ≤ fDivSubgrad φ` for `y ≤ fDivSubgrad φ`. -/
theorem fenchelConjNonnegReal_bounds_of_le_subgrad {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ)
    (h1 : φ 1 = 0) {y : ℝ} (hy : y ≤ fDivSubgrad φ) :
    y ≤ fenchelConjNonnegReal φ y ∧ fenchelConjNonnegReal φ y ≤ fDivSubgrad φ := by
  have hbdd := bddAbove_nonnegConj_of_le_subgrad hcvx h1 hy
  refine ⟨le_fenchelConjNonnegReal_of_one h1 hbdd, ?_⟩
  rw [fenchelConjNonnegReal_def]
  refine csSup_le ⟨1 * y - φ 1, 1, zero_le_one, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hsub := fDivSubgrad_spec_nonneg hcvx h1 hx0
  have hmul : x * y ≤ x * fDivSubgrad φ := mul_le_mul_of_nonneg_left hy hx0
  linarith

/-- Downward closure of the effective domain of `fenchelConjNonnegReal φ`. -/
theorem bddAbove_nonnegConj_mono {φ : ℝ → ℝ} {y₁ y₂ : ℝ} (hle : y₁ ≤ y₂)
    (hbdd : BddAbove ((fun x : ℝ ↦ x * y₂ - φ x) '' Set.Ici 0)) :
    BddAbove ((fun x : ℝ ↦ x * y₁ - φ x) '' Set.Ici 0) := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hmul : x * y₁ ≤ x * y₂ := mul_le_mul_of_nonneg_left hle (mem_Ici.mp hx)
  have h2 : x * y₂ - φ x ≤ B := hB ⟨x, hx, rfl⟩
  linarith

/-- `fenchelConjNonnegReal φ` is monotone on its effective domain. -/
theorem monotoneOn_fenchelConjNonnegReal (φ : ℝ → ℝ) :
    MonotoneOn (fenchelConjNonnegReal φ)
      {y : ℝ | BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ici 0)} := by
  intro y₁ hy₁ y₂ hy₂ hle
  rw [fenchelConjNonnegReal_def]
  refine csSup_le ⟨0 * y₁ - φ 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hmul : x * y₁ ≤ x * y₂ := mul_le_mul_of_nonneg_left hle (mem_Ici.mp hx)
  have h2 := mul_sub_le_fenchelConjNonnegReal hy₂ (mem_Ici.mp hx)
  linarith

/-- `fenchelConjNonnegReal φ` is convex on its effective domain. -/
theorem convexOn_fenchelConjNonnegReal (φ : ℝ → ℝ) :
    ConvexOn ℝ {y : ℝ | BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ici 0)}
      (fenchelConjNonnegReal φ) := by
  refine ⟨?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hmax : a * y₁ + b * y₂ ≤ max y₁ y₂ := by
      calc a * y₁ + b * y₂ ≤ a * max y₁ y₂ + b * max y₁ y₂ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = (a + b) * max y₁ y₂ := by ring
        _ = max y₁ y₂ := by rw [hab, one_mul]
    rcases max_choice y₁ y₂ with hm | hm <;> rw [hm] at hmax
    · exact bddAbove_nonnegConj_mono hmax hy₁
    · exact bddAbove_nonnegConj_mono hmax hy₂
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [smul_eq_mul]
    rw [fenchelConjNonnegReal_def]
    refine csSup_le ⟨0 * (a * y₁ + b * y₂) - φ 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := mul_sub_le_fenchelConjNonnegReal hy₁ (mem_Ici.mp hx)
    have h2 := mul_sub_le_fenchelConjNonnegReal hy₂ (mem_Ici.mp hx)
    have hid : x * (a * y₁ + b * y₂) - φ x =
        a * (x * y₁ - φ x) + b * (x * y₂ - φ x) := by
      calc x * (a * y₁ + b * y₂) - φ x
          = x * (a * y₁ + b * y₂) - (a + b) * φ x := by rw [hab, one_mul]
        _ = a * (x * y₁ - φ x) + b * (x * y₂ - φ x) := by ring
    dsimp only
    rw [hid]
    nlinarith

private lemma measurableSet_of_isLowerSet {S : Set ℝ} (hS : IsLowerSet S) : MeasurableSet S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact MeasurableSet.empty
  · by_cases hbdd : BddAbove S
    · let s := sSup S
      by_cases hs : s ∈ S
      · have heq : S = Set.Iic s := Set.Subset.antisymm (fun x hx ↦ le_csSup hbdd hx)
          (fun x hx ↦ hS hx hs)
        rw [heq]
        exact measurableSet_Iic
      · have heq : S = Set.Iio s := by
          ext x
          simp only [mem_Iio]
          refine ⟨fun hx ↦ lt_of_le_of_ne (le_csSup hbdd hx) (fun h ↦ hs (h ▸ hx)), fun hlt ↦ ?_⟩
          obtain ⟨y, hyS, hxy⟩ := (lt_csSup_iff hbdd hne).mp hlt
          exact hS hxy.le hyS
        rw [heq]
        exact measurableSet_Iio
    · have heq : S = Set.univ := by
        ext x
        simp only [mem_univ, iff_true]
        by_contra hx
        apply hbdd
        refine ⟨x, fun y hy ↦ ?_⟩
        by_contra hnot
        exact hx (hS (not_le.mp hnot).le hy)
      rw [heq]
      exact MeasurableSet.univ

/-- `fenchelConjNonnegReal φ` is Borel measurable on `ℝ` for every `φ : ℝ → ℝ`. -/
theorem measurable_fenchelConjNonnegReal (φ : ℝ → ℝ) :
    Measurable (fenchelConjNonnegReal φ) := by
  let D : Set ℝ := {y : ℝ | BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ici 0)}
  have hD_low : IsLowerSet D := fun y₂ y₁ hle hy₂ ↦ bddAbove_nonnegConj_mono hle hy₂
  have hD_meas : MeasurableSet D := measurableSet_of_isLowerSet hD_low
  refine measurable_of_Iio fun r ↦ ?_
  let S_r : Set ℝ := {y : ℝ | y ∈ D ∧ fenchelConjNonnegReal φ y < r}
  have hSr_low : IsLowerSet S_r := by
    intro y₂ y₁ hle ⟨hy₂D, hy₂lt⟩
    have hy₁D : y₁ ∈ D := hD_low hle hy₂D
    exact ⟨hy₁D, (monotoneOn_fenchelConjNonnegReal φ hy₁D hy₂D hle).trans_lt hy₂lt⟩
  have hpre : fenchelConjNonnegReal φ ⁻¹' Set.Iio r =
      S_r ∪ (Dᶜ ∩ {y : ℝ | (0 : ℝ) < r}) := by
    ext y
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, S_r,
      mem_ofPred_eq]
    by_cases hy : y ∈ D
    · simp [hy]
    · have h0 : fenchelConjNonnegReal φ y = 0 := by
        rw [fenchelConjNonnegReal_def]
        exact Real.sSup_of_not_bddAbove hy
      simp [hy, h0]
  rw [hpre]
  exact (measurableSet_of_isLowerSet hSr_low).union
    (hD_meas.compl.inter (by by_cases hr : (0 : ℝ) < r <;> simp [hr]))

/-- `fenchelConjReal φ` is convex on its effective domain, and that effective domain is convex. -/
theorem convexOn_fenchelConjReal (φ : ℝ → ℝ) :
    ConvexOn ℝ {y : ℝ | BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)} (fenchelConjReal φ) := by
  refine ⟨?_, ?_⟩
  · intro y₁ ⟨B₁, hB₁⟩ y₂ ⟨B₂, hB₂⟩ a b ha hb hab
    refine ⟨a * B₁ + b * B₂, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 : x * y₁ - φ x ≤ B₁ := hB₁ ⟨x, rfl⟩
    have h2 : x * y₂ - φ x ≤ B₂ := hB₂ ⟨x, rfl⟩
    have hid : x * (a * y₁ + b * y₂) - φ x =
        a * (x * y₁ - φ x) + b * (x * y₂ - φ x) := by
      calc x * (a * y₁ + b * y₂) - φ x
          = x * (a * y₁ + b * y₂) - (a + b) * φ x := by rw [hab, one_mul]
        _ = a * (x * y₁ - φ x) + b * (x * y₂ - φ x) := by ring
    simp only [smul_eq_mul]
    rw [hid]
    nlinarith
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [smul_eq_mul]
    rw [fenchelConjReal_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    have h1 := mul_sub_le_fenchelConjReal hy₁ x
    have h2 := mul_sub_le_fenchelConjReal hy₂ x
    have hid : x * (a * y₁ + b * y₂) - φ x =
        a * (x * y₁ - φ x) + b * (x * y₂ - φ x) := by
      calc x * (a * y₁ + b * y₂) - φ x
          = x * (a * y₁ + b * y₂) - (a + b) * φ x := by rw [hab, one_mul]
        _ = a * (x * y₁ - φ x) + b * (x * y₂ - φ x) := by ring
    dsimp only
    rw [hid]
    nlinarith

private lemma countable_diff_interior_of_convex {D : Set ℝ} (hD : Convex ℝ D) :
    (D \ interior D).Countable := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine Set.Countable.mono ?_ ((Set.countable_singleton (sInf D)).union
      (Set.countable_singleton (sSup D)))
    rintro x ⟨hxD, hx_nint⟩
    by_contra hne_end
    simp only [mem_union, mem_singleton_iff, not_or] at hne_end
    have hex_lo : ∃ a ∈ D, a < x := by
      by_cases hlo : BddBelow D
      · have hlt : sInf D < x := lt_of_le_of_ne (csInf_le hlo hxD) (Ne.symm hne_end.1)
        exact (csInf_lt_iff hlo hne).mp hlt
      · by_contra hall
        push Not at hall
        exact hlo ⟨x, hall⟩
    have hex_hi : ∃ b ∈ D, x < b := by
      by_cases hhi : BddAbove D
      · have hlt : x < sSup D := lt_of_le_of_ne (le_csSup hhi hxD) hne_end.2
        exact (lt_csSup_iff hhi hne).mp hlt
      · by_contra hall
        push Not at hall
        exact hhi ⟨x, hall⟩
    obtain ⟨a, haD, hax⟩ := hex_lo
    obtain ⟨b, hbD, hxb⟩ := hex_hi
    have hsub : Set.Ioo a b ⊆ D := fun z hz ↦ hD.ordConnected.out haD hbD ⟨hz.1.le, hz.2.le⟩
    exact hx_nint (mem_interior.mpr ⟨Set.Ioo a b, hsub, isOpen_Ioo, ⟨hax, hxb⟩⟩)

/-- `fenchelConjReal φ` is Borel measurable on `ℝ` for every `φ : ℝ → ℝ`. -/
theorem measurable_fenchelConjReal (φ : ℝ → ℝ) :
    Measurable (fenchelConjReal φ) := by
  let D : Set ℝ := {y : ℝ | BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)}
  have hcvx := convexOn_fenchelConjReal φ
  have hcont_int : ContinuousOn (fenchelConjReal φ) (interior D) := hcvx.continuousOn_interior
  have hbd_cnt : (D \ interior D).Countable := countable_diff_interior_of_convex hcvx.1
  have hD_meas : MeasurableSet D := by
    have heq : D = interior D ∪ (D \ interior D) :=
      (Set.union_sdiff_cancel interior_subset).symm
    rw [heq]
    exact isOpen_interior.measurableSet.union hbd_cnt.measurableSet
  refine measurable_of_Iio fun r ↦ ?_
  have h1 : MeasurableSet (interior D ∩ fenchelConjReal φ ⁻¹' Set.Iio r) := by
    obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hcont_int (Set.Iio r) isOpen_Iio
    rw [Set.inter_comm, hU_eq]
    exact hU_open.measurableSet.inter isOpen_interior.measurableSet
  have h2 : MeasurableSet ((D \ interior D) ∩ fenchelConjReal φ ⁻¹' Set.Iio r) :=
    (hbd_cnt.mono Set.inter_subset_left).measurableSet
  have h3 : MeasurableSet (Dᶜ ∩ fenchelConjReal φ ⁻¹' Set.Iio r) := by
    have heq : Dᶜ ∩ fenchelConjReal φ ⁻¹' Set.Iio r = Dᶜ ∩ {y : ℝ | (0 : ℝ) < r} := by
      ext y
      simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_Iio, mem_ofPred_eq]
      by_cases hy : y ∈ D
      · simp [hy]
      · have h0 : fenchelConjReal φ y = 0 := by
          rw [fenchelConjReal_def]
          exact Real.sSup_of_not_bddAbove hy
        simp [hy, h0]
    rw [heq]
    exact hD_meas.compl.inter (by by_cases hr : (0 : ℝ) < r <;> simp [hr])
  have hunion : fenchelConjReal φ ⁻¹' Set.Iio r =
      (interior D ∩ fenchelConjReal φ ⁻¹' Set.Iio r) ∪
      ((D \ interior D) ∩ fenchelConjReal φ ⁻¹' Set.Iio r) ∪
      (Dᶜ ∩ fenchelConjReal φ ⁻¹' Set.Iio r) := by
    ext y
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, Set.mem_sdiff, mem_compl_iff]
    by_cases hyD : y ∈ D
    · by_cases hyI : y ∈ interior D <;> simp [hyD, hyI]
    · have hyI : y ∉ interior D := fun h ↦ hyD (interior_subset h)
      simp [hyD, hyI]
  rw [hunion]
  exact (h1.union h2).union h3

/-- For bounded measurable `h` and `0 < lam`, `lemma6DualFeasible φ p h lam` is nonempty. -/
theorem lemma6DualFeasible_nonempty {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (p : Measure C) [IsProbabilityMeasure p] {lam m M : ℝ} (hlam : 0 < lam)
    {h : C → ℝ} (hhm : Measurable h) (hm : ∀ c, m ≤ h c) (hM : ∀ c, h c ≤ M) :
    (lemma6DualFeasible φ p h lam).Nonempty := by
  let a := fDivSubgrad φ
  let b := lam * a - M
  refine ⟨b, ?_⟩
  rw [mem_lemma6DualFeasible_iff]
  have hy_le : ∀ c, (b + h c) / lam ≤ a := fun c ↦ by
    rw [div_le_iff₀ hlam]
    dsimp only [b]
    linarith [hM c]
  refine ⟨Filter.Eventually.of_forall fun c ↦ bddAbove_nonnegConj_of_le_subgrad hcvx h1 (hy_le c),
    ?_⟩
  have hmeas : Measurable (fun c ↦ fenchelConjNonnegReal φ ((b + h c) / lam)) :=
    (measurable_fenchelConjNonnegReal φ).comp
      (((measurable_const.add hhm).div_const lam))
  refine Integrable.of_mem_Icc ((b + m) / lam) a hmeas.aemeasurable
    (Filter.Eventually.of_forall fun c ↦ ?_)
  have hbds := fenchelConjNonnegReal_bounds_of_le_subgrad hcvx h1 (hy_le c)
  refine ⟨?_, hbds.2⟩
  have hlo : (b + m) / lam ≤ (b + h c) / lam :=
    div_le_div_of_nonneg_right (by linarith [hm c]) hlam.le
  linarith [hbds.1]

/-- For bounded measurable `g`, `drboDualFeasible φ p g` is nonempty. -/
theorem drboDualFeasible_nonempty {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (p : Measure C) [IsProbabilityMeasure p] {m M : ℝ}
    {g : C → ℝ} (hgm : Measurable g) (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    (drboDualFeasible φ p g).Nonempty := by
  obtain ⟨b, hb⟩ := lemma6DualFeasible_nonempty hcvx h1 p zero_lt_one hgm.neg
    (m := -M) (M := -m) (fun c ↦ neg_le_neg (hM c)) (fun c ↦ neg_le_neg (hm c))
  exact ⟨(1, b), (mem_drboDualFeasible_iff_lemma6DualFeasible φ p g 1 b).mpr ⟨zero_lt_one, hb⟩⟩

end DualFeasibleAndWeakDuality

/-! ### 3. Decomposable supremum–integral interchange and equality-constrained Slater minimax -/

section DecomposableAndSlater

private lemma continuousOn_Ici_of_convexOn {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) : ContinuousOn φ (Set.Ici 0) := by
  have hcvx_ioi : ConvexOn ℝ (Set.Ioi 0) φ := hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hcont_pos : ContinuousOn φ (Set.Ioi 0) := by simpa using hcvx_ioi.continuousOn_interior
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
  · change Tendsto φ (𝓝[Set.Ici 0] 0) (𝓝 (φ 0))
    rw [show 𝓝[Set.Ici 0] (0 : ℝ) = pure 0 ⊔ 𝓝[>] 0 by rw [← Set.insert_Ioi, nhdsWithin_insert],
      tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, hcont0⟩
  · exact (hcont_pos.continuousAt (Ioi_mem_nhds hpos)).continuousWithinAt

private lemma exists_measurable_finset_maximizer {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ)
    {y : C → ℝ} (hy : Measurable y) {s : Finset ℝ} (hne : s.Nonempty) :
    ∃ r : C → ℝ, Measurable r ∧ Measurable (fun c ↦ φ (r c)) ∧ (∀ c, r c ∈ s) ∧
      ∀ c, ∀ x ∈ s, x * y c - φ x ≤ r c * y c - φ (r c) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · refine ⟨fun _ ↦ a, measurable_const, measurable_const, fun _ ↦ by simp, fun c x hx ↦ ?_⟩
      simp only [Finset.cons_empty, Finset.mem_singleton] at hx
      subst hx; exact le_rfl
    · obtain ⟨r₀, hr₀_m, hφ₀_m, hr₀_mem, hr₀_max⟩ := ih hs_ne
      let cond : Set C := {c | r₀ c * y c - φ (r₀ c) ≤ a * y c - φ a}
      have hcond_m : MeasurableSet cond :=
        measurableSet_le ((hr₀_m.mul hy).sub hφ₀_m)
          ((measurable_const.mul hy).sub measurable_const)
      let r : C → ℝ := fun c ↦ if c ∈ cond then a else r₀ c
      have hr_m : Measurable r := Measurable.ite hcond_m measurable_const hr₀_m
      have hφ_eq : (fun c ↦ φ (r c)) = fun c ↦ if c ∈ cond then φ a else φ (r₀ c) := by
        ext c; dsimp only [r]; split_ifs <;> rfl
      have hφ_m : Measurable (fun c ↦ φ (r c)) := by
        rw [hφ_eq]; exact Measurable.ite hcond_m measurable_const hφ₀_m
      refine ⟨r, hr_m, hφ_m, fun c ↦ ?_, fun c x hx ↦ ?_⟩
      · dsimp only [r]; split_ifs
        · exact Finset.mem_cons_self a s
        · exact Finset.mem_cons.mpr (Or.inr (hr₀_mem c))
      · simp only [Finset.mem_cons] at hx
        dsimp only [r, cond]
        split_ifs with hc
        · rcases hx with rfl | hxs
          · exact le_rfl
          · exact (hr₀_max c x hxs).trans hc
        · have hc' : a * y c - φ a < r₀ c * y c - φ (r₀ c) := not_le.mp hc
          rcases hx with rfl | hxs
          · exact hc'.le
          · exact hr₀_max c x hxs

private lemma integrable_of_mem_finset {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {s : Finset ℝ} (hne : s.Nonempty) {r : C → ℝ} (hm : Measurable r)
    (hmem : ∀ c, r c ∈ s) : Integrable r p := by
  let B : ℝ := s.sup' hne (fun z ↦ |z|)
  refine Integrable.of_mem_Icc (-B) B hm.aemeasurable (Filter.Eventually.of_forall fun c ↦ ?_)
  have hle : |r c| ≤ B := Finset.le_sup' (fun z ↦ |z|) (hmem c)
  exact abs_le.mp hle

private lemma decomposable_sup_integral_interchange {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {dom : Set ℝ} (h1 : φ 1 = 0) (hcont : ContinuousOn φ dom)
    {S : ℕ → Finset ℝ} (hS_one : ∀ n, (1 : ℝ) ∈ S n) (hS_mono : ∀ n, S n ⊆ S (n + 1))
    (hS_dom : ∀ n x, x ∈ S n → x ∈ dom)
    (hdense : ∀ x ∈ dom, ∀ δ > 0, ∃ n, ∃ z ∈ S n, |z - x| < δ)
    {conj : ℝ → ℝ} (hconj_def : ∀ u, conj u = sSup ((fun x : ℝ ↦ x * u - φ x) '' dom))
    (hconj_meas : Measurable conj)
    {p : Measure C} [IsProbabilityMeasure p] {y : C → ℝ} (hy_meas : Measurable y)
    {y_min y_max C_bound : ℝ} (hy_lo : ∀ c, y_min ≤ y c) (hy_hi : ∀ c, y c ≤ y_max)
    (h_ub : ∀ r : C → ℝ, (∀ c, r c ∈ dom) → Integrable r p → Integrable (fun c ↦ φ (r c)) p →
      ∫ c, (r c * y c - φ (r c)) ∂p ≤ C_bound) :
    (∀ᵐ c ∂p, BddAbove ((fun x : ℝ ↦ x * y c - φ x) '' dom)) ∧
      Integrable (fun c ↦ conj (y c)) p ∧ ∫ c, conj (y c) ∂p ≤ C_bound := by
  have hSne : ∀ n, (S n).Nonempty := fun n ↦ ⟨1, hS_one n⟩
  choose r hr_m hφ_m hr_mem hr_max using
    fun n ↦ exists_measurable_finset_maximizer φ hy_meas (hSne n)
  let g : ℕ → C → ℝ := fun n c ↦ r n c * y c - φ (r n c)
  have hg_m : ∀ n, Measurable (g n) := fun n ↦ ((hr_m n).mul hy_meas).sub (hφ_m n)
  have hg_lo : ∀ n c, y_min ≤ g n c := fun n c ↦ by
    have h1_le := hr_max n c 1 (hS_one n)
    rw [one_mul, h1, sub_zero] at h1_le
    exact (hy_lo c).trans h1_le
  have hg_mono : ∀ c, Monotone (fun n ↦ g n c) := fun c ↦ monotone_nat_of_le_succ fun n ↦
    hr_max (n + 1) c (r n c) (hS_mono n (hr_mem n c))
  have hr_int : ∀ n, Integrable (r n) p :=
    fun n ↦ integrable_of_mem_finset (hSne n) (hr_m n) (hr_mem n)
  have hφ_int : ∀ n, Integrable (fun c ↦ φ (r n c)) p := fun n ↦ by
    classical
    exact integrable_of_mem_finset ((hSne n).image φ) (hφ_m n)
      (fun c ↦ Finset.mem_image_of_mem φ (hr_mem n c))
  have hy_int : Integrable y p :=
    Integrable.of_mem_Icc y_min y_max hy_meas.aemeasurable
      (Filter.Eventually.of_forall fun c ↦ ⟨hy_lo c, hy_hi c⟩)
  have hy_abs : ∀ c, |y c| ≤ max |y_min| |y_max| := fun c ↦
    abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le y_min, hy_lo c]),
      le_trans (hy_hi c) (le_trans (le_abs_self y_max) (le_max_right _ _))⟩
  have hg_int : ∀ n, Integrable (g n) p := fun n ↦ by
    have hry : Integrable (fun c ↦ r n c * y c) p :=
      ((hr_int n).bdd_mul hy_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun c ↦ by rw [Real.norm_eq_abs]; exact hy_abs c)).congr
        (Filter.Eventually.of_forall fun c ↦ mul_comm _ _)
    exact hry.sub (hφ_int n)
  have hg_int_ub : ∀ n, ∫ c, g n c ∂p ≤ C_bound := fun n ↦
    h_ub (r n) (fun c ↦ hS_dom n (r n c) (hr_mem n c)) (hr_int n) (hφ_int n)
  let h : ℕ → C → ℝ≥0∞ := fun n c ↦ ENNReal.ofReal (g n c - y_min)
  have hh_m : ∀ n, Measurable (h n) := fun n ↦ ENNReal.measurable_ofReal.comp ((hg_m n).sub_const _)
  have hh_mono : Monotone h := fun n m hnm c ↦
    ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_mono c hnm) _)
  have h_lint_ub : ∫⁻ c, ⨆ n, h n c ∂p ≤ ENNReal.ofReal (C_bound - y_min) := by
    rw [lintegral_iSup hh_m hh_mono]
    refine iSup_le fun n ↦ ?_
    have hnn : 0 ≤ᵐ[p] fun c ↦ g n c - y_min :=
      Filter.Eventually.of_forall fun c ↦ sub_nonneg.mpr (hg_lo n c)
    have hsub_n : Integrable (fun c ↦ g n c - y_min) p := (hg_int n).sub (integrable_const y_min)
    dsimp only [h]
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_n hnn,
      integral_sub (hg_int n) (integrable_const y_min), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_int_ub n) _)
  have h_ae_lt : ∀ᵐ c ∂p, (⨆ n, h n c) < ⊤ :=
    ae_lt_top (Measurable.iSup hh_m) (h_lint_ub.trans_lt ENNReal.ofReal_lt_top).ne
  have h_bdd_ae : ∀ᵐ c ∂p, BddAbove ((fun x : ℝ ↦ x * y c - φ x) '' dom) := by
    filter_upwards [h_ae_lt] with c hc
    refine ⟨(⨆ n, h n c).toReal + y_min, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_contra hgt
    push Not at hgt
    let δ₀ : ℝ := (x * y c - φ x - ((⨆ n, h n c).toReal + y_min)) / 2
    have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith
    have hcont_x : ContinuousWithinAt (fun z ↦ z * y c - φ z) dom x :=
      (continuous_id.mul continuous_const).continuousWithinAt.sub (hcont x hx)
    rw [Metric.continuousWithinAt_iff] at hcont_x
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hcont_x δ₀ hδ₀
    obtain ⟨n, z, hzS, hz_dist⟩ := hdense x hx δ hδ_pos
    have hz_eval : |z * y c - φ z - (x * y c - φ x)| < δ₀ :=
      hδ_ball (hS_dom n z hzS) (by simpa [Real.dist_eq] using hz_dist)
    have hz_gt : (⨆ n, h n c).toReal + y_min < z * y c - φ z := by
      rw [abs_lt] at hz_eval
      dsimp only [δ₀] at hz_eval
      linarith
    have hgn : z * y c - φ z ≤ g n c := hr_max n c z hzS
    have hle_sup : h n c ≤ ⨆ m, h m c := le_iSup (fun m ↦ h m c) n
    have hreal : g n c - y_min ≤ (⨆ m, h m c).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hc.ne]
      exact hle_sup
    linarith
  have h_lim_eq : ∀ᵐ c ∂p, (fun c ↦ conj (y c)) c =
      (⨆ n, h n c).toReal + y_min := by
    filter_upwards [h_bdd_ae, h_ae_lt] with c hbdd hc_top
    rw [hconj_def (y c)]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1 * y c - φ 1, ⟨1, hS_dom 0 1 (hS_one 0), rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      by_contra hgt
      push Not at hgt
      let δ₀ : ℝ := (x * y c - φ x - ((⨆ n, h n c).toReal + y_min)) / 2
      have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith
      have hcont_x : ContinuousWithinAt (fun z ↦ z * y c - φ z) dom x :=
        (continuous_id.mul continuous_const).continuousWithinAt.sub (hcont x hx)
      rw [Metric.continuousWithinAt_iff] at hcont_x
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := hcont_x δ₀ hδ₀
      obtain ⟨n, z, hzS, hz_dist⟩ := hdense x hx δ hδ_pos
      have hz_eval : |z * y c - φ z - (x * y c - φ x)| < δ₀ :=
        hδ_ball (hS_dom n z hzS) (by simpa [Real.dist_eq] using hz_dist)
      have hz_gt : (⨆ n, h n c).toReal + y_min < z * y c - φ z := by
        rw [abs_lt] at hz_eval; dsimp only [δ₀] at hz_eval; linarith
      have hgn : z * y c - φ z ≤ g n c := hr_max n c z hzS
      have hreal : g n c - y_min ≤ (⨆ m, h m c).toReal := by
        rw [← ENNReal.ofReal_le_iff_le_toReal hc_top.ne]
        exact le_iSup (fun m ↦ h m c) n
      linarith
    · have hsup_le : ⨆ n, h n c ≤
          ENNReal.ofReal (sSup ((fun x : ℝ ↦ x * y c - φ x) '' dom) - y_min) := by
        refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_right ?_ _)
        exact le_csSup hbdd ⟨r n c, hS_dom n (r n c) (hr_mem n c), rfl⟩
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hsup_le
      have hnn : 0 ≤ sSup ((fun x : ℝ ↦ x * y c - φ x) '' dom) - y_min := by
        have h1_le := le_csSup hbdd ⟨1, hS_dom 0 1 (hS_one 0), rfl⟩
        dsimp only at h1_le
        rw [one_mul, h1, sub_zero] at h1_le
        linarith [hy_lo c]
      rw [ENNReal.toReal_ofReal hnn] at htoReal
      linarith
  have h_sub_int : Integrable (fun c ↦ conj (y c) - y_min) p := by
    refine ⟨((hconj_meas.comp hy_meas).sub_const _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq_lint : ∫⁻ c, ‖conj (y c) - y_min‖ₑ ∂p = ∫⁻ c, ⨆ n, h n c ∂p := by
      refine lintegral_congr_ae ?_
      filter_upwards [h_lim_eq, h_ae_lt] with c hceq hc_top
      have hnn : 0 ≤ conj (y c) - y_min := by rw [hceq]; simp [ENNReal.toReal_nonneg]
      rw [Real.eNorm_of_nonneg hnn, hceq, add_sub_cancel_right, ENNReal.ofReal_toReal hc_top.ne]
    rw [heq_lint]
    exact h_lint_ub.trans_lt ENNReal.ofReal_lt_top
  have hconj_int : Integrable (fun c ↦ conj (y c)) p :=
    (h_sub_int.add (integrable_const y_min)).congr
      (Filter.Eventually.of_forall fun c ↦ by simp only [Pi.add_apply]; ring)
  have h_int_le : ∫ c, conj (y c) ∂p ≤ C_bound := by
    have hnn_sub : 0 ≤ᵐ[p] fun c ↦ conj (y c) - y_min := by
      filter_upwards [h_lim_eq] with c hceq
      rw [hceq]; simp [ENNReal.toReal_nonneg]
    have hofReal : ENNReal.ofReal (∫ c, conj (y c) - y_min ∂p) = ∫⁻ c, ⨆ n, h n c ∂p := by
      rw [ofReal_integral_eq_lintegral_ofReal h_sub_int hnn_sub]
      refine lintegral_congr_ae ?_
      filter_upwards [h_lim_eq, h_ae_lt] with c hceq hc_top
      rw [hceq, add_sub_cancel_right, ENNReal.ofReal_toReal hc_top.ne]
    have hle_ofReal :
        ENNReal.ofReal (∫ c, conj (y c) - y_min ∂p) ≤ ENNReal.ofReal (C_bound - y_min) :=
      hofReal ▸ h_lint_ub
    have h1_le : ∫ c, (conj (y c) - y_min) ∂p ≤ C_bound - y_min := by
      have hint_nn : 0 ≤ ∫ c, (conj (y c) - y_min) ∂p := integral_nonneg_of_ae hnn_sub
      by_cases hcb : 0 ≤ C_bound - y_min
      · exact (ENNReal.ofReal_le_ofReal_iff hcb).mp hle_ofReal
      · exfalso
        have hlt : ENNReal.ofReal (C_bound - y_min) = 0 :=
          ENNReal.ofReal_of_nonpos (not_le.mp hcb).le
        rw [hlt, le_zero_iff] at hle_ofReal
        have hy_le0 : ∫ c, (conj (y c) - y_min) ∂p ≤ 0 := by
          rw [ENNReal.ofReal_eq_zero] at hle_ofReal; exact hle_ofReal
        have hsub0 : C_bound - y_min < 0 := not_le.mp hcb
        have hr1 := h_ub (fun _ ↦ 1) (fun _ ↦ hS_dom 0 1 (hS_one 0)) (integrable_const 1)
          (integrable_const _)
        have hy_lb : y_min ≤ ∫ c, (1 * y c - φ 1) ∂p := by
          simp only [one_mul, h1, sub_zero]
          calc y_min = ∫ _ : C, y_min ∂p := by
                rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
            _ ≤ ∫ c, y c ∂p := integral_mono (integrable_const y_min) hy_int hy_lo
        linarith
    rw [integral_sub hconj_int (integrable_const y_min), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h1_le
    linarith
  exact ⟨h_bdd_ae, hconj_int, h_int_le⟩

private noncomputable def dyadicFinset (n : ℕ) : Finset ℝ :=
  (Finset.range ((n + 1) * 2 ^ n + 1)).image (fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ n)

private lemma one_mem_dyadicFinset (n : ℕ) : (1 : ℝ) ∈ dyadicFinset n := by
  rw [dyadicFinset, Finset.mem_image]
  refine ⟨2 ^ n, Finset.mem_range.mpr ?_, ?_⟩
  · have : 2 ^ n ≤ (n + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    omega
  · push_cast; exact div_self (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0))

private lemma dyadicFinset_mono (n : ℕ) : dyadicFinset n ⊆ dyadicFinset (n + 1) := by
  intro x hx
  rw [dyadicFinset, Finset.mem_image] at hx ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  refine ⟨2 * k, Finset.mem_range.mpr ?_, ?_⟩
  · have hk' : k ≤ (n + 1) * 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc 2 * k ≤ 2 * ((n + 1) * 2 ^ n) := Nat.mul_le_mul_left 2 hk'
      _ = (n + 1) * (2 ^ n * 2) := by ring
      _ = (n + 1) * 2 ^ (n + 1) := by rw [pow_succ]
      _ ≤ (n + 2) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ (by omega)
      _ < (n + 2) * 2 ^ (n + 1) + 1 := Nat.lt_succ_self _
  · push_cast; rw [pow_succ]; field_simp

private lemma dyadicFinset_nonneg (n : ℕ) (x : ℝ) (hx : x ∈ dyadicFinset n) :
    x ∈ Set.Ici (0 : ℝ) := by
  rw [dyadicFinset, Finset.mem_image] at hx
  obtain ⟨k, _, rfl⟩ := hx
  exact mem_Ici.mpr (by positivity)

private lemma dyadicFinset_dense (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n, ∃ z ∈ dyadicFinset n, |z - x| < δ := by
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt x
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
  let n : ℕ := max N₀ N₁
  have hn_x : x < n := hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have hn_d : 1 / δ < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have h2n_gt : (n : ℝ) < (2 : ℝ) ^ n := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast this
  have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ n < δ := by
    have hn_pos : (0 : ℝ) < n := (div_pos one_pos hδ).trans hn_d
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_lt_iff₀ h2_pos]
    nlinarith [(div_lt_iff₀ hδ).mp hn_d]
  let k : ℕ := Nat.floor (x * (2 : ℝ) ^ n)
  have hk_le : (k : ℝ) ≤ x * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
  have hk_lt : x * (2 : ℝ) ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_range : k ∈ Finset.range ((n + 1) * 2 ^ n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle_real : (k : ℝ) ≤ ((n + 1) * 2 ^ n : ℕ) := by
      push_cast
      exact hk_le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact_mod_cast hle_real
  refine ⟨n, (k : ℝ) / (2 : ℝ) ^ n, Finset.mem_image.mpr ⟨k, hk_range, rfl⟩, ?_⟩
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · have hstep : x - 1 / (2 : ℝ) ^ n < (k : ℝ) / (2 : ℝ) ^ n := by
      rw [show x - 1 / (2 : ℝ) ^ n = (x * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n by field_simp,
        div_lt_div_iff_of_pos_right h2_pos]
      linarith
    linarith
  · have : (k : ℝ) / (2 : ℝ) ^ n ≤ x := (div_le_iff₀ h2_pos).mpr hk_le
    linarith

private noncomputable def signedDyadicFinset (n : ℕ) : Finset ℝ :=
  (Finset.Icc (-((n + 1 : ℤ) * 2 ^ n)) ((n + 1 : ℤ) * 2 ^ n)).image
    (fun k : ℤ ↦ (k : ℝ) / (2 : ℝ) ^ n)

private lemma one_mem_signedDyadicFinset (n : ℕ) : (1 : ℝ) ∈ signedDyadicFinset n := by
  rw [signedDyadicFinset, Finset.mem_image]
  refine ⟨(2 ^ n : ℕ), Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · exact le_trans (by
      have : (0 : ℤ) ≤ (n + 1 : ℤ) * 2 ^ n := by positivity
      linarith) (Int.natCast_nonneg _)
  · exact_mod_cast Nat.le_mul_of_pos_left (2 ^ n) (Nat.succ_pos n)
  · push_cast; exact div_self (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0))

private lemma signedDyadicFinset_mono (n : ℕ) :
    signedDyadicFinset n ⊆ signedDyadicFinset (n + 1) := by
  intro x hx
  rw [signedDyadicFinset, Finset.mem_image] at hx ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  rw [Finset.mem_Icc] at hk
  refine ⟨2 * k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have hscale : 2 * ((n + 1 : ℤ) * 2 ^ n) ≤ (n + 2 : ℤ) * 2 ^ (n + 1) := by
      have : 2 * ((n + 1 : ℤ) * 2 ^ n) = (n + 1 : ℤ) * 2 ^ (n + 1) := by rw [pow_succ]; ring
      rw [this]
      nlinarith [show (0 : ℤ) ≤ 2 ^ (n + 1) by positivity]
    have hmul : -(2 * ((n + 1 : ℤ) * 2 ^ n)) ≤ 2 * k := by linarith [hk.1]
    push_cast at hscale ⊢
    linarith
  · have hscale : 2 * ((n + 1 : ℤ) * 2 ^ n) ≤ (n + 2 : ℤ) * 2 ^ (n + 1) := by
      have : 2 * ((n + 1 : ℤ) * 2 ^ n) = (n + 1 : ℤ) * 2 ^ (n + 1) := by rw [pow_succ]; ring
      rw [this]
      nlinarith [show (0 : ℤ) ≤ 2 ^ (n + 1) by positivity]
    have hmul : 2 * k ≤ 2 * ((n + 1 : ℤ) * 2 ^ n) := by linarith [hk.2]
    push_cast at hscale ⊢
    linarith
  · push_cast; rw [pow_succ]; field_simp

private lemma signedDyadicFinset_dense (x : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n, ∃ z ∈ signedDyadicFinset n, |z - x| < δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt |x|
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
  let n : ℕ := max N₀ N₁
  have hn_x : |x| < n := hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have hn_d : 1 / δ < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have h2n_gt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ n < δ := by
    have hn_pos : (0 : ℝ) < n := (div_pos one_pos hδ).trans hn_d
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_lt_iff₀ h2_pos]
    nlinarith [(div_lt_iff₀ hδ).mp hn_d]
  let k : ℤ := Int.floor (x * (2 : ℝ) ^ n)
  have hk_le : (k : ℝ) ≤ x * (2 : ℝ) ^ n := Int.floor_le _
  have hk_lt : x * (2 : ℝ) ^ n < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hk_mem : k ∈ Finset.Icc (-((n + 1 : ℤ) * 2 ^ n)) ((n + 1 : ℤ) * 2 ^ n) := by
    rw [Finset.mem_Icc]
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hax := abs_lt.mp hn_x
    have hlo_int : -((n + 1 : ℤ) * 2 ^ n) ≤ k := by
      refine Int.le_of_lt_add_one (Int.cast_lt (R := ℝ).mp ?_)
      push_cast
      nlinarith
    have hhi_int : k ≤ (n + 1 : ℤ) * 2 ^ n := by
      refine Int.cast_le (R := ℝ).mp ?_
      push_cast
      nlinarith
    exact ⟨hlo_int, hhi_int⟩
  refine ⟨n, (k : ℝ) / (2 : ℝ) ^ n, Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩, ?_⟩
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · have hstep : x - 1 / (2 : ℝ) ^ n < (k : ℝ) / (2 : ℝ) ^ n := by
      rw [show x - 1 / (2 : ℝ) ^ n = (x * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n by field_simp,
        div_lt_div_iff_of_pos_right h2_pos]
      linarith
    linarith
  · have : (k : ℝ) / (2 : ℝ) ^ n ≤ x := (div_le_iff₀ h2_pos).mpr hk_le
    linarith

private lemma equality_slater_lagrangian_duality {Q : Type*} (S : Set Q) (F H : Q → ℝ)
    (q_lo q_hi : Q) (hq_lo : q_lo ∈ S) (hq_hi : q_hi ∈ S)
    (hH_lo : H q_lo < 0) (hH_hi : 0 < H q_hi)
    (hbdd_sup : BddAbove (F '' {q ∈ S | H q = 0}))
    (h_conc : ∀ q₁ ∈ S, ∀ q₂ ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ q ∈ S, a * F q₁ + b * F q₂ ≤ F q ∧ H q = a * H q₁ + b * H q₂) :
    let V := sSup (F '' {q ∈ S | H q = 0})
    ∃ bStar : ℝ, (∀ q ∈ S, F q + bStar * H q ≤ V) ∧
      sSup ((fun q ↦ F q + bStar * H q) '' S) = V := by
  intro V
  let q₀_t : ℝ := H q_hi / (H q_hi - H q_lo)
  have hden : 0 < H q_hi - H q_lo := by linarith
  have hq₀_t0 : 0 ≤ q₀_t := div_nonneg hH_hi.le hden.le
  have hq₀_t1 : 0 ≤ 1 - q₀_t := by
    rw [show 1 - q₀_t = (-H q_lo) / (H q_hi - H q_lo) by
      dsimp only [q₀_t]; field_simp [hden.ne']; ring]
    exact div_nonneg (by linarith) hden.le
  obtain ⟨q₀, hq₀_S, _, hq₀_H⟩ :=
    h_conc q_lo hq_lo q_hi hq_hi q₀_t (1 - q₀_t) hq₀_t0 hq₀_t1 (by ring)
  have hq₀_zero : H q₀ = 0 := by
    rw [hq₀_H]; dsimp only [q₀_t]; field_simp [hden.ne']; ring
  have hq₀_feas : q₀ ∈ {q ∈ S | H q = 0} := ⟨hq₀_S, hq₀_zero⟩
  have h_le_V : ∀ q ∈ S, H q = 0 → F q ≤ V := fun q hq hHq ↦ le_csSup hbdd_sup ⟨q, ⟨hq, hHq⟩, rfl⟩
  let B_lo : ℝ := (V - F q_lo) / (-H q_lo) + 1
  let B_hi : ℝ := (V - F q_hi) / H q_hi + 1
  let B : ℝ := max (max B_lo B_hi) 1
  have hB_lo : B_lo ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB_hi : B_hi ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let E : Set (ℝ × ℝ) := {uv | ∃ q ∈ S, uv.1 ≤ F q ∧ uv.2 = H q}
  have hE_conv : Convex ℝ E := by
    rintro ⟨u₁, v₁⟩ ⟨q₁, hq₁, hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨q₂, hq₂, hu₂, hv₂⟩ a b ha hb hab
    obtain ⟨q, hq, hFq, hHq⟩ := h_conc q₁ hq₁ q₂ hq₂ a b ha hb hab
    refine ⟨q, hq, ?_, ?_⟩
    · simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]; nlinarith
    · simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd]
      dsimp only at hv₁ hv₂
      rw [hHq, hv₁, hv₂]
  let L : (ℝ × ℝ) → ℝ → ℝ := fun uv b ↦ -(uv.1 + b * uv.2)
  have h_sup_ge : (-(V : ℝ) : EReal) ≤ ⨅ uv ∈ E, ⨆ b ∈ Set.Icc (-B) B, (L uv b : EReal) := by
    refine le_iInf₂ fun ⟨u, v⟩ ⟨q, hq, huF, hvH⟩ ↦ ?_
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · let θ : ℝ := (-v) / (H q_hi - v)
      have hden' : 0 < H q_hi - v := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden'.le
      have hθ1 : 0 ≤ 1 - θ := by
        rw [show 1 - θ = H q_hi / (H q_hi - v) by dsimp only [θ]; field_simp [hden'.ne']; ring]
        exact div_nonneg hH_hi.le hden'.le
      obtain ⟨q', hq', hFq', hHq'⟩ := h_conc q_hi hq_hi q hq θ (1 - θ) hθ0 hθ1 (by ring)
      have hHq'_0 : H q' = 0 := by
        rw [hHq', ← hvH]; dsimp only [θ]; field_simp [hden'.ne']; ring
      have hV' : θ * F q_hi + (1 - θ) * u ≤ V := by
        have hle := h_le_V q' hq' hHq'_0
        nlinarith
      have h_scale : (-v) * F q_hi + H q_hi * u ≤ (H q_hi - v) * V := by
        have hmul := mul_le_mul_of_nonneg_left hV' hden'.le
        have h1 : (H q_hi - v) * (θ * F q_hi + (1 - θ) * u) = (-v) * F q_hi + H q_hi * u := by
          dsimp only [θ]; field_simp [hden'.ne']; ring
        linarith
      have h_ineq : H q_hi * (u - V) ≤ (-v) * (V - F q_hi) := by linarith
      have h_div1 : (u - V) / (-v) ≤ (V - F q_hi) / H q_hi := by
        rw [div_le_div_iff₀ (by linarith) hH_hi]; linarith
      have h_b_le : u - V ≤ B * (-v) := by
        have h1 : (u - V) / (-v) ≤ B := h_div1.trans (by dsimp only [B_hi] at hB_hi; linarith)
        exact (div_le_iff₀ (by linarith)).mp h1
      exact le_iSup₂_of_le B ⟨by linarith, le_rfl⟩
        (EReal.coe_le_coe_iff.mpr (by dsimp only [L]; linarith))
    · have hle : u ≤ V := huF.trans (h_le_V q hq hvH.symm)
      exact le_iSup₂_of_le (0 : ℝ) ⟨by linarith, hB_pos.le⟩
        (EReal.coe_le_coe_iff.mpr (by dsimp only [L]; linarith))
    · let θ : ℝ := v / (v - H q_lo)
      have hden' : 0 < v - H q_lo := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg hv.le hden'.le
      have hθ1 : 0 ≤ 1 - θ := by
        rw [show 1 - θ = (-H q_lo) / (v - H q_lo) by dsimp only [θ]; field_simp [hden'.ne']; ring]
        exact div_nonneg (by linarith) hden'.le
      obtain ⟨q', hq', hFq', hHq'⟩ := h_conc q_lo hq_lo q hq θ (1 - θ) hθ0 hθ1 (by ring)
      have hHq'_0 : H q' = 0 := by
        rw [hHq', ← hvH]; dsimp only [θ]; field_simp [hden'.ne']; ring
      have hV' : θ * F q_lo + (1 - θ) * u ≤ V := by
        have hle := h_le_V q' hq' hHq'_0
        nlinarith
      have h_scale : v * F q_lo + (-H q_lo) * u ≤ (v - H q_lo) * V := by
        have hmul := mul_le_mul_of_nonneg_left hV' hden'.le
        have h1 : (v - H q_lo) * (θ * F q_lo + (1 - θ) * u) = v * F q_lo + (-H q_lo) * u := by
          dsimp only [θ]; field_simp [hden'.ne']; ring
        linarith
      have h_ineq : (-H q_lo) * (u - V) ≤ v * (V - F q_lo) := by linarith
      have h_div1 : (u - V) / v ≤ (V - F q_lo) / (-H q_lo) := by
        rw [div_le_div_iff₀ hv (by linarith)]; linarith
      have h_b_le : u - V ≤ B * v := by
        have h1 : (u - V) / v ≤ B := h_div1.trans (by dsimp only [B_lo] at hB_lo; linarith)
        exact (div_le_iff₀ hv).mp h1
      exact le_iSup₂_of_le (-B) ⟨le_rfl, by linarith⟩
        (EReal.coe_le_coe_iff.mpr (by dsimp only [L]; linarith))
  obtain ⟨bStar, hb_mem, hb_eq⟩ := Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (X := E) (Y := Set.Icc (-B) B) (L := L) ⟨0, by linarith, hB_pos.le⟩ (convex_Icc (-B) B)
    isCompact_Icc
    (fun b _ ↦ ((continuous_fst.add (continuous_const.mul continuous_snd)).neg).continuousOn)
    (fun b _ ↦ ⟨hE_conv, fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ a b' _ _ _ ↦ by
      dsimp only [L]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith⟩)
    (fun uv _ ↦ ((continuous_const.add (continuous_id.mul continuous_const)).neg).continuousOn)
    (fun uv _ ↦ ⟨convex_Icc (-B) B, fun l₁ _ l₂ _ a b' _ _ hab ↦ by
      dsimp only [L]
      simp only [smul_eq_mul]
      have h1 : uv.1 = (a + b') * uv.1 := by rw [hab, one_mul]
      linarith⟩)
  have hpt_le : ∀ q ∈ S, F q + bStar * H q ≤ V := fun q hq ↦ by
    have hle := (h_sup_ge.trans hb_eq.symm.le).trans (iInf₂_le (F q, H q) ⟨q, hq, le_rfl, rfl⟩)
    have hr := EReal.coe_le_coe_iff.mp hle
    dsimp only [L] at hr
    linarith
  have hbdd_L : BddAbove ((fun q ↦ F q + bStar * H q) '' S) :=
    ⟨V, by rintro _ ⟨q, hq, rfl⟩; exact hpt_le q hq⟩
  refine ⟨bStar, hpt_le, le_antisymm ?_ ?_⟩
  · exact csSup_le ⟨_, ⟨q₀, hq₀_S, rfl⟩⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hpt_le q hq)
  · refine csSup_le ⟨F q₀, ⟨q₀, hq₀_feas, rfl⟩⟩ ?_
    rintro _ ⟨q, ⟨hqS, hHq⟩, rfl⟩
    calc F q = F q + bStar * H q := by rw [hHq, mul_zero, add_zero]
      _ ≤ sSup ((fun q' ↦ F q' + bStar * H q') '' S) := le_csSup hbdd_L ⟨q, hqS, rfl⟩

end DecomposableAndSlater

/-! ### 4. Strong duality for Lemma 6 and Theorem 1 -/

section StrongDualityMain

private lemma convex_subgrad_on_Ici_local {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ)
    (h1 : φ 1 = 0) : ∃ a : ℝ, ∀ t : ℝ, 0 ≤ t → a * (t - 1) ≤ φ t :=
  ⟨fDivSubgrad φ, fun _ ht ↦ fDivSubgrad_spec_nonneg hcvx h1 ht⟩

private lemma phi_comp_measurable_nonneg {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) {r : C → ℝ} (hr_meas : Measurable r)
    (hr_nn : ∀ c, 0 ≤ r c) : Measurable (fun c ↦ φ (r c)) := by
  have hcvx_ioi : ConvexOn ℝ (Set.Ioi 0) φ := hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hcont : ContinuousOn φ (Set.Ioi 0) := by simpa using hcvx_ioi.continuousOn_interior
  have heq : (fun c ↦ if 0 < r c then φ (r c) else φ 0) = fun c ↦ φ (r c) := by
    ext c
    rcases eq_or_lt_of_le (hr_nn c) with hc0 | hc_pos
    · simp [← hc0]
    · simp [hc_pos]
  rw [← heq]
  exact (hcont.measurable_piecewise continuousOn_const measurableSet_Ioi).comp hr_meas

private lemma integrable_phi_convex_comb_local {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {S : Set ℝ} (hcvx : ConvexOn ℝ S φ) {s₀ : ℝ} (hs₀ : ∀ t ∈ S, s₀ * (t - 1) ≤ φ t)
    {p : Measure C} [IsFiniteMeasure p] {r₁ r₂ : C → ℝ} (hr₁_mem : ∀ c, r₁ c ∈ S)
    (hr₂_mem : ∀ c, r₂ c ∈ S) (hr₁_int : Integrable r₁ p) (hr₂_int : Integrable r₂ p)
    (hφ₁_int : Integrable (fun c ↦ φ (r₁ c)) p) (hφ₂_int : Integrable (fun c ↦ φ (r₂ c)) p)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hr_mem : ∀ c, a * r₁ c + b * r₂ c ∈ S)
    (hmeas_φ : AEStronglyMeasurable (fun c ↦ φ (a * r₁ c + b * r₂ c)) p) :
    Integrable (fun c ↦ φ (a * r₁ c + b * r₂ c)) p := by
  have hlin_int : Integrable (fun c ↦ s₀ * (a * r₁ c + b * r₂ c - 1)) p :=
    (((hr₁_int.const_mul a).add (hr₂_int.const_mul b)).sub (integrable_const 1)).const_mul s₀
  have hdom : Integrable
      (fun c ↦ |s₀ * (a * r₁ c + b * r₂ c - 1)| + |a * φ (r₁ c) + b * φ (r₂ c)|) p :=
    hlin_int.abs.add ((hφ₁_int.const_mul a).add (hφ₂_int.const_mul b)).abs
  refine hdom.mono' hmeas_φ (Filter.Eventually.of_forall fun c ↦ ?_)
  have hlo := hs₀ _ (hr_mem c)
  have hhi : φ (a * r₁ c + b * r₂ c) ≤ a * φ (r₁ c) + b * φ (r₂ c) :=
    hcvx.2 (hr₁_mem c) (hr₂_mem c) ha hb hab
  have h1 := neg_abs_le (s₀ * (a * r₁ c + b * r₂ c - 1))
  have h2 := abs_nonneg (a * φ (r₁ c) + b * φ (r₂ c))
  have h3 := le_abs_self (a * φ (r₁ c) + b * φ (r₂ c))
  have h4 := abs_nonneg (s₀ * (a * r₁ c + b * r₂ c - 1))
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma integrable_mul_bounded_local {C : Type*} [MeasurableSpace C] {p : Measure C}
    {r g : C → ℝ} (hr : Integrable r p) (hgm : Measurable g) {m M : ℝ}
    (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) : Integrable (fun c ↦ r c * g c) p := by
  have hg_bd : ∀ c, |g c| ≤ max |m| |M| := fun c ↦
    abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le m, hm c]),
      le_trans (hM c) (le_trans (le_abs_self M) (le_max_right _ _))⟩
  exact (hr.bdd_mul hgm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun c ↦ by rw [Real.norm_eq_abs]; exact hg_bd c)).congr
    (Filter.Eventually.of_forall fun c ↦ mul_comm _ _)

/-- **Lemma 6 (Density form with dual attainment)**: for `ConvexOn ℝ (Set.Ici 0) φ`, `φ 1 = 0`,
`Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))`, `0 < lam`, and bounded measurable `h`, there exists an optimal
`bStar ∈ lemma6DualFeasible φ p h lam` achieving strong Fenchel duality over nonnegative unit-mass
densities. -/
theorem exists_optimal_lemma6_dual_nonneg {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {lam m M : ℝ} (hlam : 0 < lam) {h : C → ℝ} (hhm : Measurable h)
    (hm : ∀ c, m ≤ h c) (hM : ∀ c, h c ≤ M) :
    let R_unit : Set (C → ℝ) :=
      {r | (∀ c, 0 ≤ r c) ∧ Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1}
    ∃ bStar ∈ lemma6DualFeasible φ p h lam,
      sSup ((fun r ↦ ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r) '' R_unit) =
        lam * ∫ c, fenchelConjNonnegReal φ ((bStar + h c) / lam) ∂p - bStar ∧
      sInf ((fun b ↦ lam * ∫ c, fenchelConjNonnegReal φ ((b + h c) / lam) ∂p - b) ''
        lemma6DualFeasible φ p h lam) =
        lam * ∫ c, fenchelConjNonnegReal φ ((bStar + h c) / lam) ∂p - bStar := by
  intro R_unit
  let R_pos : Set (C → ℝ) :=
    {r | (∀ c, 0 ≤ r c) ∧ Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p}
  let F : (C → ℝ) → ℝ := fun r ↦ ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r
  let H : (C → ℝ) → ℝ := fun r ↦ ∫ c, r c ∂p - 1
  have hr_unit_eq : {r ∈ R_pos | H r = 0} = R_unit := by
    ext r; simp only [mem_ofPred_eq, R_pos, R_unit, H, sub_eq_zero, and_assoc]
  have hr_lo : (fun _ : C ↦ (1 / 2 : ℝ)) ∈ R_pos := by
    refine ⟨fun _ ↦ by norm_num, integrable_const _, integrable_const _⟩
  have hr_hi : (fun _ : C ↦ (2 : ℝ)) ∈ R_pos := by
    refine ⟨fun _ ↦ by norm_num, integrable_const _, integrable_const _⟩
  have hH_lo : H (fun _ ↦ (1 / 2 : ℝ)) < 0 := by
    dsimp only [H]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num
  have hH_hi : 0 < H (fun _ ↦ (2 : ℝ)) := by
    dsimp only [H]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num
  have hbdd_sup : BddAbove (F '' {r ∈ R_pos | H r = 0}) := by
    rw [hr_unit_eq]
    refine ⟨M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hrh : Integrable (fun c ↦ r c * h c) p := integrable_mul_bounded_local hr.2.1 hhm hm hM
    have hle1 : ∫ c, r c * h c ∂p ≤ M := by
      calc ∫ c, r c * h c ∂p ≤ ∫ c, r c * M ∂p := integral_mono hrh (hr.2.1.mul_const M)
            fun c ↦ mul_le_mul_of_nonneg_left (hM c) (hr.1 c)
        _ = M := by rw [integral_mul_const, hr.2.2.2, one_mul]
    have hdiv_nn : 0 ≤ signedPhiDiv φ p r := by
      obtain ⟨s₀, hs₀⟩ := convex_subgrad_on_Ici_local hcvx h1
      have h0 : ∫ c, s₀ * (r c - 1) ∂p = 0 := by
        rw [integral_const_mul, integral_sub hr.2.1 (integrable_const 1), hr.2.2.2,
          integral_const, probReal_univ, smul_eq_mul]; ring
      rw [signedPhiDiv_def, ← h0]
      exact integral_mono ((hr.2.1.sub (integrable_const 1)).const_mul s₀) hr.2.2.1
        fun c ↦ hs₀ (r c) (hr.1 c)
    dsimp only [F]
    linarith [mul_nonneg hlam.le hdiv_nn]
  obtain ⟨s₀, hs₀⟩ := convex_subgrad_on_Ici_local hcvx h1
  have h_conc : ∀ r₁ ∈ R_pos, ∀ r₂ ∈ R_pos, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ r ∈ R_pos, a * F r₁ + b * F r₂ ≤ F r ∧ H r = a * H r₁ + b * H r₂ := by
    intro r₁ hr₁ r₂ hr₂ a b ha hb hab
    let r : C → ℝ := fun c ↦ a * r₁ c + b * r₂ c
    have hr_nn : ∀ c, 0 ≤ r c :=
      fun c ↦ add_nonneg (mul_nonneg ha (hr₁.1 c)) (mul_nonneg hb (hr₂.1 c))
    let r' : C → ℝ := fun c ↦
      max (a * hr₁.2.1.aemeasurable.mk r₁ c + b * hr₂.2.1.aemeasurable.mk r₂ c) 0
    have hr'_meas : Measurable r' :=
      ((measurable_const.mul hr₁.2.1.aemeasurable.measurable_mk).add
        (measurable_const.mul hr₂.2.1.aemeasurable.measurable_mk)).max measurable_const
    have hae : r =ᵐ[p] r' := by
      filter_upwards [hr₁.2.1.aemeasurable.ae_eq_mk, hr₂.2.1.aemeasurable.ae_eq_mk] with c h1' h2'
      dsimp only [r, r']; rw [← h1', ← h2', max_eq_left (hr_nn c)]
    have hφ_int := integrable_phi_convex_comb_local hcvx (fun _ ht ↦ hs₀ _ ht) hr₁.1 hr₂.1
      hr₁.2.1 hr₂.2.1 hr₁.2.2 hr₂.2.2 ha hb hab hr_nn
      ((phi_comp_measurable_nonneg hcvx hr'_meas
        fun _ ↦ le_max_right _ _).aestronglyMeasurable.congr (hae.symm.fun_comp φ))
    have hr_int : Integrable r p := (hr₁.2.1.const_mul a).add (hr₂.2.1.const_mul b)
    have hrh₁ := integrable_mul_bounded_local hr₁.2.1 hhm hm hM
    have hrh₂ := integrable_mul_bounded_local hr₂.2.1 hhm hm hM
    have hF : a * F r₁ + b * F r₂ ≤ F r := by
      have hlin : ∫ c, r c * h c ∂p = a * ∫ c, r₁ c * h c ∂p + b * ∫ c, r₂ c * h c ∂p := by
        rw [integral_congr_ae (Filter.Eventually.of_forall fun c ↦ show r c * h c =
            a * (r₁ c * h c) + b * (r₂ c * h c) by dsimp only [r]; ring),
          integral_add (hrh₁.const_mul a) (hrh₂.const_mul b), integral_const_mul,
          integral_const_mul]
      have hdiv : signedPhiDiv φ p r ≤ a * signedPhiDiv φ p r₁ + b * signedPhiDiv φ p r₂ := by
        rw [signedPhiDiv_def, signedPhiDiv_def, signedPhiDiv_def]
        calc ∫ c, φ (r c) ∂p ≤ ∫ c, a * φ (r₁ c) + b * φ (r₂ c) ∂p :=
              integral_mono hφ_int ((hr₁.2.2.const_mul a).add (hr₂.2.2.const_mul b))
                fun c ↦ hcvx.2 (mem_Ici.mpr (hr₁.1 c)) (mem_Ici.mpr (hr₂.1 c)) ha hb hab
          _ = a * ∫ c, φ (r₁ c) ∂p + b * ∫ c, φ (r₂ c) ∂p := by
              rw [integral_add (hr₁.2.2.const_mul a) (hr₂.2.2.const_mul b),
                integral_const_mul, integral_const_mul]
      dsimp only [F]; nlinarith
    have hH : H r = a * H r₁ + b * H r₂ := by
      dsimp only [H, r]
      rw [integral_add (hr₁.2.1.const_mul a) (hr₂.2.1.const_mul b), integral_const_mul,
        integral_const_mul]
      calc a * ∫ c, r₁ c ∂p + b * ∫ c, r₂ c ∂p - 1
          = a * ∫ c, r₁ c ∂p + b * ∫ c, r₂ c ∂p - (a + b) := by rw [hab]
        _ = a * (∫ c, r₁ c ∂p - 1) + b * (∫ c, r₂ c ∂p - 1) := by ring
    exact ⟨r, ⟨hr_nn, hr_int, hφ_int⟩, hF, hH⟩
  obtain ⟨bStar, hpt_le, hsup_eq⟩ :=
    equality_slater_lagrangian_duality R_pos F H _ _ hr_lo hr_hi hH_lo hH_hi hbdd_sup h_conc
  let V : ℝ := sSup (F '' {r ∈ R_pos | H r = 0})
  have hcont_Ici : ContinuousOn φ (Set.Ici 0) := continuousOn_Ici_of_convexOn hcvx hcont0
  let y : C → ℝ := fun c ↦ (bStar + h c) / lam
  have hy_meas : Measurable y := (measurable_const.add hhm).div_const lam
  have hy_lo : ∀ c, (bStar + m) / lam ≤ y c :=
    fun c ↦ div_le_div_of_nonneg_right (by linarith [hm c]) hlam.le
  have hy_hi : ∀ c, y c ≤ (bStar + M) / lam :=
    fun c ↦ div_le_div_of_nonneg_right (by linarith [hM c]) hlam.le
  have h_ub : ∀ r : C → ℝ, (∀ c, r c ∈ Set.Ici (0 : ℝ)) → Integrable r p →
      Integrable (fun c ↦ φ (r c)) p → ∫ c, (r c * y c - φ (r c)) ∂p ≤ (V + bStar) / lam := by
    intro r hr_nn hr_int hφ_int
    have hr_mem : r ∈ R_pos := ⟨fun c ↦ mem_Ici.mp (hr_nn c), hr_int, hφ_int⟩
    have hF_le := hpt_le r hr_mem
    have hrh : Integrable (fun c ↦ r c * h c) p := integrable_mul_bounded_local hr_int hhm hm hM
    have hry : Integrable (fun c ↦ r c * y c) p :=
      integrable_mul_bounded_local hr_int hy_meas hy_lo hy_hi
    have heq_int : lam * ∫ c, (r c * y c - φ (r c)) ∂p = F r + bStar * H r + bStar := by
      rw [integral_sub hry hφ_int,
        integral_congr_ae (Filter.Eventually.of_forall fun c ↦ show r c * y c =
          (bStar / lam) * r c + (1 / lam) * (r c * h c) by dsimp only [y]; ring),
        integral_add (hr_int.const_mul _) (hrh.const_mul _), integral_const_mul,
        integral_const_mul]
      dsimp only [F, H]
      rw [signedPhiDiv_def]
      have hne : lam ≠ 0 := hlam.ne'
      field_simp [hne]
      ring
    rw [le_div_iff₀' hlam]
    linarith
  obtain ⟨hbdd_ae, hconj_int, hint_le⟩ :=
    decomposable_sup_integral_interchange h1 hcont_Ici one_mem_dyadicFinset dyadicFinset_mono
      dyadicFinset_nonneg dyadicFinset_dense (fun u ↦ fenchelConjNonnegReal_def φ u)
      (measurable_fenchelConjNonnegReal φ) hy_meas hy_lo hy_hi h_ub
  have hbStar_feas : bStar ∈ lemma6DualFeasible φ p h lam := ⟨hbdd_ae, hconj_int⟩
  have hV_le_b : ∀ b ∈ lemma6DualFeasible φ p h lam,
      V ≤ lam * ∫ c, fenchelConjNonnegReal φ ((b + h c) / lam) ∂p - b := by
    intro b hb
    dsimp only [V]
    rw [hr_unit_eq]
    refine csSup_le ⟨F (fun _ ↦ 1), ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, integrable_const 1,
      by simp [h1], by simp [probReal_univ]⟩, rfl⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact lemma6_weak_duality_nonneg_ae hlam (Filter.Eventually.of_forall hr.1) hr.2.1 hr.2.2.2
      hr.2.2.1 (integrable_mul_bounded_local hr.2.1 hhm hm hM) hb
  have hV_le_dual : V ≤ lam * ∫ c, fenchelConjNonnegReal φ ((bStar + h c) / lam) ∂p - bStar :=
    hV_le_b bStar hbStar_feas
  have hdual_le_V : lam * ∫ c, fenchelConjNonnegReal φ ((bStar + h c) / lam) ∂p - bStar ≤ V := by
    have hmul := mul_le_mul_of_nonneg_left hint_le hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at hmul
    linarith
  have hval_eq : V = lam * ∫ c, fenchelConjNonnegReal φ ((bStar + h c) / lam) ∂p - bStar :=
    le_antisymm hV_le_dual hdual_le_V
  have hbdd_dual : BddBelow ((fun b ↦
      lam * ∫ c, fenchelConjNonnegReal φ ((b + h c) / lam) ∂p - b) ''
      lemma6DualFeasible φ p h lam) :=
    ⟨V, by rintro _ ⟨b, hb, rfl⟩; exact hV_le_b b hb⟩
  refine ⟨bStar, hbStar_feas, ?_, ?_⟩
  · dsimp only [V] at hval_eq
    rw [hr_unit_eq] at hval_eq
    exact hval_eq
  · refine le_antisymm (csInf_le hbdd_dual ⟨bStar, hbStar_feas, rfl⟩)
      (le_csInf ⟨_, ⟨bStar, hbStar_feas, rfl⟩⟩ fun y hy ↦ ?_)
    rcases hy with ⟨b, hb, rfl⟩
    rw [← hval_eq]
    exact hV_le_b b hb

end StrongDualityMain

end Papers.arxiv_2203_02128

end



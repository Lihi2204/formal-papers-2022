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

public import Papers.arxiv_2203_02128.PhiDivergence

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Fenchel–Legendre Conjugates, Weak Duality, and Step 1 Lagrangian Minimax

Fenchel–Legendre conjugates (unrestricted and nonnegative-domain, real and `EReal`), closed-form
conjugates for $\chi^2$ and KL generators, weak duality for Lemma 6 and Theorem 1, and convex
Slater Lagrangian minimax duality (`SionMinimax` on a 2D epigraph) establishing Step 1 of
Theorem 1 from Section 3 and Appendix B of *Distributionally Robust Bayesian Optimization with
$\varphi$-divergences* (`arXiv:2203.02128v1`).

## Main declarations

* **Fenchel conjugates and weak duality**: `fenchelConjReal`, `fenchelConjEReal`,
  `fenchelConjNonnegReal`, `fenchelConjNonnegEReal`, `fenchelConjNonnegReal_const_mul`,
  `fenchelConjReal_phiChiSq`, `fenchelConjNonnegReal_phiChiSq`, `fenchelConjNonnegReal_phiKL`,
  `drboDualTerm`, `lemma6_weak_duality_nonneg`, `lemma6_weak_duality_signed`,
  `theorem1_weak_duality_nonneg`, `theorem1_weak_duality_signed`.
* **Lagrangian minimax duality (Step 1 of Theorem 1)**: `convex_slater_lagrangian_duality`,
  `theorem1_step1_lagrangian_minimax_nonneg`, `theorem1_step1_lagrangian_minimax_signed`.

## Source correspondence

* Section 3 (`content/theory.tex:17-27`): `fenchelConjReal`, `fenchelConjNonnegReal`,
  `drboDualTerm`, `theorem1_weak_duality_nonneg`, `theorem1_weak_duality_signed`.
* Appendix B (`content/appendix_August.tex:70-102`): `lemma6_weak_duality_nonneg`,
  `lemma6_weak_duality_signed`, `convex_slater_lagrangian_duality`,
  `theorem1_step1_lagrangian_minimax_nonneg`, `theorem1_step1_lagrangian_minimax_signed`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2203_02128

/-! ### 3. Fenchel–Legendre conjugates and weak duality -/

section FenchelConjugates

/-- Unrestricted real-valued Fenchel conjugate `φ*(y) = sup_{x ∈ ℝ} (x * y - φ(x))`. -/
def fenchelConjReal (φ : ℝ → ℝ) (y : ℝ) : ℝ := sSup (Set.range fun x : ℝ ↦ x * y - φ x)

theorem fenchelConjReal_def (φ : ℝ → ℝ) (y : ℝ) :
    fenchelConjReal φ y = sSup (Set.range fun x : ℝ ↦ x * y - φ x) := by rfl

/-- Unrestricted `EReal`-valued Fenchel conjugate `sup_{x ∈ ℝ} ((x * y - φ x : ℝ) : EReal)`. -/
def fenchelConjEReal (φ : ℝ → ℝ) (y : ℝ) : EReal := ⨆ x : ℝ, ((x * y - φ x : ℝ) : EReal)

theorem fenchelConjEReal_def (φ : ℝ → ℝ) (y : ℝ) :
    fenchelConjEReal φ y = ⨆ x : ℝ, ((x * y - φ x : ℝ) : EReal) := by rfl

/-- Nonnegative-domain Fenchel conjugate `φ*₊(y) = sup_{x ≥ 0} (x * y - φ(x))`. -/
def fenchelConjNonnegReal (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ x * y - φ x) '' Set.Ici 0)

theorem fenchelConjNonnegReal_def (φ : ℝ → ℝ) (y : ℝ) :
    fenchelConjNonnegReal φ y = sSup ((fun x : ℝ ↦ x * y - φ x) '' Set.Ici 0) := by rfl

/-- Nonnegative-domain `EReal`-valued Fenchel conjugate
`sup_{x ≥ 0} ((x * y - φ x : ℝ) : EReal)`. -/
def fenchelConjNonnegEReal (φ : ℝ → ℝ) (y : ℝ) : EReal :=
  ⨆ x : Set.Ici (0 : ℝ), ((x.1 * y - φ x.1 : ℝ) : EReal)

theorem fenchelConjNonnegEReal_def (φ : ℝ → ℝ) (y : ℝ) :
    fenchelConjNonnegEReal φ y = ⨆ x : Set.Ici (0 : ℝ), ((x.1 * y - φ x.1 : ℝ) : EReal) := by rfl

theorem le_fenchelConjEReal (φ : ℝ → ℝ) (x y : ℝ) :
    ((x * y - φ x : ℝ) : EReal) ≤ fenchelConjEReal φ y :=
  le_iSup (fun t : ℝ ↦ ((t * y - φ t : ℝ) : EReal)) x

theorem le_fenchelConjNonnegEReal (φ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    ((x * y - φ x : ℝ) : EReal) ≤ fenchelConjNonnegEReal φ y :=
  le_iSup (fun t : Set.Ici (0 : ℝ) ↦ ((t.1 * y - φ t.1 : ℝ) : EReal)) ⟨x, hx⟩

theorem mul_sub_le_fenchelConjReal {φ : ℝ → ℝ} {y : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)) (x : ℝ) :
    x * y - φ x ≤ fenchelConjReal φ y := le_csSup hbdd ⟨x, rfl⟩

theorem mul_sub_le_fenchelConjNonnegReal {φ : ℝ → ℝ} {y : ℝ}
    (hbdd : BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    x * y - φ x ≤ fenchelConjNonnegReal φ y := le_csSup hbdd ⟨x, hx, rfl⟩

theorem le_fenchelConjReal_of_one {φ : ℝ → ℝ} (h1 : φ 1 = 0) {y : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)) : y ≤ fenchelConjReal φ y := by
  simpa [h1] using mul_sub_le_fenchelConjReal hbdd 1

theorem le_fenchelConjNonnegReal_of_one {φ : ℝ → ℝ} (h1 : φ 1 = 0) {y : ℝ}
    (hbdd : BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ici 0)) :
    y ≤ fenchelConjNonnegReal φ y := by
  simpa [h1] using mul_sub_le_fenchelConjNonnegReal hbdd zero_le_one

theorem fenchelConjNonnegReal_le_fenchelConjReal {φ : ℝ → ℝ} {y : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)) :
    fenchelConjNonnegReal φ y ≤ fenchelConjReal φ y :=
  csSup_le ⟨1 * y - φ 1, 1, zero_le_one, rfl⟩
    (by rintro _ ⟨x, _, rfl⟩; exact mul_sub_le_fenchelConjReal hbdd x)

private lemma iSup_coe_eq_coe_sSup {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hbdd : BddAbove (Set.range f)) :
    (⨆ i : ι, (f i : EReal)) = ((sSup (Set.range f) : ℝ) : EReal) := by
  apply le_antisymm
  · exact iSup_le fun i ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨i, rfl⟩)
  · obtain ⟨B, hB⟩ := hbdd
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hbot : (⨆ i : ι, (f i : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup (fun i ↦ (f i : EReal)) i₀)).ne'
    have htop : (⨆ i : ι, (f i : EReal)) ≠ ⊤ :=
      (lt_of_le_of_lt (iSup_le fun i ↦ EReal.coe_le_coe_iff.mpr (hB ⟨i, rfl⟩))
        (EReal.coe_lt_top B)).ne
    have hm : (((⨆ i : ι, (f i : EReal)).toReal) : EReal) = ⨆ i : ι, (f i : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hm]
    refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.range_nonempty f) ?_)
    rintro _ ⟨i, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_iSup (fun j ↦ (f j : EReal)) i).trans_eq hm.symm)

theorem fenchelConjEReal_eq_coe_of_bddAbove {φ : ℝ → ℝ} {y : ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ x)) :
    fenchelConjEReal φ y = (fenchelConjReal φ y : EReal) :=
  iSup_coe_eq_coe_sSup hbdd

theorem fenchelConjNonnegEReal_eq_coe_of_bddAbove {φ : ℝ → ℝ} {y : ℝ}
    (hbdd : BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ici 0)) :
    fenchelConjNonnegEReal φ y = (fenchelConjNonnegReal φ y : EReal) := by
  have hbdd' : BddAbove (Set.range fun x : Set.Ici (0 : ℝ) ↦ x.1 * y - φ x.1) := by
    obtain ⟨B, hB⟩ := hbdd
    exact ⟨B, by rintro _ ⟨⟨x, hx⟩, rfl⟩; exact hB ⟨x, hx, rfl⟩⟩
  rw [fenchelConjNonnegEReal_def, iSup_coe_eq_coe_sSup hbdd', fenchelConjNonnegReal_def]
  congr 2; ext z; simp only [Set.mem_range, Set.mem_image, Subtype.exists, mem_Ici, exists_prop]

/-- Perspective scaling `(lam • φ)*₊(v) = lam * φ*₊(v / lam)` for `0 < lam`. -/
theorem fenchelConjNonnegReal_const_mul {φ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    fenchelConjNonnegReal (fun x ↦ lam * φ x) v = lam * fenchelConjNonnegReal φ (v / lam) := by
  rw [fenchelConjNonnegReal_def, fenchelConjNonnegReal_def]
  have himg : ((fun x : ℝ ↦ x * v - lam * φ x) '' Set.Ici 0) =
      lam • ((fun x : ℝ ↦ x * (v / lam) - φ x) '' Set.Ici 0) := by
    ext z; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x * (v / lam) - φ x, ⟨x, hx, rfl⟩, by field_simp [hlam.ne']; linarith⟩,
      fun ⟨w, ⟨x, hx, hw⟩, h⟩ ↦ ⟨x, hx, by rw [← h, ← hw]; field_simp [hlam.ne']⟩⟩
  rw [himg, Real.sSup_smul_of_nonneg hlam.le, smul_eq_mul]

/-- Closed-form unrestricted conjugate of `phiChiSq`: `φ*(y) = y ^ 2 / 4 + y`. -/
theorem fenchelConjReal_phiChiSq (y : ℝ) :
    fenchelConjReal phiChiSq y = y ^ 2 / 4 + y := by
  have hId : ∀ x : ℝ, x * y - phiChiSq x = (y ^ 2 / 4 + y) - (x - (1 + y / 2)) ^ 2 := fun x ↦ by
    rw [phiChiSq_apply]; ring
  rw [fenchelConjReal_def]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨x, rfl⟩; dsimp only; rw [hId x]; linarith [sq_nonneg (x - (1 + y / 2))]
  · have hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - phiChiSq x) := ⟨y ^ 2 / 4 + y,
      by rintro _ ⟨x, rfl⟩; dsimp only; rw [hId x]; linarith [sq_nonneg (x - (1 + y / 2))]⟩
    have hpt := le_csSup hbdd ⟨1 + y / 2, rfl⟩
    dsimp only at hpt; rw [hId (1 + y / 2)] at hpt; linarith

/-- Closed-form nonnegative conjugate of `phiChiSq`:
`φ*₊(y) = (max (y + 2) 0) ^ 2 / 4 - 1`. -/
theorem fenchelConjNonnegReal_phiChiSq (y : ℝ) :
    fenchelConjNonnegReal phiChiSq y = (max (y + 2) 0) ^ 2 / 4 - 1 := by
  rw [fenchelConjNonnegReal_def]
  have hId : ∀ x : ℝ, x * y - phiChiSq x = (y + 2) ^ 2 / 4 - 1 - (x - (1 + y / 2)) ^ 2 := fun x ↦ by
    rw [phiChiSq_apply]; ring
  rcases le_or_gt 0 (y + 2) with hy | hy
  · rw [max_eq_left hy]
    refine le_antisymm (csSup_le ⟨-1, 0, le_rfl, by simp [phiChiSq_apply]⟩ ?_) ?_
    · rintro _ ⟨x, _, rfl⟩; dsimp only; rw [hId x]; linarith [sq_nonneg (x - (1 + y / 2))]
    · have hbdd : BddAbove ((fun x : ℝ ↦ x * y - phiChiSq x) '' Set.Ici 0) :=
        ⟨(y + 2) ^ 2 / 4 - 1, by
          rintro _ ⟨x, _, rfl⟩; dsimp only; rw [hId x]; linarith [sq_nonneg (x - (1 + y / 2))]⟩
      have hpt := le_csSup hbdd ⟨1 + y / 2, mem_Ici.mpr (by linarith), rfl⟩
      dsimp only at hpt; rw [hId (1 + y / 2)] at hpt; linarith
  · rw [max_eq_right hy.le, zero_pow two_ne_zero, zero_div, zero_sub]
    have hneg : ∀ x : ℝ, 0 ≤ x → x * y - phiChiSq x ≤ -1 := fun x hx ↦ by
      rw [phiChiSq_apply]; have : x * y - (x - 1) ^ 2 = -1 + x * (y + 2) - x ^ 2 := by ring
      nlinarith [sq_nonneg x]
    refine le_antisymm (csSup_le ⟨-1, 0, le_rfl, by simp [phiChiSq_apply]⟩ ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hneg x (mem_Ici.mp hx)
    · have hbdd : BddAbove ((fun x : ℝ ↦ x * y - phiChiSq x) '' Set.Ici 0) :=
        ⟨-1, by rintro _ ⟨x, hx, rfl⟩; exact hneg x (mem_Ici.mp hx)⟩
      simpa [phiChiSq_apply] using le_csSup hbdd ⟨0, le_rfl, rfl⟩

/-- Closed-form nonnegative conjugate of `phiKL`: `φ*₊(y) = Real.exp (y - 1)`. -/
theorem fenchelConjNonnegReal_phiKL (y : ℝ) :
    fenchelConjNonnegReal phiKL y = Real.exp (y - 1) := by
  rw [fenchelConjNonnegReal_def]
  have hle : ∀ x : ℝ, 0 ≤ x → x * y - phiKL x ≤ Real.exp (y - 1) := fun x hx ↦ by
    rw [phiKL_apply]
    rcases eq_or_lt_of_le hx with rfl | hpos
    · rw [zero_mul, Real.log_zero, mul_zero, sub_self]; positivity
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (y - 1)) hpos)
      rw [Real.log_div (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      nth_rw 2 [mul_sub] at hmul
      rw [mul_div_cancel₀ _ hpos.ne', mul_one] at hmul
      linarith
  refine le_antisymm (csSup_le ⟨0, 0, le_rfl, by simp [phiKL_apply]⟩ ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact hle x (mem_Ici.mp hx)
  · have hbdd : BddAbove ((fun x : ℝ ↦ x * y - phiKL x) '' Set.Ici 0) :=
      ⟨Real.exp (y - 1), by rintro _ ⟨x, hx, rfl⟩; exact hle x (mem_Ici.mp hx)⟩
    have hpt := le_csSup hbdd ⟨Real.exp (y - 1), (Real.exp_pos _).le, rfl⟩
    dsimp only at hpt; rw [phiKL_apply, Real.log_exp] at hpt; linarith

/-- Theorem 1 Fenchel dual inner objective (with nonnegative conjugate):
`b - lam * ε - lam * ∫ c, fenchelConjNonnegReal φ ((b - g c) / lam) ∂p`. -/
def drboDualTerm {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ)
    (g : C → ℝ) (lam b : ℝ) : ℝ :=
  b - lam * ε - lam * ∫ c, fenchelConjNonnegReal φ ((b - g c) / lam) ∂p

theorem drboDualTerm_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ)
    (g : C → ℝ) (lam b : ℝ) : drboDualTerm φ p ε g lam b =
      b - lam * ε - lam * ∫ c, fenchelConjNonnegReal φ ((b - g c) / lam) ∂p := by rfl

private lemma lemma6_weak_duality_aux {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {h r : C → ℝ} {lam b : ℝ} (hlam : 0 < lam)
    (hr_int : Integrable r p) (hr_sum : ∫ c, r c ∂p = 1)
    (hφ_int : Integrable (fun c ↦ φ (r c)) p) (hrh_int : Integrable (fun c ↦ r c * h c) p)
    {conj : C → ℝ} (hconj_int : Integrable conj p)
    (hfy : ∀ c, r c * ((b + h c) / lam) - φ (r c) ≤ conj c) :
    ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r ≤ lam * ∫ c, conj c ∂p - b := by
  have hpt : ∀ c, r c * (b + h c) - lam * φ (r c) ≤ lam * conj c := fun c ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hfy c) hlam.le
    have hdiv : lam * (r c * ((b + h c) / lam) - φ (r c)) = r c * (b + h c) - lam * φ (r c) := by
      field_simp [hlam.ne']
    linarith
  have hint_l : Integrable (fun c ↦ r c * (b + h c) - lam * φ (r c)) p :=
    ((hr_int.mul_const b).add hrh_int).congr
      (ae_of_all _ fun c ↦ by simp only [Pi.add_apply]; ring) |>.sub (hφ_int.const_mul lam)
  have hint_mono := integral_mono hint_l (hconj_int.const_mul lam) hpt
  rw [integral_sub ((hr_int.mul_const b).add hrh_int |>.congr
      (ae_of_all _ fun c ↦ by simp only [Pi.add_apply]; ring)) (hφ_int.const_mul lam),
    integral_congr_ae (ae_of_all _ fun c ↦ show r c * (b + h c) = r c * b + r c * h c by ring),
    integral_add (hr_int.mul_const b) hrh_int, integral_mul_const, hr_sum, one_mul,
    integral_const_mul, integral_const_mul] at hint_mono
  rw [signedPhiDiv_def]; linarith

/-- Weak duality for Lemma 6 (nonnegative densities, `λ > 0`). -/
theorem lemma6_weak_duality_nonneg {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {h r : C → ℝ} {lam b : ℝ} (hlam : 0 < lam)
    (hr_nn : ∀ c, 0 ≤ r c) (hr_int : Integrable r p) (hr_sum : ∫ c, r c ∂p = 1)
    (hφ_int : Integrable (fun c ↦ φ (r c)) p) (hrh_int : Integrable (fun c ↦ r c * h c) p)
    (hconj_bdd : ∀ c, BddAbove ((fun x : ℝ ↦ x * ((b + h c) / lam) - φ x) '' Set.Ici 0))
    (hconj_int : Integrable (fun c ↦ fenchelConjNonnegReal φ ((b + h c) / lam)) p) :
    ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r ≤
      lam * ∫ c, fenchelConjNonnegReal φ ((b + h c) / lam) ∂p - b :=
  lemma6_weak_duality_aux hlam hr_int hr_sum hφ_int hrh_int hconj_int
    fun c ↦ mul_sub_le_fenchelConjNonnegReal (hconj_bdd c) (hr_nn c)

/-- Weak duality for Lemma 6 (signed densities, `λ > 0`). -/
theorem lemma6_weak_duality_signed {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {h r : C → ℝ} {lam b : ℝ} (hlam : 0 < lam)
    (hr_int : Integrable r p) (hr_sum : ∫ c, r c ∂p = 1)
    (hφ_int : Integrable (fun c ↦ φ (r c)) p) (hrh_int : Integrable (fun c ↦ r c * h c) p)
    (hconj_bdd : ∀ c, BddAbove (Set.range fun x : ℝ ↦ x * ((b + h c) / lam) - φ x))
    (hconj_int : Integrable (fun c ↦ fenchelConjReal φ ((b + h c) / lam)) p) :
    ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r ≤
      lam * ∫ c, fenchelConjReal φ ((b + h c) / lam) ∂p - b :=
  lemma6_weak_duality_aux hlam hr_int hr_sum hφ_int hrh_int hconj_int
    fun c ↦ mul_sub_le_fenchelConjReal (hconj_bdd c) (r c)

/-- Weak duality for Theorem 1 (nonnegative densities, `λ > 0`). -/
theorem theorem1_weak_duality_nonneg {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {ε lam b : ℝ} (hlam : 0 < lam)
    {g r : C → ℝ} (hr : r ∈ nonnegPhiDroBall φ p ε)
    (hrg_int : Integrable (fun c ↦ r c * g c) p)
    (hconj_bdd : ∀ c, BddAbove ((fun x : ℝ ↦ x * ((b - g c) / lam) - φ x) '' Set.Ici 0))
    (hconj_int : Integrable (fun c ↦ fenchelConjNonnegReal φ ((b - g c) / lam)) p) :
    drboDualTerm φ p ε g lam b ≤ ∫ c, r c * g c ∂p := by
  rw [mem_nonnegPhiDroBall_iff, mem_signedPhiDroBall_iff] at hr
  have hneg := lemma6_weak_duality_nonneg hlam hr.1 hr.2.1 hr.2.2.2.1 hr.2.2.1
    (hrg_int.neg.congr (ae_of_all _ fun c ↦ by simp only [Pi.neg_apply]; ring))
    hconj_bdd hconj_int
  have h_eq : ∫ c, r c * (-g c) ∂p = -(∫ c, r c * g c ∂p) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun c ↦ by ring)
  simp_rw [← sub_eq_add_neg] at hneg
  rw [h_eq] at hneg
  have heps : lam * signedPhiDiv φ p r ≤ lam * ε := mul_le_mul_of_nonneg_left hr.2.2.2.2 hlam.le
  rw [drboDualTerm_def]; linarith

/-- Weak duality for Theorem 1 (signed densities, `λ > 0`). -/
theorem theorem1_weak_duality_signed {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {ε lam b : ℝ} (hlam : 0 < lam)
    {g r : C → ℝ} (hr : r ∈ signedPhiDroBall φ p ε)
    (hrg_int : Integrable (fun c ↦ r c * g c) p)
    (hconj_bdd : ∀ c, BddAbove (Set.range fun x : ℝ ↦ x * ((b - g c) / lam) - φ x))
    (hconj_int : Integrable (fun c ↦ fenchelConjReal φ ((b - g c) / lam)) p) :
    b - lam * ε - lam * ∫ c, fenchelConjReal φ ((b - g c) / lam) ∂p ≤ ∫ c, r c * g c ∂p := by
  rw [mem_signedPhiDroBall_iff] at hr
  have hneg := lemma6_weak_duality_signed hlam hr.1 hr.2.2.1 hr.2.1
    (hrg_int.neg.congr (ae_of_all _ fun c ↦ by simp only [Pi.neg_apply]; ring))
    hconj_bdd hconj_int
  have h_eq : ∫ c, r c * (-g c) ∂p = -(∫ c, r c * g c ∂p) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun c ↦ by ring)
  simp_rw [← sub_eq_add_neg] at hneg
  rw [h_eq] at hneg
  have heps : lam * signedPhiDiv φ p r ≤ lam * ε := mul_le_mul_of_nonneg_left hr.2.2.2 hlam.le
  linarith

end FenchelConjugates

private lemma convex_univ_subgrad {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ Set.univ φ) (x₀ : ℝ) :
    ∃ a : ℝ, ∀ t : ℝ, φ x₀ + a * (t - x₀) ≤ φ t := by
  refine ⟨derivWithin φ (Set.Ioi x₀) x₀, fun t ↦ ?_⟩
  have hx₀ : x₀ ∈ interior (Set.univ : Set ℝ) := by simp
  rcases lt_trichotomy t x₀ with hlt | rfl | hgt
  · have hs := hcvx.slope_le_leftDeriv_of_mem_interior (mem_univ t) hx₀ hlt
    have hlr := hcvx.leftDeriv_le_rightDeriv_of_mem_interior hx₀
    rw [slope_def_field] at hs
    have hpos : 0 < x₀ - t := sub_pos.mpr hlt
    have hmul : φ x₀ - φ t ≤ derivWithin φ (Set.Iio x₀) x₀ * (x₀ - t) := (div_le_iff₀ hpos).mp hs
    have := mul_le_mul_of_nonneg_right hlr hpos.le
    linarith
  · simp
  · have hs := hcvx.rightDeriv_le_slope_of_mem_interior hx₀ (mem_univ t) hgt
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr hgt)).mp hs
    linarith


private lemma integrable_mul_of_bounded {C : Type*} [MeasurableSpace C] {p : Measure C}
    {r g : C → ℝ} (hr : Integrable r p) (hgm : Measurable g) {M : ℝ} (hg_bd : ∀ c, |g c| ≤ M) :
    Integrable (fun c ↦ r c * g c) p :=
  (hr.bdd_mul hgm.aestronglyMeasurable
    (ae_of_all _ fun c ↦ by simpa [Real.norm_eq_abs] using hg_bd c)).congr
    (ae_of_all _ fun c ↦ mul_comm _ _)

private lemma abs_le_max_of_Icc {C : Type*} {m M : ℝ} {g : C → ℝ} (hm : ∀ c, m ≤ g c)
    (hM : ∀ c, g c ≤ M) (c : C) : |g c| ≤ max |m| |M| :=
  abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le m, hm c]),
    le_trans (hM c) (le_trans (le_abs_self M) (le_max_right _ _))⟩



/-! ### 4. Step 1: Lagrangian minimax via `SionMinimax` on 2D epigraph -/

section LagrangianMinimax

/-- **Convex Slater Lagrangian minimax duality**: for any convex program `inf_{q ∈ S, D q ≤ ε} G q`
with strict Slater point `q₀ ∈ S` (`D q₀ ≤ 0 < ε`) and finite feasible infimum, strong Lagrangian
duality holds with an attained optimal dual multiplier `0 ≤ lamStar`. -/
theorem convex_slater_lagrangian_duality {Q : Type*} (S : Set Q) (G D : Q → ℝ)
    (q₀ : Q) (hq₀ : q₀ ∈ S) {ε : ℝ} (hε : 0 < ε) (hD₀ : D q₀ ≤ 0)
    (hbdd_u : BddBelow (G '' {q ∈ S | D q ≤ ε}))
    (h_cvx : ∀ q₁ ∈ S, ∀ q₂ ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ q ∈ S, G q ≤ a * G q₁ + b * G q₂ ∧ D q ≤ a * D q₁ + b * D q₂) :
    let uStar := sInf (G '' {q ∈ S | D q ≤ ε})
    ∃ lamStar : ℝ, 0 ≤ lamStar ∧ (∀ q ∈ S, uStar ≤ G q + lamStar * (D q - ε)) ∧
      sInf ((fun q ↦ G q + lamStar * (D q - ε)) '' S) = uStar := by
  intro uStar
  have hmem₀ : q₀ ∈ {q ∈ S | D q ≤ ε} := ⟨hq₀, hD₀.trans hε.le⟩
  have hu_le_G₀ : uStar ≤ G q₀ := csInf_le hbdd_u ⟨q₀, hmem₀, rfl⟩
  let Λ : ℝ := (G q₀ - uStar) / ε + 1
  have hΛ_pos : 0 < Λ := by
    have : 0 ≤ (G q₀ - uStar) / ε := div_nonneg (sub_nonneg.mpr hu_le_G₀) hε.le
    linarith
  let E : Set (ℝ × ℝ) := {uv | ∃ q ∈ S, G q ≤ uv.1 ∧ D q - ε ≤ uv.2}
  have hE_conv : Convex ℝ E := by
    rintro ⟨u₁, v₁⟩ ⟨q₁, hq₁, hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨q₂, hq₂, hu₂, hv₂⟩ a b ha hb hab
    obtain ⟨q, hq, hGq, hDq⟩ := h_cvx q₁ hq₁ q₂ hq₂ a b ha hb hab
    refine ⟨q, hq, by simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]; nlinarith, ?_⟩
    simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd]
    calc D q - ε ≤ a * D q₁ + b * D q₂ - ε := sub_le_sub_right hDq ε
      _ = a * D q₁ + b * D q₂ - (a + b) * ε := by rw [hab, one_mul]
      _ = a * (D q₁ - ε) + b * (D q₂ - ε) := by ring
      _ ≤ a * v₁ + b * v₂ := by nlinarith
  let L : (ℝ × ℝ) → ℝ → ℝ := fun uv lam ↦ uv.1 + lam * uv.2
  have hu_le_sup : (uStar : EReal) ≤ ⨅ uv ∈ E, ⨆ lam ∈ Set.Icc (0 : ℝ) Λ, (L uv lam : EReal) := by
    refine le_iInf₂ fun ⟨u, v⟩ ⟨q, hq, hGu, hDv⟩ ↦ ?_
    rcases le_or_gt v 0 with hv | hv
    · have hu_le : uStar ≤ L (u, v) 0 := by
        simpa [L] using (csInf_le hbdd_u ⟨q, ⟨hq, by linarith⟩, rfl⟩).trans hGu
      exact le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, hΛ_pos.le⟩ (EReal.coe_le_coe_iff.mpr hu_le)
    · have hD_pos : 0 < ε + v := by linarith
      let θ : ℝ := v / (ε + v)
      have hθ0 : 0 ≤ θ := div_nonneg hv.le hD_pos.le
      have hθ1 : 0 ≤ 1 - θ := by
        rw [show 1 - θ = ε / (ε + v) by dsimp only [θ]; field_simp [hD_pos.ne']; ring]
        exact div_nonneg hε.le hD_pos.le
      obtain ⟨q', hq', hGq', hDq'⟩ := h_cvx q₀ hq₀ q hq θ (1 - θ) hθ0 hθ1 (by ring)
      have hDq'_le : D q' ≤ ε := by
        have h1 : θ * D q₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 hD₀
        have h2 : (1 - θ) * D q ≤ (1 - θ) * (ε + v) := mul_le_mul_of_nonneg_left (by linarith) hθ1
        have h3 : (1 - θ) * (ε + v) = ε := by dsimp only [θ]; field_simp [hD_pos.ne']; ring
        linarith
      have hle_G : uStar ≤ θ * G q₀ + (1 - θ) * u :=
        (csInf_le hbdd_u ⟨q', ⟨hq', hDq'_le⟩, rfl⟩).trans
          (hGq'.trans (add_le_add_right (mul_le_mul_of_nonneg_left hGu hθ1) _ |>.trans_eq
            (by ring)))
      have hscaled := mul_le_mul_of_nonneg_left hle_G (div_nonneg hD_pos.le hε.le)
      have hL_lhs : ((ε + v) / ε) * uStar = uStar + (v / ε) * uStar := by
        field_simp [hε.ne']
      have hL_rhs : ((ε + v) / ε) * (θ * G q₀ + (1 - θ) * u) = (v / ε) * G q₀ + u := by
        dsimp only [θ]; field_simp [hε.ne', hD_pos.ne']; ring
      rw [hL_lhs, hL_rhs] at hscaled
      have hmul : (v / ε) * (G q₀ - uStar) ≤ Λ * v := by
        have : ((G q₀ - uStar) / ε) * v ≤ Λ * v :=
          mul_le_mul_of_nonneg_right (by dsimp only [Λ]; linarith) hv.le
        linarith [show ((G q₀ - uStar) / ε) * v = (v / ε) * (G q₀ - uStar) by ring]
      exact le_iSup₂_of_le Λ ⟨hΛ_pos.le, le_rfl⟩
        (EReal.coe_le_coe_iff.mpr (by dsimp only [L]; linarith))
  obtain ⟨lamStar, hlam_mem, hlam_eq⟩ := Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (X := E) (Y := Set.Icc 0 Λ) (L := L) ⟨0, le_rfl, hΛ_pos.le⟩ (convex_Icc 0 Λ) isCompact_Icc
    (fun _ _ ↦ (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn)
    (fun _ _ ↦ ⟨hE_conv, fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ a b _ _ _ ↦ by
      dsimp only [L]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith⟩)
    (fun _ _ ↦ (continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
    (fun uv _ ↦ ⟨convex_Icc 0 Λ, fun l₁ _ l₂ _ a b _ _ hab ↦ by
      dsimp only [L]
      simp only [smul_eq_mul]
      have h1 : uv.1 = (a + b) * uv.1 := by rw [hab, one_mul]
      linarith⟩)
  have hpt_le : ∀ q ∈ S, uStar ≤ G q + lamStar * (D q - ε) := fun q hq ↦
    EReal.coe_le_coe_iff.mp
      ((hu_le_sup.trans hlam_eq.symm.le).trans (iInf₂_le (G q, D q - ε) ⟨q, hq, le_rfl, le_rfl⟩))
  have hbdd_L : BddBelow ((fun q ↦ G q + lamStar * (D q - ε)) '' S) :=
    ⟨uStar, by rintro _ ⟨q, hq, rfl⟩; exact hpt_le q hq⟩
  refine ⟨lamStar, hlam_mem.1, hpt_le, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨G q₀, ⟨q₀, hmem₀, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    have h1 := csInf_le hbdd_L ⟨q, hq.1, rfl⟩
    have h2 : lamStar * (D q - ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam_mem.1 (by linarith [hq.2])
    linarith
  · exact le_csInf ⟨_, ⟨q₀, hq₀, rfl⟩⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hpt_le q hq)

private lemma convex_subgrad_on_Ici {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0) :
    ∃ a : ℝ, ∀ t : ℝ, 0 ≤ t → a * (t - 1) ≤ φ t := by
  have hcvx_ioi : ConvexOn ℝ (Set.Ioi 0) φ := hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  refine ⟨fDivSubgrad φ, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hhalf : φ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ 1 := by
      simpa [smul_eq_mul, show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1 = 1 / 2 by norm_num] using
        hcvx.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hs := fDivSubgrad_spec hcvx_ioi h1 (t := 1 / 2) (by norm_num)
    rw [h1, mul_zero, add_zero] at hhalf; linarith
  · exact fDivSubgrad_spec hcvx_ioi h1 hpos

private lemma phi_comp_measurable_of_convex {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) {r : C → ℝ} (hr_meas : Measurable r) (hr_nn : ∀ c, 0 ≤ r c) :
    Measurable (fun c ↦ φ (r c)) := by
  have hcvx_ioi : ConvexOn ℝ (Set.Ioi 0) φ := hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hcont : ContinuousOn φ (Set.Ioi 0) := by simpa using hcvx_ioi.continuousOn_interior
  have heq : (fun c ↦ if 0 < r c then φ (r c) else φ 0) = fun c ↦ φ (r c) := by
    ext c; rcases eq_or_lt_of_le (hr_nn c) with hc0 | hc_pos
    · simp [← hc0]
    · simp [hc_pos]
  rw [← heq]
  exact (hcont.measurable_piecewise continuousOn_const measurableSet_Ioi).comp hr_meas

private lemma integrable_phi_convex_comb_aux {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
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
  refine hdom.mono' hmeas_φ (ae_of_all _ fun c ↦ ?_)
  have hlo := hs₀ _ (hr_mem c)
  have hhi : φ (a * r₁ c + b * r₂ c) ≤ a * φ (r₁ c) + b * φ (r₂ c) :=
    hcvx.2 (hr₁_mem c) (hr₂_mem c) ha hb hab
  have h1 := neg_abs_le (s₀ * (a * r₁ c + b * r₂ c - 1))
  have h2 := abs_nonneg (a * φ (r₁ c) + b * φ (r₂ c))
  have h3 := le_abs_self (a * φ (r₁ c) + b * φ (r₂ c))
  have h4 := abs_nonneg (s₀ * (a * r₁ c + b * r₂ c - 1))
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma convex_comb_expect_and_div {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} {g r₁ r₂ : C → ℝ} (hgm : Measurable g) {M : ℝ} (hg_bd : ∀ c, |g c| ≤ M)
    (hr₁_int : Integrable r₁ p) (hr₂_int : Integrable r₂ p)
    (hφ₁_int : Integrable (fun c ↦ φ (r₁ c)) p) (hφ₂_int : Integrable (fun c ↦ φ (r₂ c)) p)
    {a b : ℝ} (hr₁_sum : ∫ c, r₁ c ∂p = 1) (hr₂_sum : ∫ c, r₂ c ∂p = 1)
    (hab : a + b = 1)
    (hφ_int : Integrable (fun c ↦ φ (a * r₁ c + b * r₂ c)) p)
    (hpt_cvx : ∀ c, φ (a * r₁ c + b * r₂ c) ≤ a * φ (r₁ c) + b * φ (r₂ c)) :
    Integrable (fun c ↦ a * r₁ c + b * r₂ c) p ∧
      ∫ c, (a * r₁ c + b * r₂ c) ∂p = 1 ∧
      ∫ c, (a * r₁ c + b * r₂ c) * g c ∂p ≤ a * ∫ c, r₁ c * g c ∂p + b * ∫ c, r₂ c * g c ∂p ∧
      signedPhiDiv φ p (fun c ↦ a * r₁ c + b * r₂ c) ≤
        a * signedPhiDiv φ p r₁ + b * signedPhiDiv φ p r₂ := by
  have hr_int : Integrable (fun c ↦ a * r₁ c + b * r₂ c) p :=
    (hr₁_int.const_mul a).add (hr₂_int.const_mul b)
  have hsum : ∫ c, (a * r₁ c + b * r₂ c) ∂p = 1 := by
    rw [integral_add (hr₁_int.const_mul a) (hr₂_int.const_mul b), integral_const_mul,
      integral_const_mul, hr₁_sum, hr₂_sum, mul_one, mul_one, hab]
  have hrg₁ := integrable_mul_of_bounded hr₁_int hgm hg_bd
  have hrg₂ := integrable_mul_of_bounded hr₂_int hgm hg_bd
  have hG : ∫ c, (a * r₁ c + b * r₂ c) * g c ∂p =
      a * ∫ c, r₁ c * g c ∂p + b * ∫ c, r₂ c * g c ∂p := by
    rw [integral_congr_ae (ae_of_all _ fun c ↦ show (a * r₁ c + b * r₂ c) * g c =
        a * (r₁ c * g c) + b * (r₂ c * g c) by ring),
      integral_add (hrg₁.const_mul a) (hrg₂.const_mul b), integral_const_mul, integral_const_mul]
  have hD : signedPhiDiv φ p (fun c ↦ a * r₁ c + b * r₂ c) ≤
      a * signedPhiDiv φ p r₁ + b * signedPhiDiv φ p r₂ := by
    rw [signedPhiDiv_def, signedPhiDiv_def, signedPhiDiv_def]
    calc ∫ c, φ (a * r₁ c + b * r₂ c) ∂p ≤ ∫ c, a * φ (r₁ c) + b * φ (r₂ c) ∂p :=
          integral_mono hφ_int ((hφ₁_int.const_mul a).add (hφ₂_int.const_mul b)) hpt_cvx
      _ = a * ∫ c, φ (r₁ c) ∂p + b * ∫ c, φ (r₂ c) ∂p := by
          rw [integral_add (hφ₁_int.const_mul a) (hφ₂_int.const_mul b),
            integral_const_mul, integral_const_mul]
  exact ⟨hr_int, hsum, hG.le, hD⟩

/-- **Step 1 Lagrangian minimax (nonnegative densities and probability balls)**: for convex
`φ` on `[0, ∞)` with `φ 1 = 0`, bounded measurable `g`, and `0 < ε`, strong Lagrangian duality
holds with an attained `0 ≤ lamStar`. -/
theorem theorem1_step1_lagrangian_minimax_nonneg {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {ε m M : ℝ} (hε : 0 < ε) {g : C → ℝ} (hgm : Measurable g)
    (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    ∃ lamStar : ℝ, 0 ≤ lamStar ∧
      (∀ r : C → ℝ, (∀ c, 0 ≤ r c) → Integrable r p → Integrable (fun c ↦ φ (r c)) p →
        ∫ c, r c ∂p = 1 →
        worstCasePhiExpect φ p ε g ≤ ∫ c, r c * g c ∂p + lamStar * (signedPhiDiv φ p r - ε)) ∧
      sInf ((fun r ↦ ∫ c, r c * g c ∂p + lamStar * (signedPhiDiv φ p r - ε)) ''
        {r | (∀ c, 0 ≤ r c) ∧ Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧
          ∫ c, r c ∂p = 1}) = worstCasePhiExpect φ p ε g := by
  let S : Set (C → ℝ) :=
    {r | (∀ c, 0 ≤ r c) ∧ Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1}
  let G : (C → ℝ) → ℝ := fun r ↦ ∫ c, r c * g c ∂p
  let D : (C → ℝ) → ℝ := signedPhiDiv φ p
  have hq₀ : (fun _ : C ↦ (1 : ℝ)) ∈ S :=
    ⟨fun _ ↦ zero_le_one, integrable_const 1, by simp [h1], by simp [probReal_univ]⟩
  have hbdd_u : BddBelow (G '' {r ∈ S | D r ≤ ε}) := ⟨m, by
    rintro _ ⟨r, ⟨⟨hr_nn, hr_int, _, hr_sum⟩, _⟩, rfl⟩
    dsimp only [G]
    calc m = ∫ c, r c * m ∂p := by rw [integral_mul_const, hr_sum, one_mul]
      _ ≤ ∫ c, r c * g c ∂p := integral_mono (hr_int.mul_const m)
          (integrable_mul_of_bounded hr_int hgm (abs_le_max_of_Icc hm hM))
          fun c ↦ mul_le_mul_of_nonneg_left (hm c) (hr_nn c)⟩
  obtain ⟨s₀, hs₀⟩ := convex_subgrad_on_Ici hcvx h1
  have h_cvx : ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ r ∈ S, G r ≤ a * G r₁ + b * G r₂ ∧ D r ≤ a * D r₁ + b * D r₂ := by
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
    have hφ_int := integrable_phi_convex_comb_aux hcvx (fun _ ht ↦ hs₀ _ ht) hr₁.1 hr₂.1
      hr₁.2.1 hr₂.2.1 hr₁.2.2.1 hr₂.2.2.1 ha hb hab hr_nn
      ((phi_comp_measurable_of_convex hcvx hr'_meas
        fun _ ↦ le_max_right _ _).aestronglyMeasurable.congr (hae.symm.fun_comp φ))
    obtain ⟨hr_int, hr_sum, hG, hD⟩ := convex_comb_expect_and_div hgm (abs_le_max_of_Icc hm hM)
      hr₁.2.1 hr₂.2.1 hr₁.2.2.1 hr₂.2.2.1 hr₁.2.2.2 hr₂.2.2.2 hab hφ_int
      fun c ↦ hcvx.2 (mem_Ici.mpr (hr₁.1 c)) (mem_Ici.mpr (hr₂.1 c)) ha hb hab
    exact ⟨r, ⟨hr_nn, hr_int, hφ_int, hr_sum⟩, hG, hD⟩
  obtain ⟨lamStar, hlam_nn, hpt, hinf_eq⟩ :=
    convex_slater_lagrangian_duality S G D (fun _ ↦ 1) hq₀ hε (by simp [D, signedPhiDiv_def, h1])
      hbdd_u h_cvx
  have heq_ball : sInf (G '' {r ∈ S | D r ≤ ε}) = worstCasePhiExpect φ p ε g := by
    rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect (hcvx.subset (Ioi_subset_Ici le_rfl)
        (convex_Ioi 0)) h1 hcont0 hε.le hgm hm hM, nonnegWorstCasePhiExpect_def]
    congr 2; ext r
    dsimp only [S, D]
    simp only [Set.mem_ofPred_eq, mem_nonnegPhiDroBall_iff, mem_signedPhiDroBall_iff, and_assoc]
  rw [heq_ball] at hpt hinf_eq
  exact ⟨lamStar, hlam_nn, fun r h1' h2' h3' h4' ↦ hpt r ⟨h1', h2', h3', h4'⟩, hinf_eq⟩

/-- **Step 1 Lagrangian minimax (signed densities)**: for convex `φ` on `ℝ` with `φ 1 = 0`,
bounded measurable `g`, `0 < ε`, and finite signed-ball infimum, strong Lagrangian duality
holds with an attained `0 ≤ lamStar`. -/
theorem theorem1_step1_lagrangian_minimax_signed {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ Set.univ φ) (h1 : φ 1 = 0)
    {p : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 < ε)
    {g : C → ℝ} (hgm : Measurable g) (hg_bd : ∃ M : ℝ, ∀ c, |g c| ≤ M)
    (hbdd_signed : BddBelow ((fun r ↦ ∫ c, r c * g c ∂p) '' signedPhiDroBall φ p ε)) :
    ∃ lamStar : ℝ, 0 ≤ lamStar ∧
      (∀ r : C → ℝ, Integrable r p → Integrable (fun c ↦ φ (r c)) p → ∫ c, r c ∂p = 1 →
        signedWorstCasePhiExpect φ p ε g ≤
          ∫ c, r c * g c ∂p + lamStar * (signedPhiDiv φ p r - ε)) ∧
      sInf ((fun r ↦ ∫ c, r c * g c ∂p + lamStar * (signedPhiDiv φ p r - ε)) ''
        {r | Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1}) =
        signedWorstCasePhiExpect φ p ε g := by
  obtain ⟨M, hM⟩ := hg_bd
  let S : Set (C → ℝ) := {r | Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1}
  let G : (C → ℝ) → ℝ := fun r ↦ ∫ c, r c * g c ∂p
  let D : (C → ℝ) → ℝ := signedPhiDiv φ p
  have hset : {r ∈ S | D r ≤ ε} = signedPhiDroBall φ p ε := by
    ext r; dsimp only [S, D]; simp only [Set.mem_ofPred_eq, mem_signedPhiDroBall_iff, and_assoc]
  have hq₀ : (fun _ : C ↦ (1 : ℝ)) ∈ S :=
    ⟨integrable_const 1, by simp [h1], by simp [probReal_univ]⟩
  have hbdd_u : BddBelow (G '' {r ∈ S | D r ≤ ε}) := by rw [hset]; exact hbdd_signed
  obtain ⟨s₀, hs₀⟩ := convex_univ_subgrad hcvx 1
  simp only [h1, zero_add] at hs₀
  have hcont : Continuous φ := continuousOn_univ.mp (by simpa using hcvx.continuousOn_interior)
  have h_cvx : ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ r ∈ S, G r ≤ a * G r₁ + b * G r₂ ∧ D r ≤ a * D r₁ + b * D r₂ := by
    intro r₁ hr₁ r₂ hr₂ a b ha hb hab
    let r : C → ℝ := fun c ↦ a * r₁ c + b * r₂ c
    have hr_int : Integrable r p := (hr₁.1.const_mul a).add (hr₂.1.const_mul b)
    have hφ_int := integrable_phi_convex_comb_aux hcvx (fun t _ ↦ hs₀ t) (fun _ ↦ mem_univ _)
      (fun _ ↦ mem_univ _) hr₁.1 hr₂.1 hr₁.2.1 hr₂.2.1 ha hb hab (fun _ ↦ mem_univ _)
      ((hcont.measurable.comp hr_int.aemeasurable.measurable_mk).aestronglyMeasurable.congr
        (hr_int.aemeasurable.ae_eq_mk.symm.fun_comp φ))
    obtain ⟨_, hr_sum, hG, hD⟩ := convex_comb_expect_and_div hgm hM hr₁.1 hr₂.1
      hr₁.2.1 hr₂.2.1 hr₁.2.2 hr₂.2.2 hab hφ_int
      fun c ↦ hcvx.2 (mem_univ (r₁ c)) (mem_univ (r₂ c)) ha hb hab
    exact ⟨r, ⟨hr_int, hφ_int, hr_sum⟩, hG, hD⟩
  obtain ⟨lamStar, hlam_nn, hpt, hinf_eq⟩ :=
    convex_slater_lagrangian_duality S G D (fun _ ↦ 1) hq₀ hε (by simp [D, signedPhiDiv_def, h1])
      hbdd_u h_cvx
  have heq_ball : sInf (G '' {r ∈ S | D r ≤ ε}) = signedWorstCasePhiExpect φ p ε g := by
    rw [hset, signedWorstCasePhiExpect_def]
  rw [heq_ball] at hpt hinf_eq
  exact ⟨lamStar, hlam_nn, fun r h1' h2' h3' ↦ hpt r ⟨h1', h2', h3'⟩, hinf_eq⟩

end LagrangianMinimax

end Papers.arxiv_2203_02128

end

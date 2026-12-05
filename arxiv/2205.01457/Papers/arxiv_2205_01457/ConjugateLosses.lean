module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v2),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Conjugate Loss Functions and One-Dimensional Dual Problems

Formalization of the scalar loss functions, Legendre–Fenchel conjugates and biconjugates,
1-Lipschitz bounds, and one-dimensional dual maximization and bracketing results:
`halfSquaredLoss`, `Real.softplus` (`-Real.binEntropy` + `erealIndicator`, `logisticDual`,
`logisticDualDeriv`), `Real.relu`, and `absLoss`. All theorems use standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). (In the source paper's prose proof for the
logistic dual, `+ ln(1 + s)` is a minor typo for `+ ln(1 - s)` as in its defining dual and code.)
-/

public section

namespace Papers.arxiv_2205_01457

noncomputable section

open Filter Set Topology
open scoped NNReal

/-! ### Private conjugation and convexity helpers -/

section Helpers

private lemma fenchelConjugate_real_le {f : ℝ → ℝ} {s c : ℝ} (h : ∀ z : ℝ, z * s - f z ≤ c) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (f z : EReal)) s ≤ (c : EReal) :=
  TauCeti.fenchelConjugate_le (innerₗ ℝ) fun z ↦ by
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm s z, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]; exact h z

private lemma le_fenchelConjugate_real {f : ℝ → ℝ} {s : ℝ} (z : ℝ) :
    ((z * s - f z : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (f z : EReal)) s := by
  have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun z ↦ (f z : EReal)) z s
  rwa [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm s z, ← EReal.coe_sub] at h

private lemma fenchelConjugate_real_eq_top (f : ℝ → ℝ) (s : ℝ)
    (h : ∀ r : ℝ, ∃ z : ℝ, r ≤ z * s - f z) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (f z : EReal)) s = ⊤ := by
  rw [← top_le_iff]
  have hle (r : ℝ) : (r : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (f z : EReal)) s :=
    let ⟨z, hz⟩ := h r; (EReal.coe_le_coe_iff.mpr hz).trans (le_fenchelConjugate_real z)
  generalize TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (f z : EReal)) s = x at hle ⊢
  induction x using EReal.rec with
  | bot => exact absurd (hle 0) (by simp)
  | coe a => have h1 := hle (a + 1); norm_cast at h1; linarith
  | top => exact le_rfl

private lemma fenchelConjugate_real_eq_zero {f : ℝ → ℝ} {s : ℝ}
    (hf : TauCeti.IsProper (fun z ↦ (f z : EReal))) (hle : ∀ z : ℝ, z * s - f z ≤ 0)
    (happrox : ∀ ε > (0 : ℝ), ∃ z : ℝ, -ε ≤ z * s - f z) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (f z : EReal)) s = 0 := by
  refine le_antisymm (fenchelConjugate_real_le hle) (le_of_not_gt fun hlt ↦ ?_)
  have hne := TauCeti.IsProper.fenchelConjugate_ne_bot (innerₗ ℝ) hf s
  generalize hfc : TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (f z : EReal)) s = x at hlt hne
  induction x using EReal.rec with
  | bot => exact hne rfl
  | top => simp at hlt
  | coe a =>
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
    obtain ⟨z, hz⟩ := happrox (-a / 2) (by linarith)
    have ht := hfc ▸ le_fenchelConjugate_real (f := f) (s := s) z
    rw [EReal.coe_le_coe_iff] at ht; linarith

private lemma linear_ray_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ z ≥ (0 : ℝ), b ≤ a * z :=
  ⟨max 0 (b / a), le_max_left _ _,
    by nlinarith [le_max_right 0 (b / a), mul_div_cancel₀ b ha.ne']⟩

private lemma linear_ray_neg {a : ℝ} (ha : a < 0) (b : ℝ) : ∃ z ≤ (0 : ℝ), b ≤ a * z :=
  ⟨min 0 (b / a), min_le_left _ _,
    by nlinarith [min_le_right 0 (b / a), mul_div_cancel₀ b ha.ne]⟩

private lemma convex_epigraph_coe_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  convert hf.convex_epigraph using 1; ext p; simp [EReal.coe_le_coe_iff]

private lemma fenchelConjugate_biconjugate_real {f : ℝ → ℝ} {g : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous (fun w ↦ (f w : EReal)))
    (hconj : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (f w : EReal)) s = g s)
    (z : ℝ) : TauCeti.fenchelConjugate (innerₗ ℝ) g z = (f z : EReal) := by
  have hbm := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc
    (fun w ↦ EReal.coe_ne_bot (f w))
  rw [funext hconj] at hbm; exact congrFun hbm z

private lemma fenchelConjugate_eq_erealIndicator_Icc {f : ℝ → ℝ} {a b s : ℝ} (h0 : f 0 = 0)
    (hle : s ∈ Set.Icc a b → ∀ z, z * s - f z ≤ 0)
    (htop : s ∉ Set.Icc a b → ∀ r : ℝ, ∃ z, r ≤ z * s - f z) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (f z : EReal)) s =
      TauCeti.erealIndicator (Set.Icc a b) s := by
  by_cases hs : s ∈ Set.Icc a b
  · rw [TauCeti.erealIndicator_of_mem hs]
    exact le_antisymm (fenchelConjugate_real_le (hle hs))
      (by simpa [h0] using le_fenchelConjugate_real (f := f) (s := s) 0)
  · rw [TauCeti.erealIndicator_of_notMem hs]; exact fenchelConjugate_real_eq_top f s (htop hs)

end Helpers

/-! ### Half-squared loss and non-compact dyadic bracketing -/

section HalfSquared

/-- The half-squared loss function `z ↦ z ^ 2 / 2`. -/
def halfSquaredLoss (z : ℝ) : ℝ := z ^ 2 / 2

/-- Function-valued defining equation for `halfSquaredLoss`. -/
theorem halfSquaredLoss_def : halfSquaredLoss = fun z ↦ z ^ 2 / 2 := by rfl

/-- Pointwise evaluation formula for `halfSquaredLoss`. -/
@[simp] theorem halfSquaredLoss_apply (z : ℝ) : halfSquaredLoss z = z ^ 2 / 2 := by rfl

/-- The extended-real half-squared loss is proper. -/
theorem isProper_halfSquaredLoss : TauCeti.IsProper (fun z ↦ (halfSquaredLoss z : EReal)) :=
  TauCeti.isProper_coe halfSquaredLoss

/-- `halfSquaredLoss` is continuous on `ℝ`. -/
theorem continuous_halfSquaredLoss : Continuous halfSquaredLoss := by
  rw [halfSquaredLoss_def]; exact (continuous_pow 2).div_const 2

/-- The extended-real half-squared loss is lower semicontinuous. -/
theorem lowerSemicontinuous_halfSquaredLoss_ereal :
    LowerSemicontinuous (fun z ↦ (halfSquaredLoss z : EReal)) :=
  (EReal.continuous_coe_iff.mpr continuous_halfSquaredLoss).lowerSemicontinuous

/-- `halfSquaredLoss` has derivative `z` at every `z : ℝ`. -/
theorem hasDerivAt_halfSquaredLoss (z : ℝ) : HasDerivAt halfSquaredLoss z z := by
  rw [halfSquaredLoss_def]; exact ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by norm_num)

/-- `halfSquaredLoss` is strictly convex on `ℝ`. -/
theorem strictConvexOn_halfSquaredLoss : StrictConvexOn ℝ Set.univ halfSquaredLoss :=
  StrictMono.strictConvexOn_univ_of_deriv continuous_halfSquaredLoss <| by
    rw [show deriv halfSquaredLoss = id from funext fun z ↦ (hasDerivAt_halfSquaredLoss z).deriv]
    exact strictMono_id

/-- `halfSquaredLoss` is convex on `ℝ`. -/
theorem convexOn_halfSquaredLoss : ConvexOn ℝ Set.univ halfSquaredLoss :=
  strictConvexOn_halfSquaredLoss.convexOn

/-- The real epigraph of the extended-real half-squared loss is convex. -/
theorem convex_epigraph_halfSquaredLoss :
    Convex ℝ {p : ℝ × ℝ | (halfSquaredLoss p.1 : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_coe_of_convexOn convexOn_halfSquaredLoss

/-- The half-squared loss is self-conjugate under the real inner-product pairing. -/
theorem fenchelConjugate_halfSquaredLoss (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (halfSquaredLoss z : EReal)) s =
      (halfSquaredLoss s : EReal) :=
  le_antisymm (fenchelConjugate_real_le fun z ↦ by
      simp only [halfSquaredLoss_apply]; nlinarith [sq_nonneg (z - s)])
    (by simpa [halfSquaredLoss_apply, show s * s - s ^ 2 / 2 = s ^ 2 / 2 from by ring] using
      le_fenchelConjugate_real (f := halfSquaredLoss) (s := s) s)

/-- Characterization of global maximizers of `-((1 + α) / 2) * s ^ 2 + β * s` for `0 < 1 + α`. -/
theorem halfSquared_dual_isMaxOn_iff {α : ℝ} (hα : 0 < 1 + α) (β s : ℝ) :
    IsMaxOn (fun s ↦ -((1 + α) / 2) * s ^ 2 + β * s) Set.univ s ↔ s = β / (1 + α) := by
  have hid (x : ℝ) : -((1 + α) / 2) * (β / (1 + α)) ^ 2 + β * (β / (1 + α)) -
      (-((1 + α) / 2) * x ^ 2 + β * x) = ((1 + α) / 2) * (x - β / (1 + α)) ^ 2 := by
    field_simp [hα.ne']; ring
  rw [isMaxOn_iff]; refine ⟨fun hs ↦ ?_, fun h x _ ↦ ?_⟩
  · have hle := hs (β / (1 + α)) (Set.mem_univ _)
    have h0 : ((1 + α) / 2) * (s - β / (1 + α)) ^ 2 = 0 :=
      le_antisymm (by linarith [hid s]) (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (by positivity)))
  · rw [h]; nlinarith [hid x, mul_nonneg (half_pos hα).le (sq_nonneg (x - β / (1 + α)))]

/-- For `0 < 1 + α`, `β / (1 + α)` is the unique global maximizer of the half-squared dual. -/
theorem halfSquared_dual_argmax {α : ℝ} (hα : 0 < 1 + α) (β : ℝ) :
    ∃! sStar : ℝ, IsMaxOn (fun s ↦ -((1 + α) / 2) * s ^ 2 + β * s) Set.univ sStar :=
  ⟨β / (1 + α), (halfSquared_dual_isMaxOn_iff hα β _).mpr rfl,
    fun s hs ↦ (halfSquared_dual_isMaxOn_iff hα β s).mp hs⟩

/-- Every real point lies in `(-(2 : ℝ) ^ j, (2 : ℝ) ^ j)` for some `j : ℕ`. -/
theorem exists_dyadic_bracket (sStar : ℝ) :
    ∃ j : ℕ, -(2 : ℝ) ^ j < sStar ∧ sStar < (2 : ℝ) ^ j :=
  let ⟨j, hj⟩ := pow_unbounded_of_one_lt |sStar| one_lt_two; ⟨j, abs_lt.mp hj⟩

/-- For strictly decreasing `q'` vanishing at `sStar`, some `-(2 : ℝ) ^ j` makes `q'` positive. -/
theorem exists_dyadic_pos_of_strictAnti {q' : ℝ → ℝ} {sStar : ℝ}
    (hanti : StrictAnti q') (hz : q' sStar = 0) : ∃ j : ℕ, 0 < q' (-(2 : ℝ) ^ j) :=
  let ⟨j, hj, _⟩ := exists_dyadic_bracket sStar; ⟨j, hz ▸ hanti hj⟩

/-- For strictly decreasing `q'` vanishing at `sStar`, some `(2 : ℝ) ^ j` makes `q'` negative. -/
theorem exists_dyadic_neg_of_strictAnti {q' : ℝ → ℝ} {sStar : ℝ}
    (hanti : StrictAnti q') (hz : q' sStar = 0) : ∃ j : ℕ, q' ((2 : ℝ) ^ j) < 0 :=
  let ⟨j, _, hj⟩ := exists_dyadic_bracket sStar; ⟨j, hz ▸ hanti hj⟩

/-- Any `[l, u]` with `0 < q' l` and `q' u < 0` for strictly decreasing `q'` encloses `sStar`. -/
theorem mem_Ioo_of_strictAnti_root {q' : ℝ → ℝ} {sStar l u : ℝ}
    (hanti : StrictAnti q') (hz : q' sStar = 0) (hl : 0 < q' l) (hu : q' u < 0) :
    l < sStar ∧ sStar < u :=
  ⟨not_le.mp fun h ↦ by linarith [hanti.antitone h],
   not_le.mp fun h ↦ by linarith [hanti.antitone h]⟩

end HalfSquared

/-! ### Logistic loss (`Real.softplus`) and binary negative entropy (`-Real.binEntropy`) -/

section Logistic

private lemma softplus_eq_add_neg (z : ℝ) : Real.softplus z = z + Real.softplus (-z) := by
  simp only [Real.softplus_def]
  have h : 1 + Real.exp z = Real.exp z * (1 + Real.exp (-z)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
  rw [h, Real.log_mul (Real.exp_ne_zero z) (by positivity), Real.log_exp]

private lemma neg_softplus_log_ge {ε : ℝ} (hε : 0 < ε) :
    -ε ≤ -Real.softplus (Real.log ε) := by
  rw [Real.softplus_def, Real.exp_log hε]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ε)]

private lemma neg_binEntropy_eq (s : ℝ) :
    -Real.binEntropy s = s * Real.log s + (1 - s) * Real.log (1 - s) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_eq_neg]
  ring

/-- The extended-real softplus loss is proper. -/
theorem isProper_softplus : TauCeti.IsProper (fun z ↦ (Real.softplus z : EReal)) :=
  TauCeti.isProper_coe Real.softplus

/-- The extended-real softplus loss is lower semicontinuous. -/
theorem lowerSemicontinuous_softplus_ereal :
    LowerSemicontinuous (fun z ↦ (Real.softplus z : EReal)) :=
  (EReal.continuous_coe_iff.mpr Real.continuous_softplus).lowerSemicontinuous

/-- Equivalence between `exp z / (1 + exp z)` and `(1 + exp (-z))⁻¹`. -/
theorem exp_div_one_add_exp_eq_inv (z : ℝ) :
    Real.exp z / (1 + Real.exp z) = (1 + Real.exp (-z))⁻¹ := by
  have h1 : 1 + Real.exp z ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-z) ≠ 0 := by positivity
  rw [Real.exp_neg] at h2 ⊢; field_simp [Real.exp_ne_zero z]; ring

/-- `Real.softplus` has derivative `(1 + Real.exp (-z))⁻¹` at every `z : ℝ`. -/
theorem hasDerivAt_softplus_inv (z : ℝ) :
    HasDerivAt Real.softplus (1 + Real.exp (-z))⁻¹ z :=
  exp_div_one_add_exp_eq_inv z ▸ Real.hasDerivAt_softplus z

/-- `Real.softplus` is strictly convex on `ℝ`. -/
theorem strictConvexOn_softplus : StrictConvexOn ℝ Set.univ Real.softplus :=
  StrictMono.strictConvexOn_univ_of_deriv Real.continuous_softplus <| by
    rw [show deriv Real.softplus = fun z ↦ (1 + Real.exp (-z))⁻¹ from
      funext fun z ↦ (hasDerivAt_softplus_inv z).deriv]
    exact fun w z hwz ↦ (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (by linarith [Real.exp_strictMono (neg_lt_neg hwz)])

/-- The real epigraph of the extended-real softplus loss is convex. -/
theorem convex_epigraph_softplus :
    Convex ℝ {p : ℝ × ℝ | (Real.softplus p.1 : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_coe_of_convexOn Real.convexOn_softplus

/-- The extended-real binary negative entropy `s ↦ (-Real.binEntropy s : EReal) + δ_{[0,1]}(s)`
is proper. -/
theorem isProper_neg_binEntropy_add_indicator :
    TauCeti.IsProper (fun s ↦ ((-Real.binEntropy s : ℝ) : EReal) +
      TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1) s) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun s ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
    TauCeti.erealIndicator_ne_bot _ _⟩, 0, ?_⟩
  simp

/-- The Legendre–Fenchel conjugate of `Real.softplus` is
`s ↦ (-Real.binEntropy s : EReal) + TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1) s`. -/
theorem fenchelConjugate_softplus (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (Real.softplus z : EReal)) s =
      ((-Real.binEntropy s : ℝ) : EReal) + TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1) s := by
  rcases lt_trichotomy s 0 with hs₀ | rfl | hs₀
  · have hnm : s ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ not_le.mpr hs₀ h.1
    rw [TauCeti.erealIndicator_of_notMem hnm, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    refine fenchelConjugate_real_eq_top Real.softplus s fun r ↦ ?_
    obtain ⟨z, hz0, hzr⟩ := linear_ray_neg hs₀ (r + Real.log 2)
    have hlog : Real.softplus z ≤ Real.log 2 := by
      rw [Real.softplus_def]
      exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.mpr hz0])
    exact ⟨z, by linarith⟩
  · rw [TauCeti.erealIndicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩, add_zero,
      Real.binEntropy_zero, neg_zero, EReal.coe_zero]
    exact fenchelConjugate_real_eq_zero isProper_softplus
      (fun z ↦ by simpa using (Real.softplus_pos z).le) fun ε hε ↦
        ⟨Real.log ε, by simpa using neg_softplus_log_ge hε⟩
  · rcases lt_trichotomy s 1 with hs₁ | rfl | hs₁
    · rw [TauCeti.erealIndicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hs₀.le, hs₁.le⟩, add_zero]
      have h1s : 0 < 1 - s := sub_pos.mpr hs₁
      set z₀ := Real.log (s / (1 - s))
      have he : Real.exp z₀ = s / (1 - s) := Real.exp_log (div_pos hs₀ h1s)
      have hval : z₀ * s - Real.softplus z₀ = -Real.binEntropy s := by
        rw [Real.softplus_def, show 1 + Real.exp z₀ = (1 - s)⁻¹ by rw [he]; field_simp; ring,
          Real.log_inv, show z₀ = Real.log (s / (1 - s)) from rfl,
          Real.log_div hs₀.ne' h1s.ne', neg_binEntropy_eq]
        ring
      refine le_antisymm (fenchelConjugate_real_le fun z ↦ ?_)
        (hval ▸ le_fenchelConjugate_real (f := Real.softplus) (s := s) z₀)
      have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Real.exp_pos (z - z₀)) zero_lt_one
        hs₀.le h1s.le (by ring)
      have hcomb : s * Real.exp (z - z₀) + (1 - s) = (1 + Real.exp z) / (1 + Real.exp z₀) := by
        rw [Real.exp_sub, he]; field_simp; ring
      simp only [smul_eq_mul, Real.log_exp, Real.log_one, mul_zero, add_zero, mul_one] at hc
      rw [hcomb, Real.log_div (by positivity) (by positivity)] at hc
      simp only [Real.softplus_def] at hval ⊢; linarith
    · rw [TauCeti.erealIndicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨zero_le_one, le_rfl⟩, add_zero,
        Real.binEntropy_one, neg_zero, EReal.coe_zero]
      exact fenchelConjugate_real_eq_zero isProper_softplus
        (fun z ↦ by rw [mul_one, softplus_eq_add_neg]; linarith [Real.softplus_pos (-z)])
        fun ε hε ↦ ⟨-Real.log ε, by
          rw [mul_one, softplus_eq_add_neg, neg_neg]; linarith [neg_softplus_log_ge hε]⟩
    · have hnm : s ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ not_le.mpr hs₁ h.2
      rw [TauCeti.erealIndicator_of_notMem hnm, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      refine fenchelConjugate_real_eq_top Real.softplus s fun r ↦ ?_
      obtain ⟨z, hz0, hzr⟩ := linear_ray_pos (sub_pos.mpr hs₁) (r + Real.log 2)
      have hlog : Real.softplus z ≤ z + Real.log 2 := by
        rw [softplus_eq_add_neg, Real.softplus_def]
        linarith [Real.log_le_log (by positivity)
          (show 1 + Real.exp (-z) ≤ 2 by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz0)])]
      exact ⟨z, by linarith [show z * s - z = (s - 1) * z from by ring]⟩

/-- Biconjugate identity: the conjugate of the extended-real binary negative entropy recovers
`Real.softplus`. -/
theorem fenchelConjugate_neg_binEntropy_add_indicator (z : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun s ↦ ((-Real.binEntropy s : ℝ) : EReal) +
          TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1) s) z =
      (Real.softplus z : EReal) :=
  fenchelConjugate_biconjugate_real convex_epigraph_softplus
    lowerSemicontinuous_softplus_ereal fenchelConjugate_softplus z

/-- The extended-real binary negative entropy is lower semicontinuous. -/
theorem lowerSemicontinuous_neg_binEntropy_add_indicator :
    LowerSemicontinuous (fun s ↦ ((-Real.binEntropy s : ℝ) : EReal) +
      TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1) s) := by
  rw [← funext fenchelConjugate_softplus]
  exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _

/-- The real epigraph of the extended-real binary negative entropy is convex. -/
theorem convex_epigraph_neg_binEntropy_add_indicator :
    Convex ℝ {p : ℝ × ℝ | ((-Real.binEntropy p.1 : ℝ) : EReal) +
      TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1) p.1 ≤ (p.2 : EReal)} := by
  simp_rw [← fenchelConjugate_softplus]
  exact TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) _

end Logistic

/-! ### Logistic one-dimensional dual maximization and bisection -/

section LogisticDual

/-- The one-dimensional logistic dual objective on `[0, 1]`:
`s ↦ -(α / 2) * s ^ 2 + β * s + Real.binEntropy s`. -/
def logisticDual (α β s : ℝ) : ℝ := -(α / 2) * s ^ 2 + β * s + Real.binEntropy s

/-- Function-valued defining equation for `logisticDual α β`. -/
theorem logisticDual_def (α β : ℝ) :
    logisticDual α β = fun s ↦ -(α / 2) * s ^ 2 + β * s + Real.binEntropy s := by rfl

/-- Pointwise evaluation formula for `logisticDual`. -/
@[simp] theorem logisticDual_apply (α β s : ℝ) :
    logisticDual α β s = -(α / 2) * s ^ 2 + β * s + Real.binEntropy s := by rfl

/-- The derivative of `logisticDual α β` on `(0, 1)`. -/
def logisticDualDeriv (α β s : ℝ) : ℝ := -α * s + β + Real.log (1 - s) - Real.log s

/-- Function-valued defining equation for `logisticDualDeriv α β`. -/
theorem logisticDualDeriv_def (α β : ℝ) :
    logisticDualDeriv α β = fun s ↦ -α * s + β + Real.log (1 - s) - Real.log s := by rfl

/-- Pointwise evaluation formula for `logisticDualDeriv`. -/
@[simp] theorem logisticDualDeriv_apply (α β s : ℝ) :
    logisticDualDeriv α β s = -α * s + β + Real.log (1 - s) - Real.log s := by rfl

/-- `logisticDual α β` is continuous on `[0, 1]`. -/
theorem continuousOn_logisticDual (α β : ℝ) : ContinuousOn (logisticDual α β) (Set.Icc 0 1) := by
  rw [logisticDual_def]
  exact (((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).add
    Real.binEntropy_continuous).continuousOn

/-- At every `s ∈ (0, 1)`, `logisticDual α β` has derivative `logisticDualDeriv α β s`. -/
theorem hasDerivAt_logisticDual {α β s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    HasDerivAt (logisticDual α β) (logisticDualDeriv α β s) s := by
  rw [logisticDual_def, logisticDualDeriv_apply]
  have hq : HasDerivAt (fun x : ℝ ↦ -(α / 2) * x ^ 2 + β * x) (-α * s + β) s :=
    (((hasDerivAt_pow 2 s).const_mul (-(α / 2))).add
      ((hasDerivAt_id s).const_mul β)).congr_deriv (by norm_num; ring)
  exact (hq.add (Real.hasDerivAt_binEntropy hs₀.ne' hs₁.ne)).congr_deriv (by ring)

/-- `logisticDualDeriv α β` is continuous on `(0, 1)`. -/
theorem continuousOn_logisticDualDeriv (α β : ℝ) :
    ContinuousOn (logisticDualDeriv α β) (Set.Ioo 0 1) := by
  rw [logisticDualDeriv_def]; intro s hs
  exact ((((continuous_const.mul continuous_id).add continuous_const).continuousAt.add
    ((Real.continuousAt_log (sub_pos.mpr hs.2).ne').comp
      (continuous_const.sub continuous_id).continuousAt)).sub
    (Real.continuousAt_log hs.1.ne')).continuousWithinAt

/-- `logisticDualDeriv α β` is strictly decreasing on `(0, 1)` whenever `0 ≤ α`. -/
theorem strictAntiOn_logisticDualDeriv {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    StrictAntiOn (logisticDualDeriv α β) (Set.Ioo 0 1) := fun x hx y hy hxy ↦ by
  simp only [logisticDualDeriv_apply]
  have hmul : α * x ≤ α * y := mul_le_mul_of_nonneg_left hxy.le hα
  linarith [Real.log_lt_log (sub_pos.mpr hy.2) (sub_lt_sub_left hxy 1), Real.log_lt_log hx.1 hxy]

/-- `logisticDual α β` is strictly concave on `[0, 1]` whenever `0 ≤ α`. -/
theorem strictConcaveOn_logisticDual {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (logisticDual α β) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) (continuousOn_logisticDual α β) ?_
  rw [interior_Icc]; intro x hx y hy hxy
  rw [(hasDerivAt_logisticDual hx.1 hx.2).deriv, (hasDerivAt_logisticDual hy.1 hy.2).deriv]
  exact strictAntiOn_logisticDualDeriv hα β hx hy hxy

/-- As `s → 0⁺`, `logisticDualDeriv α β s` diverges to `+∞`. -/
theorem tendsto_logisticDualDeriv_nhdsGT_zero (α β : ℝ) :
    Tendsto (logisticDualDeriv α β) (𝓝[>] 0) atTop := by
  have hcont : ContinuousAt (fun s : ℝ ↦ -α * s + β + Real.log (1 - s)) 0 :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.add
      ((Real.continuousAt_log (by norm_num)).comp
        (continuous_const.sub continuous_id).continuousAt)
  exact ((hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).add_atTop
    (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).congr
    fun s ↦ by simp [logisticDualDeriv_apply, sub_eq_add_neg]

/-- As `s → 1⁻`, `logisticDualDeriv α β s` diverges to `-∞`. -/
theorem tendsto_logisticDualDeriv_nhdsLT_one (α β : ℝ) :
    Tendsto (logisticDualDeriv α β) (𝓝[<] 1) atBot := by
  have hcont : ContinuousAt (fun s : ℝ ↦ -α * s + β - Real.log s) 1 :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.sub
      (Real.continuousAt_log one_ne_zero)
  have hmap : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have h : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
            (continuous_const.sub continuous_id).tendsto 1
          rw [sub_self] at h; exact h.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr hs)
  exact ((hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))).add_atBot
    (Real.tendsto_log_nhdsGT_zero.comp hmap)).congr fun s ↦ by
      dsimp only [Function.comp_apply]; rw [logisticDualDeriv_apply]; ring

/-- Existence of dyadic bisection endpoints `2⁻¹ ^ k₁` and `1 - 2⁻¹ ^ k₂` in `(0, 1)`. -/
theorem exists_logistic_bisection_bracket (α β : ℝ) :
    ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ 1 ≤ k₂ ∧
      0 < logisticDualDeriv α β (2⁻¹ ^ k₁) ∧ logisticDualDeriv α β (1 - 2⁻¹ ^ k₂) < 0 := by
  have ht0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
  have hp0 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
      (Eventually.of_forall fun k ↦ show (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) by positivity)
  have hp1 : Tendsto (fun k : ℕ ↦ 1 - (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht0)
      (Eventually.of_forall fun _ ↦ sub_lt_self 1 (by positivity))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp
    (((tendsto_logisticDualDeriv_nhdsGT_zero α β).comp hp0) (eventually_gt_atTop 0))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp
    (((tendsto_logisticDualDeriv_nhdsLT_one α β).comp hp1) (eventually_lt_atBot 0))
  exact ⟨n₁ + 1, n₂ + 1, by omega, by omega, hn₁ n₁ le_rfl, hn₂ n₂ le_rfl⟩

/-- For `0 ≤ α`, `logisticDualDeriv α β` has a unique zero in `(0, 1)`. -/
theorem existsUnique_logisticDualDeriv_eq_zero {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ∃! sStar ∈ Set.Ioo (0 : ℝ) 1, logisticDualDeriv α β sStar = 0 := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hl_pos, hu_neg⟩ := exists_logistic_bisection_bracket α β
  set l := (2⁻¹ : ℝ) ^ k₁; set u := 1 - (2⁻¹ : ℝ) ^ k₂
  have hl_mem : l ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩
  have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)),
      sub_lt_self 1 (by positivity)⟩
  have hanti := strictAntiOn_logisticDualDeriv hα β
  have hlu : l < u := not_le.mp fun hle ↦ by linarith [hanti.antitoneOn hu_mem hl_mem hle]
  have hsub : Set.Icc l u ⊆ Set.Ioo 0 1 := fun x hx ↦
    ⟨lt_of_lt_of_le hl_mem.1 hx.1, lt_of_le_of_lt hx.2 hu_mem.2⟩
  obtain ⟨sStar, hs_mem, hs_zero⟩ := intermediate_value_Icc' hlu.le
    ((continuousOn_logisticDualDeriv α β).mono hsub) ⟨hu_neg.le, hl_pos.le⟩
  refine ⟨sStar, ⟨hsub hs_mem, hs_zero⟩, fun y ⟨hy_mem, hy_zero⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hy | hy
  · exact absurd (hanti hy_mem (hsub hs_mem) hy) (by linarith)
  · exact absurd (hanti (hsub hs_mem) hy_mem hy) (by linarith)

private lemma logisticDual_lt_of_deriv_eq_zero {α : ℝ} (hα : 0 ≤ α) {β sStar x : ℝ}
    (hs₀ : 0 < sStar) (hs₁ : sStar < 1) (hzero : logisticDualDeriv α β sStar = 0)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hne : x ≠ sStar) :
    logisticDual α β x < logisticDual α β sStar := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (logisticDual α β) (logisticDualDeriv α β)
      hlt ((continuousOn_logisticDual α β).mono (Set.Icc_subset_Icc hx.1 hs₁.le))
      fun y hy ↦ hasDerivAt_logisticDual (lt_of_le_of_lt hx.1 hy.1) (lt_trans hy.2 hs₁)
    have hp : 0 < logisticDualDeriv α β c := hzero ▸ strictAntiOn_logisticDualDeriv hα β
      ⟨lt_of_le_of_lt hx.1 hc.1, lt_trans hc.2 hs₁⟩ ⟨hs₀, hs₁⟩ hc.2
    rw [hs, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hp; linarith
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (logisticDual α β) (logisticDualDeriv α β)
      hgt ((continuousOn_logisticDual α β).mono (Set.Icc_subset_Icc hs₀.le hx.2))
      fun y hy ↦ hasDerivAt_logisticDual (lt_trans hs₀ hy.1) (lt_of_lt_of_le hy.2 hx.2)
    have hn : logisticDualDeriv α β c < 0 := hzero ▸ strictAntiOn_logisticDualDeriv hα β
      ⟨hs₀, hs₁⟩ ⟨lt_trans hs₀ hc.1, lt_of_lt_of_le hc.2 hx.2⟩ hc.1
    rw [hs, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at hn; linarith

private lemma isMaxOn_logisticDual_of_deriv_eq_zero {α : ℝ} (hα : 0 ≤ α) {β sStar : ℝ}
    (hs₀ : 0 < sStar) (hs₁ : sStar < 1) (hzero : logisticDualDeriv α β sStar = 0) :
    IsMaxOn (logisticDual α β) (Set.Icc 0 1) sStar :=
  isMaxOn_iff.mpr fun x hx ↦ if hne : x = sStar then hne ▸ le_rfl
    else (logisticDual_lt_of_deriv_eq_zero hα hs₀ hs₁ hzero hx hne).le

/-- For `0 ≤ α`, `logisticDual α β` has a unique maximizer on `[0, 1]`, lying in `(0, 1)`. -/
theorem existsUnique_logisticDual_argmax {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ∃! sStar ∈ Set.Ioo (0 : ℝ) 1, IsMaxOn (logisticDual α β) (Set.Icc 0 1) sStar := by
  obtain ⟨sStar, ⟨hs_mem, hs_zero⟩, _⟩ := existsUnique_logisticDualDeriv_eq_zero hα β
  refine ⟨sStar, ⟨hs_mem, isMaxOn_logisticDual_of_deriv_eq_zero hα hs_mem.1 hs_mem.2 hs_zero⟩,
    fun y ⟨hy_mem, hy_max⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hlt := logisticDual_lt_of_deriv_eq_zero hα hs_mem.1 hs_mem.2 hs_zero
    (Set.Ioo_subset_Icc_self hy_mem) hne
  linarith [isMaxOn_iff.mp hy_max sStar (Set.Ioo_subset_Icc_self hs_mem)]

/-- On `(0, 1)`, `sStar` maximizes `logisticDual α β` over `[0, 1]` iff `q' sStar = 0`. -/
theorem isMaxOn_logisticDual_iff_deriv_eq_zero {α : ℝ} (hα : 0 ≤ α) {β sStar : ℝ}
    (hs : sStar ∈ Set.Ioo (0 : ℝ) 1) :
    IsMaxOn (logisticDual α β) (Set.Icc 0 1) sStar ↔ logisticDualDeriv α β sStar = 0 := by
  refine ⟨fun hmax ↦ by_contra fun hne ↦ ?_, isMaxOn_logisticDual_of_deriv_eq_zero hα hs.1 hs.2⟩
  obtain ⟨s₀, ⟨hs₀_mem, hs₀_zero⟩, _⟩ := existsUnique_logisticDualDeriv_eq_zero hα β
  have hlt := logisticDual_lt_of_deriv_eq_zero hα hs₀_mem.1 hs₀_mem.2 hs₀_zero
    (Set.Ioo_subset_Icc_self hs) (fun h ↦ hne (h ▸ hs₀_zero))
  linarith [isMaxOn_iff.mp hmax s₀ (Set.Ioo_subset_Icc_self hs₀_mem)]

/-- Any bracket `[l, u] ⊆ (0, 1)` with `0 < q' l` and `q' u < 0` strictly contains `sStar`. -/
theorem logistic_bisection_bracket_contains {α : ℝ} (hα : 0 ≤ α) {β sStar l u : ℝ}
    (hs : sStar ∈ Set.Ioo (0 : ℝ) 1) (hmax : IsMaxOn (logisticDual α β) (Set.Icc 0 1) sStar)
    (hl_mem : l ∈ Set.Ioo (0 : ℝ) 1) (hu_mem : u ∈ Set.Ioo (0 : ℝ) 1)
    (hl : 0 < logisticDualDeriv α β l) (hu : logisticDualDeriv α β u < 0) :
    l < sStar ∧ sStar < u := by
  have hz := (isMaxOn_logisticDual_iff_deriv_eq_zero hα hs).mp hmax
  have hanti := strictAntiOn_logisticDualDeriv hα β
  exact ⟨not_le.mp fun h ↦ by linarith [hanti.antitoneOn hs hl_mem h],
    not_le.mp fun h ↦ by linarith [hanti.antitoneOn hu_mem hs h]⟩

end LogisticDual

/-! ### Hinge / ReLU loss (`Real.relu`) and box-constrained quadratic dual -/

section Hinge

/-- The extended-real `Real.relu` loss is proper. -/
theorem isProper_relu : TauCeti.IsProper (fun z ↦ (Real.relu z : EReal)) :=
  TauCeti.isProper_coe Real.relu

/-- The extended-real `Real.relu` loss is lower semicontinuous. -/
theorem lowerSemicontinuous_relu_ereal :
    LowerSemicontinuous (fun z ↦ (Real.relu z : EReal)) :=
  (EReal.continuous_coe_iff.mpr Real.continuous_relu).lowerSemicontinuous

/-- `Real.relu` is convex on `ℝ`. -/
theorem convexOn_relu : ConvexOn ℝ Set.univ Real.relu := by
  rw [show Real.relu = fun z : ℝ ↦ max 0 z from funext Real.relu_def]
  exact (convexOn_const 0 convex_univ).sup (convexOn_id convex_univ)

/-- The real epigraph of the extended-real `Real.relu` loss is convex. -/
theorem convex_epigraph_relu :
    Convex ℝ {p : ℝ × ℝ | (Real.relu p.1 : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_coe_of_convexOn convexOn_relu

/-- The Legendre–Fenchel conjugate of `Real.relu` is the indicator of `[0, 1]`. -/
theorem fenchelConjugate_relu (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (Real.relu z : EReal)) s =
      TauCeti.erealIndicator (Set.Icc 0 1) s :=
  fenchelConjugate_eq_erealIndicator_Icc Real.relu_zero
    (fun hs z ↦ by
      rw [Real.relu_def]; rcases le_or_gt z 0 with hz | hz
      · rw [max_eq_left hz, sub_zero]; exact mul_nonpos_of_nonpos_of_nonneg hz hs.1
      · rw [max_eq_right hz.le]; nlinarith [hs.2])
    (fun hs r ↦ by
      rcases not_and_or.mp hs with hs0 | hs1
      · obtain ⟨z, hz0, hzr⟩ := linear_ray_neg (not_le.mp hs0) r
        exact ⟨z, by rw [Real.relu_of_nonpos hz0]; linarith⟩
      · obtain ⟨z, hz0, hzr⟩ := linear_ray_pos (sub_pos.mpr (not_le.mp hs1)) r
        exact ⟨z, by rw [Real.relu_of_nonneg hz0]; linarith⟩)

/-- Biconjugate identity: the conjugate of the indicator of `[0, 1]` recovers `Real.relu`. -/
theorem fenchelConjugate_erealIndicator_Icc_zero_one (z : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator (Set.Icc (0 : ℝ) 1)) z =
      (Real.relu z : EReal) :=
  fenchelConjugate_biconjugate_real convex_epigraph_relu lowerSemicontinuous_relu_ereal
    fenchelConjugate_relu z

/-- The clipped dual point `max 0 (min 1 (β / α))` belongs to `[0, 1]`. -/
theorem hinge_dual_mem_Icc (α β : ℝ) : max 0 (min 1 (β / α)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Characterization of maximizers of the hinge dual quadratic objective on `[0, 1]`. -/
theorem hinge_dual_isMaxOn_iff {α : ℝ} (hα : 0 < α) (β : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsMaxOn (fun s ↦ -(α / 2) * s ^ 2 + β * s) (Set.Icc 0 1) s ↔
      s = max 0 (min 1 (β / α)) := by
  set sStar := max 0 (min 1 (β / α))
  have hlin : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (β - α * sStar) * (sStar - x) := fun x hx ↦ by
    rcases le_or_gt β 0 with hβ | hβ
    · have hs0 : sStar = 0 :=
        max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg hβ hα.le))
      rw [hs0, mul_zero, sub_zero, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos hβ (neg_nonpos.mpr hx.1)
    · rcases le_or_gt β α with hβα | hβα
      · have hs1 : sStar = β / α := by
          simp [sStar, min_eq_right ((div_le_one hα).mpr hβα),
            max_eq_right (div_nonneg hβ.le hα.le)]
        rw [hs1, mul_div_cancel₀ _ hα.ne', sub_self, zero_mul]
      · have hs1 : sStar = 1 := by simp [sStar, min_eq_left ((one_le_div hα).mpr hβα.le)]
        rw [hs1, mul_one]; exact mul_nonneg (sub_nonneg.mpr hβα.le) (sub_nonneg.mpr hx.2)
  have hid (x : ℝ) : -(α / 2) * sStar ^ 2 + β * sStar - (-(α / 2) * x ^ 2 + β * x) =
      (α / 2) * (x - sStar) ^ 2 + (β - α * sStar) * (sStar - x) := by ring
  rw [isMaxOn_iff]; refine ⟨fun hmax ↦ ?_, fun h x hx ↦ ?_⟩
  · have hle := hmax sStar (hinge_dual_mem_Icc α β)
    have h0 : (α / 2) * (s - sStar) ^ 2 = 0 :=
      le_antisymm (by linarith [hid s, hlin s hs]) (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (by positivity)))
  · rw [h]; nlinarith [hid x, hlin x hx, mul_nonneg (half_pos hα).le (sq_nonneg (x - sStar))]

/-- For `0 < α`, the hinge dual objective has unique maximizer `max 0 (min 1 (β / α))`. -/
theorem hinge_dual_argmax {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃! sStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (fun s ↦ -(α / 2) * s ^ 2 + β * s) (Set.Icc 0 1) sStar :=
  ⟨max 0 (min 1 (β / α)),
    ⟨hinge_dual_mem_Icc α β, (hinge_dual_isMaxOn_iff hα β (hinge_dual_mem_Icc α β)).mpr rfl⟩,
    fun _ ⟨hs_mem, hs_max⟩ ↦ (hinge_dual_isMaxOn_iff hα β hs_mem).mp hs_max⟩

end Hinge

/-! ### Absolute-value loss -/

section AbsValue

/-- The absolute-value loss function `z ↦ |z|`. -/
def absLoss (z : ℝ) : ℝ := |z|

/-- Function-valued defining equation for `absLoss`. -/
theorem absLoss_def : absLoss = fun z ↦ |z| := by rfl

/-- Pointwise evaluation formula for `absLoss`. -/
@[simp] theorem absLoss_apply (z : ℝ) : absLoss z = |z| := by rfl

/-- The extended-real absolute-value loss is proper. -/
theorem isProper_absLoss : TauCeti.IsProper (fun z ↦ (absLoss z : EReal)) :=
  TauCeti.isProper_coe absLoss

/-- `absLoss` is continuous on `ℝ`. -/
theorem continuous_absLoss : Continuous absLoss := by rw [absLoss_def]; exact continuous_abs

/-- The extended-real absolute-value loss is lower semicontinuous. -/
theorem lowerSemicontinuous_absLoss_ereal :
    LowerSemicontinuous (fun z ↦ (absLoss z : EReal)) :=
  (EReal.continuous_coe_iff.mpr continuous_absLoss).lowerSemicontinuous

/-- `absLoss` is convex on `ℝ`. -/
theorem convexOn_absLoss : ConvexOn ℝ Set.univ absLoss :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)⟩

/-- The real epigraph of the extended-real absolute-value loss is convex. -/
theorem convex_epigraph_absLoss :
    Convex ℝ {p : ℝ × ℝ | (absLoss p.1 : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_coe_of_convexOn convexOn_absLoss

/-- Pointwise 1-Lipschitz inequality for `absLoss`. -/
theorem abs_absLoss_sub_le (w z : ℝ) : |absLoss w - absLoss z| ≤ |w - z| :=
  abs_abs_sub_abs_le_abs_sub w z

/-- `absLoss` is 1-Lipschitz on `ℝ`. -/
theorem lipschitzWith_absLoss : LipschitzWith 1 absLoss :=
  LipschitzWith.of_dist_le_mul fun w z ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_absLoss_sub_le w z

/-- The Legendre–Fenchel conjugate of `absLoss` is the indicator of `[-1, 1]`. -/
theorem fenchelConjugate_absLoss (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (absLoss z : EReal)) s =
      TauCeti.erealIndicator (Set.Icc (-1) 1) s :=
  fenchelConjugate_eq_erealIndicator_Icc (by simp)
    (fun hs z ↦ by
      rw [absLoss_apply]
      calc z * s - |z| ≤ |z * s| - |z| := sub_le_sub_right (le_abs_self _) _
        _ = |z| * (|s| - 1) := by rw [abs_mul]; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg z) (sub_nonpos.mpr (abs_le.mpr hs)))
    (fun hs r ↦ by
      rcases not_and_or.mp hs with hs0 | hs1
      · obtain ⟨z, hz0, hzr⟩ := linear_ray_neg (by linarith [not_le.mp hs0] : s + 1 < 0) r
        exact ⟨z, by rw [absLoss_apply, abs_of_nonpos hz0]; linarith⟩
      · obtain ⟨z, hz0, hzr⟩ := linear_ray_pos (sub_pos.mpr (not_le.mp hs1)) r
        exact ⟨z, by rw [absLoss_apply, abs_of_nonneg hz0]; linarith⟩)

/-- Biconjugate identity: the conjugate of the indicator of `[-1, 1]` recovers `absLoss`. -/
theorem fenchelConjugate_erealIndicator_Icc_neg_one_one (z : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator (Set.Icc (-1 : ℝ) 1)) z =
      (absLoss z : EReal) :=
  fenchelConjugate_biconjugate_real convex_epigraph_absLoss lowerSemicontinuous_absLoss_ereal
    fenchelConjugate_absLoss z

end AbsValue

end

end Papers.arxiv_2205_01457

end

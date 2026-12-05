module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Agrawal, Megha Pandey, Tanmoy Som,
   "Box Dimension and Fractional Integrals of Multivariate Fractal Interpolation Functions",
   arXiv:2206.13186, https://arxiv.org/abs/2206.13186. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13186.Defs
public import Papers.arxiv_2206_13186.FractalInterpolation
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mixed Riemann-Liouville Fractional Integral of Multivariate FIFs

This module formalizes Section 5 of Agrawal, Pandey, and Som (2022), *Box Dimension and
Fractional Integrals of Multivariate Fractal Interpolation Functions* (`arXiv:2206.13186`).

## Main definitions and results
* `clampCube`, `mixedRLNorm`, `mixedRLBox`, `mixedRLKernel`, `mixedRLIntegral`: the mixed
  Riemann-Liouville fractional integral on `[0, 1]^q` with product Lebesgue measure.
* `mixedRLIntegral_integrableOn`, `mixedRLIntegral_add`, `mixedRLIntegral_const_mul`:
  integrability and linearity for continuous functions on `UnitCube q`.
* `mixedRLIntegral_one_eq_riemannLiouvilleIntegral`: canonical bridge identifying the `q = 1`
  mixed integral with `MeasureTheory.riemannLiouvilleIntegral`.
* `mixedRLIntegral_comp_posAffine`: general affine change-of-variables telescoping formula for
  positive-slope coordinate affine contractions `u_k(w) = a_k w + b_k` (`a_k > 0`, `b_k ≥ 0`,
  `a_k + b_k ≤ 1`).
* `mixedRLBhat`, `mixedRLFhat`, `theorem_5_2_mixedRL_mapBox`, `theorem_5_2_mixedRL_selfRef`:
  the self-referential equation for the mixed Riemann-Liouville fractional integral of an
  affine-in-`z` multivariate FIF on every orientation-preserving sub-cell (`∀ k, Even (i k).val`).
* `theorem_5_2_mixedRL_nat_orders_all_indices`: integer-order (`β = n ≥ 1`) one-dimensional
  corollary holding for all sub-cells (both positive and negative slopes).
-/

namespace Papers.arxiv_2206_13186

open Set MeasureTheory

public section

/-! ### Definition 5.1: Mixed Riemann-Liouville Fractional Integral -/

/-- Clamp a coordinate vector `t : Fin q → ℝ` componentwise into `[0, 1]^q`. -/
def clampCube {q : ℕ} (t : Fin q → ℝ) : UnitCube q :=
  UnitCube.ofFn (fun k => max 0 (min 1 (t k))) fun _ =>
    mem_Icc.mpr ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clampCube_def {q : ℕ} (t : Fin q → ℝ) :
    clampCube t = UnitCube.ofFn (fun k => max 0 (min 1 (t k))) fun _ =>
      mem_Icc.mpr ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ := by rfl

@[simp] lemma clampCube_apply {q : ℕ} (t : Fin q → ℝ) (k : Fin q) :
    (clampCube t).1 k = max 0 (min 1 (t k)) := UnitCube.ofFn_apply _ _ k

lemma clampCube_apply_of_mem_Icc {q : ℕ} {t : Fin q → ℝ} {k : Fin q}
    (ht : t k ∈ Icc (0 : ℝ) 1) : (clampCube t).1 k = t k := by
  rw [clampCube_apply, min_eq_right ht.2, max_eq_right ht.1]

lemma clampCube_eq_ofFn {q : ℕ} {t : Fin q → ℝ} (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) :
    clampCube t = UnitCube.ofFn t ht := by
  ext k; rw [clampCube_apply_of_mem_Icc (ht k), UnitCube.ofFn_apply]

lemma continuous_clampCube (q : ℕ) : Continuous (clampCube (q := q)) := by
  refine Continuous.subtype_mk ?_ _
  have hval : (fun t : Fin q → ℝ => (clampCube t).1) =
      (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm ∘
        fun (t : Fin q → ℝ) (k : Fin q) => max (0 : ℝ) (min (1 : ℝ) (t k)) := by
    funext t; ext k; exact clampCube_apply t k
  change Continuous (fun t : Fin q → ℝ => (clampCube t).1)
  rw [hval]
  exact (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.continuous_of_finiteDimensional.comp <|
    continuous_pi fun k => continuous_const.max (continuous_const.min (continuous_apply k))

/-- Normalization constant `ℳ = (∏ k, Γ(β k))⁻¹` for the mixed Riemann-Liouville integral. -/
noncomputable def mixedRLNorm {q : ℕ} (β : Fin q → ℝ) : ℝ := (∏ k : Fin q, Real.Gamma (β k))⁻¹

lemma mixedRLNorm_def {q : ℕ} (β : Fin q → ℝ) :
    mixedRLNorm β = (∏ k : Fin q, Real.Gamma (β k))⁻¹ := by rfl

/-- Integration box `(0, x_1) × ⋯ × (0, x_q) ⊆ (Fin q → ℝ)` for a point `x ∈ I^q`. -/
def mixedRLBox {q : ℕ} (x : UnitCube q) : Set (Fin q → ℝ) :=
  Set.univ.pi fun k => Ioo (0 : ℝ) (x.1 k)

lemma mixedRLBox_def {q : ℕ} (x : UnitCube q) :
    mixedRLBox x = Set.univ.pi fun k => Ioo (0 : ℝ) (x.1 k) := by rfl

@[simp] lemma mem_mixedRLBox_iff {q : ℕ} {x : UnitCube q} {t : Fin q → ℝ} :
    t ∈ mixedRLBox x ↔ ∀ k : Fin q, t k ∈ Ioo (0 : ℝ) (x.1 k) := by
  simp [mixedRLBox]

/-- Product Riemann-Liouville kernel `∏ k, (x_k - t_k)^(β_k - 1)`. -/
noncomputable def mixedRLKernel {q : ℕ} (β : Fin q → ℝ) (x t : Fin q → ℝ) : ℝ :=
  ∏ k : Fin q, (x k - t k) ^ (β k - 1)

lemma mixedRLKernel_def {q : ℕ} (β : Fin q → ℝ) (x t : Fin q → ℝ) :
    mixedRLKernel β x t = ∏ k : Fin q, (x k - t k) ^ (β k - 1) := by rfl

/-- The mixed Riemann-Liouville fractional integral `𝔍^(β_1, ..., β_q) f (x)` of order `β`
on the unit hypercube `I^q` with respect to product Lebesgue measure. -/
noncomputable def mixedRLIntegral {q : ℕ} (β : Fin q → ℝ) (f : UnitCube q → ℝ)
    (x : UnitCube q) : ℝ :=
  mixedRLNorm β * ∫ t in mixedRLBox x, mixedRLKernel β x.1 t * f (clampCube t)
    ∂(Measure.pi fun _ : Fin q => volume)

lemma mixedRLIntegral_def {q : ℕ} (β : Fin q → ℝ) (f : UnitCube q → ℝ) (x : UnitCube q) :
    mixedRLIntegral β f x = mixedRLNorm β *
      ∫ t in mixedRLBox x, mixedRLKernel β x.1 t * f (clampCube t)
        ∂(Measure.pi fun _ : Fin q => volume) := by rfl

/-! ### Integrability, 1D Canonical Bridge, and Linearity -/

private lemma integrableOn_rpow_Ioo {β l c d : ℝ} (hβ : 0 < β) (hcd : c ≤ d) :
    IntegrableOn (fun t : ℝ => (d - t) ^ (β - 1)) (Ioo l c) volume := by
  have hrl : RiemannLiouvilleIntegrable β l (fun _ : ℝ => (1 : ℝ)) d :=
    ContinuousOn.riemannLiouvilleIntegrable hβ continuousOn_const
  rw [riemannLiouvilleIntegrable_iff] at hrl
  have hfull : IntegrableOn (fun t : ℝ => (d - t) ^ (β - 1)) (Ioo l d) volume := by
    refine (hrl.const_mul (Real.Gamma β)).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, mul_one]
    exact mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hβ).ne'
  exact hfull.mono_set (Ioo_subset_Ioo_right hcd)

private lemma integrableOn_prod_rpow_mul {q : ℕ} {β l c d : Fin q → ℝ}
    (hβ : ∀ k, 0 < β k) (hcd : ∀ k, c k ≤ d k)
    {g : (Fin q → ℝ) → ℝ} (hg_cont : Continuous g) {C : ℝ} (hg_bdd : ∀ t, ‖g t‖ ≤ C) :
    IntegrableOn (fun t : Fin q → ℝ => (∏ k : Fin q, (d k - t k) ^ (β k - 1)) * g t)
      (Set.univ.pi fun k => Ioo (l k) (c k)) (Measure.pi fun _ : Fin q => volume) := by
  have hker : Integrable (fun t : Fin q → ℝ => ∏ k : Fin q, (d k - t k) ^ (β k - 1))
      ((Measure.pi fun _ : Fin q => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun k => Ioo (l k) (c k))) := by
    rw [Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun k => integrableOn_rpow_Ioo (hβ k) (hcd k)
  exact (hker.bdd_mul hg_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall hg_bdd)).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private lemma continuous_unitCube_bounded {q : ℕ} {f : UnitCube q → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x : UnitCube q, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf.norm).bddAbove
  exact ⟨C, fun x => hC ⟨x, mem_univ x, rfl⟩⟩

/-- For any continuous `f : UnitCube q → ℝ` and positive orders `β`, the mixed Riemann-Liouville
integrand is integrable on `mixedRLBox x`. -/
theorem mixedRLIntegral_integrableOn {q : ℕ} {β : Fin q → ℝ} (hβ : ∀ k, 0 < β k)
    {f : UnitCube q → ℝ} (hf : Continuous f) (x : UnitCube q) :
    IntegrableOn (fun t => mixedRLKernel β x.1 t * f (clampCube t))
      (mixedRLBox x) (Measure.pi fun _ : Fin q => volume) := by
  obtain ⟨C, hC⟩ := continuous_unitCube_bounded hf
  have h := integrableOn_prod_rpow_mul (l := fun _ => 0) (c := fun k => x.1 k)
    (d := fun k => x.1 k) hβ (fun _ => le_rfl)
    (g := fun t => f (clampCube t)) (hf.comp (continuous_clampCube q)) (fun t => hC (clampCube t))
  rw [mixedRLBox_def]
  exact h.congr (Filter.Eventually.of_forall fun t => by dsimp only; rw [mixedRLKernel_def])

/-- In dimension `q = 1`, `mixedRLIntegral` agrees identically with the canonical one-dimensional
Riemann-Liouville fractional integral `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem mixedRLIntegral_one_eq_riemannLiouvilleIntegral (β : Fin 1 → ℝ)
    (f : UnitCube 1 → ℝ) (x : UnitCube 1) :
    mixedRLIntegral β f x =
      MeasureTheory.riemannLiouvilleIntegral (β 0) 0
        (fun t => f (clampCube fun _ => t)) (x.1 0) := by
  rw [mixedRLIntegral_def, mixedRLNorm_def, Fin.prod_univ_one,
    MeasureTheory.riemannLiouvilleIntegral_def]
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => (volume : Measure ℝ)) volume :=
    measurePreserving_funUnique volume (Fin 1)
  have hpre : e ⁻¹' Ioo (0 : ℝ) (x.1 0) = mixedRLBox x := by
    ext t
    simp only [mem_preimage, mem_mixedRLBox_iff, e, MeasurableEquiv.funUnique_apply,
      Fin.default_eq_zero]
    exact ⟨fun h k => by rw [Fin.eq_zero k]; exact h, fun h => h 0⟩
  let g : ℝ → ℝ := fun u => (x.1 0 - u) ^ (β 0 - 1) * f (clampCube fun _ => u)
  have hfun : ∀ t : Fin 1 → ℝ, mixedRLKernel β x.1 t * f (clampCube t) = g (e t) := fun t => by
    have ht : (fun _ : Fin 1 => t 0) = t := funext fun k => by rw [Fin.eq_zero k]
    simp only [mixedRLKernel_def, Fin.prod_univ_one, g, e, MeasurableEquiv.funUnique_apply,
      Fin.default_eq_zero, ht]
  have hpush := hmp.setIntegral_preimage_emb e.measurableEmbedding g (Ioo (0 : ℝ) (x.1 0))
  simp_rw [hfun]
  rw [← hpre, hpush, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by
    simp only [g, smul_eq_mul, div_eq_mul_inv]; ring

/-- Additivity of `mixedRLIntegral` on continuous functions. -/
theorem mixedRLIntegral_add {q : ℕ} {β : Fin q → ℝ} (hβ : ∀ k, 0 < β k)
    {f g : UnitCube q → ℝ} (hf : Continuous f) (hg : Continuous g) (x : UnitCube q) :
    mixedRLIntegral β (fun y => f y + g y) x =
      mixedRLIntegral β f x + mixedRLIntegral β g x := by
  rw [mixedRLIntegral_def, mixedRLIntegral_def, mixedRLIntegral_def, ← mul_add]
  congr 1
  rw [show (fun t : Fin q → ℝ => mixedRLKernel β x.1 t * (f (clampCube t) + g (clampCube t))) =
      fun t => mixedRLKernel β x.1 t * f (clampCube t) +
        mixedRLKernel β x.1 t * g (clampCube t) from funext fun _ => by ring,
    integral_add (mixedRLIntegral_integrableOn hβ hf x) (mixedRLIntegral_integrableOn hβ hg x)]

/-- Homogeneity of `mixedRLIntegral` with respect to scalar multiplication. -/
theorem mixedRLIntegral_const_mul {q : ℕ} (β : Fin q → ℝ) (c : ℝ)
    (f : UnitCube q → ℝ) (x : UnitCube q) :
    mixedRLIntegral β (fun y => c * f y) x = c * mixedRLIntegral β f x := by
  rw [mixedRLIntegral_def, mixedRLIntegral_def,
    show (fun t : Fin q → ℝ => mixedRLKernel β x.1 t * (c * f (clampCube t))) =
      fun t => c * (mixedRLKernel β x.1 t * f (clampCube t)) from funext fun _ => by ring,
    integral_const_mul]
  ring

/-! ### Positive-Slope Affine Telescoping and Repaired Theorem 5.2 -/

/-- Product of slope powers `∏_{k > r} a_k^(β_k)` appearing in the `r`-th remainder term. -/
noncomputable def mixedRLTailProd {q : ℕ} (β a : Fin q → ℝ) (r : Fin q) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin q => r < k), (a k) ^ (β k)

lemma mixedRLTailProd_def {q : ℕ} (β a : Fin q → ℝ) (r : Fin q) :
    mixedRLTailProd β a r =
      ∏ k ∈ Finset.univ.filter (fun k : Fin q => r < k), (a k) ^ (β k) := by rfl

/-- Integration domain for the `r`-th split remainder term:
`(0, u_k(x_k))` for `k < r`, `(0, u_r(0))` for `k = r`, and `(0, x_k)` for `k > r`. -/
def mixedRLSplitBox {q : ℕ} (a b : Fin q → ℝ) (r : Fin q) (x : UnitCube q) :
    Set (Fin q → ℝ) :=
  Set.univ.pi fun k : Fin q =>
    if k < r then Ioo (0 : ℝ) (a k * x.1 k + b k)
    else if k = r then Ioo (0 : ℝ) (b k) else Ioo (0 : ℝ) (x.1 k)

lemma mixedRLSplitBox_def {q : ℕ} (a b : Fin q → ℝ) (r : Fin q) (x : UnitCube q) :
    mixedRLSplitBox a b r x = Set.univ.pi fun k : Fin q =>
      if k < r then Ioo (0 : ℝ) (a k * x.1 k + b k)
      else if k = r then Ioo (0 : ℝ) (b k) else Ioo (0 : ℝ) (x.1 k) := by rfl

/-- Kernel for the `r`-th split remainder term:
`(u_k(x_k) - t_k)^(β_k - 1)` for `k ≤ r`, and `(x_k - t_k)^(β_k - 1)` for `k > r`. -/
noncomputable def mixedRLSplitKernel {q : ℕ} (β a b : Fin q → ℝ) (r : Fin q)
    (x : UnitCube q) (t : Fin q → ℝ) : ℝ :=
  ∏ k : Fin q,
    if k ≤ r then ((a k * x.1 k + b k) - t k) ^ (β k - 1) else (x.1 k - t k) ^ (β k - 1)

lemma mixedRLSplitKernel_def {q : ℕ} (β a b : Fin q → ℝ) (r : Fin q)
    (x : UnitCube q) (t : Fin q → ℝ) :
    mixedRLSplitKernel β a b r x t = ∏ k : Fin q,
      if k ≤ r then ((a k * x.1 k + b k) - t k) ^ (β k - 1) else (x.1 k - t k) ^ (β k - 1) := by
  rfl

/-- Clamped argument for the `r`-th split remainder term:
`t_k` for `k ≤ r`, and `a_k t_k + b_k` for `k > r`. -/
def mixedRLSplitArg {q : ℕ} (a b : Fin q → ℝ) (r : Fin q) (t : Fin q → ℝ) : UnitCube q :=
  clampCube fun k : Fin q => if k ≤ r then t k else a k * t k + b k

lemma mixedRLSplitArg_def {q : ℕ} (a b : Fin q → ℝ) (r : Fin q) (t : Fin q → ℝ) :
    mixedRLSplitArg a b r t =
      clampCube fun k : Fin q => if k ≤ r then t k else a k * t k + b k := by rfl

private lemma oneDim_posAffine_split {β a b x : ℝ} (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ s in Ioo (0 : ℝ) (a * x + b), (a * x + b - s) ^ (β - 1) * g s =
      (∫ s in Ioo (0 : ℝ) b, (a * x + b - s) ^ (β - 1) * g s) +
        a ^ β * ∫ w in Ioo (0 : ℝ) x, (x - w) ^ (β - 1) * g (a * w + b) := by
  set u := a * x + b
  have hbu : b ≤ u := by nlinarith
  have h0u : 0 ≤ u := le_trans hb hbu
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u)).image hg.norm |>.bddAbove
  have hint_u : IntegrableOn (fun s => (u - s) ^ (β - 1) * g s) (Ioo 0 u) volume := by
    have hker := integrableOn_rpow_Ioo (l := 0) (c := u) (d := u) hβ le_rfl
    have hbdd : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) u)), ‖g s‖ ≤ C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hC ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
    exact (hker.bdd_mul hg.aestronglyMeasurable hbdd).congr
      (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have hint_0b : IntervalIntegrable (fun s => (u - s) ^ (β - 1) * g s) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr <|
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (hint_u.mono_set (Ioo_subset_Ioo_right hbu))
  have hint_bu : IntervalIntegrable (fun s => (u - s) ^ (β - 1) * g s) volume b u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hbu).mpr <|
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (hint_u.mono_set (Ioo_subset_Ioo_left hb))
  have hconv : ∀ p : ℝ, 0 ≤ p →
      (∫ s in Ioo (0 : ℝ) p, (u - s) ^ (β - 1) * g s) =
        ∫ s in (0 : ℝ)..p, (u - s) ^ (β - 1) * g s := fun p hp => by
    rw [intervalIntegral.integral_of_le hp, integral_Ioc_eq_integral_Ioo]
  rw [hconv u h0u, hconv b hb, ← intervalIntegral.integral_add_adjacent_intervals hint_0b hint_bu]
  congr 1
  have hsub : ∫ s in b..u, (u - s) ^ (β - 1) * g s =
      a * ∫ w in (0 : ℝ)..x, (u - (a * w + b)) ^ (β - 1) * g (a * w + b) := by
    have h := intervalIntegral.mul_integral_comp_mul_add
      (f := fun s => (u - s) ^ (β - 1) * g s) (a := (0 : ℝ)) (b := x) (c := a) (d := b)
    simpa only [mul_zero, zero_add, u] using h.symm
  rw [hsub, intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ w in Ioo (0 : ℝ) x, (u - (a * w + b)) ^ (β - 1) * g (a * w + b) =
      ∫ w in Ioo (0 : ℝ) x, a ^ (β - 1) * ((x - w) ^ (β - 1) * g (a * w + b)) :=
    setIntegral_congr_fun measurableSet_Ioo fun w hw => by
      rw [show u - (a * w + b) = a * (x - w) by simp only [u]; ring,
        Real.mul_rpow ha.le (sub_nonneg.mpr hw.2.le), mul_assoc]
  rw [hcongr, integral_const_mul, ← mul_assoc,
    show a * a ^ (β - 1) = a ^ β from by
      calc a * a ^ (β - 1) = a ^ (1 : ℝ) * a ^ (β - 1) := by rw [Real.rpow_one]
        _ = a ^ (1 + (β - 1)) := (Real.rpow_add ha 1 (β - 1)).symm
        _ = a ^ β := by rw [add_sub_cancel]]

private noncomputable def partialTail {q : ℕ} (β a : Fin q → ℝ) (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin q => m ≤ k.val), (a k) ^ (β k)

private def partialBox {q : ℕ} (a b : Fin q → ℝ) (m : ℕ) (x : UnitCube q) :
    Set (Fin q → ℝ) :=
  Set.univ.pi fun k : Fin q =>
    if k.val < m then Ioo (0 : ℝ) (a k * x.1 k + b k) else Ioo (0 : ℝ) (x.1 k)

private noncomputable def partialKernel {q : ℕ} (β a b : Fin q → ℝ) (m : ℕ)
    (x : UnitCube q) (t : Fin q → ℝ) : ℝ :=
  ∏ k : Fin q,
    if k.val < m then ((a k * x.1 k + b k) - t k) ^ (β k - 1) else (x.1 k - t k) ^ (β k - 1)

private def partialArg {q : ℕ} (a b : Fin q → ℝ) (m : ℕ) (t : Fin q → ℝ) : UnitCube q :=
  clampCube fun k : Fin q => if k.val < m then t k else a k * t k + b k

private noncomputable def partialInt {q : ℕ} (β a b : Fin q → ℝ) (f : UnitCube q → ℝ)
    (x : UnitCube q) (m : ℕ) : ℝ :=
  partialTail β a m * ∫ t in partialBox a b m x,
    partialKernel β a b m x t * f (partialArg a b m t) ∂(Measure.pi fun _ : Fin q => volume)

private lemma pi_split_coord_spec {q' : ℕ} (r : Fin (q' + 1))
    (S : Fin (q' + 1) → Set ℝ) (F : (Fin (q' + 1) → ℝ) → ℝ)
    (hF : IntegrableOn F (Set.univ.pi S) (Measure.pi fun _ : Fin (q' + 1) => volume)) :
    ((∫ t in Set.univ.pi S, F t ∂(Measure.pi fun _ : Fin (q' + 1) => volume)) =
      ∫ y in Set.univ.pi (fun j : Fin q' => S (r.succAbove j)),
        ∫ s in S r, F (r.insertNth s y) ∂volume ∂(Measure.pi fun _ : Fin q' => volume)) ∧
    Integrable (fun y => ∫ s in S r, F (r.insertNth s y) ∂volume)
      ((Measure.pi fun _ : Fin q' => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun j : Fin q' => S (r.succAbove j))) := by
  let e : (Fin (q' + 1) → ℝ) ≃ᵐ ℝ × (Fin q' → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q' + 1) => ℝ) r
  let μ : Measure (Fin (q' + 1) → ℝ) := Measure.pi fun _ : Fin (q' + 1) => volume
  let μ' : Measure (Fin q' → ℝ) := Measure.pi fun _ : Fin q' => volume
  have hmp : MeasurePreserving e μ (volume.prod μ') :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (q' + 1) => (volume : Measure ℝ)) r
  let B : Set (Fin q' → ℝ) := Set.univ.pi fun j : Fin q' => S (r.succAbove j)
  have he1 : ∀ t : Fin (q' + 1) → ℝ, (e t).1 = t r := fun _ => rfl
  have he2 : ∀ (t : Fin (q' + 1) → ℝ) (j : Fin q'), (e t).2 j = t (r.succAbove j) := fun _ _ => rfl
  have hpre : e ⁻¹' (S r ×ˢ B) = Set.univ.pi S := by
    ext t; simp only [mem_preimage, mem_prod, mem_univ_pi, B, he1, he2]
    exact ⟨fun ⟨hr, hrest⟩ k => @Fin.succAboveCases _ (fun k => t k ∈ S k) r hr hrest k,
      fun h => ⟨h r, fun j => h (r.succAbove j)⟩⟩
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin q' → ℝ) => F (e.symm p))
      (S r ×ˢ B) (volume.prod μ') := by
    refine (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp ?_
    rw [hpre]; exact hF.congr (Filter.Eventually.of_forall fun t => by simp [Function.comp_apply])
  have hres : (volume.prod μ').restrict (S r ×ˢ B) = (volume.restrict (S r)).prod (μ'.restrict B) :=
    (Measure.prod_restrict (S r) B).symm
  have hint_res : Integrable (fun p : ℝ × (Fin q' → ℝ) => F (e.symm p))
      ((volume.restrict (S r)).prod (μ'.restrict B)) := by rwa [IntegrableOn, hres] at hint_prod
  constructor
  · have hpush := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin q' → ℝ) => F (e.symm p)) (S r ×ˢ B)
    have h_eq : (∫ t in Set.univ.pi S, F t ∂μ) =
        ∫ p in S r ×ˢ B, F (e.symm p) ∂(volume.prod μ') := by
      rw [← hpre, ← hpush]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp)
    rw [h_eq]
    change ∫ p, F (e.symm p) ∂((volume.prod μ').restrict (S r ×ˢ B)) = _
    rw [hres, integral_prod_symm _ hint_res]; rfl
  · exact hint_res.integral_prod_right

private lemma continuous_partialArg {q : ℕ} (a b : Fin q → ℝ) (n : ℕ) :
    Continuous (partialArg a b n) :=
  (continuous_clampCube q).comp <| continuous_pi fun k => by
    by_cases hk : k.val < n
    · simp only [hk, ↓reduceIte]; exact continuous_apply k
    · simp only [hk, ↓reduceIte]
      exact (continuous_const.mul (continuous_apply k)).add continuous_const

private lemma integrableOn_partial {q : ℕ} {β a b : Fin q → ℝ}
    (hβ : ∀ k, 0 < β k) {f : UnitCube q → ℝ} (hf : Continuous f) (x : UnitCube q) (n : ℕ) :
    IntegrableOn (fun t => partialKernel β a b n x t * f (partialArg a b n t))
      (partialBox a b n x) (Measure.pi fun _ : Fin q => volume) := by
  obtain ⟨C, hC⟩ := continuous_unitCube_bounded hf
  let d : Fin q → ℝ := fun k => if k.val < n then a k * x.1 k + b k else x.1 k
  have h := integrableOn_prod_rpow_mul (l := fun _ => 0) (c := d) (d := d) hβ (fun _ => le_rfl)
    (g := fun t => f (partialArg a b n t)) (hf.comp (continuous_partialArg a b n)) (fun t => hC _)
  rw [show partialBox a b n x = Set.univ.pi fun k => Ioo (0 : ℝ) (d k) by
    ext t; simp only [partialBox, mem_univ_pi, d]
    exact forall_congr' fun k => by split_ifs <;> rfl]
  exact h.congr (Filter.Eventually.of_forall fun t => by
    dsimp only; congr 1; rw [partialKernel]
    exact Finset.prod_congr rfl fun k _ => by dsimp only [d]; split_ifs <;> rfl)

private lemma partialInt_step {q : ℕ} {β a b : Fin q → ℝ}
    (hβ : ∀ k, 0 < β k) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k)
    {f : UnitCube q → ℝ} (hf : Continuous f) (x : UnitCube q) {m : ℕ} (hm : m < q) :
    partialInt β a b f x (m + 1) =
      mixedRLTailProd β a ⟨m, hm⟩ *
        (∫ t in mixedRLSplitBox a b ⟨m, hm⟩ x,
          mixedRLSplitKernel β a b ⟨m, hm⟩ x t * f (mixedRLSplitArg a b ⟨m, hm⟩ t)
            ∂(Measure.pi fun _ : Fin q => volume)) +
      partialInt β a b f x m := by
  cases q with
  | zero => exact absurd hm (Nat.not_lt_zero _)
  | succ q' =>
    let r : Fin (q' + 1) := ⟨m, hm⟩
    have hr_val : r.val = m := rfl
    have hsucc_lt_iff : ∀ j : Fin q', (r.succAbove j).val < m ↔ (r.succAbove j).val < m + 1 :=
      fun j => by
        have hne : (r.succAbove j).val ≠ m := fun h =>
          Fin.succAbove_ne r j (Fin.ext (by rw [hr_val]; exact h))
        omega
    have htail_succ : partialTail β a (m + 1) = mixedRLTailProd β a r := by
      rw [partialTail, mixedRLTailProd_def]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hr_val]; omega
    have htail_m : partialTail β a m = (a r) ^ (β r) * mixedRLTailProd β a r := by
      rw [partialTail, mixedRLTailProd_def,
        show Finset.univ.filter (fun k : Fin (q' + 1) => m ≤ k.val) =
          insert r (Finset.univ.filter (fun k : Fin (q' + 1) => r < k)) by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, Fin.lt_def, hr_val]; omega,
        Finset.prod_insert fun h => lt_irrefl r (Finset.mem_filter.mp h).2]
    rw [partialInt, partialInt, htail_succ, htail_m,
      show (a r) ^ (β r) * mixedRLTailProd β a r *
          (∫ t in partialBox a b m x, partialKernel β a b m x t * f (partialArg a b m t)
            ∂(Measure.pi fun _ : Fin (q' + 1) => volume)) =
        mixedRLTailProd β a r * ((a r) ^ (β r) *
          ∫ t in partialBox a b m x, partialKernel β a b m x t * f (partialArg a b m t)
            ∂(Measure.pi fun _ : Fin (q' + 1) => volume)) by ring, ← mul_add]
    congr 1
    have hle_iff : ∀ k : Fin (q' + 1), k ≤ r ↔ k.val < m + 1 := fun k => by
      simp only [Fin.le_def, hr_val]; omega
    have h_arg_eq : mixedRLSplitArg a b r = partialArg a b (m + 1) := by
      funext t; rw [mixedRLSplitArg_def, partialArg]; congr 1; funext k; simp only [hle_iff k]
    have h_ker_eq : mixedRLSplitKernel β a b r x = partialKernel β a b (m + 1) x := by
      funext t; rw [mixedRLSplitKernel_def, partialKernel]
      exact Finset.prod_congr rfl fun k _ => by simp only [hle_iff k]
    have hint_m1 := integrableOn_partial (a := a) (b := b) hβ hf x (m + 1)
    have hint_m := integrableOn_partial (a := a) (b := b) hβ hf x m
    have hint_split : IntegrableOn (fun t => mixedRLSplitKernel β a b r x t *
        f (mixedRLSplitArg a b r t)) (mixedRLSplitBox a b r x)
        (Measure.pi fun _ : Fin (q' + 1) => volume) := by
      rw [h_ker_eq, h_arg_eq]
      refine hint_m1.mono_set fun t ht k _ => ?_
      have htk := ht k (mem_univ k)
      by_cases hlt : k < r
      · have h1 : k.val < m + 1 := by simp only [Fin.lt_def, hr_val] at hlt; omega
        simpa only [hlt, ↓reduceIte, h1] using htk
      · by_cases heq : k = r
        · subst heq; have h1 : r.val < m + 1 := by omega
          simp only [hlt, ↓reduceIte, h1] at htk ⊢
          exact ⟨htk.1, lt_of_lt_of_le htk.2 (by nlinarith [ha r, (x.2 r).1])⟩
        · have h1 : ¬ (k.val < m + 1) := by
            simp only [Fin.lt_def, Fin.ext_iff, hr_val] at hlt heq; omega
          simpa only [hlt, heq, ↓reduceIte, h1] using htk
    let S1 : Fin (q' + 1) → Set ℝ := fun k =>
      if k.val < m + 1 then Ioo 0 (a k * x.1 k + b k) else Ioo 0 (x.1 k)
    let Ss : Fin (q' + 1) → Set ℝ := fun k =>
      if k < r then Ioo 0 (a k * x.1 k + b k) else if k = r then Ioo 0 (b k) else Ioo 0 (x.1 k)
    let S0 : Fin (q' + 1) → Set ℝ := fun k =>
      if k.val < m then Ioo 0 (a k * x.1 k + b k) else Ioo 0 (x.1 k)
    have hS_rest1 : (fun j : Fin q' => Ss (r.succAbove j)) =
        fun j : Fin q' => S1 (r.succAbove j) := funext fun j => by
      have hne : r.succAbove j ≠ r := Fin.succAbove_ne r j
      have hiff : r.succAbove j < r ↔ (r.succAbove j).val < m + 1 := by
        rw [Fin.lt_def, hr_val]; exact hsucc_lt_iff j
      simp only [Ss, S1, hne, ↓reduceIte, hiff]
    have hS_rest0 : (fun j : Fin q' => S0 (r.succAbove j)) =
        fun j : Fin q' => S1 (r.succAbove j) :=
      funext fun j => by simp only [S0, S1, hsucc_lt_iff j]
    have h1_sp := pi_split_coord_spec r S1 _ hint_m1
    have hs_sp := pi_split_coord_spec r Ss _ hint_split
    have h0_sp := pi_split_coord_spec r S0 _ hint_m
    rw [show partialBox a b (m + 1) x = Set.univ.pi S1 from rfl,
      show mixedRLSplitBox a b r x = Set.univ.pi Ss from rfl,
      show partialBox a b m x = Set.univ.pi S0 from rfl, h1_sp.1, hs_sp.1, h0_sp.1]
    have hint_s := hs_sp.2; have hint_0 := h0_sp.2
    rw [hS_rest1] at hint_s ⊢; rw [hS_rest0] at hint_0 ⊢
    rw [show Ss r = Ioo 0 (b r) by simp [Ss], h_ker_eq, h_arg_eq] at hint_s ⊢
    rw [show S0 r = Ioo 0 (x.1 r) by simp [S0, hr_val]] at hint_0 ⊢
    rw [show S1 r = Ioo 0 (a r * x.1 r + b r) by simp [S1, hr_val],
      ← integral_const_mul, ← integral_add hint_s (hint_0.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    let Krest : ℝ := ∏ j : Fin q',
      if (r.succAbove j).val < m + 1 then
        ((a (r.succAbove j) * x.1 (r.succAbove j) + b (r.succAbove j)) - y j) ^
          (β (r.succAbove j) - 1)
      else (x.1 (r.succAbove j) - y j) ^ (β (r.succAbove j) - 1)
    have hK1 : ∀ s : ℝ, partialKernel β a b (m + 1) x (r.insertNth s y) =
        Krest * (a r * x.1 r + b r - s) ^ (β r - 1) := fun s => by
      rw [partialKernel, Fin.prod_univ_succAbove _ r]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hr_val,
        lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
      exact mul_comm _ Krest
    have hK0 : ∀ w : ℝ, partialKernel β a b m x (r.insertNth w y) =
        Krest * (x.1 r - w) ^ (β r - 1) := fun w => by
      rw [partialKernel, Fin.prod_univ_succAbove _ r]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hr_val,
        lt_irrefl, ↓reduceIte]
      rw [mul_comm]; congr 1
      exact Finset.prod_congr rfl fun j _ => by simp only [hsucc_lt_iff j]
    have harg0 : ∀ w : ℝ, partialArg a b m (r.insertNth w y) =
        partialArg a b (m + 1) (r.insertNth (a r * w + b r) y) := fun w => by
      rw [partialArg, partialArg]; congr 1; funext k
      by_cases hkr : k = r
      · subst hkr; simp [hr_val]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkr
        simp only [Fin.insertNth_apply_succAbove, hsucc_lt_iff j]
    let g : ℝ → ℝ := fun s => f (partialArg a b (m + 1) (r.insertNth s y))
    have hg_cont : Continuous g :=
      hf.comp ((continuous_partialArg a b (m + 1)).comp <| continuous_pi fun k => by
        by_cases hkr : k = r
        · subst hkr; simpa only [Fin.insertNth_apply_same] using continuous_id'
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkr
          simpa only [Fin.insertNth_apply_succAbove] using continuous_const)
    have hpull : ∀ (I : Set ℝ), MeasurableSet I →
        (∫ s in I, partialKernel β a b (m + 1) x (r.insertNth s y) *
          f (partialArg a b (m + 1) (r.insertNth s y))) =
        Krest * ∫ s in I, (a r * x.1 r + b r - s) ^ (β r - 1) * g s := fun I hI => by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hI fun s _ => by rw [hK1 s, mul_assoc]
    have h3_rw : (∫ w in Ioo (0 : ℝ) (x.1 r),
        partialKernel β a b m x (r.insertNth w y) * f (partialArg a b m (r.insertNth w y))) =
        Krest * ∫ w in Ioo (0 : ℝ) (x.1 r), (x.1 r - w) ^ (β r - 1) * g (a r * w + b r) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun w _ => by
        rw [hK0 w, harg0 w, mul_assoc]
    rw [hpull _ measurableSet_Ioo, hpull _ measurableSet_Ioo, h3_rw,
      oneDim_posAffine_split (hβ r) (ha r) (hb r) (x.2 r).1 hg_cont]
    ring

/-- Core affine telescoping identity for the mixed Riemann-Liouville fractional integral under
any coordinate-wise positive-slope affine contraction `u_k(w) = a_k w + b_k` mapping `[0, 1]`
into `[0, 1]`. -/
theorem mixedRLIntegral_comp_posAffine {q : ℕ} {β a b : Fin q → ℝ}
    (hβ : ∀ k, 0 < β k) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k) (hab : ∀ k, a k + b k ≤ 1)
    {f : UnitCube q → ℝ} (hf : Continuous f) (x : UnitCube q) :
    mixedRLIntegral β f (clampCube fun k => a k * x.1 k + b k) =
      mixedRLNorm β *
        (∑ r : Fin q, mixedRLTailProd β a r *
          ∫ t in mixedRLSplitBox a b r x,
            mixedRLSplitKernel β a b r x t * f (mixedRLSplitArg a b r t)
              ∂(Measure.pi fun _ : Fin q => volume)) +
      (∏ k : Fin q, (a k) ^ (β k)) *
        mixedRLIntegral β (fun y => f (clampCube fun k => a k * y.1 k + b k)) x := by
  have hind : ∀ m ≤ q, partialInt β a b f x m =
      (∑ r ∈ Finset.univ.filter (fun r : Fin q => r.val < m), mixedRLTailProd β a r *
        ∫ t in mixedRLSplitBox a b r x, mixedRLSplitKernel β a b r x t *
          f (mixedRLSplitArg a b r t) ∂(Measure.pi fun _ : Fin q => volume)) +
      partialInt β a b f x 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [partialInt_step hβ ha hb hf x hm, ih (Nat.le_of_succ_le hm),
        show Finset.univ.filter (fun r : Fin q => r.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun r : Fin q => r.val < m)) by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega,
        Finset.sum_insert (by simp), add_assoc]
  have htop := hind q le_rfl
  rw [show Finset.univ.filter (fun r : Fin q => r.val < q) = Finset.univ by ext r; simp] at htop
  have hux_apply : ∀ k : Fin q, (clampCube fun j => a j * x.1 j + b j).1 k = a k * x.1 k + b k :=
    fun k => clampCube_apply_of_mem_Icc
      ⟨by nlinarith [ha k, hb k, (x.2 k).1], by nlinarith [ha k, hab k, (x.2 k).2]⟩
  have hpq : partialInt β a b f x q =
      ∫ t in mixedRLBox (clampCube fun k => a k * x.1 k + b k),
        mixedRLKernel β (clampCube fun k => a k * x.1 k + b k).1 t * f (clampCube t)
          ∂(Measure.pi fun _ : Fin q => volume) := by
    rw [partialInt,
      show partialTail β a q = 1 by
        rw [partialTail, show Finset.univ.filter (fun k : Fin q => q ≤ k.val) = ∅ by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_le]; exact k.isLt, Finset.prod_empty], one_mul,
      show partialBox a b q x = mixedRLBox (clampCube fun k => a k * x.1 k + b k) by
        ext t; simp only [partialBox, mixedRLBox_def, mem_univ_pi, Fin.is_lt, ↓reduceIte,
          hux_apply],
      show partialKernel β a b q x = mixedRLKernel β (clampCube fun k => a k * x.1 k + b k).1 by
        funext t; simp only [partialKernel, mixedRLKernel_def, Fin.is_lt, ↓reduceIte, hux_apply],
      show partialArg a b q = clampCube by funext t; simp only [partialArg, Fin.is_lt, ↓reduceIte]]
  have hp0 : partialInt β a b f x 0 = (∏ k : Fin q, (a k) ^ (β k)) *
      ∫ t in mixedRLBox x, mixedRLKernel β x.1 t *
        f (clampCube fun k => a k * (clampCube t).1 k + b k)
          ∂(Measure.pi fun _ : Fin q => volume) := by
    rw [partialInt,
      show partialTail β a 0 = ∏ k : Fin q, (a k) ^ (β k) by
        rw [partialTail, show Finset.univ.filter (fun k : Fin q => 0 ≤ k.val) = Finset.univ by
          ext k; simp],
      show partialBox a b 0 x = mixedRLBox x by ext t; simp [partialBox, mixedRLBox_def],
      show partialKernel β a b 0 x = mixedRLKernel β x.1 by
        funext t; simp [partialKernel, mixedRLKernel_def]]
    congr 1
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun t ht => ?_
    rw [mem_mixedRLBox_iff] at ht; congr 2; ext k
    have htk : t k ∈ Icc (0 : ℝ) 1 := ⟨(ht k).1.le, le_trans (ht k).2.le (x.2 k).2⟩
    rw [partialArg, clampCube_apply, clampCube_apply, clampCube_apply_of_mem_Icc htk]
    simp only [Nat.not_lt_zero, ↓reduceIte]
  rw [mixedRLIntegral_def, mixedRLIntegral_def, ← hpq, htop, hp0]; ring

/-! ### Theorem 5.2: Self-Referential Equation for the Mixed RL Integral of a Multivariate FIF -/

/-- The inhomogeneous remainder term `\hat{\mathcal{B}}_{i_1...i_q}(x)` for the mixed
Riemann-Liouville fractional integral of an affine-in-`z` multivariate FIF on an affine net. -/
noncomputable def mixedRLBhat {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (β : Fin q → ℝ) (D : AffineVertFIFData (affineContractionNet Δ))
    (i : MultiIdx M) (x : UnitCube q) : ℝ :=
  let a := fun k => affineSlope (Δ.part k) (i k)
  let b := fun k => affineIntercept (Δ.part k) (i k)
  mixedRLNorm β * ((∑ r : Fin q, mixedRLTailProd β a r *
      ∫ t in mixedRLSplitBox a b r x, mixedRLSplitKernel β a b r x t *
        D.toMultivariateFIFData.fifFunction (mixedRLSplitArg a b r t)
        ∂(Measure.pi fun _ : Fin q => volume)) +
    (∏ k : Fin q, (a k) ^ (β k)) * ∫ w in mixedRLBox x,
      mixedRLKernel β x.1 w * D.B i (clampCube w) ∂(Measure.pi fun _ : Fin q => volume))

lemma mixedRLBhat_def {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (β : Fin q → ℝ) (D : AffineVertFIFData (affineContractionNet Δ))
    (i : MultiIdx M) (x : UnitCube q) :
    mixedRLBhat β D i x =
      let a := fun k => affineSlope (Δ.part k) (i k)
      let b := fun k => affineIntercept (Δ.part k) (i k)
      mixedRLNorm β * ((∑ r : Fin q, mixedRLTailProd β a r *
          ∫ t in mixedRLSplitBox a b r x, mixedRLSplitKernel β a b r x t *
            D.toMultivariateFIFData.fifFunction (mixedRLSplitArg a b r t)
            ∂(Measure.pi fun _ : Fin q => volume)) +
        (∏ k : Fin q, (a k) ^ (β k)) * ∫ w in mixedRLBox x,
          mixedRLKernel β x.1 w * D.B i (clampCube w) ∂(Measure.pi fun _ : Fin q => volume)) := by
  rfl

/-- The vertical IFS map `\hat{F}_{i_1...i_q}(x, z)` for the mixed Riemann-Liouville
fractional integral of an affine-in-`z` multivariate FIF. -/
noncomputable def mixedRLFhat {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (β : Fin q → ℝ) (D : AffineVertFIFData (affineContractionNet Δ))
    (i : MultiIdx M) (x : UnitCube q) (z : ℝ) : ℝ :=
  D.delta * (∏ k : Fin q, (affineSlope (Δ.part k) (i k)) ^ (β k)) * z + mixedRLBhat β D i x

lemma mixedRLFhat_def {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (β : Fin q → ℝ) (D : AffineVertFIFData (affineContractionNet Δ))
    (i : MultiIdx M) (x : UnitCube q) (z : ℝ) :
    mixedRLFhat β D i x z =
      D.delta * (∏ k : Fin q, (affineSlope (Δ.part k) (i k)) ^ (β k)) * z +
        mixedRLBhat β D i x := by rfl

private lemma affineSlope_pos_of_even {M : ℕ} (P : GridPartition M) {i : Fin M}
    (hi : Even i.val) : 0 < affineSlope P i := by
  rw [affineSlope_def, ite_eq_left_iff.mpr fun h => absurd hi h, ← GridPartition.width_def]
  exact P.width_pos i

private lemma affineIntercept_nonneg_of_even {M : ℕ} (P : GridPartition M) {i : Fin M}
    (hi : Even i.val) : 0 ≤ affineIntercept P i := by
  rw [affineIntercept_def, ite_eq_left_iff.mpr fun h => absurd hi h]
  exact (P.node_mem_Icc i.castSucc).1

private lemma affineSlope_add_intercept_le_one_of_even {M : ℕ} (P : GridPartition M)
    {i : Fin M} (hi : Even i.val) : affineSlope P i + affineIntercept P i ≤ 1 := by
  rw [affineSlope_def, affineIntercept_def, ite_eq_left_iff.mpr fun h => absurd hi h,
    ite_eq_left_iff.mpr fun h => absurd hi h, sub_add_cancel]
  exact (P.node_mem_Icc i.succ).2

/-- Forward self-referential identity: for every orientation-preserving sub-cell
(`∀ k, Even (i k).val`), the mixed Riemann-Liouville fractional integral of an affine-in-`z`
multivariate FIF `𝒜` satisfies
`𝔍^β 𝒜 (u_i(x)) = \hat{F}_i(x, 𝔍^β 𝒜(x))` for all `x ∈ I^q`. -/
theorem theorem_5_2_mixedRL_mapBox {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {β : Fin q → ℝ} (hβ : ∀ k, 0 < β k)
    (D : AffineVertFIFData (affineContractionNet Δ))
    {i : MultiIdx M} (hi : ∀ k : Fin q, Even (i k).val) (x : UnitCube q) :
    mixedRLIntegral β D.toMultivariateFIFData.fifFunction
        ((affineContractionNet Δ).mapBox i x) =
      mixedRLFhat β D i x (mixedRLIntegral β D.toMultivariateFIFData.fifFunction x) := by
  let a := fun k => affineSlope (Δ.part k) (i k)
  let b := fun k => affineIntercept (Δ.part k) (i k)
  have ha : ∀ k, 0 < a k := fun k => affineSlope_pos_of_even (Δ.part k) (hi k)
  have hb : ∀ k, 0 ≤ b k := fun k => affineIntercept_nonneg_of_even (Δ.part k) (hi k)
  have hab : ∀ k, a k + b k ≤ 1 :=
    fun k => affineSlope_add_intercept_le_one_of_even (Δ.part k) (hi k)
  have hcomp := mixedRLIntegral_comp_posAffine hβ ha hb hab
    D.toMultivariateFIFData.fifFunction.continuous x
  have huBox : ∀ y : UnitCube q,
      (clampCube fun k => a k * y.1 k + b k) = (affineContractionNet Δ).mapBox i y := fun y => by
    ext k
    rw [clampCube_apply_of_mem_Icc
        ⟨by nlinarith [ha k, hb k, (y.2 k).1], by nlinarith [ha k, hab k, (y.2 k).2]⟩,
      ContractionNet.mapBox_apply, affineContractionNet_coord, affineContractionMap_toFun]
  rw [huBox x,
    show (fun y => D.toMultivariateFIFData.fifFunction (clampCube fun k => a k * y.1 k + b k)) =
      fun y => D.delta * D.toMultivariateFIFData.fifFunction y + D.B i y from
        funext fun y => by rw [huBox y, D.selfRef_mapBox i y],
    mixedRLIntegral_add (f := fun y => D.delta * D.toMultivariateFIFData.fifFunction y)
      (g := fun y => D.B i y) hβ
      (continuous_const.mul D.toMultivariateFIFData.fifFunction.continuous) (D.B i).continuous x,
    mixedRLIntegral_const_mul β D.delta D.toMultivariateFIFData.fifFunction x] at hcomp
  rw [hcomp, mixedRLFhat_def, mixedRLBhat_def, mixedRLIntegral_def β (D.B i) x]
  dsimp only [a, b]; ring

/-- Self-referential identity on a sub-cell: for every orientation-preserving sub-cell
(`∀ k, Even (i k).val`) and every `x ∈ Δ.cellBox i`, the mixed Riemann-Liouville fractional
integral `𝔍^β 𝒜` satisfies
`𝔍^β 𝒜(x) = \hat{F}_i(u_i⁻¹(x), 𝔍^β 𝒜(u_i⁻¹(x)))`. -/
theorem theorem_5_2_mixedRL_selfRef {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {β : Fin q → ℝ} (hβ : ∀ k, 0 < β k)
    (D : AffineVertFIFData (affineContractionNet Δ))
    {i : MultiIdx M} (hi : ∀ k : Fin q, Even (i k).val)
    {x : UnitCube q} (hx : x ∈ Δ.cellBox i) :
    mixedRLIntegral β D.toMultivariateFIFData.fifFunction x =
      mixedRLFhat β D i ((affineContractionNet Δ).invBox i x)
        (mixedRLIntegral β D.toMultivariateFIFData.fifFunction
          ((affineContractionNet Δ).invBox i x)) := by
  have h := theorem_5_2_mixedRL_mapBox hβ D hi ((affineContractionNet Δ).invBox i x)
  rwa [(affineContractionNet Δ).mapBox_invBox hx] at h

/-! ### Integer-Order One-Dimensional Corollary for All Sub-Cells -/

/-- For positive integer order `n ≥ 1` in dimension `q = 1`, the algebraic telescoping identity
holds on every sub-cell `i` (both positive-slope even-indexed and negative-slope odd-indexed
`i 0`), confirming that the positive-slope restriction is specific to non-integer orders. -/
theorem theorem_5_2_mixedRL_nat_orders_all_indices {M : Fin 1 → ℕ} {Δ : GridNet 1 M}
    {n : ℕ} (hn : 1 ≤ n) (D : AffineVertFIFData (affineContractionNet Δ))
    (i : MultiIdx M) (x : UnitCube 1) :
    let a := affineSlope (Δ.part 0) (i 0)
    let b := affineIntercept (Δ.part 0) (i 0)
    let 𝒜 := D.toMultivariateFIFData.fifFunction
    mixedRLIntegral (fun _ : Fin 1 => (n : ℝ)) 𝒜 ((affineContractionNet Δ).mapBox i x) =
      D.delta * a ^ n * mixedRLIntegral (fun _ : Fin 1 => (n : ℝ)) 𝒜 x +
        ((n - 1).factorial : ℝ)⁻¹ *
          ((∫ t in (0 : ℝ)..b, (a * x.1 0 + b - t) ^ (n - 1) * 𝒜 (clampCube fun _ => t)) +
            a ^ n * ∫ w in (0 : ℝ)..(x.1 0),
              (x.1 0 - w) ^ (n - 1) * D.B i (clampCube fun _ => w)) := by
  intro a b 𝒜
  have hnat_eval : ∀ (f : UnitCube 1 → ℝ) (y : UnitCube 1),
      mixedRLIntegral (fun _ : Fin 1 => (n : ℝ)) f y =
        ((n - 1).factorial : ℝ)⁻¹ *
          ∫ t in (0 : ℝ)..(y.1 0), (y.1 0 - t) ^ (n - 1) * f (clampCube fun _ => t) := fun f y => by
    have hgam : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
      rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hn).symm,
        Real.Gamma_nat_eq_factorial]
    have hpow : ∀ r : ℝ, r ^ ((n : ℝ) - 1) = r ^ (n - 1) := fun r => by
      rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by
        have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
        linarith, Real.rpow_natCast]
    rw [mixedRLIntegral_one_eq_riemannLiouvilleIntegral, MeasureTheory.riemannLiouvilleIntegral_def,
      hgam, intervalIntegral.integral_of_le (y.2 0).1, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by
      rw [hpow, smul_eq_mul, div_eq_mul_inv]; ring
  rw [hnat_eval 𝒜 ((affineContractionNet Δ).mapBox i x), hnat_eval 𝒜 x,
    show ((affineContractionNet Δ).mapBox i x).1 0 = a * x.1 0 + b by
      simp [ContractionNet.mapBox_apply, affineContractionNet_coord, affineContractionMap_toFun,
        a, b]]
  let g : ℝ → ℝ := fun t => 𝒜 (clampCube fun _ => t)
  have hclamp1 : Continuous (fun t : ℝ => clampCube (fun _ : Fin 1 => t)) :=
    (continuous_clampCube 1).comp (continuous_pi fun _ => continuous_id)
  have hkern_cont : Continuous (fun t : ℝ => (a * x.1 0 + b - t) ^ (n - 1) * g t) :=
    ((continuous_const.sub continuous_id).pow (n - 1)).mul (𝒜.continuous.comp hclamp1)
  have hsub : ∫ t in b..(a * x.1 0 + b), (a * x.1 0 + b - t) ^ (n - 1) * g t =
      a * ∫ w in (0 : ℝ)..(x.1 0), (a * x.1 0 + b - (a * w + b)) ^ (n - 1) * g (a * w + b) := by
    simpa only [mul_zero, zero_add] using (intervalIntegral.mul_integral_comp_mul_add
      (f := fun t => (a * x.1 0 + b - t) ^ (n - 1) * g t) (a := (0 : ℝ)) (b := x.1 0) (c := a)
      (d := b)).symm
  have hpull : (∫ w in (0 : ℝ)..(x.1 0),
        (a * x.1 0 + b - (a * w + b)) ^ (n - 1) * g (a * w + b)) =
      a ^ (n - 1) * (D.delta * (∫ w in (0 : ℝ)..(x.1 0),
          (x.1 0 - w) ^ (n - 1) * 𝒜 (clampCube fun _ => w)) +
        ∫ w in (0 : ℝ)..(x.1 0), (x.1 0 - w) ^ (n - 1) * D.B i (clampCube fun _ => w)) := by
    have h1 : Continuous (fun w : ℝ => D.delta * ((x.1 0 - w) ^ (n - 1) * g w)) :=
      continuous_const.mul (((continuous_const.sub continuous_id).pow (n - 1)).mul
        (𝒜.continuous.comp hclamp1))
    have h2 : Continuous (fun w : ℝ => (x.1 0 - w) ^ (n - 1) * D.B i (clampCube fun _ => w)) :=
      ((continuous_const.sub continuous_id).pow (n - 1)).mul ((D.B i).continuous.comp hclamp1)
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h1.intervalIntegrable (μ := volume) _ _)
        (h2.intervalIntegrable (μ := volume) _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le (x.2 0).1] at hw
    have hw_mem : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1, le_trans hw.2 (x.2 0).2⟩
    have haw_mem : a * w + b ∈ Icc (0 : ℝ) 1 := by
      have hm := (affineContractionMap (Δ.part 0) (i 0)).mapsTo hw_mem
      rw [affineContractionMap_toFun, GridPartition.mem_subinterval_iff] at hm
      exact ⟨le_trans ((Δ.part 0).node_mem_Icc _).1 hm.1,
        le_trans hm.2 ((Δ.part 0).node_mem_Icc _).2⟩
    have hcl : clampCube (fun _ : Fin 1 => a * w + b) =
        (affineContractionNet Δ).mapBox i (clampCube fun _ : Fin 1 => w) := by
      ext k; rw [Fin.eq_zero k, clampCube_apply_of_mem_Icc haw_mem, ContractionNet.mapBox_apply,
        affineContractionNet_coord, affineContractionMap_toFun, clampCube_apply_of_mem_Icc hw_mem]
    have hself : g (a * w + b) =
        D.delta * 𝒜 (clampCube fun _ => w) + D.B i (clampCube fun _ => w) := by
      dsimp only [g]; rw [hcl, D.selfRef_mapBox i]
    rw [hself, show a * x.1 0 + b - (a * w + b) = a * (x.1 0 - w) by ring, mul_pow]
    dsimp only [g]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hkern_cont.intervalIntegrable (μ := volume) 0 b)
      (hkern_cont.intervalIntegrable (μ := volume) b (a * x.1 0 + b)),
    hsub, hpull, ← mul_assoc,
    show a * a ^ (n - 1) = a ^ n by rw [← pow_succ', Nat.sub_add_cancel hn]]
  ring

end

end Papers.arxiv_2206_13186

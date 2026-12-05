module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.CountingForms
public import Papers.arxiv_2206_10004.Defs
public import Papers.arxiv_2206_10004.SimplexMeasure
public import Papers.arxiv_2206_10004.UniformKernelBounds

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Single-Simplex Uniform Smoothing Bound

This module establishes `abs_singleSimplexLaplacian_le`, the single-simplex uniform smoothing
estimate, via conditional circle-measure disintegration, the `L²` Plancherel bound from
`UniformKernelBounds`, Cauchy–Schwarz, and permutation symmetry over the simplex vertices.

## Main declarations

- `integrable_prodRescaledGaussian_shift`: Lebesgue integrability of a shifted product of rescaled
  unit Gaussians.
- `integral_prodRescaledGaussian_shift`: normalization `∫ y, prodRescaledGaussian ... = 1` for
  shifted products of rescaled unit Gaussians.
- `abs_singleSimplexLaplacian_le`: uniform `O(t^{1/2})` bound on the single-simplex Laplacian
  integral against any nonnegative measurable `F ≤ indUnitCube (d + 1)`.

## Source correspondence

Formalizes the single-simplex Cauchy–Schwarz and vertex-symmetry step in Section 5
(`\eqref{unif-integrand}`, `\eqref{unfptform}`, `main.tex:560-609`) of
`main.tex` (Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004v1),
proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set Filter
open scoped Topology BigOperators ENNReal

/-! ### Single-Simplex Uniform Bound via Cauchy–Schwarz and Vertex Symmetry -/

section SingleSimplexBound

private abbrev Vec (D : ℕ) := EuclideanSpace ℝ (Fin D)

/-- Integrability of a shifted product of rescaled unit Gaussians on `(Fin l → ℝ^D)`. -/
lemma integrable_prodRescaledGaussian_shift (D l : ℕ) (s : ℝ)
    (c : Fin l → EuclideanSpace ℝ (Fin D)) :
    Integrable (fun y : Fin l → EuclideanSpace ℝ (Fin D) ↦
      prodRescaledGaussian D l (fun _ ↦ 1) s (fun r ↦ y r - c r)) volume := by
  rw [show (fun y : Fin l → Vec D ↦
        prodRescaledGaussian D l (fun _ ↦ 1) s (fun r ↦ y r - c r)) =
      fun y ↦ ∏ r : Fin l, rescaledKernel D s (unitGaussian D) (y r - c r) by
    ext y; simp [prodRescaledGaussian_apply], volume_pi]
  exact Integrable.fintype_prod fun r ↦
    (integrable_rescaledKernel s (integrable_unitGaussian D)).comp_sub_right (c r)

/-- Normalization of a shifted product of rescaled unit Gaussians for `s > 0`. -/
lemma integral_prodRescaledGaussian_shift (D l : ℕ) {s : ℝ} (hs : 0 < s)
    (c : Fin l → EuclideanSpace ℝ (Fin D)) :
    ∫ y : Fin l → EuclideanSpace ℝ (Fin D),
      prodRescaledGaussian D l (fun _ ↦ 1) s (fun r ↦ y r - c r) = 1 := by
  simp_rw [prodRescaledGaussian_apply, mul_one]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (r : Fin l) (z : Vec D) ↦ rescaledKernel D s (unitGaussian D) (z - c r))]
  exact Finset.prod_eq_one fun r _ ↦ by
    rw [integral_sub_right_eq_self (rescaledKernel D s (unitGaussian D)) (c r),
      integral_rescaledKernel_unitGaussian hs]

private lemma lintegral_ofReal_prodRescaledGaussian_sub2 (D l : ℕ) {s : ℝ} (hs : 0 < s)
    (x₀ : Vec D) (p : Fin l → Vec D) :
    (∫⁻ y : Fin l → Vec D,
      ENNReal.ofReal (prodRescaledGaussian D l (fun _ ↦ 1) s (fun r ↦ y r - x₀ - p r)) ∂volume) =
      1 := by
  have hsub : ∀ y : Fin l → Vec D,
      prodRescaledGaussian D l (fun _ ↦ 1) s (fun r ↦ y r - x₀ - p r) =
        prodRescaledGaussian D l (fun _ ↦ 1) s (fun r ↦ y r - (x₀ + p r)) :=
    fun _ ↦ by congr 1; ext r; exact sub_sub _ _ _
  simp_rw [hsub]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_prodRescaledGaussian_shift D l s (fun r ↦ x₀ + p r))
    (Eventually.of_forall fun _ ↦ prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _),
    integral_prodRescaledGaussian_shift D l hs, ENNReal.ofReal_one]

private lemma measurable_prodRescaledGaussian_sub3 {α : Type*} [MeasurableSpace α]
    (D l : ℕ) (s : ℝ) {f g : α → Fin l → Vec D} {h : α → Vec D}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun a : α ↦
      prodRescaledGaussian D l (fun _ ↦ 1) s (fun r ↦ f a r - h a - g a r) := by
  simp only [prodRescaledGaussian_apply, mul_one]
  exact Finset.measurable_prod Finset.univ fun r _ ↦
    (continuous_rescaledGaussian D s).measurable.comp
      ((((measurable_pi_apply r).comp hf).sub hh).sub ((measurable_pi_apply r).comp hg))

private lemma measurable_condSphereMeasure_snoc {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ) :
    Measurable fun p_pref : Fin m → Vec (m + 1 + 1) ↦
      (condSphereMeasure v lam (Fin.last m) p_pref).map
        (Fin.snoc (α := fun _ ↦ Vec (m + 1 + 1)) p_pref) := by
  let κ : ProbabilityTheory.Kernel (Fin m → Vec (m + 1 + 1)) (Vec (m + 1 + 1)) :=
    ⟨condSphereMeasure v lam (Fin.last m), measurable_condSphereMeasure v lam (Fin.last m)⟩
  have _ : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun p ↦ isProbabilityMeasure_condSphereMeasure v lam (Fin.last m) p⟩
  have hsnoc : Measurable fun q : (Fin m → Vec (m + 1 + 1)) × Vec (m + 1 + 1) ↦
      Fin.snoc (α := fun _ ↦ Vec (m + 1 + 1)) q.1 q.2 := by
    refine Measurable.of_eval fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact measurable_snd
    | cast r => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply r).comp measurable_fst
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun p_pref : Fin m → Vec (m + 1 + 1) ↦
      ((condSphereMeasure v lam (Fin.last m) p_pref).map
        (Fin.snoc (α := fun _ ↦ Vec (m + 1 + 1)) p_pref)) s) =
      fun p_pref ↦ ∫⁻ p_last, s.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (Fin.snoc (α := fun _ ↦ Vec (m + 1 + 1)) p_pref p_last) ∂κ p_pref := by
    ext1 p_pref
    have hp : Measurable (Fin.snoc (α := fun _ ↦ Vec (m + 1 + 1)) p_pref) :=
      hsnoc.comp ((measurable_const (a := p_pref)).prodMk
        (measurable_id : Measurable fun p_last : Vec (m + 1 + 1) ↦ p_last))
    rw [Measure.map_apply hp hs, ← lintegral_indicator_one (hp hs)]
    exact lintegral_congr fun p_last ↦ by
      by_cases h : Fin.snoc (α := fun _ ↦ Vec (m + 1 + 1)) p_pref p_last ∈ s <;> simp [h]
  rw [heq]
  exact ((measurable_const.indicator hs).comp hsnoc).lintegral_kernel_prod_right'

private lemma integral_simplexMeasure_lastSummand {m : ℕ} (v : Fin (m + 1) → Vec (m + 1))
    (lam : ℝ) {s : ℝ} (hs : 0 < s) (x : Fin (m + 1 + 1) → Vec (m + 1 + 1)) :
    (∫ p : Fin (m + 1) → Vec (m + 1 + 1),
        rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1))
            (x (Fin.last (m + 1)) - x 0 - p (Fin.last m)) *
          (∏ r : Fin m, rescaledKernel (m + 1 + 1) s (unitGaussian (m + 1 + 1))
            (x r.castSucc.succ - x 0 - p r.castSucc))
        ∂simplexMeasure v lam) =
      ∫ p_pref : Fin m → Vec (m + 1 + 1),
        condLaplacianKernel v lam s p_pref (x (Fin.last (m + 1)) - x 0) *
          prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
            (fun r ↦ x r.castSucc.succ - x 0 - p_pref r)
        ∂simplexPrefixMeasure v lam m (Nat.le_succ m) := by
  let g : (Fin (m + 1) → Vec (m + 1 + 1)) → ℝ := fun p ↦
    rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1))
        (x (Fin.last (m + 1)) - x 0 - p (Fin.last m)) *
      ∏ r : Fin m, rescaledKernel (m + 1 + 1) s (unitGaussian (m + 1 + 1))
        (x r.castSucc.succ - x 0 - p r.castSucc)
  have hg_meas : Measurable g :=
    ((continuous_rescaledLaplacian (m + 1 + 1) s).measurable.comp
      (measurable_const.sub (measurable_pi_apply (Fin.last m)))).mul
      (Finset.measurable_prod Finset.univ fun r _ ↦
        (continuous_rescaledGaussian (m + 1 + 1) s).measurable.comp
          (measurable_const.sub (measurable_pi_apply r.castSucc)))
  have hg_int : Integrable g (simplexMeasure v lam) := by
    refine (integrable_const (laplacianBoundConst (m + 1 + 1) s *
      (s ^ (-((m + 1 + 1 : ℕ) : ℝ))) ^ m)).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
      rescaledKernel_nonneg hs.le unitGaussian_nonneg _)]
    refine mul_le_mul (abs_rescaledKernel_unitGaussianLaplacian_le_const _ hs _) ?_
      (Finset.prod_nonneg fun _ _ ↦ rescaledKernel_nonneg hs.le unitGaussian_nonneg _)
      (laplacianBoundConst_nonneg _ hs)
    simpa [Finset.card_fin] using
      prod_rescaledGaussian_le (m + 1 + 1) (Finset.univ : Finset (Fin m)) hs
        (fun r ↦ x r.castSucc.succ - x 0 - p r.castSucc)
  have hbind_eq : simplexMeasure v lam =
      (simplexPrefixMeasure v lam m (Nat.le_succ m)).bind (fun p_pref ↦
        (condSphereMeasure v lam (Fin.last m) p_pref).map
          (Fin.snoc (α := fun _ ↦ Vec (m + 1 + 1)) p_pref)) := by
    rw [simplexMeasure_def, simplexPrefixMeasure_succ]; rfl
  rw [hbind_eq] at hg_int
  change ∫ p, g p ∂simplexMeasure v lam = _
  rw [hbind_eq, Measure.integral_bind (measurable_condSphereMeasure_snoc v lam).aemeasurable hg_int]
  refine integral_congr_ae (Eventually.of_forall fun p_pref ↦ ?_)
  dsimp only
  have hsnoc_m : Measurable (Fin.snoc (α := fun _ ↦ Vec (m + 1 + 1)) p_pref) := by
    refine Measurable.of_eval fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact measurable_id
    | cast r => simp only [Fin.snoc_castSucc]; exact measurable_const
  rw [integral_map hsnoc_m.aemeasurable hg_meas.aestronglyMeasurable]
  simp only [g, Fin.snoc_last, Fin.snoc_castSucc, integral_mul_const]
  rw [condLaplacianKernel_def]
  congr 1
  simp only [prodRescaledGaussian_apply, mul_one]

private lemma prod_fin_last_zero_mid {m : ℕ} {α : Type*} [CommMonoid α]
    (f : Fin (m + 1 + 1) → α) :
    ∏ a : Fin (m + 1 + 1), f a =
      f (Fin.last (m + 1)) * (f 0 * ∏ r : Fin m, f r.castSucc.succ) := by
  rw [Fin.prod_univ_castSucc, mul_comm _ (f (Fin.last (m + 1))), Fin.prod_univ_succ]; rfl

private lemma integral_splitLastOrigin (D m : ℕ)
    (g : Vec D → Vec D → (Fin m → Vec D) → ℝ) :
    (∫ x : Fin (m + 1 + 1) → Vec D,
      g (x (Fin.last (m + 1))) (x 0) (fun r ↦ x r.castSucc.succ)) =
      ∫ q : Vec D × (Vec D × (Fin m → Vec D)), g q.1 q.2.1 q.2.2 := by
  let e₂ := (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (m + 1 + 1) ↦ Vec D) (Fin.last (m + 1))).symm
  let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Vec D) 0).symm
  have he₂ : MeasurePreserving e₂ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1 + 1) ↦ Vec D) (Fin.last (m + 1))).symm
  have he₁ : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Vec D)) e₁)
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Vec D) 0).symm
  rw [← he₂.integral_comp', ← he₁.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun ⟨z, x₀, x_mid⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  change g (e₂ (z, e₁ (x₀, x_mid)) (Fin.last (m + 1))) (e₂ (z, e₁ (x₀, x_mid)) 0)
    (fun r ↦ e₂ (z, e₁ (x₀, x_mid)) r.castSucc.succ) = g z x₀ x_mid
  have hlast : e₂ (z, e₁ (x₀, x_mid)) (Fin.last (m + 1)) = z :=
    Fin.insertNth_apply_same (α := fun _ : Fin (m + 1 + 1) ↦ Vec D)
      (Fin.last (m + 1)) z (e₁ (x₀, x_mid))
  have hzero : e₂ (z, e₁ (x₀, x_mid)) 0 = x₀ := by
    change (Fin.last (m + 1)).insertNth (α := fun _ : Fin (m + 1 + 1) ↦ Vec D) z (e₁ (x₀, x_mid))
        ((Fin.last (m + 1)).succAbove 0) = x₀
    rw [Fin.insertNth_apply_succAbove]
    exact Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ Vec D) 0 x₀ x_mid
  have hmid : (fun r : Fin m ↦ e₂ (z, e₁ (x₀, x_mid)) r.castSucc.succ) = x_mid := by
    ext r j
    rw [show r.castSucc.succ = (Fin.last (m + 1)).succAbove ((0 : Fin (m + 1)).succAbove r) by
      ext; simp]
    change (Fin.last (m + 1)).insertNth (α := fun _ : Fin (m + 1 + 1) ↦ Vec D) z
        ((0 : Fin (m + 1)).insertNth (α := fun _ : Fin (m + 1) ↦ Vec D) x₀ x_mid)
        ((Fin.last (m + 1)).succAbove ((0 : Fin (m + 1)).succAbove r)) j = x_mid r j
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  rw [hlast, hzero, hmid]

private lemma integrable_indUnitCube_mul_prodGaussian (D m : ℕ) {s : ℝ} (hs : 0 < s)
    (p_pref : Fin m → Vec D) :
    Integrable (fun u : Vec D × (Fin m → Vec D) ↦
      indUnitCube D u.1 *
        prodRescaledGaussian D m (fun _ ↦ 1) s (fun r ↦ u.2 r - u.1 - p_pref r)) volume := by
  have hm : Measurable fun u : Vec D × (Fin m → Vec D) ↦
      indUnitCube D u.1 *
        prodRescaledGaussian D m (fun _ ↦ 1) s (fun r ↦ u.2 r - u.1 - p_pref r) :=
    ((measurable_indUnitCube D).comp measurable_fst).mul
      (measurable_prodRescaledGaussian_sub3 D m s measurable_snd measurable_const measurable_fst)
  have hm_ofReal : Measurable fun u : Vec D × (Fin m → Vec D) ↦ ENNReal.ofReal
      (indUnitCube D u.1 *
        prodRescaledGaussian D m (fun _ ↦ 1) s (fun r ↦ u.2 r - u.1 - p_pref r)) :=
    ENNReal.measurable_ofReal.comp hm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
    mul_nonneg (indUnitCube_nonneg D _)
      (prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _)),
    Measure.volume_eq_prod, lintegral_prod _ hm_ofReal.aemeasurable]
  have hslice : ∀ x₀ : Vec D,
      (∫⁻ x_mid : Fin m → Vec D, ENNReal.ofReal (indUnitCube D x₀ *
          prodRescaledGaussian D m (fun _ ↦ 1) s (fun r ↦ x_mid r - x₀ - p_pref r)) ∂volume) =
        ENNReal.ofReal (indUnitCube D x₀) := fun x₀ ↦ by
    simp_rw [ENNReal.ofReal_mul (indUnitCube_nonneg D x₀)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_ofReal_prodRescaledGaussian_sub2 D m hs x₀ p_pref, mul_one]
  simp_rw [hslice]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_indUnitCube D)
    (Eventually.of_forall fun _ ↦ indUnitCube_nonneg D _), integral_indUnitCube]
  exact ENNReal.ofReal_lt_top

private lemma integral_indUnitCube_mul_prodGaussian (D m : ℕ) {s : ℝ} (hs : 0 < s)
    (p_pref : Fin m → Vec D) :
    ∫ u : Vec D × (Fin m → Vec D),
      indUnitCube D u.1 *
        prodRescaledGaussian D m (fun _ ↦ 1) s (fun r ↦ u.2 r - u.1 - p_pref r) = 1 := by
  have hu := integrable_indUnitCube_mul_prodGaussian D m hs p_pref
  rw [Measure.volume_eq_prod] at hu ⊢
  rw [integral_prod _ hu]
  have hslice : ∀ x₀ : Vec D,
      (∫ x_mid : Fin m → Vec D, indUnitCube D x₀ *
          prodRescaledGaussian D m (fun _ ↦ 1) s (fun r ↦ x_mid r - x₀ - p_pref r)) =
        indUnitCube D x₀ := fun x₀ ↦ by
    rw [integral_const_mul, show (fun x_mid : Fin m → Vec D ↦
        prodRescaledGaussian D m (fun _ ↦ 1) s (fun r ↦ x_mid r - x₀ - p_pref r)) =
        fun x_mid ↦ prodRescaledGaussian D m (fun _ ↦ 1) s
          (fun r ↦ x_mid r - (x₀ + p_pref r)) by ext; congr 1; ext r; exact sub_sub _ _ _,
      integral_prodRescaledGaussian_shift D m hs, mul_one]
  dsimp only
  simp_rw [hslice]
  exact integral_indUnitCube D

private lemma integral_lastSummand_eq_conv {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) {F : Vec (m + 1 + 1) → ℝ} (hFm : Measurable F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_le : ∀ z, F z ≤ indUnitCube (m + 1 + 1) z) :
    (∫ x : Fin (m + 1 + 1) → Vec (m + 1 + 1),
        (∏ a : Fin (m + 1 + 1), F (x a)) *
          ∫ p : Fin (m + 1) → Vec (m + 1 + 1),
            rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1))
                (x (Fin.last (m + 1)) - x 0 - p (Fin.last m)) *
              (∏ r : Fin m, rescaledKernel (m + 1 + 1) s (unitGaussian (m + 1 + 1))
                (x r.castSucc.succ - x 0 - p r.castSucc))
            ∂simplexMeasure v lam) =
      ∫ p_pref : Fin m → Vec (m + 1 + 1),
        (∫ u : Vec (m + 1 + 1) × (Fin m → Vec (m + 1 + 1)),
          (F u.1 * ∏ r : Fin m, F (u.2 r)) * convCondLaplacian v lam s F p_pref u.1 *
            prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s (fun r ↦ u.2 r - u.1 - p_pref r))
        ∂simplexPrefixMeasure v lam m (Nat.le_succ m) := by
  let ν := simplexPrefixMeasure v lam m (Nat.le_succ m)
  let Q := Vec (m + 1 + 1) × (Vec (m + 1 + 1) × (Fin m → Vec (m + 1 + 1)))
  let Ψ : Q → (Fin m → Vec (m + 1 + 1)) → ℝ := fun q p_pref ↦
    F q.1 * (F q.2.1 * ∏ r : Fin m, F (q.2.2 r)) *
      condLaplacianKernel v lam s p_pref (q.1 - q.2.1) *
      prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s (fun r ↦ q.2.2 r - q.2.1 - p_pref r)
  have hF_le_one : ∀ z, F z ≤ 1 := fun z ↦ (hF_le z).trans (indUnitCube_le_one _ z)
  have hrew_x : (∫ x : Fin (m + 1 + 1) → Vec (m + 1 + 1), (∏ a, F (x a)) *
        ∫ p, rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1))
              (x (Fin.last (m + 1)) - x 0 - p (Fin.last m)) *
            (∏ r : Fin m, rescaledKernel (m + 1 + 1) s (unitGaussian (m + 1 + 1))
              (x r.castSucc.succ - x 0 - p r.castSucc))
          ∂simplexMeasure v lam) =
      ∫ q : Q, ∫ p_pref, Ψ q p_pref ∂ν := by
    have hpt : ∀ x : Fin (m + 1 + 1) → Vec (m + 1 + 1),
        (∏ a, F (x a)) * (∫ p, rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1))
              (x (Fin.last (m + 1)) - x 0 - p (Fin.last m)) *
            (∏ r : Fin m, rescaledKernel (m + 1 + 1) s (unitGaussian (m + 1 + 1))
              (x r.castSucc.succ - x 0 - p r.castSucc))
          ∂simplexMeasure v lam) =
        ∫ p_pref, Ψ (x (Fin.last (m + 1)), (x 0, fun r ↦ x r.castSucc.succ)) p_pref ∂ν := by
      intro x
      rw [integral_simplexMeasure_lastSummand v lam hs x, prod_fin_last_zero_mid,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p_pref ↦ ?_)
      dsimp only [Ψ]; ring
    simp_rw [hpt]
    exact integral_splitLastOrigin (m + 1 + 1) m
      (fun z x₀ x_mid ↦ ∫ p_pref, Ψ (z, (x₀, x_mid)) p_pref ∂ν)
  have hmΨ : Measurable (Function.uncurry Ψ) := by
    have hm1 : Measurable fun r : Q × (Fin m → Vec (m + 1 + 1)) ↦ F r.1.1 :=
      hFm.comp (measurable_fst.comp measurable_fst)
    have hm2 : Measurable fun r : Q × (Fin m → Vec (m + 1 + 1)) ↦
        F r.1.2.1 * ∏ j : Fin m, F (r.1.2.2 j) :=
      (hFm.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul
        (Finset.measurable_prod Finset.univ fun j _ ↦
          hFm.comp ((measurable_pi_apply j).comp
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have hm3 : Measurable fun r : Q × (Fin m → Vec (m + 1 + 1)) ↦
        condLaplacianKernel v lam s r.2 (r.1.1 - r.1.2.1) :=
      (condLaplacianKernel_measurable v lam s).comp
        ((measurable_snd : Measurable fun r : Q × (Fin m → Vec (m + 1 + 1)) ↦ r.2).prodMk
          ((measurable_fst.comp (measurable_fst :
              Measurable fun r : Q × (Fin m → Vec (m + 1 + 1)) ↦ r.1)).sub
            (measurable_fst.comp (measurable_snd.comp (measurable_fst :
              Measurable fun r : Q × (Fin m → Vec (m + 1 + 1)) ↦ r.1)))))
    have hm4 : Measurable fun r : Q × (Fin m → Vec (m + 1 + 1)) ↦
        prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s (fun j ↦ r.1.2.2 j - r.1.2.1 - r.2 j) :=
      measurable_prodRescaledGaussian_sub3 (m + 1 + 1) m s
        (measurable_snd.comp (measurable_snd.comp measurable_fst)) measurable_snd
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
    exact ((hm1.mul hm2).mul hm3).mul hm4
  have hΨ_pt_bd : ∀ q p_pref, |Ψ q p_pref| ≤ laplacianBoundConst (m + 1 + 1) s *
      (indUnitCube (m + 1 + 1) q.1 * (indUnitCube (m + 1 + 1) q.2.1 *
        prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
          (fun r ↦ q.2.2 r - q.2.1 - p_pref r))) := by
    rintro ⟨z, u⟩ p_pref; dsimp only [Ψ]
    have hprod_le : F u.1 * ∏ r : Fin m, F (u.2 r) ≤ indUnitCube (m + 1 + 1) u.1 :=
      (mul_le_of_le_one_right (hF_nn u.1)
        (Finset.prod_le_one₀ (fun _ _ ↦ hF_nn _) fun _ _ ↦ hF_le_one _)).trans (hF_le u.1)
    have hprod_nn : 0 ≤ F u.1 * ∏ r : Fin m, F (u.2 r) :=
      mul_nonneg (hF_nn _) (Finset.prod_nonneg fun _ _ ↦ hF_nn _)
    have hgnn : 0 ≤ prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
        (fun r ↦ u.2 r - u.1 - p_pref r) :=
      prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hF_nn z), abs_of_nonneg hprod_nn,
      abs_of_nonneg hgnn]
    have h1 := mul_le_mul (hF_le z) hprod_le hprod_nn (indUnitCube_nonneg _ z)
    have h2 := mul_le_mul h1 (abs_condLaplacianKernel_le v lam hs p_pref (z - u.1)) (abs_nonneg _)
      (mul_nonneg (indUnitCube_nonneg _ _) (indUnitCube_nonneg _ _))
    exact (mul_le_mul_of_nonneg_right h2 hgnn).trans_eq (by ring)
  have hdom_slice : ∀ p_pref : Fin m → Vec (m + 1 + 1), Integrable
      (fun q : Q ↦
        laplacianBoundConst (m + 1 + 1) s * (indUnitCube (m + 1 + 1) q.1 *
          (indUnitCube (m + 1 + 1) q.2.1 *
            prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
              (fun r ↦ q.2.2 r - q.2.1 - p_pref r)))) volume := fun p_pref ↦ by
    rw [Measure.volume_eq_prod]
    exact ((integrable_indUnitCube _).mul_prod
      (integrable_indUnitCube_mul_prodGaussian (m + 1 + 1) m hs p_pref)).const_mul _
  have hΨ_slice_int : ∀ p_pref, Integrable (fun q : Q ↦ Ψ q p_pref) volume := fun p_pref ↦
    (hdom_slice p_pref).mono'
      (hmΨ.of_uncurry_right (y := p_pref)).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hΨ_pt_bd q p_pref)
  have hΨ_joint : Integrable (Function.uncurry Ψ) (volume.prod ν) := by
    refine ⟨hmΨ.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_prod_symm (fun r : Q × (Fin m → Vec (m + 1 + 1)) ↦ ‖Function.uncurry Ψ r‖ₑ)
        hmΨ.eNorm.aemeasurable]
    have hbd_p : ∀ p_pref, (∫⁻ q, ‖Ψ q p_pref‖ₑ ∂volume) ≤
        ENNReal.ofReal (laplacianBoundConst (m + 1 + 1) s) := fun p_pref ↦ by
      have hdom_int : ∫ q : Q,
          laplacianBoundConst (m + 1 + 1) s * (indUnitCube (m + 1 + 1) q.1 *
            (indUnitCube (m + 1 + 1) q.2.1 * prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
              (fun r ↦ q.2.2 r - q.2.1 - p_pref r))) = laplacianBoundConst (m + 1 + 1) s := by
        rw [integral_const_mul, Measure.volume_eq_prod,
          integral_prod_mul (f := indUnitCube (m + 1 + 1))
            (g := fun u : Vec (m + 1 + 1) × (Fin m → Vec (m + 1 + 1)) ↦
              indUnitCube (m + 1 + 1) u.1 *
                prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
                  (fun r ↦ u.2 r - u.1 - p_pref r)),
          integral_indUnitCube,
          integral_indUnitCube_mul_prodGaussian (m + 1 + 1) m hs p_pref, one_mul, mul_one]
      calc (∫⁻ q, ‖Ψ q p_pref‖ₑ ∂volume)
          ≤ ∫⁻ q : Q, ENNReal.ofReal (laplacianBoundConst (m + 1 + 1) s *
              (indUnitCube (m + 1 + 1) q.1 * (indUnitCube (m + 1 + 1) q.2.1 *
                prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
                  (fun r ↦ q.2.2 r - q.2.1 - p_pref r)))) ∂volume := by
            refine lintegral_mono fun q ↦ ?_
            rw [← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hΨ_pt_bd q p_pref)
        _ = ENNReal.ofReal (laplacianBoundConst (m + 1 + 1) s) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hdom_slice p_pref)
              (Eventually.of_forall fun _ ↦
                mul_nonneg (laplacianBoundConst_nonneg _ hs) (mul_nonneg (indUnitCube_nonneg _ _)
                  (mul_nonneg (indUnitCube_nonneg _ _)
                    (prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _)))), hdom_int]
    exact (lintegral_mono hbd_p).trans_lt
      (by simp only [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_lt_top])
  rw [hrew_x, integral_integral_swap hΨ_joint]
  refine integral_congr_ae (Eventually.of_forall fun p_pref ↦ ?_)
  have hsi : Integrable (fun q : Q ↦ Ψ q p_pref) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hΨ_slice_int p_pref
  dsimp only
  rw [Measure.volume_eq_prod, integral_prod_symm (fun q : Q ↦ Ψ q p_pref) hsi]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [Ψ]; rw [convCondLaplacian_def]
  have hpull : (fun z ↦ F z * (F u.1 * ∏ r : Fin m, F (u.2 r)) *
        condLaplacianKernel v lam s p_pref (z - u.1) *
        prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s (fun r ↦ u.2 r - u.1 - p_pref r)) =
      fun z ↦ ((F u.1 * ∏ r : Fin m, F (u.2 r)) *
        prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s (fun r ↦ u.2 r - u.1 - p_pref r)) *
        (F z * condLaplacianKernel v lam s p_pref (z - u.1)) := by ext z; ring
  simp_rw [hpull]
  rw [integral_const_mul]; ring

private lemma integrable_convCondLaplacian_sq_local {m : ℕ}
    (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ) {s : ℝ} (hs : 0 < s)
    {F : Vec (m + 1 + 1) → ℝ} (hFm : Measurable F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_le : ∀ z, F z ≤ indUnitCube (m + 1 + 1) z) (p_pref : Fin m → Vec (m + 1 + 1)) :
    Integrable (fun x₀ ↦ (convCondLaplacian v lam s F p_pref x₀) ^ 2) volume := by
  let K := condLaplacianKernel v lam s p_pref
  have hK_int := integrable_condLaplacianKernel v lam s p_pref
  have hF_int := integrable_of_le_indUnitCube hFm hF_nn hF_le
  have hFK_prod : Integrable (fun q : Vec (m + 1 + 1) × Vec (m + 1 + 1) ↦
      F q.1 * K (q.1 - q.2)) (volume.prod volume) := by
    have hm : Measurable fun q : Vec (m + 1 + 1) × Vec (m + 1 + 1) ↦ F q.1 * K (q.1 - q.2) :=
      (hFm.comp measurable_fst).mul
        ((condLaplacianKernel_measurable v lam s).comp
          ((measurable_const (a := p_pref)).prodMk (measurable_fst.sub measurable_snd)))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_prod (fun q : Vec (m + 1 + 1) × Vec (m + 1 + 1) ↦ ‖F q.1 * K (q.1 - q.2)‖ₑ)
        hm.eNorm.aemeasurable]
    have hinner : ∀ z : Vec (m + 1 + 1),
        (∫⁻ x₀ : Vec (m + 1 + 1), ‖F z * K (z - x₀)‖ₑ ∂volume) =
          ‖F z‖ₑ * ∫⁻ w : Vec (m + 1 + 1), ‖K w‖ₑ ∂volume := fun z ↦ by
      simp_rw [eNorm_mul, lintegral_const_mul' _ _ eNorm_ne_top]
      congr 1; exact lintegral_sub_left_eq_self (fun w ↦ ‖K w‖ₑ) z
    rw [lintegral_congr hinner,
      lintegral_mul_const' _ _ hK_int.hasFiniteIntegral.lt_top.ne]
    exact ENNReal.mul_lt_top hF_int.hasFiniteIntegral.lt_top hK_int.hasFiniteIntegral.lt_top
  have hconv_int : Integrable (convCondLaplacian v lam s F p_pref) volume := by
    rw [show convCondLaplacian v lam s F p_pref = fun x₀ ↦ ∫ z, F z * K (z - x₀) from
      funext fun x₀ ↦ convCondLaplacian_def v lam s F p_pref x₀]
    exact hFK_prod.integral_prod_right
  have hm2 : Measurable fun x₀ : Vec (m + 1 + 1) ↦
      (convCondLaplacian v lam s F p_pref x₀) ^ 2 :=
    ((measurable_convCondLaplacian v lam s hFm).comp
      ((measurable_const (a := p_pref)).prodMk
        (measurable_id : Measurable fun x₀ : Vec (m + 1 + 1) ↦ x₀))).pow_const 2
  refine (hconv_int.norm.const_mul (laplacianBoundConst (m + 1 + 1) s)).mono'
    hm2.aestronglyMeasurable (Eventually.of_forall fun x₀ ↦ ?_)
  calc ‖convCondLaplacian v lam s F p_pref x₀ ^ 2‖
      = |convCondLaplacian v lam s F p_pref x₀| * |convCondLaplacian v lam s F p_pref x₀| := by
        rw [Real.norm_eq_abs, abs_pow, sq]
    _ ≤ laplacianBoundConst (m + 1 + 1) s * ‖convCondLaplacian v lam s F p_pref x₀‖ := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_convCondLaplacian_le v lam hs hF_nn hF_le p_pref x₀)
          (abs_nonneg _)

private lemma lintegral_convCondLaplacian_sq_mul_prodGaussian {m : ℕ}
    (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ) {s : ℝ} (hs : 0 < s)
    {F : Vec (m + 1 + 1) → ℝ} (hFm : Measurable F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_le : ∀ z, F z ≤ indUnitCube (m + 1 + 1) z) (p_pref : Fin m → Vec (m + 1 + 1)) :
    (∫⁻ u : Vec (m + 1 + 1) × (Fin m → Vec (m + 1 + 1)),
        ENNReal.ofReal ((convCondLaplacian v lam s F p_pref u.1) ^ 2 *
          prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
            (fun r ↦ u.2 r - u.1 - p_pref r)) ∂volume) =
      ENNReal.ofReal (∫ x₀, (convCondLaplacian v lam s F p_pref x₀) ^ 2) := by
  let U := Vec (m + 1 + 1) × (Fin m → Vec (m + 1 + 1))
  have hm_u : Measurable fun u : U ↦
      ENNReal.ofReal ((convCondLaplacian v lam s F p_pref u.1) ^ 2 *
        prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s (fun r ↦ u.2 r - u.1 - p_pref r)) :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_convCondLaplacian v lam s hFm).comp
        ((measurable_const (a := p_pref)).prodMk
          (measurable_fst : Measurable fun u : U ↦ u.1))).pow_const 2).mul
        (measurable_prodRescaledGaussian_sub3 (m + 1 + 1) m s
          measurable_snd measurable_const measurable_fst))
  rw [Measure.volume_eq_prod, lintegral_prod _ hm_u.aemeasurable]
  have hx₀ : ∀ x₀ : Vec (m + 1 + 1),
      (∫⁻ x_mid : Fin m → Vec (m + 1 + 1), ENNReal.ofReal
          ((convCondLaplacian v lam s F p_pref x₀) ^ 2 *
            prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
              (fun r ↦ x_mid r - x₀ - p_pref r)) ∂volume) =
        ENNReal.ofReal ((convCondLaplacian v lam s F p_pref x₀) ^ 2) := fun x₀ ↦ by
    simp_rw [ENNReal.ofReal_mul (sq_nonneg (convCondLaplacian v lam s F p_pref x₀))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_ofReal_prodRescaledGaussian_sub2 (m + 1 + 1) m hs x₀ p_pref, mul_one]
  simp_rw [hx₀]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_convCondLaplacian_sq_local v lam hs hFm hF_nn hF_le p_pref)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm

private lemma abs_lastSummand_le {m : ℕ} {v : Fin (m + 1) → Vec (m + 1)}
    (hv : LinearIndependent ℝ v) :
    ∃ C > 0, ∀ {lam t : ℝ}, 0 < lam → 0 < t →
      ∀ {F : Vec (m + 1 + 1) → ℝ}, Measurable F → (∀ z, 0 ≤ F z) →
        (∀ z, F z ≤ indUnitCube (m + 1 + 1) z) →
        |∫ x : Fin (m + 1 + 1) → Vec (m + 1 + 1), (∏ a, F (x a)) *
            ∫ p : Fin (m + 1) → Vec (m + 1 + 1),
              rescaledKernel (m + 1 + 1) (t * lam) (unitGaussianLaplacian (m + 1 + 1))
                  (x (Fin.last (m + 1)) - x 0 - p (Fin.last m)) *
                (∏ r : Fin m, rescaledKernel (m + 1 + 1) (t * lam) (unitGaussian (m + 1 + 1))
                  (x r.castSucc.succ - x 0 - p r.castSucc))
              ∂simplexMeasure v lam| ≤ C * t ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hconv_sq⟩ := integral_conv_condLaplacianKernel_sq_le hv
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.2 hC₀, fun {lam t} hlam ht {F} hFm hF_nn hF_le ↦ ?_⟩
  let s : ℝ := t * lam
  have hs : 0 < s := mul_pos ht hlam
  let ν := simplexPrefixMeasure v lam m (Nat.le_succ m)
  have hF_le_one : ∀ z, F z ≤ 1 := fun z ↦ (hF_le z).trans (indUnitCube_le_one _ z)
  rw [integral_lastSummand_eq_conv v lam hs hFm hF_nn hF_le]
  let Ω := (Fin m → Vec (m + 1 + 1)) × (Vec (m + 1 + 1) × (Fin m → Vec (m + 1 + 1)))
  let μΩ : Measure Ω := ν.prod volume
  let f₁ : Ω → ℝ := fun ω ↦ indUnitCube (m + 1 + 1) ω.2.1 *
    Real.sqrt (prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s (fun r ↦ ω.2.2 r - ω.2.1 - ω.1 r))
  let f₂ : Ω → ℝ := fun ω ↦
    (F ω.2.1 * ∏ r : Fin m, F (ω.2.2 r)) * convCondLaplacian v lam s F ω.1 ω.2.1 *
      Real.sqrt (prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
        (fun r ↦ ω.2.2 r - ω.2.1 - ω.1 r))
  have hm_Gs : Measurable fun ω : Ω ↦
      prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s (fun r ↦ ω.2.2 r - ω.2.1 - ω.1 r) :=
    measurable_prodRescaledGaussian_sub3 (m + 1 + 1) m s
      (measurable_snd.comp measurable_snd) measurable_fst (measurable_fst.comp measurable_snd)
  have hf₁_meas : Measurable f₁ :=
    ((measurable_indUnitCube _).comp (measurable_fst.comp measurable_snd)).mul hm_Gs.sqrt
  have hf₂_meas : Measurable f₂ :=
    (((hFm.comp (measurable_fst.comp measurable_snd)).mul
      (Finset.measurable_prod Finset.univ fun r _ ↦
        hFm.comp ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)))).mul
      ((measurable_convCondLaplacian v lam s hFm).comp
        ((measurable_fst : Measurable fun ω : Ω ↦ ω.1).prodMk
          (measurable_fst.comp (measurable_snd : Measurable fun ω : Ω ↦ ω.2))))).mul hm_Gs.sqrt
  have hf₁_sq_eq : ∀ ω : Ω, (f₁ ω) ^ 2 = indUnitCube (m + 1 + 1) ω.2.1 *
      prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s (fun r ↦ ω.2.2 r - ω.2.1 - ω.1 r) :=
    fun ω ↦ by
      dsimp only [f₁]
      rw [mul_pow, indUnitCube_sq,
        Real.sq_sqrt (prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _)]
  have hf₁_sq_int : Integrable (fun ω : Ω ↦ (f₁ ω) ^ 2) μΩ := by
    have hm_ofReal : Measurable fun ω : Ω ↦ ENNReal.ofReal ((f₁ ω) ^ 2) :=
      ENNReal.measurable_ofReal.comp (hf₁_meas.pow_const 2)
    refine ⟨(hf₁_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod _ hm_ofReal.aemeasurable]
    have hsl : ∀ p_pref : Fin m → Vec (m + 1 + 1),
        (∫⁻ u, ENNReal.ofReal ((f₁ (p_pref, u)) ^ 2) ∂volume) = 1 := fun p_pref ↦ by
      simp_rw [hf₁_sq_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_indUnitCube_mul_prodGaussian (m + 1 + 1) m hs p_pref)
        (Eventually.of_forall fun _ ↦ mul_nonneg (indUnitCube_nonneg _ _)
          (prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _)),
        integral_indUnitCube_mul_prodGaussian (m + 1 + 1) m hs p_pref, ENNReal.ofReal_one]
    simp_rw [hsl, lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_lt_top
  have hf₁_int_one : ∫ ω : Ω, (f₁ ω) ^ 2 ∂μΩ = 1 := by
    rw [integral_prod _ hf₁_sq_int]
    simp_rw [hf₁_sq_eq, integral_indUnitCube_mul_prodGaussian (m + 1 + 1) m hs]; simp
  have hprod_le1 : ∀ u : Vec (m + 1 + 1) × (Fin m → Vec (m + 1 + 1)),
      F u.1 * ∏ r : Fin m, F (u.2 r) ≤ 1 := fun u ↦
    (mul_le_of_le_one_right (hF_nn u.1)
      (Finset.prod_le_one₀ (fun _ _ ↦ hF_nn _) fun _ _ ↦ hF_le_one _)).trans (hF_le_one u.1)
  have hf₂_sq_int : Integrable (fun ω : Ω ↦ (f₂ ω) ^ 2) μΩ := by
    refine (hf₁_sq_int.const_mul ((laplacianBoundConst (m + 1 + 1) s) ^ 2)).mono'
      (hf₂_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f₂]
    have hgnn := prodRescaledGaussian_nonneg (d := m + 1 + 1) (l := m) (α := fun _ ↦ 1)
      (fun _ ↦ zero_le_one) hs.le (fun r ↦ ω.2.2 r - ω.2.1 - ω.1 r)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow, Real.sq_sqrt hgnn,
      hf₁_sq_eq]
    have hp_cube :
        (F ω.2.1 * ∏ r : Fin m, F (ω.2.2 r)) ^ 2 ≤ indUnitCube (m + 1 + 1) ω.2.1 := by
      rw [sq]
      exact (mul_le_of_le_one_right
        (mul_nonneg (hF_nn _) (Finset.prod_nonneg fun _ _ ↦ hF_nn _)) (hprod_le1 ω.2)).trans
        ((mul_le_of_le_one_right (hF_nn _) (Finset.prod_le_one₀ (fun _ _ ↦ hF_nn _)
          fun _ _ ↦ hF_le_one _)).trans (hF_le ω.2.1))
    have hc_sq : (convCondLaplacian v lam s F ω.1 ω.2.1) ^ 2 ≤
        (laplacianBoundConst (m + 1 + 1) s) ^ 2 := by
      rw [← sq_abs (convCondLaplacian v lam s F ω.1 ω.2.1)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_convCondLaplacian_le v lam hs hF_nn hF_le ω.1 ω.2.1) 2
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hp_cube hc_sq (sq_nonneg _) (indUnitCube_nonneg _ _)) hgnn).trans_eq (by ring)
  have hf₁_mem : MemLp f₁ 2 μΩ :=
    (memLp_two_iff_integrable_sq hf₁_meas.aestronglyMeasurable).2 hf₁_sq_int
  have hf₂_mem : MemLp f₂ 2 μΩ :=
    (memLp_two_iff_integrable_sq hf₂_meas.aestronglyMeasurable).2 hf₂_sq_int
  have hprod_eq : (∫ p_pref, (∫ u : Vec (m + 1 + 1) × (Fin m → Vec (m + 1 + 1)),
        (F u.1 * ∏ r : Fin m, F (u.2 r)) * convCondLaplacian v lam s F p_pref u.1 *
          prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
            (fun r ↦ u.2 r - u.1 - p_pref r)) ∂ν) =
      ∫ ω : Ω, f₁ ω * f₂ ω ∂μΩ := by
    have hmul_int : Integrable (fun ω : Ω ↦ f₁ ω * f₂ ω) (ν.prod volume) :=
      hf₁_mem.integrable_mul hf₂_mem
    rw [show (∫ ω : Ω, f₁ ω * f₂ ω ∂μΩ) = ∫ ω : Ω, f₁ ω * f₂ ω ∂(ν.prod volume) from rfl,
      integral_prod (fun ω : Ω ↦ f₁ ω * f₂ ω) hmul_int]
    refine integral_congr_ae (Eventually.of_forall fun p_pref ↦
      integral_congr_ae (Eventually.of_forall fun u ↦ ?_))
    dsimp only [f₁, f₂]
    have hgnn := prodRescaledGaussian_nonneg (d := m + 1 + 1) (l := m) (α := fun _ ↦ 1)
      (fun _ ↦ zero_le_one) hs.le (fun r ↦ u.2 r - u.1 - p_pref r)
    calc (F u.1 * ∏ r : Fin m, F (u.2 r)) * convCondLaplacian v lam s F p_pref u.1 *
          prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s (fun r ↦ u.2 r - u.1 - p_pref r)
        = (indUnitCube (m + 1 + 1) u.1 * F u.1) * (∏ r : Fin m, F (u.2 r)) *
            convCondLaplacian v lam s F p_pref u.1 *
            (Real.sqrt (prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
              (fun r ↦ u.2 r - u.1 - p_pref r)) *
             Real.sqrt (prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
              (fun r ↦ u.2 r - u.1 - p_pref r))) := by
          rw [indUnitCube_mul_eq_self hF_nn hF_le, Real.mul_self_sqrt hgnn]
      _ = _ := by ring
  rw [hprod_eq]
  have hf₂_int_le : ∫ ω : Ω, (f₂ ω) ^ 2 ∂μΩ ≤ C₀ * t := by
    have hlint : ENNReal.ofReal (∫ ω : Ω, (f₂ ω) ^ 2 ∂μΩ) ≤ ENNReal.ofReal (C₀ * t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf₂_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hm_rhs : Measurable fun ω : Ω ↦
          ENNReal.ofReal ((convCondLaplacian v lam s F ω.1 ω.2.1) ^ 2 *
            prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
              (fun r ↦ ω.2.2 r - ω.2.1 - ω.1 r)) :=
        ENNReal.measurable_ofReal.comp
          ((((measurable_convCondLaplacian v lam s hFm).comp
            ((measurable_fst : Measurable fun ω : Ω ↦ ω.1).prodMk
              (measurable_fst.comp (measurable_snd : Measurable fun ω : Ω ↦ ω.2)))).pow_const
            2).mul hm_Gs)
      have hpt_le : ∀ ω : Ω, (f₂ ω) ^ 2 ≤ (convCondLaplacian v lam s F ω.1 ω.2.1) ^ 2 *
          prodRescaledGaussian (m + 1 + 1) m (fun _ ↦ 1) s
            (fun r ↦ ω.2.2 r - ω.2.1 - ω.1 r) := fun ω ↦ by
        dsimp only [f₂]
        have hgnn := prodRescaledGaussian_nonneg (d := m + 1 + 1) (l := m) (α := fun _ ↦ 1)
          (fun _ ↦ zero_le_one) hs.le (fun r ↦ ω.2.2 r - ω.2.1 - ω.1 r)
        rw [mul_pow, mul_pow, Real.sq_sqrt hgnn]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (mul_nonneg (hF_nn _) (Finset.prod_nonneg fun _ _ ↦ hF_nn _))
            (hprod_le1 ω.2))) hgnn
      refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt_le ω)).trans ?_
      rw [lintegral_prod _ hm_rhs.aemeasurable]
      simp_rw [lintegral_convCondLaplacian_sq_mul_prodGaussian v lam hs hFm hF_nn hF_le]
      exact hconv_sq hlam ht hFm hF_nn hF_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlint
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf₁_mem hf₂_mem
  rw [hf₁_int_one, one_mul] at hcs
  calc |∫ ω : Ω, f₁ ω * f₂ ω ∂μΩ|
      = Real.sqrt ((∫ ω : Ω, f₁ ω * f₂ ω ∂μΩ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (C₀ * t) := Real.sqrt_le_sqrt (hcs.trans hf₂_int_le)
    _ = Real.sqrt C₀ * t ^ (1 / 2 : ℝ) := by rw [Real.sqrt_mul hC₀.le]; simp_rw [Real.sqrt_eq_rpow]

private lemma singleSimplexLaplacian_term_eq_last {m : ℕ}
    {v : Fin (m + 1) → Vec (m + 1)} (hv : LinearIndependent ℝ v) {lam s : ℝ} (hlam : 0 < lam)
    (F : Vec (m + 1 + 1) → ℝ) (w : Fin (m + 1)) :
    (∫ x : Fin (m + 1 + 1) → Vec (m + 1 + 1), (∏ a, F (x a)) *
        ∫ p : Fin (m + 1) → Vec (m + 1 + 1),
          rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1))
              (x w.succ - x 0 - p w) *
            (∏ r ∈ Finset.univ.erase w, rescaledKernel (m + 1 + 1) s (unitGaussian (m + 1 + 1))
              (x r.succ - x 0 - p r))
          ∂simplexMeasure v lam) =
      ∫ x : Fin (m + 1 + 1) → Vec (m + 1 + 1), (∏ a, F (x a)) *
        ∫ p : Fin (m + 1) → Vec (m + 1 + 1),
          rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1))
              (x (Fin.last (m + 1)) - x 0 - p (Fin.last m)) *
            (∏ r : Fin m, rescaledKernel (m + 1 + 1) s (unitGaussian (m + 1 + 1))
              (x r.castSucc.succ - x 0 - p r.castSucc))
          ∂simplexMeasure (v ∘ Equiv.swap w (Fin.last m)) lam := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap w (Fin.last m)
  let τ : Equiv.Perm (Fin (m + 1 + 1)) := Equiv.swap w.succ (Fin.last m).succ
  have hτ_mp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1 + 1) ↦
      Vec (m + 1 + 1)) τ) volume volume :=
    ⟨(MeasurableEquiv.piCongrLeft _ τ).measurable, by
      rw [volume_pi]
      exact Measure.pi_map_piCongrLeft τ (fun _ : Fin (m + 1 + 1) ↦ (volume : Measure _))⟩
  rw [← hτ_mp.symm.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  have hτ_symm : ∀ a : Fin (m + 1 + 1),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1 + 1) ↦ Vec (m + 1 + 1)) τ).symm x a =
        x (τ a) := fun _ ↦ rfl
  simp_rw [hτ_symm]
  rw [Equiv.Perm.prod_comp τ Finset.univ (fun a ↦ F (x a)) (by simp)]
  congr 1
  have hτ0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero w).symm
    (Fin.succ_ne_zero (Fin.last m)).symm
  have hτ_succ : ∀ r : Fin (m + 1), τ r.succ = (σ r).succ := fun r ↦ by
    dsimp only [τ, σ]
    by_cases hrw : r = w
    · subst hrw; simp
    · by_cases hrl : r = Fin.last m
      · subst hrl; simp
      · rw [Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hrw)
          ((Fin.succ_injective _).ne hrl), Equiv.swap_apply_of_ne_of_ne hrw hrl]
  symm
  rw [simplexMeasure_map_perm hv hlam σ]
  have hp_meas : Measurable fun p : Fin (m + 1) → Vec (m + 1 + 1) ↦ fun r ↦ p (σ r) :=
    Measurable.of_eval fun r ↦ measurable_pi_apply (σ r)
  have hg_meas : Measurable fun p : Fin (m + 1) → Vec (m + 1 + 1) ↦
      rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1))
          (x (Fin.last (m + 1)) - x 0 - p (Fin.last m)) *
        ∏ r : Fin m, rescaledKernel (m + 1 + 1) s (unitGaussian (m + 1 + 1))
          (x r.castSucc.succ - x 0 - p r.castSucc) :=
    ((continuous_rescaledLaplacian (m + 1 + 1) s).measurable.comp
      (measurable_const.sub (measurable_pi_apply (Fin.last m)))).mul
      (Finset.measurable_prod Finset.univ fun r _ ↦
        (continuous_rescaledGaussian (m + 1 + 1) s).measurable.comp
          (measurable_const.sub (measurable_pi_apply r.castSucc)))
  rw [integral_map hp_meas.aemeasurable hg_meas.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  rw [hτ0]; simp_rw [hτ_succ]
  have hlast_eq : x (Fin.last (m + 1)) - x 0 - p (σ (Fin.last m)) =
      x (σ w).succ - x 0 - p w := by
    rw [show σ (Fin.last m) = w from Equiv.swap_apply_right w (Fin.last m),
      show (σ w).succ = Fin.last (m + 1) by
        rw [show σ w = Fin.last m from Equiv.swap_apply_left w (Fin.last m)]; rfl]
  rw [hlast_eq]; congr 1
  have herase_last : (Finset.univ.erase (Fin.last m) : Finset (Fin (m + 1))) =
      Finset.univ.image Fin.castSucc := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    refine ⟨fun hi ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ Fin.castSucc_ne_last r⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨r, rfl⟩ | rfl
    · exact ⟨r, rfl⟩
    · exact absurd rfl hi
  rw [← Finset.prod_image (f := fun j : Fin (m + 1) ↦
      rescaledKernel (m + 1 + 1) s (unitGaussian (m + 1 + 1)) (x j.succ - x 0 - p (σ j)))
    (fun _ _ _ _ hab ↦ Fin.castSucc_injective m hab), ← herase_last]
  refine Finset.prod_bij (fun j _ ↦ σ j) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
    (fun j _ ↦ by rw [show σ (σ j) = j from Equiv.swap_apply_self w (Fin.last m) j])
  · intro j hj; rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun h ↦ hj.1 (by simpa [σ] using congrArg σ h), Finset.mem_univ _⟩
  · intro b hb; rw [Finset.mem_erase] at hb
    exact ⟨σ b, Finset.mem_erase.2 ⟨fun h ↦ hb.1 (by simpa [σ] using congrArg σ h),
      Finset.mem_univ _⟩, by simp [σ]⟩

private def laplacianTerm {m : ℕ} (s : ℝ) (w : Fin (m + 1))
    (z : Fin (m + 1) → Vec (m + 1 + 1)) : ℝ :=
  rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1)) (z w) *
    ∏ r ∈ Finset.univ.erase w, rescaledKernel (m + 1 + 1) s (unitGaussian (m + 1 + 1)) (z r)

private lemma abs_laplacianTerm_le {m : ℕ} {s : ℝ} (hs : 0 < s) (w : Fin (m + 1))
    (z : Fin (m + 1) → Vec (m + 1 + 1)) :
    |laplacianTerm s w z| ≤
      laplacianBoundConst (m + 1 + 1) s * (s ^ (-((m + 1 + 1 : ℕ) : ℝ))) ^ m := by
  dsimp only [laplacianTerm]
  rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
    rescaledKernel_nonneg hs.le unitGaussian_nonneg _)]
  refine mul_le_mul (abs_rescaledKernel_unitGaussianLaplacian_le_const _ hs _) ?_
    (Finset.prod_nonneg fun _ _ ↦ rescaledKernel_nonneg hs.le unitGaussian_nonneg _)
    (laplacianBoundConst_nonneg _ hs)
  have hcard : (Finset.univ.erase w : Finset (Fin (m + 1))).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_fin]; simp
  exact (prod_rescaledGaussian_le (m + 1 + 1) (Finset.univ.erase w) hs z).trans_eq
    (by rw [hcard])

private lemma continuous_laplacianTerm {m : ℕ} (s : ℝ) (w : Fin (m + 1)) :
    Continuous (laplacianTerm s w) :=
  ((continuous_rescaledLaplacian (m + 1 + 1) s).comp (continuous_apply w)).mul
    (continuous_finsetProd (Finset.univ.erase w) fun r _ ↦
      (continuous_rescaledGaussian (m + 1 + 1) s).comp (continuous_apply r))

private lemma integrable_laplacianTerm_p {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) (w : Fin (m + 1)) (y : Fin (m + 1) → Vec (m + 1 + 1)) :
    Integrable (fun p ↦ laplacianTerm s w (y - p)) (simplexMeasure v lam) := by
  have hc : Continuous fun p : Fin (m + 1) → Vec (m + 1 + 1) ↦ laplacianTerm s w (y - p) :=
    (continuous_laplacianTerm s w).comp (continuous_const.sub continuous_id)
  exact (integrable_const _).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact abs_laplacianTerm_le hs w _)

private lemma integrable_laplacianTerm_x {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) {F : Vec (m + 1 + 1) → ℝ} (hFm : Measurable F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_le : ∀ z, F z ≤ indUnitCube (m + 1 + 1) z) (w : Fin (m + 1)) :
    Integrable (fun x : Fin (m + 1 + 1) → Vec (m + 1 + 1) ↦
      (∏ a, F (x a)) * ∫ p, laplacianTerm s w ((fun r ↦ x r.succ - x 0) - p)
        ∂simplexMeasure v lam) volume := by
  let B : ℝ := laplacianBoundConst (m + 1 + 1) s * (s ^ (-((m + 1 + 1 : ℕ) : ℝ))) ^ m
  have hprodF_int : Integrable (fun x : Fin (m + 1 + 1) → Vec (m + 1 + 1) ↦ ∏ a, F (x a))
      volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun _ ↦ integrable_of_le_indUnitCube hFm hF_nn hF_le
  let Xc := Fin (m + 1 + 1) → Vec (m + 1 + 1)
  let Xp := Fin (m + 1) → Vec (m + 1 + 1)
  let κp : ProbabilityTheory.Kernel Xc Xp :=
    ProbabilityTheory.Kernel.const _ (simplexMeasure v lam)
  have hm_sub : Continuous fun q : Xc × Xp ↦ (fun r : Fin (m + 1) ↦ q.1 r.succ - q.1 0) - q.2 :=
    (continuous_pi fun r ↦
      ((continuous_apply r.succ).comp continuous_fst).sub
        ((continuous_apply 0).comp continuous_fst)).sub continuous_snd
  have hm_in : Measurable fun q : Xc × Xp ↦
      laplacianTerm s w ((fun r ↦ q.1 r.succ - q.1 0) - q.2) :=
    ((continuous_laplacianTerm s w).comp hm_sub).measurable
  have hm_lhs : Measurable fun x : Xc ↦
      (∏ a, F (x a)) * ∫ p, laplacianTerm s w ((fun r ↦ x r.succ - x 0) - p)
        ∂simplexMeasure v lam :=
    (Finset.measurable_prod Finset.univ fun a _ ↦ hFm.comp (measurable_pi_apply a)).mul
      (hm_in.stronglyMeasurable.integral_kernel_prod_right' (κ := κp)).measurable
  refine (hprodF_int.const_mul B).mono' hm_lhs.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hp0 : 0 ≤ ∏ a, F (x a) := Finset.prod_nonneg fun _ _ ↦ hF_nn _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hp0
  have hbd := norm_integral_le_of_norm_le_const (μ := simplexMeasure v lam)
    (f := fun p ↦ laplacianTerm s w ((fun r ↦ x r.succ - x 0) - p)) (C := B)
    (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact abs_laplacianTerm_le hs w _)
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one,
    mul_one] using hbd

private lemma abs_singleSimplexLaplacian_succ {m : ℕ}
    {v : Fin (m + 1) → Vec (m + 1)} (hv : LinearIndependent ℝ v) :
    ∃ C > 0, ∀ {lam t : ℝ}, 0 < lam → 0 < t →
      ∀ {F : Vec (m + 1 + 1) → ℝ}, Measurable F → (∀ z, 0 ≤ F z) →
        (∀ z, F z ≤ indUnitCube (m + 1 + 1) z) →
        |∫ x : Fin (m + 1 + 1) → Vec (m + 1 + 1), (∏ a, F (x a)) *
            simplexMeasureConvLaplacian v lam (t * lam) (fun r ↦ x r.succ - x 0)| ≤
          C * t ^ (1 / 2 : ℝ) := by
  let σ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) := fun w ↦ Equiv.swap w (Fin.last m)
  choose C_w hC_w_pos hC_w_bd using fun w : Fin (m + 1) ↦
    abs_lastSummand_le (hv.comp (σ w) (σ w).injective)
  refine ⟨∑ w : Fin (m + 1), C_w w,
    Finset.sum_pos (fun w _ ↦ hC_w_pos w) ⟨0, Finset.mem_univ 0⟩,
    fun {lam t} hlam ht {F} hFm hF_nn hF_le ↦ ?_⟩
  let s : ℝ := t * lam
  have hs : 0 < s := mul_pos ht hlam
  have hsum_x : (∫ x : Fin (m + 1 + 1) → Vec (m + 1 + 1), (∏ a, F (x a)) *
        simplexMeasureConvLaplacian v lam s (fun r ↦ x r.succ - x 0)) =
      ∑ w : Fin (m + 1), ∫ x : Fin (m + 1 + 1) → Vec (m + 1 + 1), (∏ a, F (x a)) *
        ∫ p, laplacianTerm s w ((fun r ↦ x r.succ - x 0) - p) ∂simplexMeasure v lam := by
    have hpt : ∀ x : Fin (m + 1 + 1) → Vec (m + 1 + 1),
        (∏ a, F (x a)) * simplexMeasureConvLaplacian v lam s (fun r ↦ x r.succ - x 0) =
          ∑ w : Fin (m + 1), (∏ a, F (x a)) *
            ∫ p, laplacianTerm s w ((fun r ↦ x r.succ - x 0) - p) ∂simplexMeasure v lam :=
      fun x ↦ by
        rw [simplexMeasureConvLaplacian_def]
        have hsub : (fun p : Fin (m + 1) → Vec (m + 1 + 1) ↦
            prodRescaledGaussianLaplacian (m + 1 + 1) (m + 1) (fun _ ↦ 1) s
              ((fun r ↦ x r.succ - x 0) - p)) =
            fun p ↦ ∑ w : Fin (m + 1), laplacianTerm s w ((fun r ↦ x r.succ - x 0) - p) := by
          ext p; simp only [prodRescaledGaussianLaplacian_apply, mul_one, laplacianTerm]
        rw [hsub, integral_finsetSum Finset.univ fun w _ ↦ integrable_laplacianTerm_p v lam hs w _,
          Finset.mul_sum]
    rw [integral_congr_ae (Eventually.of_forall hpt)]
    exact integral_finsetSum Finset.univ fun w _ ↦
      integrable_laplacianTerm_x v lam hs hFm hF_nn hF_le w
  rw [hsum_x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun w _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
  have h0 := singleSimplexLaplacian_term_eq_last hv hlam (s := t * lam) F w
  have h1 : (∫ x : Fin (m + 1 + 1) → Vec (m + 1 + 1), (∏ a, F (x a)) *
        ∫ p : Fin (m + 1) → Vec (m + 1 + 1),
          laplacianTerm s w ((fun r ↦ x r.succ - x 0) - p) ∂simplexMeasure v lam) =
      ∫ x : Fin (m + 1 + 1) → Vec (m + 1 + 1), (∏ a, F (x a)) *
        ∫ p : Fin (m + 1) → Vec (m + 1 + 1),
          rescaledKernel (m + 1 + 1) (t * lam) (unitGaussianLaplacian (m + 1 + 1))
              (x w.succ - x 0 - p w) *
            (∏ r ∈ Finset.univ.erase w,
              rescaledKernel (m + 1 + 1) (t * lam) (unitGaussian (m + 1 + 1))
                (x r.succ - x 0 - p r)) ∂simplexMeasure v lam := rfl
  rw [h1, h0]
  exact hC_w_bd w hlam ht hFm hF_nn hF_le

/-- Single-simplex uniform `O(t^{1/2})` smoothing bound for `1 ≤ d` and linearly independent
simplex vertices `v`. -/
theorem abs_singleSimplexLaplacian_le {d : ℕ} (hd : 1 ≤ d)
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v) :
    ∃ C > 0, ∀ {lam t : ℝ}, 0 < lam → 0 < t →
      ∀ {F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}, Measurable F → (∀ z, 0 ≤ F z) →
        (∀ z, F z ≤ indUnitCube (d + 1) z) →
        |∫ x : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)), (∏ a, F (x a)) *
            simplexMeasureConvLaplacian v lam (t * lam) (fun r ↦ x r.succ - x 0)| ≤
          C * t ^ (1 / 2 : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact abs_singleSimplexLaplacian_succ hv

end SingleSimplexBound

end Papers.arxiv_2206_10004

end
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v2), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12274.BilayerEulerLagrange
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Strong Bilayer Euler--Lagrange PDEs

Formalization of the strong Euler--Lagrange system in Section 2.5 (`Revision.tex:304--310`) of
Cazeaux, Clark, Engelke, Kim, and Luskin, "Relaxation and domain wall structure of bilayer moiré
systems" (`arXiv:2211.12274v2`), under standard Lean axioms.

## Main declarations

* `stressDiv2D`, `integral_frobInner2D_elasticStress2D_linearStrain2D_eq_neg_stressDiv2D`:
  Cauchy stress divergence $(\mathrm{div}\,\sigma(\mathbf{u}))_i = \sum_j \partial_j \sigma_{ij}$
  and periodic integration by parts over $\Gamma_{\mathcal{M}}$.
* `strong_euler_lagrange_layer1`, `stressDiv2D_eq_interlayerForce_of_isLocalMin_layer1`,
  `strong_euler_lagrange_layer2`, `strong_euler_lagrange_bilayerTotalEnergy`: strong
  Euler--Lagrange PDEs $-\mathrm{div}\,\sigma_1(\mathbf{u}_1) =
  -\mathbf{F}_{\mathcal{M}}[\mathbf{u}_1 - \mathbf{u}_2]$ and
  $-\mathrm{div}\,\sigma_2(\mathbf{u}_2) = \mathbf{F}_{\mathcal{M}}[\mathbf{u}_1 - \mathbf{u}_2]$
  for $C^2$ moiré-periodic local minimizers.
* `eq_neg_of_strong_euler_lagrange`: interlayer symmetry uniqueness $\mathbf{u}_1 = -\mathbf{u}_2$
  for $C^2$ periodic strong solutions with identical Lamé moduli and mean-zero sum.

See `Papers.arxiv_2211_12274.BilayerStrongELWitness` for the explicit nontrivial $C^\infty$
periodic global minimizer witness (`strong_euler_lagrange_nontrivial_witness`) and concrete
counterexample to the printed right-hand-side signs of `Revision.tex:306--310`
(`strong_euler_lagrange_printed_sign_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

open MeasureTheory

/-! ### 1. Strong 2D Cauchy Stress Divergence and Regularity Helpers -/

/-- Planar Cauchy stress divergence
$(\mathrm{div}\,\sigma(\mathbf{u}))_i(\mathbf{x}) =
\sum_{j=0}^1 \partial_j \sigma_{ij}(\mathbf{u})(\mathbf{x})$. -/
def stressDiv2D (lam mu : ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  ∑ j : Fin 2, fderiv ℝ (fun y ↦ elasticStress2D lam mu u y i j) x (Pi.single j 1)

/-- Definitional unfolding of `stressDiv2D`. -/
theorem stressDiv2D_def (lam mu : ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) (i : Fin 2) :
    stressDiv2D lam mu u x i =
      ∑ j : Fin 2, fderiv ℝ (fun y ↦ elasticStress2D lam mu u y i j) x (Pi.single j 1) := by
  rfl

private theorem contDiff_partial_scalar {n : ℕ∞} {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ (n + 1) f) (j : Fin 2) :
    ContDiff ℝ n (fun x ↦ fderiv ℝ f x (Pi.single j 1)) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

private theorem contDiff0_partial_scalar {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (j : Fin 2) :
    ContDiff ℝ 0 (fun x ↦ fderiv ℝ f x (Pi.single j 1)) :=
  contDiff_partial_scalar (n := 0) (by convert hf using 1; norm_num) j

private theorem contDiff_jacobianMatrix2D_entry {n : ℕ∞} {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu : ContDiff ℝ (n + 1) u) (i j : Fin 2) :
    ContDiff ℝ n (fun x ↦ jacobianMatrix2D u x i j) := by
  have hcomp : ContDiff ℝ (n + 1) (fun y ↦ u y i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.comp hu
  simpa only [jacobianMatrix2D_apply] using contDiff_partial_scalar hcomp j

private theorem contDiff_elasticStress2D_entry {n : ℕ∞} (lam mu : ℝ)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ (n + 1) u) (i j : Fin 2) :
    ContDiff ℝ n (fun x ↦ elasticStress2D lam mu u x i j) := by
  have hdiv : ContDiff ℝ n (div2D u) := by
    have heq : div2D u = fun x ↦ jacobianMatrix2D u x 0 0 + jacobianMatrix2D u x 1 1 := by
      ext x; simp [div2D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [heq]
    exact (contDiff_jacobianMatrix2D_entry hu 0 0).add (contDiff_jacobianMatrix2D_entry hu 1 1)
  have hls : ContDiff ℝ n (fun x ↦ linearStrain2D u x i j) := by
    have heq : (fun x ↦ linearStrain2D u x i j) =
        fun x ↦ (1 / 2 : ℝ) * (jacobianMatrix2D u x i j + jacobianMatrix2D u x j i) := by
      ext x; simp [linearStrain2D_def, symmStrainMat_apply]
    rw [heq]; exact contDiff_const.mul
      ((contDiff_jacobianMatrix2D_entry hu i j).add (contDiff_jacobianMatrix2D_entry hu j i))
  have heq : (fun x ↦ elasticStress2D lam mu u x i j) =
      fun x ↦ (lam * div2D u x) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
        (2 * mu) * linearStrain2D u x i j := by
    ext x; simp [elasticStress2D_def]
  rw [heq]; exact ((contDiff_const.mul hdiv).mul contDiff_const).add (contDiff_const.mul hls)

private theorem contDiff_stressDiv2D_entry {n : ℕ∞} (lam mu : ℝ)
    {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ (n + 1 + 1) u) (i : Fin 2) :
    ContDiff ℝ n (fun x ↦ stressDiv2D lam mu u x i) := by
  have heq : (fun x ↦ stressDiv2D lam mu u x i) =
      fun x ↦ fderiv ℝ (fun y ↦ elasticStress2D lam mu u y i 0) x (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ elasticStress2D lam mu u y i 1) x (Pi.single 1 1) := by
    ext x; simp [stressDiv2D_def, Fin.sum_univ_two]
  rw [heq]
  exact (contDiff_partial_scalar (contDiff_elasticStress2D_entry lam mu hu i 0) 0).add
    (contDiff_partial_scalar (contDiff_elasticStress2D_entry lam mu hu i 1) 1)

private theorem isLatticePeriodic_partial_scalar {A : Matrix (Fin 2) (Fin 2) ℝ}
    {f : (Fin 2 → ℝ) → ℝ} (hf : Differentiable ℝ f) (hper : IsLatticePeriodic A f) (j : Fin 2) :
    IsLatticePeriodic A (fun x ↦ fderiv ℝ f x (Pi.single j 1)) := by
  intro x r hr
  dsimp only
  have hd : HasFDerivAt f (fderiv ℝ f (x + r)) x := by
    have hcomp := (hf (x + r)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const r)
    rw [ContinuousLinearMap.comp_id] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    exact (hper y r hr).symm
  rw [hd.fderiv]

private theorem isLatticePeriodic_elasticStress2D_entry (A : Matrix (Fin 2) (Fin 2) ℝ)
    (lam mu : ℝ) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u)
    (hper : IsLatticePeriodic A u) (i j : Fin 2) :
    IsLatticePeriodic A (fun x ↦ elasticStress2D lam mu u x i j) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hjac : ∀ a b : Fin 2, IsLatticePeriodic A (fun x ↦ jacobianMatrix2D u x a b) := fun a b ↦ by
    simpa only [jacobianMatrix2D_apply] using isLatticePeriodic_partial_scalar
      (fun y ↦ differentiableAt_pi.mp (hu_diff y) a) (fun y r hr ↦ congrFun (hper y r hr) a) b
  intro x r hr
  have h00 : jacobianMatrix2D u (x + r) 0 0 = jacobianMatrix2D u x 0 0 := hjac 0 0 x r hr
  have h11 : jacobianMatrix2D u (x + r) 1 1 = jacobianMatrix2D u x 1 1 := hjac 1 1 x r hr
  have hij : jacobianMatrix2D u (x + r) i j = jacobianMatrix2D u x i j := hjac i j x r hr
  have hji : jacobianMatrix2D u (x + r) j i = jacobianMatrix2D u x j i := hjac j i x r hr
  simp only [elasticStress2D_def, div2D_def, linearStrain2D_def, symmStrainMat_apply,
    Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    h00, h11, hij, hji]

private theorem integrableOn_unitCell_of_continuous {E : Type*} [NormedAddCommGroup E]
    (A : Matrix (Fin 2) (Fin 2) ℝ) {f : (Fin 2 → ℝ) → E} (hf : Continuous f) :
    IntegrableOn f (unitCell A) :=
  (hf.continuousOn.integrableOn_compact
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (Matrix.toLin' A).continuous_of_finiteDimensional)).mono_set
    (fun _ ⟨s, hs, hx⟩ ↦ ⟨s, fun i _ ↦ ⟨(hs i).1, (hs i).2.le⟩, hx.symm⟩)

private theorem integrableOn_intralayerDensity_of_contDiff (A : Matrix (Fin 2) (Fin 2) ℝ)
    (lam mu : ℝ) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 1 u) :
    IntegrableOn (intralayerDensity lam mu u) (unitCell A) := by
  have hu0 : ContDiff ℝ ((0 : ℕ∞) + 1) u := by convert hu using 1; norm_num
  have hjac : ∀ a b : Fin 2, Continuous fun y ↦ jacobianMatrix2D u y a b := fun a b ↦
    (contDiff_jacobianMatrix2D_entry hu0 a b).continuous
  have hdiv : Continuous (div2D u) := by
    have h : div2D u = fun y ↦ jacobianMatrix2D u y 0 0 + jacobianMatrix2D u y 1 1 := by
      ext y; simp [div2D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [h]; exact (hjac 0 0).add (hjac 1 1)
  have hls : ∀ a b : Fin 2, Continuous fun y ↦ linearStrain2D u y a b := fun a b ↦ by
    have h : (fun y ↦ linearStrain2D u y a b) =
        fun y ↦ (1 / 2 : ℝ) * (jacobianMatrix2D u y a b + jacobianMatrix2D u y b a) := by
      ext y; simp [linearStrain2D_def, symmStrainMat_apply]
    rw [h]; exact continuous_const.mul ((hjac a b).add (hjac b a))
  have heq : intralayerDensity lam mu u = fun y ↦
      (lam / 2) * (div2D u y) ^ 2 +
        mu * (((linearStrain2D u y 0 0) ^ 2 + (linearStrain2D u y 0 1) ^ 2) +
          ((linearStrain2D u y 1 0) ^ 2 + (linearStrain2D u y 1 1) ^ 2)) := by
    ext y; rw [intralayerDensity_def, frobInner2D_explicit]; ring
  exact integrableOn_unitCell_of_continuous A (heq ▸
    (continuous_const.mul (hdiv.pow 2)).add
      (continuous_const.mul (((((hls 0 0).pow 2).add ((hls 0 1).pow 2)).add
        (((hls 1 0).pow 2).add ((hls 1 1).pow 2))))))

private theorem setIntegral_unitCell_eq_box (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (f : (Fin 2 → ℝ) → ℝ) :
    (∫ x in unitCell A, f x) =
      |A.det| * ∫ s in Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1, f (A.mulVec s) := by
  have hlin : LinearMap.det (Matrix.toLin' A) ≠ 0 := by rwa [LinearMap.det_toLin']
  let e := (LinearMap.equivOfDetNeZero (Matrix.toLin' A) hlin).toContinuousLinearEquiv
  have hunit : unitCell A = e '' (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) := by
    rw [unitCell_def]; ext x
    exact ⟨fun ⟨s, hs, hx⟩ ↦ ⟨s, fun i _ ↦ hs i, hx.symm⟩,
      fun ⟨s, hs, hx⟩ ↦ ⟨s, fun i ↦ hs i (Set.mem_univ i), hx.symm⟩⟩
  rw [hunit, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
    (fun s _ ↦ e.hasFDerivAt.hasFDerivWithinAt) e.injective.injOn]
  have hdet : |(e : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).det| = |A.det| := by
    congr 1; exact LinearMap.det_toLin' A
  simp only [hdet, smul_eq_mul]
  exact MeasureTheory.integral_const_mul _ _

/-! ### 2. Two-Dimensional Periodic Integration by Parts -/

private theorem partial_pullback_eq_sum (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    {h : (Fin 2 → ℝ) → ℝ} (hh : Differentiable ℝ h) (j : Fin 2) (s : Fin 2 → ℝ) :
    fderiv ℝ h (A.mulVec s) (Pi.single j 1) =
      ∑ m : Fin 2, A⁻¹ m j * fderiv ℝ (fun t : Fin 2 → ℝ ↦ h (A.mulVec t)) s (Pi.single m 1) := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have hcomp : fderiv ℝ (h ∘ L) s = (fderiv ℝ h (L s)).comp L := by
    rw [fderiv_comp s (hh (L s)) L.differentiableAt, L.fderiv]
  have hvec : Pi.single j (1 : ℝ) = L (∑ m : Fin 2, A⁻¹ m j • Pi.single m 1) := by
    have hinv : A.mulVec (A⁻¹.mulVec (Pi.single j 1)) = Pi.single j 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
        Matrix.one_mulVec]
    have hsum : A⁻¹.mulVec (Pi.single j 1) = ∑ m : Fin 2, A⁻¹ m j • Pi.single m 1 := by
      ext m; simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
    change Pi.single j 1 = A.mulVec (∑ m : Fin 2, A⁻¹ m j • Pi.single m 1)
    rw [← hsum, hinv]
  conv_lhs => rw [hvec]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul]
  change A⁻¹ m j * fderiv ℝ h (L s) (L (Pi.single m 1)) =
    A⁻¹ m j * fderiv ℝ (h ∘ L) s (Pi.single m 1)
  rw [hcomp, ContinuousLinearMap.comp_apply]

private theorem hasDerivAt_update (m : Fin 2) (s : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Function.update s m r) (Pi.single m 1) t := by
  have h := ((hasDerivAt_id t).smul_const (Pi.single m (1 : ℝ) : Fin 2 → ℝ)).add_const
    (Function.update s m 0)
  simpa only [one_smul] using h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
    ext k; by_cases hk : k = m
    · subst hk; simp
    · simp [hk])

private theorem integral_box_partial_eq_zero {H : (Fin 2 → ℝ) → ℝ} (hH : ContDiff ℝ 1 H)
    (hH_per : ∀ m : Fin 2, ∀ s : Fin 2 → ℝ, H (s + Pi.single m 1) = H s) (m : Fin 2) :
    (∫ s in Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1,
      fderiv ℝ H s (Pi.single m 1)) = 0 := by
  let D : (Fin 2 → ℝ) → ℝ := fun s ↦ fderiv ℝ H s (Pi.single m 1)
  have hD_cont : Continuous D := (contDiff0_partial_scalar hH m).continuous
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow).symm
  let boxProd : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) = boxProd := by
    ext p; simp [e, boxProd, Fin.forall_fin_two]
  have hint_prod : (∫ s in Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1, D s) =
      ∫ p in boxProd, D (e p) := by
    rw [← hpre, ← (volume_preserving_finTwoArrow ℝ).symm.setIntegral_preimage_emb
      e.measurableEmbedding D _]
  have hD_prod_int : IntegrableOn (fun p : ℝ × ℝ ↦ D (e p)) boxProd := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ D (e p)) :=
      hD_cont.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_fst; exact continuous_snd])
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  have hD_prod_int_swap : IntegrableOn (fun p : ℝ × ℝ ↦ D (e p.swap)) boxProd := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ D (e p.swap)) :=
      hD_cont.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_snd; exact continuous_fst])
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  have h1d : ∀ s : Fin 2 → ℝ, (∫ t in (0 : ℝ)..1, D (Function.update s m t)) = 0 := fun s ↦ by
    have hcont_line : Continuous (fun t : ℝ ↦ D (Function.update s m t)) :=
      hD_cont.comp (continuous_pi fun k ↦ by
        by_cases hk : k = m
        · subst hk; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne hk]; exact continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ ↦ ((hH.differentiable one_ne_zero)
        (Function.update s m t)).hasFDerivAt.comp_hasDerivAt
        t (hasDerivAt_update m s t))
      (hcont_line.intervalIntegrable 0 1)
    have hupd : Function.update s m 1 = Function.update s m 0 + Pi.single m 1 := by
      ext k; by_cases hk : k = m
      · subst hk; simp
      · simp [hk]
    dsimp only [Function.comp_apply] at hftc
    rw [hftc, hupd, hH_per m (Function.update s m 0), sub_self]
  rw [hint_prod]
  dsimp only [boxProd] at hD_prod_int hD_prod_int_swap ⊢
  rw [Measure.volume_eq_prod ℝ ℝ] at hD_prod_int hD_prod_int_swap ⊢
  fin_cases m
  · rw [← MeasureTheory.setIntegral_prod_swap, MeasureTheory.setIntegral_prod _ hD_prod_int_swap]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s₁ _ ↦ ?_
    rw [MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le
      zero_le_one]
    have heq : (fun s₀ : ℝ ↦ D (e (s₁, s₀).swap)) =
        fun s₀ ↦ D (Function.update ![0, s₁] 0 s₀) := by
      ext s₀; congr 1; ext k; fin_cases k <;> simp [e]
    rw [heq]; exact h1d ![0, s₁]
  · rw [MeasureTheory.setIntegral_prod _ hD_prod_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s₀ _ ↦ ?_
    rw [MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le
      zero_le_one]
    have heq : (fun s₁ : ℝ ↦ D (e (s₀, s₁))) = fun s₁ ↦ D (Function.update ![s₀, 0] 1 s₁) := by
      ext s₁; congr 1; ext k; fin_cases k <;> simp [e]
    rw [heq]; exact h1d ![s₀, 0]

private theorem integral_partial_eq_zero_of_isLatticePeriodic
    (A_M : Matrix (Fin 2) (Fin 2) ℝ) (hA : A_M.det ≠ 0)
    {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiff ℝ 1 h) (hh_per : IsLatticePeriodic A_M h) (j : Fin 2) :
    (∫ x in unitCell A_M, fderiv ℝ h x (Pi.single j 1)) = 0 := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (Matrix.toLin' A_M).toContinuousLinearMap
  let boxIco : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1
  let H : (Fin 2 → ℝ) → ℝ := fun s ↦ h (A_M.mulVec s)
  have hH : ContDiff ℝ 1 H := hh.comp L.contDiff
  have hH_per : ∀ m : Fin 2, ∀ s : Fin 2 → ℝ, H (s + Pi.single m 1) = H s := fun m s ↦ by
    have hmem : A_M.mulVec (Pi.single m 1) ∈ latticeSubgroup A_M := by
      convert mulVec_intCast_mem_latticeSubgroup A_M (Pi.single m 1) using 2
      ext i; by_cases hi : i = m <;> simp [hi]
    simp only [H, Matrix.mulVec_add]; exact hh_per (A_M.mulVec s) _ hmem
  have hD_int : ∀ m : Fin 2,
      IntegrableOn (fun s ↦ A_M⁻¹ m j * fderiv ℝ H s (Pi.single m 1)) boxIco := fun m ↦
    (continuous_const.mul
      (contDiff0_partial_scalar hH m).continuous).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) |>.mono_set
      (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
  rw [setIntegral_unitCell_eq_box A_M hA]
  have hcongr : (fun s ↦ fderiv ℝ h (A_M.mulVec s) (Pi.single j 1)) =
      fun s ↦ A_M⁻¹ 0 j * fderiv ℝ H s (Pi.single 0 1) +
        A_M⁻¹ 1 j * fderiv ℝ H s (Pi.single 1 1) := by
    ext s
    rw [partial_pullback_eq_sum A_M hA (hh.differentiable one_ne_zero) j s, Fin.sum_univ_two]
  rw [hcongr]
  have hadd := integral_add (hD_int 0) (hD_int 1)
  rw [hadd, integral_const_mul, integral_const_mul,
    integral_box_partial_eq_zero hH hH_per 0, integral_box_partial_eq_zero hH hH_per 1]
  ring

private theorem integral_mul_partial_eq_neg (A_M : Matrix (Fin 2) (Fin 2) ℝ) (hA : A_M.det ≠ 0)
    {f g : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hf_per : IsLatticePeriodic A_M f)
    (hg : ContDiff ℝ 1 g) (hg_per : IsLatticePeriodic A_M g) (j : Fin 2) :
    (∫ x in unitCell A_M, f x * fderiv ℝ g x (Pi.single j 1)) =
      -(∫ x in unitCell A_M, fderiv ℝ f x (Pi.single j 1) * g x) := by
  have hprod : ∀ x : Fin 2 → ℝ, fderiv ℝ (fun y ↦ f y * g y) x (Pi.single j 1) =
      fderiv ℝ f x (Pi.single j 1) * g x + f x * fderiv ℝ g x (Pi.single j 1) := fun x ↦ by
    have hmul := ((hf.differentiable one_ne_zero x).hasFDerivAt.mul
      (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (f * g) x (Pi.single j 1) = _
    rw [hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have h0 := integral_partial_eq_zero_of_isLatticePeriodic A_M hA (hf.mul hg)
    (fun x r hr ↦ by dsimp only; rw [hf_per x r hr, hg_per x r hr]) j
  have hcongr : (fun x ↦ fderiv ℝ (fun y ↦ f y * g y) x (Pi.single j 1)) =
      fun x ↦ fderiv ℝ f x (Pi.single j 1) * g x + f x * fderiv ℝ g x (Pi.single j 1) :=
    funext hprod
  rw [hcongr] at h0
  have hi1 : IntegrableOn (fun x ↦ fderiv ℝ f x (Pi.single j 1) * g x) (unitCell A_M) :=
    integrableOn_unitCell_of_continuous A_M
      ((contDiff0_partial_scalar hf j).continuous.mul hg.continuous)
  have hi2 : IntegrableOn (fun x ↦ f x * fderiv ℝ g x (Pi.single j 1)) (unitCell A_M) :=
    integrableOn_unitCell_of_continuous A_M
      (hf.continuous.mul (contDiff0_partial_scalar hg j).continuous)
  have hadd := integral_add hi1 hi2
  rw [hadd] at h0
  linarith

/-- Periodic integration by parts for isotropic Cauchy stress against linearized strain:
$\int_{\Gamma_{\mathcal{M}}} \sigma(\mathbf{u}) : \varepsilon(\boldsymbol{\eta})\,d\mathbf{x} =
-\int_{\Gamma_{\mathcal{M}}} (\mathrm{div}\,\sigma(\mathbf{u})) \cdot
\boldsymbol{\eta}\,d\mathbf{x}$. -/
theorem integral_frobInner2D_elasticStress2D_linearStrain2D_eq_neg_stressDiv2D
    (A_M : Matrix (Fin 2) (Fin 2) ℝ) (hA : A_M.det ≠ 0) (lam mu : ℝ)
    {u η : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu : ContDiff ℝ 2 u) (hu_per : IsLatticePeriodic A_M u)
    (hη : ContDiff ℝ 1 η) (hη_per : IsLatticePeriodic A_M η) :
    (∫ x in unitCell A_M,
        frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x)) =
      -(∫ x in unitCell A_M, ∑ i : Fin 2, stressDiv2D lam mu u x i * η x i) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hu2 : ContDiff ℝ ((1 : ℕ∞) + 1) u := by convert hu using 1; norm_num
  have hσ_C1 : ∀ i j : Fin 2, ContDiff ℝ 1 (fun x ↦ elasticStress2D lam mu u x i j) :=
    fun i j ↦ contDiff_elasticStress2D_entry lam mu hu2 i j
  have hσ_per : ∀ i j : Fin 2, IsLatticePeriodic A_M (fun x ↦ elasticStress2D lam mu u x i j) :=
    fun i j ↦ isLatticePeriodic_elasticStress2D_entry A_M lam mu hu1 hu_per i j
  have hη_C1 : ∀ i : Fin 2, ContDiff ℝ 1 (fun x ↦ η x i) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.comp hη
  have hη_per_i : ∀ i : Fin 2, IsLatticePeriodic A_M (fun x ↦ η x i) := fun i x r hr ↦
    congrFun (hη_per x r hr) i
  have hint_lhs : ∀ i j : Fin 2,
      IntegrableOn (fun x ↦ elasticStress2D lam mu u x i j *
        fderiv ℝ (fun y ↦ η y i) x (Pi.single j 1)) (unitCell A_M) := fun i j ↦
    integrableOn_unitCell_of_continuous A_M ((hσ_C1 i j).continuous.mul
      (contDiff0_partial_scalar (hη_C1 i) j).continuous)
  have hint_rhs : ∀ i j : Fin 2,
      IntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ elasticStress2D lam mu u y i j) x (Pi.single j 1) *
        η x i) (unitCell A_M) := fun i j ↦
    integrableOn_unitCell_of_continuous A_M
      ((contDiff0_partial_scalar (hσ_C1 i j) j).continuous.mul (hη_C1 i).continuous)
  have hlhs_eq :
      (∫ x in unitCell A_M, frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x)) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in unitCell A_M,
          elasticStress2D lam mu u x i j * fderiv ℝ (fun y ↦ η y i) x (Pi.single j 1) := by
    have hcongr : (fun x ↦ frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x)) =
        fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
          elasticStress2D lam mu u x i j * fderiv ℝ (fun y ↦ η y i) x (Pi.single j 1) := by
      ext x; rw [← frobInner2D_elasticStress2D_jacobianMatrix2D, frobInner2D_def]; rfl
    rw [hcongr]
    have hsum_eq : (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        elasticStress2D lam mu u x i j * fderiv ℝ (fun y ↦ η y i) x (Pi.single j 1)) =
        ((fun x ↦ elasticStress2D lam mu u x 0 0 * fderiv ℝ (fun y ↦ η y 0) x (Pi.single 0 1)) +
         (fun x ↦ elasticStress2D lam mu u x 0 1 * fderiv ℝ (fun y ↦ η y 0) x (Pi.single 1 1))) +
        ((fun x ↦ elasticStress2D lam mu u x 1 0 * fderiv ℝ (fun y ↦ η y 1) x (Pi.single 0 1)) +
         (fun x ↦ elasticStress2D lam mu u x 1 1 * fderiv ℝ (fun y ↦ η y 1) x (Pi.single 1 1)))
           := by
      ext x; simp [Fin.sum_univ_two]
    have h0 := integral_add (hint_lhs 0 0) (hint_lhs 0 1)
    have h1 := integral_add (hint_lhs 1 0) (hint_lhs 1 1)
    have h01 := integral_add ((hint_lhs 0 0).add (hint_lhs 0 1)) ((hint_lhs 1 0).add (hint_lhs 1 1))
    simp only [Pi.add_apply] at h0 h1 h01
    rw [hsum_eq]
    change (∫ x in unitCell A_M,
        ((elasticStress2D lam mu u x 0 0 * fderiv ℝ (fun y ↦ η y 0) x (Pi.single 0 1) +
          elasticStress2D lam mu u x 0 1 * fderiv ℝ (fun y ↦ η y 0) x (Pi.single 1 1)) +
         (elasticStress2D lam mu u x 1 0 * fderiv ℝ (fun y ↦ η y 1) x (Pi.single 0 1) +
          elasticStress2D lam mu u x 1 1 * fderiv ℝ (fun y ↦ η y 1) x (Pi.single 1 1)))) = _
    rw [h01, h0, h1]
    simp only [Fin.sum_univ_two]
  have hrhs_eq :
      (∫ x in unitCell A_M, ∑ i : Fin 2, stressDiv2D lam mu u x i * η x i) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in unitCell A_M,
          fderiv ℝ (fun y ↦ elasticStress2D lam mu u y i j) x (Pi.single j 1) * η x i := by
    have hcongr : (fun x ↦ ∑ i : Fin 2, stressDiv2D lam mu u x i * η x i) =
        ((fun x ↦ fderiv ℝ (fun y ↦ elasticStress2D lam mu u y 0 0) x (Pi.single 0 1) * η x 0) +
         (fun x ↦ fderiv ℝ (fun y ↦ elasticStress2D lam mu u y 0 1) x (Pi.single 1 1) * η x 0)) +
        ((fun x ↦ fderiv ℝ (fun y ↦ elasticStress2D lam mu u y 1 0) x (Pi.single 0 1) * η x 1) +
         (fun x ↦ fderiv ℝ (fun y ↦ elasticStress2D lam mu u y 1 1) x (Pi.single 1 1) * η x 1))
           := by
      ext x; simp [stressDiv2D_def, Fin.sum_univ_two]; ring
    have h0 := integral_add (hint_rhs 0 0) (hint_rhs 0 1)
    have h1 := integral_add (hint_rhs 1 0) (hint_rhs 1 1)
    have h01 := integral_add ((hint_rhs 0 0).add (hint_rhs 0 1)) ((hint_rhs 1 0).add (hint_rhs 1 1))
    simp only [Pi.add_apply] at h0 h1 h01
    rw [hcongr]
    change (∫ x in unitCell A_M,
        ((fderiv ℝ (fun y ↦ elasticStress2D lam mu u y 0 0) x (Pi.single 0 1) * η x 0 +
          fderiv ℝ (fun y ↦ elasticStress2D lam mu u y 0 1) x (Pi.single 1 1) * η x 0) +
         (fderiv ℝ (fun y ↦ elasticStress2D lam mu u y 1 0) x (Pi.single 0 1) * η x 1 +
          fderiv ℝ (fun y ↦ elasticStress2D lam mu u y 1 1) x (Pi.single 1 1) * η x 1))) = _
    rw [h01, h0, h1]
    simp only [Fin.sum_univ_two]
  rw [hlhs_eq, hrhs_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_mul_partial_eq_neg A_M hA (hσ_C1 i j) (hσ_per i j) (hη_C1 i) (hη_per_i i) j

/-! ### 3. Periodic du Bois--Reymond Lemma and Strong Euler--Lagrange PDEs -/

private def trigBump1D (t : ℝ) : ℝ :=
  (1 + Real.cos (2 * Real.pi * t)) / 2

private theorem trigBump1D_nonneg (t : ℝ) : 0 ≤ trigBump1D t := by
  dsimp only [trigBump1D]
  linarith [Real.neg_one_le_cos (2 * Real.pi * t)]

private theorem trigBump1D_le_one (t : ℝ) : trigBump1D t ≤ 1 := by
  dsimp only [trigBump1D]
  linarith [Real.cos_le_one (2 * Real.pi * t)]

private theorem trigBump1D_neg (t : ℝ) : trigBump1D (-t) = trigBump1D t := by
  simp [trigBump1D, mul_neg, Real.cos_neg]

private theorem trigBump1D_add_int (t : ℝ) (n : ℤ) : trigBump1D (t + n) = trigBump1D t := by
  dsimp only [trigBump1D]
  rw [show 2 * Real.pi * (t + n) = 2 * Real.pi * t + n * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

private theorem trigBump1D_antitone_on {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    trigBump1D b ≤ trigBump1D a := by
  dsimp only [trigBump1D]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : Real.cos (2 * Real.pi * b) ≤ Real.cos (2 * Real.pi * a) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  linarith

private theorem trigBump1D_le_of_abs_ge {δ t : ℝ} (hδ0 : 0 ≤ δ) (ht : |t| ≤ 1 / 2)
    (hge : δ ≤ |t|) : trigBump1D t ≤ trigBump1D δ := by
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at hge ht
    exact trigBump1D_antitone_on hδ0 hge ht
  · rw [abs_of_neg ht0] at hge ht
    rw [← trigBump1D_neg t]
    exact trigBump1D_antitone_on hδ0 hge ht

private theorem trigBump1D_ge_of_abs_le {δ t : ℝ} (hδ : δ ≤ 1 / 2) (hle : |t| ≤ δ) :
    trigBump1D δ ≤ trigBump1D t := by
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have h1 := trigBump1D_antitone_on ht0 hle hδ
  rcases abs_choice t with h | h
  · rwa [h] at h1
  · rwa [h, trigBump1D_neg] at h1

private theorem trigBump1D_lt_sq_half {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    trigBump1D δ < trigBump1D (δ / 2) ^ 2 := by
  let u : ℝ := Real.cos (Real.pi * δ)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu_pos : 0 < u :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hu_lt_one : u < 1 := by
    have hlt := Real.strictAntiOn_cos (a := 0) (b := Real.pi * δ)
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    simpa [u] using hlt
  have hr1 : trigBump1D (δ / 2) = (1 + u) / 2 := by
    simp [trigBump1D, u, show 2 * Real.pi * (δ / 2) = Real.pi * δ by ring]
  have hr2 : trigBump1D δ = u ^ 2 := by
    dsimp only [trigBump1D]
    rw [show 2 * Real.pi * δ = 2 * (Real.pi * δ) by ring, Real.cos_two_mul]
    change (1 + (2 * u ^ 2 - 1)) / 2 = u ^ 2
    ring
  rw [hr1, hr2]
  nlinarith

private theorem contDiff_trigBump1D : ContDiff ℝ 1 trigBump1D :=
  (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const 2

private theorem not_pos_of_isLatticePeriodic_integral_mul_eq_zero
    (A_M : Matrix (Fin 2) (Fin 2) ℝ) (hA : A_M.det ≠ 0)
    {g : (Fin 2 → ℝ) → ℝ} (hg_cont : Continuous g) (hg_per : IsLatticePeriodic A_M g)
    (horth : ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 φ → IsLatticePeriodic A_M φ →
      (∫ x in unitCell A_M, g x * φ x) = 0)
    (x₀ : Fin 2 → ℝ) : ¬ (0 < g x₀) := by
  intro hg₀
  let c : ℝ := g x₀
  let s₀ : Fin 2 → ℝ := A_M⁻¹.mulVec x₀
  let G : (Fin 2 → ℝ) → ℝ := fun s ↦ g (A_M.mulVec s)
  have hG_cont : Continuous G :=
    hg_cont.comp (Matrix.toLin' A_M).continuous_of_finiteDimensional
  have hG_per : ∀ m : Fin 2, ∀ s : Fin 2 → ℝ, G (s + Pi.single m 1) = G s := fun m s ↦ by
    have hmem : A_M.mulVec (Pi.single m 1) ∈ latticeSubgroup A_M := by
      convert mulVec_intCast_mem_latticeSubgroup A_M (Pi.single m 1) using 2
      ext i; by_cases hi : i = m <;> simp [hi]
    simp only [G, Matrix.mulVec_add]; exact hg_per (A_M.mulVec s) _ hmem
  have hGs₀ : G s₀ = c := by
    simp only [G, s₀, c, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A_M (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  obtain ⟨B, hB⟩ := exists_norm_bound_of_isLatticePeriodic hA hg_cont hg_per
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hG_bnd : ∀ s : Fin 2 → ℝ, |G s| ≤ M := fun s ↦
    (Real.norm_eq_abs _ ▸ hB (A_M.mulVec s)).trans (le_max_left B 1)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hG_cont.continuousAt (c / 2) (half_pos hg₀)
  let δ : ℝ := min (ρ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hρ_pos) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hG_near : ∀ t₀ t₁ : ℝ, |t₀| ≤ δ → |t₁| ≤ δ → c / 2 ≤ G (s₀ + ![t₀, t₁]) := by
    intro t₀ t₁ ht₀ ht₁
    have hdist : dist (s₀ + ![t₀, t₁]) s₀ < ρ := by
      rw [dist_pi_lt_iff hρ_pos]
      intro i
      fin_cases i
      · simp only [Pi.add_apply, Real.dist_eq, add_sub_cancel_left]
        exact ht₀.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos))
      · simp only [Pi.add_apply, Real.dist_eq, add_sub_cancel_left]
        exact ht₁.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos))
    have hdiff := hρ hdist
    rw [Real.dist_eq, hGs₀] at hdiff
    linarith [(abs_lt.mp hdiff).1]
  let κ : ℕ → (Fin 2 → ℝ) → ℝ := fun k s ↦
    trigBump1D (s 0 - s₀ 0) ^ k * trigBump1D (s 1 - s₀ 1) ^ k
  let φ : ℕ → (Fin 2 → ℝ) → ℝ := fun k x ↦ κ k (A_M⁻¹.mulVec x)
  have hφ_C1 : ∀ k : ℕ, ContDiff ℝ 1 (φ k) := fun k ↦ by
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (Matrix.toLin' A_M⁻¹).toContinuousLinearMap
    have hp0 : ContDiff ℝ 1 (fun s : Fin 2 → ℝ ↦ s 0 - s₀ 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff).sub contDiff_const
    have hp1 : ContDiff ℝ 1 (fun s : Fin 2 → ℝ ↦ s 1 - s₀ 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).sub contDiff_const
    exact (((contDiff_trigBump1D.comp hp0).pow k).mul
      ((contDiff_trigBump1D.comp hp1).pow k)).comp L.contDiff
  have hφ_per : ∀ k : ℕ, IsLatticePeriodic A_M (φ k) := fun k ↦ by
    rw [isLatticePeriodic_iff_int]
    intro x n
    have hinv : A_M⁻¹.mulVec (x + A_M.mulVec (fun i ↦ (n i : ℝ))) =
        A_M⁻¹.mulVec x + fun i ↦ (n i : ℝ) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul A_M (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
    simp only [φ, κ, hinv, Pi.add_apply]
    rw [show A_M⁻¹.mulVec x 0 + (n 0 : ℝ) - s₀ 0 = (A_M⁻¹.mulVec x 0 - s₀ 0) + (n 0 : ℝ) by ring,
      show A_M⁻¹.mulVec x 1 + (n 1 : ℝ) - s₀ 1 = (A_M⁻¹.mulVec x 1 - s₀ 1) + (n 1 : ℝ) by ring,
      trigBump1D_add_int, trigBump1D_add_int]
  have hint_zero : ∀ k : ℕ,
      (∫ p in Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        G (s₀ + ![p.1, p.2]) * (trigBump1D p.1 ^ k * trigBump1D p.2 ^ k)) = 0 := fun k ↦ by
    have h0 := horth (φ k) (hφ_C1 k) (hφ_per k)
    rw [setIntegral_unitCell_eq_box A_M hA] at h0
    have hmul0 : (∫ s in Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1,
        G s * κ k s) = 0 := by
      have hcongr : (fun s ↦ g (A_M.mulVec s) * φ k (A_M.mulVec s)) = fun s ↦ G s * κ k s := by
        ext s
        simp only [G, φ, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul A_M (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
      rw [hcongr] at h0
      exact (mul_eq_zero.mp h0).resolve_left (abs_pos.mpr hA).ne'
    let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow).symm
    let boxProd : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
    let F : ℝ × ℝ → ℝ := fun p ↦ G ![p.1, p.2] * κ k ![p.1, p.2]
    have hF_cont : Continuous F := by
      have he_cont : Continuous fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ) :=
        continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
      have hκ_cont : Continuous (κ k) :=
        ((contDiff_trigBump1D.continuous.comp ((continuous_apply 0).sub continuous_const)).pow
          k).mul
          ((contDiff_trigBump1D.continuous.comp ((continuous_apply 1).sub continuous_const)).pow k)
      exact (hG_cont.comp he_cont).mul (hκ_cont.comp he_cont)
    have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) = boxProd := by
      ext p; simp [e, boxProd, Fin.forall_fin_two]
    have hint_prod : (∫ s in Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1, G s * κ k s) =
        ∫ p in boxProd, F p := by
      rw [← hpre, ← (volume_preserving_finTwoArrow ℝ).symm.setIntegral_preimage_emb
        e.measurableEmbedding (fun s ↦ G s * κ k s) _]
      congr 1
    have hF_int : IntegrableOn F boxProd (volume.prod volume) := by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      exact (hF_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
    rw [hint_prod, Measure.volume_eq_prod ℝ ℝ] at hmul0
    rw [MeasureTheory.setIntegral_prod _ hF_int] at hmul0
    have hF_per1 : ∀ x₀ : ℝ, Function.Periodic (fun x₁ ↦ F (x₀, x₁)) 1 := fun x₀ x₁ ↦ by
      have hG_s := hG_per 1 ![x₀, x₁]
      have hvec : ![x₀, x₁] + Pi.single 1 (1 : ℝ) = ![x₀, x₁ + 1] := by
        ext i; fin_cases i <;> simp
      rw [hvec] at hG_s
      dsimp only [F, κ]
      rw [hG_s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        show x₁ + 1 - s₀ 1 = (x₁ - s₀ 1) + ((1 : ℤ) : ℝ) by ring, trigBump1D_add_int]
    have hshift1 : ∀ x₀ : ℝ, (∫ x₁ in Set.Ico (0 : ℝ) 1, F (x₀, x₁)) =
        ∫ t₁ in (-(1 / 2 : ℝ))..(1 / 2), F (x₀, t₁ + s₀ 1) := fun x₀ ↦ by
      have hp := (hF_per1 x₀).intervalIntegral_add_eq 0 (s₀ 1 - 1 / 2)
      rw [zero_add] at hp
      rw [MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, hp,
        show s₀ 1 - 1 / 2 + 1 = 1 / 2 + s₀ 1 by ring,
        show s₀ 1 - 1 / 2 = -(1 / 2 : ℝ) + s₀ 1 by ring,
        ← intervalIntegral.integral_comp_add_right (fun t₁ ↦ F (x₀, t₁)) (s₀ 1)]
    have hcongr0 : (∫ x₀ in Set.Ico (0 : ℝ) 1, ∫ x₁ in Set.Ico (0 : ℝ) 1, F (x₀, x₁)) =
        ∫ x₀ in (0 : ℝ)..1, ∫ t₁ in (-(1 / 2 : ℝ))..(1 / 2), F (x₀, t₁ + s₀ 1) := by
      rw [MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_congr fun x₀ _ ↦ hshift1 x₀
    rw [hcongr0] at hmul0
    have hF_per0 : Function.Periodic
        (fun x₀ ↦ ∫ t₁ in (-(1 / 2 : ℝ))..(1 / 2), F (x₀, t₁ + s₀ 1)) 1 := fun x₀ ↦ by
      refine intervalIntegral.integral_congr fun t₁ _ ↦ ?_
      have hG_s := hG_per 0 ![x₀, t₁ + s₀ 1]
      have hvec : ![x₀, t₁ + s₀ 1] + Pi.single 0 (1 : ℝ) = ![x₀ + 1, t₁ + s₀ 1] := by
        ext i; fin_cases i <;> simp
      rw [hvec] at hG_s
      dsimp only [F, κ]
      rw [hG_s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        show x₀ + 1 - s₀ 0 = (x₀ - s₀ 0) + ((1 : ℤ) : ℝ) by ring, trigBump1D_add_int]
    have hp0 := hF_per0.intervalIntegral_add_eq 0 (s₀ 0 - 1 / 2)
    rw [zero_add] at hp0
    rw [hp0,
      show s₀ 0 - 1 / 2 + 1 = 1 / 2 + s₀ 0 by ring,
      show s₀ 0 - 1 / 2 = -(1 / 2 : ℝ) + s₀ 0 by ring,
      ← intervalIntegral.integral_comp_add_right
        (fun x₀ ↦ ∫ t₁ in (-(1 / 2 : ℝ))..(1 / 2), F (x₀, t₁ + s₀ 1)) (s₀ 0)] at hmul0
    let Fsh : ℝ × ℝ → ℝ := fun p ↦ G (s₀ + ![p.1, p.2]) * (trigBump1D p.1 ^ k * trigBump1D p.2 ^ k)
    have hFsh_eq : ∀ t₀ t₁ : ℝ, F (t₀ + s₀ 0, t₁ + s₀ 1) = Fsh (t₀, t₁) := fun t₀ t₁ ↦ by
      have hvec : ![t₀ + s₀ 0, t₁ + s₀ 1] = s₀ + ![t₀, t₁] := by
        ext i; fin_cases i <;> simp [add_comm]
      simp only [F, Fsh, κ, hvec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_sub_cancel_right]
    have hFsh_cont : Continuous Fsh := by
      have hvec_cont : Continuous fun p : ℝ × ℝ ↦ s₀ + ![p.1, p.2] :=
        continuous_const.add (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      exact (hG_cont.comp hvec_cont).mul
        (((contDiff_trigBump1D.continuous.comp continuous_fst).pow k).mul
          ((contDiff_trigBump1D.continuous.comp continuous_snd).pow k))
    have hFsh_int : IntegrableOn Fsh
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      exact hFsh_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hbox_eq : (∫ t₀ in (-(1 / 2 : ℝ))..(1 / 2), ∫ t₁ in (-(1 / 2 : ℝ))..(1 / 2),
        F (t₀ + s₀ 0, t₁ + s₀ 1)) =
        ∫ p in Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Fsh p := by
      simp_rw [hFsh_eq, intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
        MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
      rw [← MeasureTheory.setIntegral_prod _ hFsh_int, ← Measure.volume_eq_prod ℝ ℝ]
    exact hbox_eq.symm.trans hmul0
  let r₁ : ℝ := trigBump1D (δ / 2)
  let r₂ : ℝ := trigBump1D δ
  have hr₂_nonneg : 0 ≤ r₂ := trigBump1D_nonneg δ
  have hr₂_lt : r₂ < r₁ ^ 2 := trigBump1D_lt_sq_half hδ_pos hδ_le
  have hr₁_sq_pos : 0 < r₁ ^ 2 := lt_of_le_of_lt hr₂_nonneg hr₂_lt
  let S : Set (ℝ × ℝ) := Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let B : Set (ℝ × ℝ) := Set.Icc (-(δ / 2)) (δ / 2) ×ˢ Set.Icc (-(δ / 2)) (δ / 2)
  have hB_sub : B ⊆ S := Set.prod_mono
    (Set.Icc_subset_Icc (by linarith) (by linarith))
    (Set.Icc_subset_Icc (by linarith) (by linarith))
  have hvolB : (volume : Measure (ℝ × ℝ)).real B = δ ^ 2 := by
    rw [Measure.real_def, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc,
      show δ / 2 - -(δ / 2) = δ by ring, ← ENNReal.ofReal_mul hδ_pos.le,
      ENNReal.toReal_ofReal (mul_nonneg hδ_pos.le hδ_pos.le), sq]
  have hvolS : (volume : Measure (ℝ × ℝ)).real S = 1 := by
    rw [Measure.real_def, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc,
      show (1 / 2 : ℝ) - -(1 / 2 : ℝ) = 1 by ring, ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_one]
  have hbound : ∀ k : ℕ, (c / 2) * δ ^ 2 * (r₁ ^ 2) ^ k - M * r₂ ^ k ≤ 0 := fun k ↦ by
    let Fsh : ℝ × ℝ → ℝ := fun p ↦ G (s₀ + ![p.1, p.2]) * (trigBump1D p.1 ^ k * trigBump1D p.2 ^ k)
    let C : ℝ := (c / 2) * (r₁ ^ 2) ^ k + M * r₂ ^ k
    let L : ℝ × ℝ → ℝ := fun p ↦ Set.indicator B (fun _ ↦ C) p - M * r₂ ^ k
    have hL_le : ∀ p ∈ S, L p ≤ Fsh p := fun p hp ↦ by
      have hp1_half : |p.1| ≤ 1 / 2 := abs_le.mpr ⟨hp.1.1, hp.1.2⟩
      have hp2_half : |p.2| ≤ 1 / 2 := abs_le.mpr ⟨hp.2.1, hp.2.2⟩
      have hb1_nn : 0 ≤ trigBump1D p.1 := trigBump1D_nonneg p.1
      have hb2_nn : 0 ≤ trigBump1D p.2 := trigBump1D_nonneg p.2
      have hK_nn : 0 ≤ trigBump1D p.1 ^ k * trigBump1D p.2 ^ k :=
        mul_nonneg (pow_nonneg hb1_nn k) (pow_nonneg hb2_nn k)
      by_cases hpB : p ∈ B
      · have hp1 : |p.1| ≤ δ / 2 := abs_le.mpr ⟨hpB.1.1, hpB.1.2⟩
        have hp2 : |p.2| ≤ δ / 2 := abs_le.mpr ⟨hpB.2.1, hpB.2.2⟩
        have hG_p : c / 2 ≤ G (s₀ + ![p.1, p.2]) :=
          hG_near p.1 p.2 (hp1.trans (by linarith)) (hp2.trans (by linarith))
        have h1 : r₁ ≤ trigBump1D p.1 := trigBump1D_ge_of_abs_le (by linarith) hp1
        have h2 : r₁ ≤ trigBump1D p.2 := trigBump1D_ge_of_abs_le (by linarith) hp2
        have hr1_nn : 0 ≤ r₁ := trigBump1D_nonneg (δ / 2)
        have hK_ge : (r₁ ^ 2) ^ k ≤ trigBump1D p.1 ^ k * trigBump1D p.2 ^ k := by
          rw [sq, mul_pow]
          exact mul_le_mul (pow_le_pow_left₀ hr1_nn h1 k) (pow_le_pow_left₀ hr1_nn h2 k)
            (pow_nonneg hr1_nn k) (pow_nonneg hb1_nn k)
        have hL_eq : L p = (c / 2) * (r₁ ^ 2) ^ k := by
          simp [L, Set.indicator_of_mem hpB, C]
        rw [hL_eq]
        exact mul_le_mul hG_p hK_ge (pow_nonneg hr₁_sq_pos.le k) ((half_pos hg₀).le.trans hG_p)
      · have hL_eq : L p = -M * r₂ ^ k := by
          simp [L, Set.indicator_of_notMem hpB]
        rw [hL_eq]
        by_cases hpδ : |p.1| ≤ δ ∧ |p.2| ≤ δ
        · have hG_p : 0 ≤ G (s₀ + ![p.1, p.2]) :=
            le_trans (half_pos hg₀).le (hG_near p.1 p.2 hpδ.1 hpδ.2)
          have hK_ge : 0 ≤ G (s₀ + ![p.1, p.2]) * (trigBump1D p.1 ^ k * trigBump1D p.2 ^ k) :=
            mul_nonneg hG_p hK_nn
          have hm_le : -M * r₂ ^ k ≤ 0 := by
            have : 0 ≤ M * r₂ ^ k := mul_nonneg hM_pos.le (pow_nonneg hr₂_nonneg k)
            linarith
          exact hm_le.trans hK_ge
        · have hK_le : trigBump1D p.1 ^ k * trigBump1D p.2 ^ k ≤ r₂ ^ k := by
            rcases not_and_or.mp hpδ with h1 | h2
            · have hle1 : trigBump1D p.1 ≤ r₂ :=
                trigBump1D_le_of_abs_ge hδ_pos.le hp1_half (not_le.mp h1).le
              calc trigBump1D p.1 ^ k * trigBump1D p.2 ^ k
                  ≤ r₂ ^ k * (1 : ℝ) ^ k := mul_le_mul (pow_le_pow_left₀ hb1_nn hle1 k)
                    (pow_le_pow_left₀ hb2_nn (trigBump1D_le_one p.2) k)
                    (pow_nonneg hb2_nn k) (pow_nonneg hr₂_nonneg k)
                _ = r₂ ^ k := by simp
            · have hle2 : trigBump1D p.2 ≤ r₂ :=
                trigBump1D_le_of_abs_ge hδ_pos.le hp2_half (not_le.mp h2).le
              calc trigBump1D p.1 ^ k * trigBump1D p.2 ^ k
                  ≤ (1 : ℝ) ^ k * r₂ ^ k := mul_le_mul
                    (pow_le_pow_left₀ hb1_nn (trigBump1D_le_one p.1) k)
                    (pow_le_pow_left₀ hb2_nn hle2 k) (pow_nonneg hb2_nn k)
                    (pow_nonneg zero_le_one k)
                _ = r₂ ^ k := by simp
          have hG_lb : -M ≤ G (s₀ + ![p.1, p.2]) := (abs_le.mp (hG_bnd _)).1
          calc -M * r₂ ^ k ≤ -(M * (trigBump1D p.1 ^ k * trigBump1D p.2 ^ k)) := by
                have := mul_le_mul_of_nonneg_left hK_le hM_pos.le; linarith
            _ = (-M) * (trigBump1D p.1 ^ k * trigBump1D p.2 ^ k) := by ring
            _ ≤ G (s₀ + ![p.1, p.2]) * (trigBump1D p.1 ^ k * trigBump1D p.2 ^ k) :=
                mul_le_mul_of_nonneg_right hG_lb hK_nn
    have hFsh_int : IntegrableOn Fsh S := by
      have hvec_cont : Continuous fun p : ℝ × ℝ ↦ s₀ + ![p.1, p.2] :=
        continuous_const.add (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      have hFsh_cont : Continuous Fsh :=
        (hG_cont.comp hvec_cont).mul
          (((contDiff_trigBump1D.continuous.comp continuous_fst).pow k).mul
            ((contDiff_trigBump1D.continuous.comp continuous_snd).pow k))
      exact hFsh_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hL1_int : IntegrableOn (Set.indicator B (fun _ : ℝ × ℝ ↦ C)) S :=
      (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).indicator
        hB_meas
    have hL2_int : IntegrableOn (fun _ : ℝ × ℝ ↦ M * r₂ ^ k) S :=
      integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
    have hmono := MeasureTheory.setIntegral_mono_on (hL1_int.sub hL2_int) hFsh_int hS_meas hL_le
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub hL1_int hL2_int, MeasureTheory.setIntegral_indicator hB_meas,
      Set.inter_eq_right.mpr hB_sub, MeasureTheory.setIntegral_const,
      MeasureTheory.setIntegral_const, smul_eq_mul, smul_eq_mul, hvolB, hvolS, one_mul] at hmono
    have hle0 : δ ^ 2 * C - M * r₂ ^ k ≤ 0 := hmono.trans (hint_zero k).le
    have hmr_nn : 0 ≤ M * r₂ ^ k * δ ^ 2 :=
      mul_nonneg (mul_nonneg hM_pos.le (pow_nonneg hr₂_nonneg k)) (sq_nonneg δ)
    have : δ ^ 2 * C = (c / 2) * δ ^ 2 * (r₁ ^ 2) ^ k + M * r₂ ^ k * δ ^ 2 := by
      dsimp only [C]; ring
    linarith
  have hratio_lt : r₂ / r₁ ^ 2 < 1 := (div_lt_one hr₁_sq_pos).mpr hr₂_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (div_pos (mul_pos (half_pos hg₀) (sq_pos_of_pos hδ_pos)) hM_pos) hratio_lt
  have hmul := mul_lt_mul_of_pos_right hk (mul_pos hM_pos (pow_pos hr₁_sq_pos k))
  rw [div_pow] at hmul
  have h1 : (r₂ ^ k / (r₁ ^ 2) ^ k) * (M * (r₁ ^ 2) ^ k) = M * r₂ ^ k := by
    field_simp [hr₁_sq_pos.ne']
  have h2 : (c / 2 * δ ^ 2 / M) * (M * (r₁ ^ 2) ^ k) = c / 2 * δ ^ 2 * (r₁ ^ 2) ^ k := by
    field_simp [hM_pos.ne']
  linarith [hbound k]

private theorem eq_zero_of_isLatticePeriodic_integral_mul_eq_zero
    (A_M : Matrix (Fin 2) (Fin 2) ℝ) (hA : A_M.det ≠ 0)
    {g : (Fin 2 → ℝ) → ℝ} (hg_cont : Continuous g) (hg_per : IsLatticePeriodic A_M g)
    (horth : ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 φ → IsLatticePeriodic A_M φ →
      (∫ x in unitCell A_M, g x * φ x) = 0) :
    ∀ x : Fin 2 → ℝ, g x = 0 := by
  intro x
  have h1 := not_pos_of_isLatticePeriodic_integral_mul_eq_zero A_M hA hg_cont hg_per horth x
  have h2 := not_pos_of_isLatticePeriodic_integral_mul_eq_zero A_M hA hg_cont.neg
    (fun y r hr ↦ by simp [hg_per y r hr])
    (fun φ hφ hφ_per ↦ by
      have heq : (fun y ↦ (-g) y * φ y) = fun y ↦ -(g y * φ y) := by ext y; simp
      rw [heq, integral_neg, horth φ hφ hφ_per, neg_zero]) x
  simp only [Pi.neg_apply] at h2
  linarith

private theorem isLatticePeriodic_stressDiv2D_entry (A_M : Matrix (Fin 2) (Fin 2) ℝ)
    (lam mu : ℝ) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hu : ContDiff ℝ 2 u)
    (hper : IsLatticePeriodic A_M u) (i : Fin 2) :
    IsLatticePeriodic A_M (fun x ↦ stressDiv2D lam mu u x i) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hu2 : ContDiff ℝ ((1 : ℕ∞) + 1) u := by convert hu using 1; norm_num
  have hσ_diff : ∀ j : Fin 2, Differentiable ℝ (fun y ↦ elasticStress2D lam mu u y i j) :=
    fun j ↦ (contDiff_elasticStress2D_entry lam mu hu2 i j).differentiable one_ne_zero
  have hσ_per : ∀ j : Fin 2, IsLatticePeriodic A_M (fun y ↦ elasticStress2D lam mu u y i j) :=
    fun j ↦ isLatticePeriodic_elasticStress2D_entry A_M lam mu hu1 hper i j
  intro x r hr
  have h0 := isLatticePeriodic_partial_scalar (hσ_diff 0) (hσ_per 0) 0 x r hr
  have h1 := isLatticePeriodic_partial_scalar (hσ_diff 1) (hσ_per 1) 1 x r hr
  dsimp only at h0 h1
  simp only [stressDiv2D_def, Fin.sum_univ_two]
  rw [h0, h1]

private theorem continuous_interlayerForce_entry (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    {v : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hv_cont : Continuous v) (i : Fin 2) :
    Continuous (fun x ↦ interlayerForce A₁ A₂ Φ₁ Φ₂ v x i) := by
  have h1 : Continuous fun x ↦ fderiv ℝ Φ₁ (disregistryLin12 A₁ A₂ x + v x) (Pi.single i 1) :=
    (contDiff0_partial_scalar hΦ₁_C1 i).continuous.comp
      ((disregistryLin12 A₁ A₂).continuous_of_finiteDimensional.add hv_cont)
  have h2 : Continuous fun x ↦ fderiv ℝ Φ₂ (disregistryLin21 A₁ A₂ x - v x) (Pi.single i 1) :=
    (contDiff0_partial_scalar hΦ₂_C1 i).continuous.comp
      ((disregistryLin21 A₁ A₂).continuous_of_finiteDimensional.sub hv_cont)
  have heq : (fun x ↦ interlayerForce A₁ A₂ Φ₁ Φ₂ v x i) =
      fun x ↦ (1 / 2 : ℝ) * fderiv ℝ Φ₁ (disregistryLin12 A₁ A₂ x + v x) (Pi.single i 1) -
        (1 / 2 : ℝ) * fderiv ℝ Φ₂ (disregistryLin21 A₁ A₂ x - v x) (Pi.single i 1) := by
    ext x; exact interlayerForce_def A₁ A₂ Φ₁ Φ₂ v x i
  rw [heq]
  exact (continuous_const.mul h1).sub (continuous_const.mul h2)

private theorem isLatticePeriodic_interlayerForce_entry (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {v : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hv_per : IsLatticePeriodic (moireMatrix A₁ A₂) v)
    (i : Fin 2) :
    IsLatticePeriodic (moireMatrix A₁ A₂) (fun x ↦ interlayerForce A₁ A₂ Φ₁ Φ₂ v x i) := by
  have hd1 := isLatticePeriodic_partial_scalar (hΦ₁_C1.differentiable one_ne_zero) hΦ₁_per i
  have hd2 := isLatticePeriodic_partial_scalar (hΦ₂_C1.differentiable one_ne_zero) hΦ₂_per i
  intro x r hr
  have h1 := hd1 (disregistryLin12 A₁ A₂ x + v x) (disregistryLin12 A₁ A₂ r)
    (disregistryLin12_moireLattice_mem A₁ A₂ h₂ hM hr)
  have h2 := hd2 (disregistryLin21 A₁ A₂ x - v x) (disregistryLin21 A₁ A₂ r)
    (disregistryLin21_moireLattice_mem A₁ A₂ h₁ hM hr)
  dsimp only at h1 h2 ⊢
  rw [interlayerForce_def, interlayerForce_def, map_add, map_add, hv_per x r hr,
    show disregistryLin12 A₁ A₂ x + disregistryLin12 A₁ A₂ r + v x =
      (disregistryLin12 A₁ A₂ x + v x) + disregistryLin12 A₁ A₂ r by abel,
    show disregistryLin21 A₁ A₂ x + disregistryLin21 A₁ A₂ r - v x =
      (disregistryLin21 A₁ A₂ x - v x) + disregistryLin21 A₁ A₂ r by abel, h1, h2]

private lemma contDiff_pi_single (i : Fin 2) {φ : (Fin 2 → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ (Pi.single i (φ y) : Fin 2 → ℝ)) :=
  contDiff_pi.mpr fun j ↦ by
    by_cases h : j = i
    · subst h; simpa only [Pi.single_eq_same] using hφ
    · simpa only [Pi.single_eq_of_ne h] using
        (contDiff_const : ContDiff ℝ 1 fun _ : Fin 2 → ℝ ↦ (0 : ℝ))

/-- Strong Euler--Lagrange PDE for layer 1 at a $C^2$ moiré-periodic local minimizer:
$-\mathrm{div}\,\sigma_1(\mathbf{u}_1) = -\mathbf{F}_{\mathcal{M}}[\mathbf{u}_1 - \mathbf{u}_2]$. -/
theorem strong_euler_lagrange_layer1 (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    {lam₁ mu₁ lam₂ mu₂ : ℝ} (hbulk₁ : 0 < lam₁ + mu₁) (hshear₁ : 0 < mu₁)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁_C2 : ContDiff ℝ 2 u₁) (hu₂_C1 : ContDiff ℝ 1 u₂)
    (hu₁_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₁)
    (hu₂_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₂)
    (hmin : ∀ η₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 η₁ →
      IsLatticePeriodic (moireMatrix A₁ A₂) η₁ →
      IsLocalMin (fun t : ℝ ↦
        bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ (u₁ + t • η₁) u₂) 0) :
    ∀ (x : Fin 2 → ℝ) (i : Fin 2),
      -stressDiv2D lam₁ mu₁ u₁ x i = -interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i := by
  let A_M := moireMatrix A₁ A₂
  have hA : A_M.det ≠ 0 := det_moireMatrix_ne_zero hM
  have hu₁_C1 : ContDiff ℝ 1 u₁ := hu₁_C2.of_le (by norm_num)
  have hu₁_diff : ∀ x ∈ unitCell A_M, DifferentiableAt ℝ u₁ x :=
    fun x _ ↦ (hu₁_C1.differentiable one_ne_zero) x
  have hu₂_diff : ∀ x ∈ unitCell A_M, DifferentiableAt ℝ u₂ x :=
    fun x _ ↦ (hu₂_C1.differentiable one_ne_zero) x
  have hiu₁ : IntegrableOn (intralayerDensity lam₁ mu₁ u₁) (unitCell A_M) :=
    integrableOn_intralayerDensity_of_contDiff A_M lam₁ mu₁ hu₁_C1
  have hv_per : IsLatticePeriodic A_M (u₁ - u₂) := fun x r hr ↦ by
    simp only [Pi.sub_apply, hu₁_per x r hr, hu₂_per x r hr]
  intro x i
  let g : (Fin 2 → ℝ) → ℝ := fun y ↦
    -stressDiv2D lam₁ mu₁ u₁ y i + interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) y i
  have hg_cont : Continuous g :=
    (contDiff_stressDiv2D_entry (n := 0) lam₁ mu₁ (by convert hu₁_C2 using 1; norm_num)
      i).continuous.neg.add
      (continuous_interlayerForce_entry A₁ A₂ hΦ₁_C1 hΦ₂_C1
        (hu₁_C1.continuous.sub hu₂_C1.continuous) i)
  have hg_per : IsLatticePeriodic A_M g := fun y r hr ↦ by
    have hsd := isLatticePeriodic_stressDiv2D_entry A_M lam₁ mu₁ hu₁_C2 hu₁_per i y r hr
    have hif := isLatticePeriodic_interlayerForce_entry A₁ A₂ h₁ h₂ hM hΦ₁_C1 hΦ₂_C1
      hΦ₁_per hΦ₂_per hv_per i y r hr
    dsimp only [g] at hsd hif ⊢
    rw [hsd, hif]
  have horth : ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 φ → IsLatticePeriodic A_M φ →
      (∫ y in unitCell A_M, g y * φ y) = 0 := by
    intro φ hφ hφ_per
    let η₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ Pi.single i (φ y)
    have hη₁_C1 : ContDiff ℝ 1 η₁ := contDiff_pi_single i hφ
    have hη₁_per : IsLatticePeriodic A_M η₁ := fun y r hr ↦ by
      simp only [η₁, hφ_per y r hr]
    have hwel := weak_euler_lagrange_layer1 A₁ A₂ h₁ h₂ hbulk₁ hshear₁ hΦ₁_C1 hΦ₂_C1
      hΦ₁_per hΦ₂_per hu₁_diff hu₂_diff (fun y _ ↦ (hη₁_C1.differentiable one_ne_zero) y)
      hiu₁ (integrableOn_intralayerDensity_of_contDiff A_M lam₁ mu₁ hη₁_C1)
      (integrableOn_unitCell_of_continuous A_M hη₁_C1.continuous) (hmin η₁ hη₁_C1 hη₁_per)
    have hibp := integral_frobInner2D_elasticStress2D_linearStrain2D_eq_neg_stressDiv2D
      A_M hA lam₁ mu₁ hu₁_C2 hu₁_per hη₁_C1 hη₁_per
    have hsum_s : (fun y ↦ ∑ j : Fin 2, stressDiv2D lam₁ mu₁ u₁ y j * η₁ y j) =
        fun y ↦ stressDiv2D lam₁ mu₁ u₁ y i * φ y := by
      ext y; fin_cases i <;> simp [η₁, Fin.sum_univ_two]
    have hsum_f : (fun y ↦ ∑ j : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) y j * η₁ y j) =
        fun y ↦ interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) y i * φ y := by
      ext y; fin_cases i <;> simp [η₁, Fin.sum_univ_two]
    rw [hibp, hsum_s, hsum_f] at hwel
    have hi_s : IntegrableOn (fun y ↦ -stressDiv2D lam₁ mu₁ u₁ y i * φ y) (unitCell A_M) :=
      integrableOn_unitCell_of_continuous A_M
        (((contDiff_stressDiv2D_entry (n := 0) lam₁ mu₁ (by convert hu₁_C2 using 1; norm_num)
          i).continuous.neg).mul hφ.continuous)
    have hi_f : IntegrableOn
        (fun y ↦ interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) y i * φ y) (unitCell A_M) :=
      integrableOn_unitCell_of_continuous A_M
        ((continuous_interlayerForce_entry A₁ A₂ hΦ₁_C1 hΦ₂_C1
          (hu₁_C1.continuous.sub hu₂_C1.continuous) i).mul hφ.continuous)
    have hcongr : (fun y ↦ g y * φ y) =
        fun y ↦ -stressDiv2D lam₁ mu₁ u₁ y i * φ y +
          interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) y i * φ y := by
      ext y; simp only [g]; ring
    rw [hcongr, integral_add hi_s hi_f]
    simp only [neg_mul, integral_neg]
    linarith
  have hg0 := eq_zero_of_isLatticePeriodic_integral_mul_eq_zero A_M hA hg_cont hg_per horth x
  dsimp only [g] at hg0
  linarith

/-- Positive-sign form of `strong_euler_lagrange_layer1`:
$\mathrm{div}\,\sigma_1(\mathbf{u}_1) = \mathbf{F}_{\mathcal{M}}[\mathbf{u}_1 - \mathbf{u}_2]$. -/
theorem stressDiv2D_eq_interlayerForce_of_isLocalMin_layer1 (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    {lam₁ mu₁ lam₂ mu₂ : ℝ} (hbulk₁ : 0 < lam₁ + mu₁) (hshear₁ : 0 < mu₁)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁_C2 : ContDiff ℝ 2 u₁) (hu₂_C1 : ContDiff ℝ 1 u₂)
    (hu₁_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₁)
    (hu₂_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₂)
    (hmin : ∀ η₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 η₁ →
      IsLatticePeriodic (moireMatrix A₁ A₂) η₁ →
      IsLocalMin (fun t : ℝ ↦
        bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ (u₁ + t • η₁) u₂) 0) :
    ∀ (x : Fin 2 → ℝ) (i : Fin 2),
      stressDiv2D lam₁ mu₁ u₁ x i = interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i := fun x i ↦ by
  linarith [strong_euler_lagrange_layer1 A₁ A₂ h₁ h₂ hM hbulk₁ hshear₁ hΦ₁_C1 hΦ₂_C1
    hΦ₁_per hΦ₂_per hu₁_C2 hu₂_C1 hu₁_per hu₂_per hmin x i]

/-- Strong Euler--Lagrange PDE for layer 2 at a $C^2$ moiré-periodic local minimizer:
$-\mathrm{div}\,\sigma_2(\mathbf{u}_2) = \mathbf{F}_{\mathcal{M}}[\mathbf{u}_1 - \mathbf{u}_2]$. -/
theorem strong_euler_lagrange_layer2 (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    {lam₁ mu₁ lam₂ mu₂ : ℝ} (hbulk₂ : 0 < lam₂ + mu₂) (hshear₂ : 0 < mu₂)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁_C1 : ContDiff ℝ 1 u₁) (hu₂_C2 : ContDiff ℝ 2 u₂)
    (hu₁_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₁)
    (hu₂_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₂)
    (hmin : ∀ η₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 η₂ →
      IsLatticePeriodic (moireMatrix A₁ A₂) η₂ →
      IsLocalMin (fun t : ℝ ↦
        bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ u₁ (u₂ + t • η₂)) 0) :
    ∀ (x : Fin 2 → ℝ) (i : Fin 2),
      -stressDiv2D lam₂ mu₂ u₂ x i = interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i := by
  let A_M := moireMatrix A₁ A₂
  have hA : A_M.det ≠ 0 := det_moireMatrix_ne_zero hM
  have hu₂_C1 : ContDiff ℝ 1 u₂ := hu₂_C2.of_le (by norm_num)
  have hu₁_diff : ∀ x ∈ unitCell A_M, DifferentiableAt ℝ u₁ x :=
    fun x _ ↦ (hu₁_C1.differentiable one_ne_zero) x
  have hu₂_diff : ∀ x ∈ unitCell A_M, DifferentiableAt ℝ u₂ x :=
    fun x _ ↦ (hu₂_C1.differentiable one_ne_zero) x
  have hiu₂ : IntegrableOn (intralayerDensity lam₂ mu₂ u₂) (unitCell A_M) :=
    integrableOn_intralayerDensity_of_contDiff A_M lam₂ mu₂ hu₂_C1
  have hv_per : IsLatticePeriodic A_M (u₁ - u₂) := fun x r hr ↦ by
    simp only [Pi.sub_apply, hu₁_per x r hr, hu₂_per x r hr]
  intro x i
  let g : (Fin 2 → ℝ) → ℝ := fun y ↦
    -stressDiv2D lam₂ mu₂ u₂ y i - interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) y i
  have hg_cont : Continuous g :=
    (contDiff_stressDiv2D_entry (n := 0) lam₂ mu₂ (by convert hu₂_C2 using 1; norm_num)
      i).continuous.neg.sub
      (continuous_interlayerForce_entry A₁ A₂ hΦ₁_C1 hΦ₂_C1
        (hu₁_C1.continuous.sub hu₂_C1.continuous) i)
  have hg_per : IsLatticePeriodic A_M g := fun y r hr ↦ by
    have hsd := isLatticePeriodic_stressDiv2D_entry A_M lam₂ mu₂ hu₂_C2 hu₂_per i y r hr
    have hif := isLatticePeriodic_interlayerForce_entry A₁ A₂ h₁ h₂ hM hΦ₁_C1 hΦ₂_C1
      hΦ₁_per hΦ₂_per hv_per i y r hr
    dsimp only [g] at hsd hif ⊢
    rw [hsd, hif]
  have horth : ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 φ → IsLatticePeriodic A_M φ →
      (∫ y in unitCell A_M, g y * φ y) = 0 := by
    intro φ hφ hφ_per
    let η₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ Pi.single i (φ y)
    have hη₂_C1 : ContDiff ℝ 1 η₂ := contDiff_pi_single i hφ
    have hη₂_per : IsLatticePeriodic A_M η₂ := fun y r hr ↦ by
      simp only [η₂, hφ_per y r hr]
    have hwel := weak_euler_lagrange_layer2 A₁ A₂ h₁ h₂ hbulk₂ hshear₂ hΦ₁_C1 hΦ₂_C1
      hΦ₁_per hΦ₂_per hu₁_diff hu₂_diff (fun y _ ↦ (hη₂_C1.differentiable one_ne_zero) y)
      hiu₂ (integrableOn_intralayerDensity_of_contDiff A_M lam₂ mu₂ hη₂_C1)
      (integrableOn_unitCell_of_continuous A_M hη₂_C1.continuous) (hmin η₂ hη₂_C1 hη₂_per)
    have hibp := integral_frobInner2D_elasticStress2D_linearStrain2D_eq_neg_stressDiv2D
      A_M hA lam₂ mu₂ hu₂_C2 hu₂_per hη₂_C1 hη₂_per
    have hsum_s : (fun y ↦ ∑ j : Fin 2, stressDiv2D lam₂ mu₂ u₂ y j * η₂ y j) =
        fun y ↦ stressDiv2D lam₂ mu₂ u₂ y i * φ y := by
      ext y; fin_cases i <;> simp [η₂, Fin.sum_univ_two]
    have hsum_f : (fun y ↦ ∑ j : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) y j * η₂ y j) =
        fun y ↦ interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) y i * φ y := by
      ext y; fin_cases i <;> simp [η₂, Fin.sum_univ_two]
    rw [hibp, hsum_s, hsum_f] at hwel
    have hi_s : IntegrableOn (fun y ↦ -stressDiv2D lam₂ mu₂ u₂ y i * φ y) (unitCell A_M) :=
      integrableOn_unitCell_of_continuous A_M
        (((contDiff_stressDiv2D_entry (n := 0) lam₂ mu₂ (by convert hu₂_C2 using 1; norm_num)
          i).continuous.neg).mul hφ.continuous)
    have hi_f : IntegrableOn
        (fun y ↦ interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) y i * φ y) (unitCell A_M) :=
      integrableOn_unitCell_of_continuous A_M
        ((continuous_interlayerForce_entry A₁ A₂ hΦ₁_C1 hΦ₂_C1
          (hu₁_C1.continuous.sub hu₂_C1.continuous) i).mul hφ.continuous)
    have hcongr : (fun y ↦ g y * φ y) =
        fun y ↦ -stressDiv2D lam₂ mu₂ u₂ y i * φ y -
          interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) y i * φ y := by
      ext y; simp only [g]; ring
    rw [hcongr, integral_sub hi_s hi_f]
    simp only [neg_mul, integral_neg]
    linarith
  have hg0 := eq_zero_of_isLatticePeriodic_integral_mul_eq_zero A_M hA hg_cont hg_per horth x
  dsimp only [g] at hg0
  linarith

/-- Combined strong Euler--Lagrange PDE system for a $C^2$ moiré-periodic local minimizer
$(\mathbf{u}_1, \mathbf{u}_2)$ of `bilayerTotalEnergy`:
$-\mathrm{div}\,\sigma_1(\mathbf{u}_1) = -\mathbf{F}_{\mathcal{M}}[\mathbf{u}_1 - \mathbf{u}_2]$
and
$-\mathrm{div}\,\sigma_2(\mathbf{u}_2) = \mathbf{F}_{\mathcal{M}}[\mathbf{u}_1 - \mathbf{u}_2]$. -/
theorem strong_euler_lagrange_bilayerTotalEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    {lam₁ mu₁ lam₂ mu₂ : ℝ} (hbulk₁ : 0 < lam₁ + mu₁) (hshear₁ : 0 < mu₁)
    (hbulk₂ : 0 < lam₂ + mu₂) (hshear₂ : 0 < mu₂)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁_C2 : ContDiff ℝ 2 u₁) (hu₂_C2 : ContDiff ℝ 2 u₂)
    (hu₁_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₁)
    (hu₂_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₂)
    (hmin : ∀ η₁ η₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 η₁ →
      IsLatticePeriodic (moireMatrix A₁ A₂) η₁ → ContDiff ℝ 1 η₂ →
      IsLatticePeriodic (moireMatrix A₁ A₂) η₂ →
      IsLocalMin (fun t : ℝ ↦
        bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ (u₁ + t • η₁) (u₂ + t • η₂)) 0) :
    (∀ (x : Fin 2 → ℝ) (i : Fin 2),
      -stressDiv2D lam₁ mu₁ u₁ x i = -interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i) ∧
    (∀ (x : Fin 2 → ℝ) (i : Fin 2),
      -stressDiv2D lam₂ mu₂ u₂ x i = interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i) := by
  have h0_C1 : ContDiff ℝ 1 (0 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) := contDiff_const
  have h0_per : IsLatticePeriodic (moireMatrix A₁ A₂) (0 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
    fun _ _ _ ↦ rfl
  refine ⟨?_, ?_⟩
  · refine strong_euler_lagrange_layer1 A₁ A₂ h₁ h₂ hM (lam₂ := lam₂) (mu₂ := mu₂) hbulk₁ hshear₁
      hΦ₁_C1 hΦ₂_C1 hΦ₁_per hΦ₂_per hu₁_C2 (hu₂_C2.of_le (by norm_num)) hu₁_per hu₂_per
      fun η₁ hη₁ hη₁_per ↦ ?_
    simpa only [smul_zero, add_zero] using hmin η₁ 0 hη₁ hη₁_per h0_C1 h0_per
  · refine strong_euler_lagrange_layer2 A₁ A₂ h₁ h₂ hM (lam₁ := lam₁) (mu₁ := mu₁) hbulk₂ hshear₂
      hΦ₁_C1 hΦ₂_C1 hΦ₁_per hΦ₂_per (hu₁_C2.of_le (by norm_num)) hu₂_C2 hu₁_per hu₂_per
      fun η₂ hη₂ hη₂_per ↦ ?_
    simpa only [smul_zero, add_zero] using hmin 0 η₂ h0_C1 h0_per hη₂ hη₂_per

/-! ### 4. Interlayer Symmetry Uniqueness from Strong Euler--Lagrange PDEs -/

/-- **Interlayer symmetry uniqueness (strong PDE formulation)**:
if two $C^2$ $A_{\mathcal{M}}$-periodic displacements $\mathbf{u}_1, \mathbf{u}_2$ with identical
Lamé moduli $(\lambda, \mu)$ ($\lambda + \mu > 0$, $\mu > 0$) and mean-zero sum
$\int_{\Gamma_{\mathcal{M}}} (\mathbf{u}_1 + \mathbf{u}_2) = 0$ satisfy opposite strong
Euler--Lagrange forcing equations $-\mathrm{div}\,\sigma(\mathbf{u}_1) = -\mathbf{F}$ and
$-\mathrm{div}\,\sigma(\mathbf{u}_2) = \mathbf{F}$, then $\mathbf{u}_1 = -\mathbf{u}_2$. -/
theorem eq_neg_of_strong_euler_lagrange (A_M : Matrix (Fin 2) (Fin 2) ℝ) (hA : A_M.det ≠ 0)
    {lam mu : ℝ} (hbulk : 0 < lam + mu) (hshear : 0 < mu)
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁_C2 : ContDiff ℝ 2 u₁) (hu₂_C2 : ContDiff ℝ 2 u₂)
    (hu₁_per : IsLatticePeriodic A_M u₁) (hu₂_per : IsLatticePeriodic A_M u₂)
    (hmean : ∫ x in unitCell A_M, (u₁ x + u₂ x) = 0)
    (hsel₁ : ∀ x : Fin 2 → ℝ, ∀ i : Fin 2, -stressDiv2D lam mu u₁ x i = -F x i)
    (hsel₂ : ∀ x : Fin 2 → ℝ, ∀ i : Fin 2, -stressDiv2D lam mu u₂ x i = F x i) :
    u₁ = -u₂ := by
  have hu₁_C1 : ContDiff ℝ 1 u₁ := hu₁_C2.of_le (by norm_num)
  have hu₂_C1 : ContDiff ℝ 1 u₂ := hu₂_C2.of_le (by norm_num)
  let w : (Fin 2 → ℝ) → (Fin 2 → ℝ) := u₁ + u₂
  have hw_C1 : ContDiff ℝ 1 w := hu₁_C1.add hu₂_C1
  have hw_per : IsLatticePeriodic A_M w := fun x r hr ↦ by
    simp only [w, Pi.add_apply, hu₁_per x r hr, hu₂_per x r hr]
  have hibp₁ := integral_frobInner2D_elasticStress2D_linearStrain2D_eq_neg_stressDiv2D
    A_M hA lam mu hu₁_C2 hu₁_per hw_C1 hw_per
  have hibp₂ := integral_frobInner2D_elasticStress2D_linearStrain2D_eq_neg_stressDiv2D
    A_M hA lam mu hu₂_C2 hu₂_per hw_C1 hw_per
  have hi_s : ∀ {v : (Fin 2 → ℝ) → (Fin 2 → ℝ)}, ContDiff ℝ 2 v →
      IntegrableOn (fun x ↦ ∑ i : Fin 2, stressDiv2D lam mu v x i * w x i) (unitCell A_M) := by
    intro v hv
    have hv2 : ContDiff ℝ ((0 : ℕ∞) + 1 + 1) v := by convert hv using 1; norm_num
    have ht : ∀ i : Fin 2, Continuous fun x ↦ stressDiv2D lam mu v x i * w x i := fun i ↦
      (contDiff_stressDiv2D_entry (n := 0) lam mu hv2 i).continuous.mul
        ((continuous_apply i).comp hw_C1.continuous)
    refine integrableOn_unitCell_of_continuous A_M ?_
    simp_rw [Fin.sum_univ_two]
    exact (ht 0).add (ht 1)
  have hi_s₁ := hi_s hu₁_C2
  have hi_s₂ := hi_s hu₂_C2
  have hsum_s :
      (∫ x in unitCell A_M, ∑ i : Fin 2, stressDiv2D lam mu u₁ x i * w x i) +
        (∫ x in unitCell A_M, ∑ i : Fin 2, stressDiv2D lam mu u₂ x i * w x i) = 0 := by
    rw [← integral_add hi_s₁ hi_s₂]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 := hsel₁ x i
    have h2 := hsel₂ x i
    linear_combination -(w x i) * h1 - (w x i) * h2
  have hi_e : ∀ {v : (Fin 2 → ℝ) → (Fin 2 → ℝ)}, ContDiff ℝ 2 v →
      IntegrableOn (fun x ↦ frobInner2D (elasticStress2D lam mu v x) (linearStrain2D w x))
        (unitCell A_M) := by
    intro v hv
    have hv2 : ContDiff ℝ ((1 : ℕ∞) + 1) v := by convert hv using 1; norm_num
    have hcont : ∀ i j : Fin 2, Continuous fun x ↦ elasticStress2D lam mu v x i j := fun i j ↦
      (contDiff_elasticStress2D_entry (n := 1) lam mu hv2 i j).continuous
    have hw0 : ContDiff ℝ ((0 : ℕ∞) + 1) w := by convert hw_C1 using 1; norm_num
    have hls : ∀ i j : Fin 2, Continuous fun x ↦ linearStrain2D w x i j := fun i j ↦ by
      have heq : (fun x ↦ linearStrain2D w x i j) =
          fun x ↦ (1 / 2 : ℝ) * (jacobianMatrix2D w x i j + jacobianMatrix2D w x j i) := by
        ext x; simp [linearStrain2D_def, symmStrainMat_apply]
      rw [heq]
      exact continuous_const.mul
        ((contDiff_jacobianMatrix2D_entry hw0 i j).continuous.add
          (contDiff_jacobianMatrix2D_entry hw0 j i).continuous)
    refine integrableOn_unitCell_of_continuous A_M ?_
    simp_rw [frobInner2D_explicit]
    exact ((((hcont 0 0).mul (hls 0 0)).add ((hcont 0 1).mul (hls 0 1))).add
      ((hcont 1 0).mul (hls 1 0))).add ((hcont 1 1).mul (hls 1 1))
  have hwel_sum :
      (∫ x in unitCell A_M,
        (frobInner2D (elasticStress2D lam mu u₁ x) (linearStrain2D (u₁ + u₂) x) +
          frobInner2D (elasticStress2D lam mu u₂ x) (linearStrain2D (u₁ + u₂) x))) = 0 := by
    rw [integral_add (hi_e hu₁_C2) (hi_e hu₂_C2)]
    change (∫ x in unitCell A_M, frobInner2D (elasticStress2D lam mu u₁ x) (linearStrain2D w x)) +
      (∫ x in unitCell A_M, frobInner2D (elasticStress2D lam mu u₂ x) (linearStrain2D w x)) = 0
    rw [hibp₁, hibp₂]
    linarith
  exact eq_neg_of_weak_euler_lagrange_sum_periodic A_M hA hbulk hshear
    hu₁_C1 hu₂_C1 hu₁_per hu₂_per hmean hwel_sum

end Papers.arxiv_2211_12274

end

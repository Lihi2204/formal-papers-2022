module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loc H. Nguyen, Huong T. Vu, "Reconstructing
   a space-dependent source term via the quasi-reversibility method", arXiv:2210.09112,
   https://arxiv.org/abs/2210.09112, DOI: https://doi.org/10.1090/conm/784/15755. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_09112.QuasiReversibility

import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Non-Degenerate Joint-Hypothesis Witness for Theorem 4.1

Instantiates `Papers.arxiv_2210_09112.theorem_main_quasiReversibility` on
the bounded 2D open unit ball $\Omega = B_1(0) \subset \mathbb{R}^2$ with the 2D incident plane wave
$u_0(x, \theta) = e^{i (3\pi) x \cdot \xi(\theta)}$ on $[0, 2\pi]$, homogeneous background
$c_0 \equiv 1$, Galerkin truncation $N = 2$, regularization $\epsilon = 10^{-1}$, nonzero true
solution $W^* \ne 0$, nonzero error $\mathcal{E} \ne 0$, nonzero boundary extension
$W_{\mathrm{bg}} \ne 0$, and strictly positive noise level $\delta = \|\mathcal{E}\| > 0$.

## Main declarations

* `Papers.arxiv_2210_09112.quasiReversibility_nonvacuity_witness`: unconditional non-degenerate
  joint-hypothesis witness for `theorem_main_quasiReversibility`.

## Source correspondence

Corresponds to `LocNguyenR1.tex` (Section 4, Theorem 4.1
, lines 657--665, instantiated on the 2D plane-wave parameters of Section 5,
lines 680--694).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Laplacian Matrix NNReal Topology

namespace Papers.arxiv_2210_09112

section Witness

private lemma witness_galerkinZeroOrderMatrix_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    galerkinZeroOrderMatrix 0 (2 * Real.pi) (3 * Real.pi) (fun _ ↦ 1)
      (incidentPlaneWave 2 (3 * Real.pi)) 2 x = 0 := by
  ext m n
  rw [galerkinZeroOrderMatrix_apply, Matrix.zero_apply, galerkinZeroOrderCoeff_apply]
  have hcoeff : ∀ t : ℝ,
      complexLaplacian (fun y ↦ incidentPlaneWave 2 (3 * Real.pi) y t) x /
        incidentPlaneWave 2 (3 * Real.pi) x t +
        ((3 * Real.pi : ℝ) : ℂ) ^ 2 * ((1 : ℝ) : ℂ) = 0 := by
    intro t
    have hh := helmholtz_incidentPlaneWave (by norm_num : 2 ≤ 2) (3 * Real.pi) x t
    have hne := incidentPlaneWave_ne_zero 2 (3 * Real.pi) x t
    have hlap : complexLaplacian (fun y ↦ incidentPlaneWave 2 (3 * Real.pi) y t) x =
        -(((3 * Real.pi : ℝ) : ℂ) ^ 2) * incidentPlaneWave 2 (3 * Real.pi) x t := by
      linear_combination hh
    rw [hlap]
    field_simp [hne]
    push_cast
    ring
  simp_rw [hcoeff]
  simp

private lemma witness_galerkinFirstOrderMatrix_eq_zero_pt
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    galerkinFirstOrderMatrix 0 (2 * Real.pi) (incidentPlaneWave 2 (3 * Real.pi)) 2 x i =
      galerkinFirstOrderMatrix 0 (2 * Real.pi) (incidentPlaneWave 2 (3 * Real.pi)) 2 0 i := by
  ext m n
  rw [galerkinFirstOrderMatrix_apply, galerkinFirstOrderMatrix_apply,
    galerkinFirstOrderCoeff_apply, galerkinFirstOrderCoeff_apply]
  have hratio : ∀ (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      complexGradient (fun z ↦ incidentPlaneWave 2 (3 * Real.pi) z t) y i /
        incidentPlaneWave 2 (3 * Real.pi) y t =
      Complex.I * ((3 * Real.pi : ℝ) : ℂ) * (incidentDirection 2 t i : ℂ) := by
    intro y t
    rw [complexGradient_incidentPlaneWave_apply]
    have hne := incidentPlaneWave_ne_zero 2 (3 * Real.pi) y t
    field_simp [hne]
  simp_rw [hratio]

private lemma witness_constMode_weakLaplacian_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    wkpWeakLaplacian (TauCeti.PDE.Biharmonic.constMode hb) = 0 := by
  apply Lp.ext
  have h1 := wkpWeakLaplacian_apply_ae (TauCeti.PDE.Biharmonic.constMode hb)
  have h2 : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (TauCeti.Wkp.iteratedGradient 1 (TauCeti.PDE.Biharmonic.constMode hb) x)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) := by
    rw [TauCeti.PDE.Biharmonic.constMode_def]
    exact TauCeti.PDE.Biharmonic.trace_iteratedGradient_ofContDiff_ae_laplacian hb contDiff_const
  filter_upwards [h1, h2, Lp.coeFn_zero ℝ 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hx1 hx2 hx0
  rw [hx1, hx2, hx0, InnerProductSpace.laplacian_const]

private lemma witness_constMode_partialDeriv_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (i : Fin 2) :
    w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (TauCeti.PDE.Biharmonic.constMode hb)) = 0 := by
  have heq : TauCeti.Wkp.firstOrderL 1 (TauCeti.PDE.Biharmonic.constMode hb) =
      TauCeti.PDE.constW1p hb.measure_lt_top 1 := by
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    have h1 : (W1p.value (TauCeti.Wkp.firstOrderL 1 (TauCeti.PDE.Biharmonic.constMode hb)) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (1 : ℝ) := by
      rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.value_firstOrder,
        TauCeti.PDE.Biharmonic.constMode_def]
      exact TauCeti.PDE.Biharmonic.value_ofContDiff_ae hb contDiff_const
    filter_upwards [h1, TauCeti.PDE.value_constW1p_ae hb.measure_lt_top 1] with x hx1 hx2
    rw [hx1, hx2]
  rw [heq]
  exact TauCeti.PDE.w1pPartialDerivL_constW1p hb.measure_lt_top i 1

/-- Concrete non-degenerate joint-hypothesis witness on the bounded 2D open unit ball (`d = 2`,
`N = 2`, `[a, b] = [0, 2π]`, `k = 3π`, `c₀ ≡ 1`, `u₀ = incidentPlaneWave 2 (3π)`): all hypotheses
of `theorem_main_quasiReversibility` are jointly satisfied on a real 2D incident plane wave with
nonzero true solution `W_star ≠ 0`, nonzero error `E_err ≠ 0`, nonzero boundary extension
`W_bg ≠ 0`, strictly positive noise level `δ > 0`, and regularization parameter `eps = 10⁻¹`. -/
theorem quasiReversibility_nonvacuity_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
    let u₁ : H2Hilbert Ω := TauCeti.PDE.Biharmonic.H2Hilbert.ofWkp
      (TauCeti.PDE.Biharmonic.constMode hb)
    let W_star : ComplexH2Vec Ω 2 :=
      WithLp.toLp 2 fun m : Fin 2 ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if m = 0 ∧ j = 0 then u₁ else 0
    let E_err : ComplexH2Vec Ω 2 := W_star
    let W_bg : ComplexH2Vec Ω 2 := W_star + E_err
    let δ : ℝ := ‖E_err‖
    let term : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i m n ↦
      ‖((klibanovDerivMatrixComplex 0 (2 * Real.pi) 2)⁻¹ *
        galerkinFirstOrderMatrix 0 (2 * Real.pi) (incidentPlaneWave 2 (3 * Real.pi)) 2 0 i) m n‖
    let M_B : ℝ := ∑ i : Fin 2, ∑ m : Fin 2, ∑ n : Fin 2, term i m n
    let L := galerkinWeakEllipticOpL Ω 0 (2 * Real.pi) (3 * Real.pi) (fun _ ↦ 1)
      (incidentPlaneWave 2 (3 * Real.pi)) 2
      (fun _ _ ↦ by
        simp_rw [witness_galerkinZeroOrderMatrix_eq_zero, Matrix.mul_zero, Matrix.zero_apply]
        exact aestronglyMeasurable_const)
      le_rfl
      (ae_of_all _ fun x m n ↦ by
        simp [witness_galerkinZeroOrderMatrix_eq_zero])
      (fun i m n ↦ by
        simp_rw [witness_galerkinFirstOrderMatrix_eq_zero_pt _ i]
        exact aestronglyMeasurable_const)
      (show 0 ≤ M_B from
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (ae_of_all _ fun x i m n ↦ by
        rw [witness_galerkinFirstOrderMatrix_eq_zero_pt x i]
        change term i m n ≤ M_B
        have h3 : term i m n ≤ ∑ n' : Fin 2, term i m n' :=
          Finset.single_le_sum (f := fun n' : Fin 2 ↦ term i m n')
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ n)
        have h2 : (∑ n' : Fin 2, term i m n') ≤ ∑ m' : Fin 2, ∑ n' : Fin 2, term i m' n' :=
          Finset.single_le_sum (f := fun m' : Fin 2 ↦ ∑ n' : Fin 2, term i m' n')
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ m)
        have h1 : (∑ m' : Fin 2, ∑ n' : Fin 2, term i m' n') ≤ M_B :=
          Finset.single_le_sum
            (f := fun i' : Fin 2 ↦ ∑ m' : Fin 2, ∑ n' : Fin 2, term i' m' n')
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ i)
        exact h3.trans (h2.trans h1))
    W_star ≠ 0 ∧ E_err ≠ 0 ∧ W_bg ≠ 0 ∧ 0 < δ ∧
      W_star + E_err ∈ admissibleSet Ω 2 W_bg ∧
      ‖E_err‖ ≤ δ ∧
      L W_star = 0 ∧
      ∃ C > 0,
        ‖complexH2VecLowerOrder1 Ω 2
          (quasiReversibilityMinimizer L (by norm_num : (0 : ℝ) < 10⁻¹) W_bg - W_star)‖ ^ 2 ≤
          C * (δ ^ 2 + 10⁻¹ * ‖W_star‖ ^ 2) := by
  intro Ω hb u₁ W_star E_err W_bg δ term M_B L
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have hcm0 : TauCeti.PDE.Biharmonic.constMode hb = 0 := by
      have := congrArg TauCeti.PDE.Biharmonic.H2Hilbert.toWkp h0
      simpa [u₁] using this
    exact TauCeti.PDE.Biharmonic.constMode_ne_zero (Metric.nonempty_ball.mpr zero_lt_one) hb hcm0
  have hW_ne : W_star ≠ 0 := by
    intro h0
    have h00 := congrArg (fun V : ComplexH2Vec Ω 2 ↦ V 0 0) h0
    exact hu₁_ne (by simpa [W_star] using h00)
  have hE_ne : E_err ≠ 0 := hW_ne
  have hδ_pos : 0 < δ := norm_pos_iff.mpr hE_ne
  have hWbg_eq : W_bg = (2 : ℝ) • W_star := by
    dsimp only [W_bg, E_err]
    rw [two_smul]
  have hWbg_ne : W_bg ≠ 0 := by
    rw [hWbg_eq]
    exact smul_ne_zero (by norm_num) hW_ne
  have hLW : L W_star = 0 := by
    dsimp only [L]
    rw [galerkinWeakEllipticOpL_def]
    refine weakEllipticSystemOpL_eq_zero_of_weakDerivs_eq_zero Ω 2 _ _ _ le_rfl _ _ _ _
      (ae_of_all _ fun x m n ↦ by simp [witness_galerkinZeroOrderMatrix_eq_zero]) W_star
      (fun m j ↦ ?_) (fun i n k ↦ ?_)
    · by_cases hmj : m = 0 ∧ j = 0
      · simp [W_star, hmj, u₁, witness_constMode_weakLaplacian_eq_zero hb]
      · simp [W_star, hmj, TauCeti.PDE.Biharmonic.H2Hilbert.toWkp_zero, wkpWeakLaplacian_zero]
    · by_cases hnk : n = 0 ∧ k = 0
      · simp [W_star, hnk, u₁, witness_constMode_partialDeriv_eq_zero hb i]
      · simp [W_star, hnk, TauCeti.PDE.Biharmonic.H2Hilbert.toWkp_zero]
  obtain ⟨_, C, hC, hbound⟩ := theorem_main_quasiReversibility (by norm_num : 0 < 2) Ω hb
    0 (2 * Real.pi) (3 * Real.pi) (fun _ ↦ 1) (incidentPlaneWave 2 (3 * Real.pi)) 2
    (fun _ _ ↦ by
      simp_rw [witness_galerkinZeroOrderMatrix_eq_zero, Matrix.mul_zero, Matrix.zero_apply]
      exact aestronglyMeasurable_const)
    le_rfl
    (ae_of_all _ fun x m n ↦ by
      simp [witness_galerkinZeroOrderMatrix_eq_zero])
    (fun i m n ↦ by
      simp_rw [witness_galerkinFirstOrderMatrix_eq_zero_pt _ i]
      exact aestronglyMeasurable_const)
    (show 0 ≤ M_B from
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (ae_of_all _ fun x i m n ↦ by
      rw [witness_galerkinFirstOrderMatrix_eq_zero_pt x i]
      change term i m n ≤ M_B
      have h3 : term i m n ≤ ∑ n' : Fin 2, term i m n' :=
        Finset.single_le_sum (f := fun n' : Fin 2 ↦ term i m n')
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ n)
      have h2 : (∑ n' : Fin 2, term i m n') ≤ ∑ m' : Fin 2, ∑ n' : Fin 2, term i m' n' :=
        Finset.single_le_sum (f := fun m' : Fin 2 ↦ ∑ n' : Fin 2, term i m' n')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ m)
      have h1 : (∑ m' : Fin 2, ∑ n' : Fin 2, term i m' n') ≤ M_B :=
        Finset.single_le_sum
          (f := fun i' : Fin 2 ↦ ∑ m' : Fin 2, ∑ n' : Fin 2, term i' m' n')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i)
      exact h3.trans (h2.trans h1))
  exact ⟨hW_ne, hE_ne, hWbg_ne, hδ_pos, self_mem_admissibleSet Ω 2 W_bg, le_rfl, hLW,
    C, hC, hbound W_bg W_star E_err hδ_pos.le (by norm_num : (0 : ℝ) < 10⁻¹) hLW
      (self_mem_admissibleSet Ω 2 W_bg) le_rfl⟩

end Witness

end Papers.arxiv_2210_09112

end

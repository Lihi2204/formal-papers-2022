module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bailleul, H. Eulry, T. Robert,
   "Variational methods for some singular stochastic elliptic PDEs", arXiv:2202.09628v1,
   https://arxiv.org/abs/2202.09628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2202_09628.KatoClass

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Data.Set.Card
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

/-!
# Spectral Decomposition of $-H + a$ and Positive Spectral Gap (`arXiv:2202.09628v1`)

Formalization of Section 2.2's spectral diagonalization results for the Schrödinger Anderson
operator $-H + a = -H_c + (a - c)$: Theorem 2,
the nondecreasing eigenvalue sequence `\eqref{EqDefnIndexm}`, the complementary spectral subspaces
$\mathscr{E}_{\le k}$ and $\mathscr{E}_{> k}$, and Lemma 6, together
with Remark 1 (validity for general Kato-class potentials $a$), from
I. Bailleul, H. Eulry, and T. Robert, *Variational methods for some singular stochastic elliptic
PDEs* (`arXiv:2202.09628v1`).

## Main declarations

- `Papers.arxiv_2202_09628.thm_spectral_decomposition_general`: index-polymorphic spectral
  diagonalization of $-H_c + a$ for any Kato-class potential $a$ on a closed Riemannian manifold
  with atomless volume.
- `Papers.arxiv_2202_09628.SpectralDecomposition`: bundled `ℕ`-indexed spectral decomposition of
  $-H_c + a$ with orthonormal $L^2(\mathcal{S})$ eigenbasis $(e_i)_{i \ge 0}$, energy-space lifts
  dense in $\mathscr{E}$, and nondecreasing eigenvalues $\mu_i \to +\infty$.
- `Papers.arxiv_2202_09628.SpectralDecomposition.numNonpos`,
  `Papers.arxiv_2202_09628.SpectralDecomposition.lowSubspace`,
  `Papers.arxiv_2202_09628.SpectralDecomposition.highSubspace`,
  `Papers.arxiv_2202_09628.SpectralDecomposition.subspaceLE`,
  `Papers.arxiv_2202_09628.SpectralDecomposition.subspaceGT`: nonpositive eigenvalue count and
  complementary spectral subspaces $\mathscr{E}_{\le k}$ and $\mathscr{E}_{> k}$ with
  $L^2$-orthogonality, quadratic-form splitting, and Rayleigh bounds.
- `Papers.arxiv_2202_09628.SpectralDecomposition.posSpectralGap`,
  `Papers.arxiv_2202_09628.SpectralDecomposition.posSpectralGap_pos`,
  `Papers.arxiv_2202_09628.lemma_pos_spectral_gap`: Lemma 6,
  strict positivity of $\delta = \inf_{v \in \mathscr{E}_{>m}, \|v\|_{\mathscr{E}}=1}
  (\|v\|_{\mathscr{E}}^2 + \int_{\mathcal{S}} a v^2)$ and the induced coercivity bound on
  $\mathscr{E}_{>m}$.
- `Papers.arxiv_2202_09628.nonempty_spectralDecomposition_of_kato`,
  `Papers.arxiv_2202_09628.nonempty_spectralDecomposition_of_memLp`,
  `Papers.arxiv_2202_09628.nonempty_spectralDecomposition_unshifted_of_memLp`,
  `thm_spectral_decomposition`: Theorem 2 for Kato-class and $L^p(\mathcal{S})$
  ($p > 1$) potentials on closed Riemannian surfaces.

## Source correspondence

- `main.tex` (`arXiv:2202.09628v1`), Section 2.2:
  - Theorem 2 (, lines 594–603):
    `thm_spectral_decomposition_general`, `nonempty_spectralDecomposition_of_memLp`,
    `nonempty_spectralDecomposition_unshifted_of_memLp`, `thm_spectral_decomposition`.
  - Eigenvalue ordering `\eqref{EqDefnIndexm}` and subspaces $\mathscr{E}_{\le k},
    \mathscr{E}_{> k}$ (lines 747–755): `SpectralDecomposition`, `SpectralDecomposition.numNonpos`,
    `SpectralDecomposition.lowSubspace`, `SpectralDecomposition.highSubspace`,
    `SpectralDecomposition.subspaceLE`, `SpectralDecomposition.subspaceGT`.
  - Lemma 6 (, lines 760–776) and Remark 1 (lines 780–782):
    `SpectralDecomposition.posSpectralGap`, `SpectralDecomposition.posSpectralGap_pos`,
    `SpectralDecomposition.posSpectralGap_mul_norm_sq_le`, `lemma_pos_spectral_gap`.
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2202_09628

section BilinearForms

universe uE uH uS uOp

variable {ME : Type uE} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type uH} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type uS} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

private theorem integrable_potential_mul_of_bound (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S))
    (hint : ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S))
    (u v : op.Energy) :
    Integrable (fun x ↦ a x * op.toL2 u x * op.toL2 v x) (TauCeti.riemannianVolume I S) := by
  have hdom : Integrable
      (fun x ↦ (1 / 2 : ℝ) * (|a x| * (op.toL2 u x) ^ 2) +
        (1 / 2 : ℝ) * (|a x| * (op.toL2 v x) ^ 2)) (TauCeti.riemannianVolume I S) :=
    ((hint u).const_mul (1 / 2)).add ((hint v).const_mul (1 / 2))
  refine hdom.mono' ((ha_meas.mul (Lp.aestronglyMeasurable (op.toL2 u))).mul
    (Lp.aestronglyMeasurable (op.toL2 v))) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have habs : |op.toL2 u x| * |op.toL2 v x| ≤
      (1 / 2 : ℝ) * (op.toL2 u x) ^ 2 + (1 / 2 : ℝ) * (op.toL2 v x) ^ 2 := by
    have hu : |op.toL2 u x| ^ 2 = (op.toL2 u x) ^ 2 := sq_abs _
    have hv : |op.toL2 v x| ^ 2 = (op.toL2 v x) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|op.toL2 u x| - |op.toL2 v x|)]
  have := mul_le_mul_of_nonneg_left habs (abs_nonneg (a x))
  linarith

private theorem abs_integral_potential_mul_le (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S))
    {m : ℝ} (hm : 0 < m)
    (hint : ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S))
    (hbound : ∀ u : op.Energy,
      ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2)
    (u v : op.Energy) :
    |∫ x, a x * op.toL2 u x * op.toL2 v x ∂(TauCeti.riemannianVolume I S)| ≤
      (1 / 2 + m * ‖op.toL2‖ ^ 2) * ‖u‖ * ‖v‖ := by
  set μ := TauCeti.riemannianVolume I S
  set C₀ : ℝ := 1 / 2 + m * ‖op.toL2‖ ^ 2
  have hdiag : ∀ w : op.Energy, ∫ x, |a x| * (op.toL2 w x) ^ 2 ∂μ ≤ C₀ * ‖w‖ ^ 2 := by
    intro w
    have hnorm : ‖op.toL2 w‖ ^ 2 ≤ (‖op.toL2‖ * ‖w‖) ^ 2 := by gcongr; exact op.toL2.le_opNorm w
    calc ∫ x, |a x| * (op.toL2 w x) ^ 2 ∂μ
        ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 + m * ‖op.toL2 w‖ ^ 2 := hbound w
      _ ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 + m * (‖op.toL2‖ * ‖w‖) ^ 2 := by gcongr
      _ = C₀ * ‖w‖ ^ 2 := by ring
  by_cases hu : u = 0
  · subst hu
    have hz : (fun x ↦ a x * op.toL2 (0 : op.Energy) x * op.toL2 v x) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hx, Pi.zero_apply]; ring
    rw [integral_congr_ae hz, integral_zero, abs_zero, norm_zero, mul_zero, zero_mul]
  by_cases hv : v = 0
  · subst hv
    have hz : (fun x ↦ a x * op.toL2 u x * op.toL2 (0 : op.Energy) x) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hx, Pi.zero_apply]; ring
    rw [integral_congr_ae hz, integral_zero, abs_zero, norm_zero, mul_zero]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t : ℝ := ‖v‖ / ‖u‖
  have ht_pos : 0 < t := div_pos hv_pos hu_pos
  have hint_uv := integrable_potential_mul_of_bound op ha_meas hint u v
  have hdom : Integrable (fun x ↦ (t / 2) * (|a x| * (op.toL2 u x) ^ 2) +
      (1 / (2 * t)) * (|a x| * (op.toL2 v x) ^ 2)) μ :=
    ((hint u).const_mul (t / 2)).add ((hint v).const_mul (1 / (2 * t)))
  have hpt : ∀ x, |a x * op.toL2 u x * op.toL2 v x| ≤
      (t / 2) * (|a x| * (op.toL2 u x) ^ 2) + (1 / (2 * t)) * (|a x| * (op.toL2 v x) ^ 2) :=
    fun x ↦ by
      rw [abs_mul, abs_mul]
      have h1 : 2 * t * (|op.toL2 u x| * |op.toL2 v x|) ≤
          t ^ 2 * (op.toL2 u x) ^ 2 + (op.toL2 v x) ^ 2 := by
        have hu2 : |op.toL2 u x| ^ 2 = (op.toL2 u x) ^ 2 := sq_abs _
        have hv2 : |op.toL2 v x| ^ 2 = (op.toL2 v x) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (t * |op.toL2 u x| - |op.toL2 v x|)]
      have h2 : |op.toL2 u x| * |op.toL2 v x| ≤
          (t / 2) * (op.toL2 u x) ^ 2 + (1 / (2 * t)) * (op.toL2 v x) ^ 2 := by
        have h2t : 0 < 2 * t := by positivity
        refine le_of_mul_le_mul_left ?_ h2t
        calc 2 * t * (|op.toL2 u x| * |op.toL2 v x|)
            ≤ t ^ 2 * (op.toL2 u x) ^ 2 + (op.toL2 v x) ^ 2 := h1
          _ = 2 * t * ((t / 2) * (op.toL2 u x) ^ 2 + (1 / (2 * t)) * (op.toL2 v x) ^ 2) := by
              field_simp [ht_pos.ne']
      linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (a x))]
  calc |∫ x, a x * op.toL2 u x * op.toL2 v x ∂μ|
      ≤ ∫ x, |a x * op.toL2 u x * op.toL2 v x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ((t / 2) * (|a x| * (op.toL2 u x) ^ 2) +
          (1 / (2 * t)) * (|a x| * (op.toL2 v x) ^ 2)) ∂μ :=
        integral_mono hint_uv.abs hdom hpt
    _ = (t / 2) * (∫ x, |a x| * (op.toL2 u x) ^ 2 ∂μ) +
          (1 / (2 * t)) * (∫ x, |a x| * (op.toL2 v x) ^ 2 ∂μ) := by
        rw [integral_add ((hint u).const_mul _) ((hint v).const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (t / 2) * (C₀ * ‖u‖ ^ 2) + (1 / (2 * t)) * (C₀ * ‖v‖ ^ 2) := by
        gcongr; exacts [hdiag u, hdiag v]
    _ = C₀ * ‖u‖ * ‖v‖ := by dsimp only [t]; field_simp [hu_pos.ne', hv_pos.ne']; ring

private noncomputable def potentialBilinCLM (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S))
    {m : ℝ} (hm : 0 < m)
    (hint : ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S))
    (hbound : ∀ u : op.Energy,
      ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2) :
    op.Energy →L[ℝ] op.Energy →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ x, a x * op.toL2 u x * op.toL2 v x ∂(TauCeti.riemannianVolume I S)
          map_add' := fun v₁ v₂ ↦ by
            have h1 := integrable_potential_mul_of_bound op ha_meas hint u v₁
            have h2 := integrable_potential_mul_of_bound op ha_meas hint u v₂
            have hae : (fun x ↦ a x * op.toL2 u x * op.toL2 (v₁ + v₂) x)
                =ᵐ[TauCeti.riemannianVolume I S]
                (fun x ↦ a x * op.toL2 u x * op.toL2 v₁ x +
                  a x * op.toL2 u x * op.toL2 v₂ x) := by
              rw [map_add]
              filter_upwards [Lp.coeFn_add (op.toL2 v₁) (op.toL2 v₂)] with x hx
              simp only [hx, Pi.add_apply]; ring
            rw [integral_congr_ae hae, integral_add h1 h2]
          map_smul' := fun c v ↦ by
            have hae : (fun x ↦ a x * op.toL2 u x * op.toL2 (c • v) x)
                =ᵐ[TauCeti.riemannianVolume I S]
                (fun x ↦ c * (a x * op.toL2 u x * op.toL2 v x)) := by
              rw [map_smul]
              filter_upwards [Lp.coeFn_smul c (op.toL2 v)] with x hx
              simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
            rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have h1 := integrable_potential_mul_of_bound op ha_meas hint u₁ v
        have h2 := integrable_potential_mul_of_bound op ha_meas hint u₂ v
        have hae : (fun x ↦ a x * op.toL2 (u₁ + u₂) x * op.toL2 v x)
            =ᵐ[TauCeti.riemannianVolume I S]
            (fun x ↦ a x * op.toL2 u₁ x * op.toL2 v x +
              a x * op.toL2 u₂ x * op.toL2 v x) := by
          rw [map_add]
          filter_upwards [Lp.coeFn_add (op.toL2 u₁) (op.toL2 u₂)] with x hx
          simp only [hx, Pi.add_apply]; ring
        rw [integral_congr_ae hae, integral_add h1 h2]
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        have hae : (fun x ↦ a x * op.toL2 (c • u) x * op.toL2 v x)
            =ᵐ[TauCeti.riemannianVolume I S]
            (fun x ↦ c * (a x * op.toL2 u x * op.toL2 v x)) := by
          rw [map_smul]
          filter_upwards [Lp.coeFn_smul c (op.toL2 u)] with x hx
          simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
    (1 / 2 + m * ‖op.toL2‖ ^ 2)
    (fun u v ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
        abs_integral_potential_mul_le op ha_meas hm hint hbound u v)

private noncomputable def energyInnerCLM (op : EllipticHeatKernelOperator I S) :
    op.Energy →L[ℝ] op.Energy →L[ℝ] ℝ :=
  innerSL ℝ

private noncomputable def l2InnerCLM (op : EllipticHeatKernelOperator I S) :
    op.Energy →L[ℝ] op.Energy →L[ℝ] ℝ :=
  ((innerSL ℝ : Lp ℝ 2 (TauCeti.riemannianVolume I S) →L[ℝ]
      Lp ℝ 2 (TauCeti.riemannianVolume I S) →L[ℝ] ℝ).bilinearComp op.toL2 op.toL2)

private noncomputable def schrodingerBilinCLM (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S))
    {m : ℝ} (hm : 0 < m)
    (hint : ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S))
    (hbound : ∀ u : op.Energy,
      ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2) :
    op.Energy →L[ℝ] op.Energy →L[ℝ] ℝ :=
  energyInnerCLM op + potentialBilinCLM op ha_meas hm hint hbound

private theorem schrodingerBilinCLM_apply (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S))
    {m : ℝ} (hm : 0 < m)
    (hint : ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S))
    (hbound : ∀ u : op.Energy,
      ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2)
    (u v : op.Energy) :
    schrodingerBilinCLM op ha_meas hm hint hbound u v =
      ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x ∂(TauCeti.riemannianVolume I S) := by
  simp only [schrodingerBilinCLM, energyInnerCLM, potentialBilinCLM, add_apply,
    LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

private noncomputable def shiftedBilinCLM (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S))
    {m : ℝ} (hm : 0 < m)
    (hint : ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S))
    (hbound : ∀ u : op.Energy,
      ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2) :
    op.Energy →L[ℝ] op.Energy →L[ℝ] ℝ :=
  schrodingerBilinCLM op ha_meas hm hint hbound + (m + 1) • l2InnerCLM op

private theorem shiftedBilinCLM_apply (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S))
    {m : ℝ} (hm : 0 < m)
    (hint : ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S))
    (hbound : ∀ u : op.Energy,
      ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2)
    (u v : op.Energy) :
    shiftedBilinCLM op ha_meas hm hint hbound u v =
      ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x ∂(TauCeti.riemannianVolume I S) +
        (m + 1) * ⟪op.toL2 u, op.toL2 v⟫_ℝ := by
  simp only [shiftedBilinCLM, l2InnerCLM, add_apply, smul_apply, smul_eq_mul,
    schrodingerBilinCLM_apply, ContinuousLinearMap.bilinearComp_apply]
  rfl

private theorem shiftedBilinCLM_symm (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S))
    {m : ℝ} (hm : 0 < m)
    (hint : ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S))
    (hbound : ∀ u : op.Energy,
      ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2)
    (u v : op.Energy) :
    shiftedBilinCLM op ha_meas hm hint hbound u v =
      shiftedBilinCLM op ha_meas hm hint hbound v u := by
  rw [shiftedBilinCLM_apply, shiftedBilinCLM_apply, real_inner_comm u v,
    real_inner_comm (op.toL2 u) (op.toL2 v)]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

private theorem shiftedBilinCLM_isCoercive (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S))
    {m : ℝ} (hm : 0 < m)
    (hint : ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S))
    (hbound : ∀ u : op.Energy,
      ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2) :
    IsCoercive (shiftedBilinCLM op ha_meas hm hint hbound) := by
  refine ⟨1 / 2, by norm_num, fun u ↦ ?_⟩
  rw [shiftedBilinCLM_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hint_uu := integrable_potential_mul_of_bound op ha_meas hint u u
  have hneg : -(∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S)) ≤
      ∫ x, a x * op.toL2 u x * op.toL2 u x ∂(TauCeti.riemannianVolume I S) := by
    rw [← integral_neg]
    refine integral_mono (hint u).neg hint_uu fun x ↦ ?_
    have := mul_le_mul_of_nonneg_right (neg_abs_le (a x)) (sq_nonneg (op.toL2 u x))
    linarith [show a x * op.toL2 u x * op.toL2 u x = a x * (op.toL2 u x) ^ 2 by ring]
  have hb := hbound u
  nlinarith [sq ‖u‖]

end BilinearForms

/-! ### Monotone `ℕ`-enumeration of sets with finite sublevel sets -/

section MonotoneEnumeration

private theorem exists_equiv_nat_monotone_of_finite_sublevel
    {ι : Type*} [Countable ι] [Infinite ι] (f : ι → ℝ)
    (hfin : ∀ Λ : ℝ, {i : ι | f i ≤ Λ}.Finite) :
    ∃ σ : ℕ ≃ ι, Monotone (f ∘ σ) ∧ Tendsto (f ∘ σ) atTop atTop := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ι
  let key : ι → ℝ ×ₗ ℕ := fun i ↦ toLex (f i, g i)
  have hkey_inj : Function.Injective key := fun x y hxy ↦
    hg (congrArg Prod.snd (toLex.injective hxy))
  have hkey_le_fst : ∀ {x y : ι}, key x ≤ key y → f x ≤ f y := fun {x y} hxy ↦
    Prod.Lex.monotone_fst (key x) (key y) hxy
  let below : ι → Set ι := fun x ↦ {i : ι | key i < key x}
  have hbelow_fin : ∀ x : ι, (below x).Finite := fun x ↦
    (hfin (f x)).subset fun i hi ↦ hkey_le_fst hi.le
  let rank : ι → ℕ := fun x ↦ (below x).ncard
  have hrank_strict : ∀ {x y : ι}, key x < key y → rank x < rank y := fun {x y} hxy ↦ by
    refine Set.ncard_lt_ncard ?_ (hbelow_fin y)
    exact ⟨fun z hz ↦ lt_trans hz hxy, fun hsub ↦ lt_irrefl (key x) (hsub hxy)⟩
  have hrank_inj : Function.Injective rank := fun x y hxy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (hkey_inj h)) with hlt | hgt
    · exact (hrank_strict hlt).ne hxy
    · exact (hrank_strict hgt).ne' hxy
  have hrank_le : ∀ {x y : ι}, rank x ≤ rank y → key x ≤ key y := fun hxy ↦ by
    by_contra hnot
    exact not_lt_of_ge hxy (hrank_strict (lt_of_not_ge hnot))
  have hrank_surj : Function.Surjective rank := by
    intro n
    let T : Set ι := {x : ι | n ≤ rank x}
    have hT_ne : T.Nonempty := by
      by_contra hT_empty
      rw [Set.not_nonempty_iff_eq_empty] at hT_empty
      have hlt : ∀ x : ι, rank x < n := fun x ↦ by
        by_contra hge
        have hx : x ∈ T := not_lt.mp hge
        rw [hT_empty] at hx
        exact hx
      have himg_fin : (rank '' (Set.univ : Set ι)).Finite :=
        (Set.finite_Iio n).subset (by rintro _ ⟨x, _, rfl⟩; exact hlt x)
      exact Set.infinite_univ (himg_fin.of_finite_image hrank_inj.injOn)
    obtain ⟨x₀, hx₀⟩ := hT_ne
    let F : Set ι := T ∩ {i : ι | f i ≤ f x₀}
    have hF_fin : F.Finite := (hfin (f x₀)).subset Set.inter_subset_right
    have hF_ne : F.Nonempty := ⟨x₀, hx₀, show f x₀ ≤ f x₀ from le_rfl⟩
    obtain ⟨m, hmF, hm_min⟩ :=
      hF_fin.toFinset.exists_min_image key (by simpa [Set.Finite.mem_toFinset] using hF_ne)
    rw [Set.Finite.mem_toFinset] at hmF
    have hm_le_all : ∀ z ∈ T, key m ≤ key z := by
      intro z hz
      by_cases hfz : f z ≤ f x₀
      · exact hm_min z (hF_fin.mem_toFinset.mpr ⟨hz, hfz⟩)
      · exact le_of_lt (Prod.Lex.lt_iff.mpr
          (Or.inl (lt_of_le_of_lt hmF.2 (lt_of_not_ge hfz))))
    have hsub_Iio : rank '' below m ⊆ Set.Iio n := by
      rintro _ ⟨z, hz, rfl⟩
      change rank z < n
      by_contra hge
      have hzT : z ∈ T := not_lt.mp hge
      exact not_lt_of_ge (hm_le_all z hzT) hz
    have hcard_le : rank m ≤ n := by
      calc rank m = (below m).ncard := rfl
        _ = (rank '' below m).ncard := (Set.ncard_image_of_injective (below m) hrank_inj).symm
        _ ≤ (Set.Iio n).ncard := Set.ncard_le_ncard hsub_Iio (Set.finite_Iio n)
        _ = n := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_Iio, Nat.card_Iio]
    exact ⟨m, le_antisymm hcard_le hmF.1⟩
  let σ : ℕ ≃ ι := (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩).symm
  have hrank_σ : ∀ n : ℕ, rank (σ n) = n := fun n ↦
    Equiv.apply_symm_apply (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩) n
  refine ⟨σ, fun a b hab ↦ hkey_le_fst (hrank_le (by rw [hrank_σ, hrank_σ]; exact hab)),
    Filter.tendsto_atTop_atTop.mpr fun Λ ↦ ?_⟩
  obtain ⟨N, hN⟩ := ((hfin Λ).preimage σ.injective.injOn).bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra hlt
  have hleN : n ≤ N := hN (le_of_lt (lt_of_not_ge hlt))
  omega

end MonotoneEnumeration

/-! ### Index-polymorphic spectral decomposition (Theorem 2, general Kato potential) -/

section GeneralSpectralDecomposition

universe uE uH uS uOp

variable {ME : Type uE} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type uH} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type uS} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

private theorem spectral_decomposition_of_form_bound (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S))
    {m : ℝ} (hm : 0 < m)
    (hint : ∀ u : op.Energy,
      Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S))
    (hbound : ∀ u : op.Energy,
      ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + m * ‖op.toL2 u‖ ^ 2) :
    ∃ (ι : Set (Lp ℝ 2 (TauCeti.riemannianVolume I S)))
      (b : HilbertBasis ι ℝ (Lp ℝ 2 (TauCeti.riemannianVolume I S)))
      (f : ι → op.Energy) (ev : ι → ℝ),
      Countable ι ∧
      (∀ i : ι, op.toL2 (f i) = b i) ∧
      (Submodule.span ℝ (Set.range f)).topologicalClosure = ⊤ ∧
      (∀ Λ : ℝ, {i : ι | ev i ≤ Λ}.Finite) ∧
      (∀ (i : ι) (w : op.Energy),
        ⟪f i, w⟫_ℝ + ∫ x, a x * op.toL2 (f i) x * op.toL2 w x ∂(TauCeti.riemannianVolume I S) =
          ev i * ⟪b i, op.toL2 w⟫_ℝ) := by
  let BM := shiftedBilinCLM op ha_meas hm hint hbound
  have hBM_symm : ∀ u v : op.Energy, BM u v = BM v u :=
    shiftedBilinCLM_symm op ha_meas hm hint hbound
  have hBM_coercive : IsCoercive BM :=
    shiftedBilinCLM_isCoercive op ha_meas hm hint hbound
  obtain ⟨ι, b, kappa, f, hb, hkappa_pos, _, hJf, heq, _⟩ :=
    hBM_coercive.exists_hilbertBasis_forall_apply_eq_smul_inner
      op.toL2_compact op.toL2_denseRange hBM_symm
  have htoL2_f : ∀ i : ι, op.toL2 (f i) = b i := fun i ↦ by rw [hb]; exact hJf i
  let ev : ι → ℝ := fun i ↦ kappa i - (m + 1)
  have hbilin : ∀ (i : ι) (w : op.Energy),
      ⟪f i, w⟫_ℝ + ∫ x, a x * op.toL2 (f i) x * op.toL2 w x ∂(TauCeti.riemannianVolume I S) =
        ev i * ⟪b i, op.toL2 w⟫_ℝ := fun i w ↦ by
    have h := heq i w
    change shiftedBilinCLM op ha_meas hm hint hbound (f i) w =
      kappa i * ⟪op.toL2 (f i), op.toL2 w⟫_ℝ at h
    rw [shiftedBilinCLM_apply] at h
    rw [htoL2_f i] at h ⊢
    dsimp only [ev]
    linarith
  have hdense : (Submodule.span ℝ (Set.range f)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    refine le_antisymm (fun F hF ↦ ?_) bot_le
    rw [Submodule.mem_bot]
    let z : op.Energy := hBM_coercive.solutionOfInner F
    have horth_b : ∀ i : ι, ⟪b i, op.toL2 z⟫_ℝ = 0 := fun i ↦ by
      have hFz : BM z (f i) = 0 := by
        rw [hBM_coercive.apply_solutionOfInner_eq_inner]
        exact (Submodule.mem_orthogonal' _ F).mp hF (f i) (Submodule.subset_span ⟨i, rfl⟩)
      have hfi_z : BM (f i) z = 0 := by rw [hBM_symm, hFz]
      have hki := heq i z
      rw [hfi_z, htoL2_f i] at hki
      exact (mul_eq_zero.mp hki.symm).resolve_left (hkappa_pos i).ne'
    have hzL2 : op.toL2 z = 0 := by
      apply b.repr.injective
      ext i
      rw [b.repr_apply_apply, horth_b i, map_zero, lp.coeFn_zero, Pi.zero_apply]
    have hz : z = 0 := op.toL2_injective (by rw [hzL2, map_zero])
    calc F = hBM_coercive.continuousLinearEquivOfBilin z :=
          (hBM_coercive.continuousLinearEquivOfBilin_solutionOfInner F).symm
      _ = 0 := by rw [hz, map_zero]
  have hfin_kappa : ∀ Λ : ℝ, {i : ι | kappa i ≤ Λ}.Finite := fun Λ ↦ by
    by_contra hinf
    have hA_inf : Set.Infinite {i : ι | kappa i ≤ Λ} := hinf
    let S_op := hBM_coercive.formSolutionOperator op.toL2
    have hS_comp : IsCompactOperator S_op :=
      hBM_coercive.isCompactOperator_formSolutionOperator op.toL2_compact
    have hS_apply : ∀ i : ι, S_op (kappa i • b i) = b i := fun i ↦ by
      have hmap : f i = hBM_coercive.formSolutionMap op.toL2 (kappa i • b i) :=
        hBM_coercive.eq_formSolutionMap op.toL2 fun v ↦ by
          rw [heq i v, htoL2_f i, real_inner_smul_left]
      rw [IsCoercive.formSolutionOperator_apply, ← hmap, htoL2_f i]
    have hK : IsCompact
        (closure (S_op '' closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) Λ)) :=
      hS_comp.isCompact_closure_image_closedBall Λ
    have _ : Infinite {i : ι | kappa i ≤ Λ} := hA_inf.to_subtype
    let φ : ℕ ↪ {i : ι | kappa i ≤ Λ} := Infinite.natEmbedding _
    have hmemK : ∀ n : ℕ, b (φ n).1 ∈
        closure (S_op '' closedBall (0 : Lp ℝ 2 (TauCeti.riemannianVolume I S)) Λ) := fun n ↦ by
      refine subset_closure ⟨kappa (φ n).1 • b (φ n).1, ?_, hS_apply (φ n).1⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hkappa_pos (φ n).1).le,
        b.orthonormal.1 (φ n).1, mul_one]
      exact (φ n).2
    obtain ⟨y, _, ψ, hψ_mono, hψ_lim⟩ := hK.isSeqCompact hmemK
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hψ_lim.cauchySeq 1 zero_lt_one
    have hlt1 : dist (b (φ (ψ N)).1) (b (φ (ψ (N + 1))).1) < 1 :=
      hN N le_rfl (N + 1) (Nat.le_succ N)
    have hne : (φ (ψ N)).1 ≠ (φ (ψ (N + 1))).1 := fun heq_i ↦
      (hψ_mono (Nat.lt_succ_self N)).ne (φ.injective (Subtype.ext heq_i))
    have hdist_sq : dist (b (φ (ψ N)).1) (b (φ (ψ (N + 1))).1) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.1, b.orthonormal.1,
        b.orthonormal.2 hne]
      norm_num
    have hdist_nn : 0 ≤ dist (b (φ (ψ N)).1) (b (φ (ψ (N + 1))).1) := dist_nonneg
    nlinarith
  have hfin_ev : ∀ Λ : ℝ, {i : ι | ev i ≤ Λ}.Finite := fun Λ ↦ by
    have heq_set : {i : ι | ev i ≤ Λ} = {i : ι | kappa i ≤ Λ + (m + 1)} := by
      ext i
      change kappa i - (m + 1) ≤ Λ ↔ kappa i ≤ Λ + (m + 1)
      constructor <;> intro h <;> linarith
    rw [heq_set]
    exact hfin_kappa (Λ + (m + 1))
  have hcount : Countable ι := by
    rw [← Set.countable_univ_iff]
    have huniv : (Set.univ : Set ι) = ⋃ n : ℕ, {i : ι | kappa i ≤ (n : ℝ)} := by
      ext i
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      exact exists_nat_ge (kappa i)
    rw [huniv]
    exact Set.countable_iUnion fun n ↦ (hfin_kappa n).countable
  exact ⟨ι, b, f, ev, hcount, htoL2_f, hdense, hfin_ev, hbilin⟩

/-- **Theorem 2 (general Kato-class, index-polymorphic form)**: for any Kato-class potential $a$ on
a closed Riemannian manifold with atomless volume, the operator $-H_c + a$ admits a countable
orthonormal eigenbasis of $L^2(\mathcal{S})$ lifted into $\mathscr{E}$ whose span is dense in
$\mathscr{E}$, with finite multiplicity below every spectral threshold. -/
theorem thm_spectral_decomposition_general [NullSingletonClass (TauCeti.riemannianVolume I S)]
    (op : EllipticHeatKernelOperator I S) {a : S → ℝ} (ha : IsKatoClass I a) :
    ∃ (ι : Set (Lp ℝ 2 (TauCeti.riemannianVolume I S)))
      (b : HilbertBasis ι ℝ (Lp ℝ 2 (TauCeti.riemannianVolume I S)))
      (f : ι → op.Energy) (ev : ι → ℝ),
      Countable ι ∧
      (∀ i : ι, op.toL2 (f i) = b i) ∧
      (Submodule.span ℝ (Set.range f)).topologicalClosure = ⊤ ∧
      (∀ Λ : ℝ, {i : ι | ev i ≤ Λ}.Finite) ∧
      (∀ (i : ι) (w : op.Energy),
        ⟪f i, w⟫_ℝ + ∫ x, a x * op.toL2 (f i) x * op.toL2 w x ∂(TauCeti.riemannianVolume I S) =
          ev i * ⟪b i, op.toL2 w⟫_ℝ) := by
  obtain ⟨m, hm, hbound⟩ := kato_form_bound op ha (by norm_num : (0 : ℝ) < 1 / 2)
  have ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S) :=
    ((isKatoClass_iff I a).mp ha).1
  exact spectral_decomposition_of_form_bound op ha_meas hm
    (fun u ↦ (hbound u).1) (fun u ↦ (hbound u).2)

end GeneralSpectralDecomposition

/-! ### `ℕ`-indexed spectral decomposition, spectral subspaces, and Lemma 6 -/

section SpectralDecompositionStruct

universe uE uH uS uOp

variable {ME : Type uE} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type uH} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type uS} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- An `ℕ`-indexed spectral decomposition of the quadratic form $-H_c + a$ on $\mathscr{E}$:
an orthonormal basis $(e_i)_{i \ge 0}$ of $L^2(\mathcal{S})$ lifted into $\mathscr{E}$ with
dense span in $\mathscr{E}$, nondecreasing eigenvalues $\mu_0 \le \mu_1 \le \cdots \to +\infty$,
and the relative form bound making the associated bilinear form continuous on $\mathscr{E}$. -/
structure SpectralDecomposition (op : EllipticHeatKernelOperator I S) (a : S → ℝ) where
  /-- Orthonormal Hilbert basis $(e_i)_{i \ge 0}$ of $L^2(\mathcal{S})$. -/
  basisL2 : HilbertBasis ℕ ℝ (Lp ℝ 2 (TauCeti.riemannianVolume I S))
  /-- Energy-space representatives $e_i \in \mathscr{E}$ of the eigenfunctions. -/
  basisEnergy : ℕ → op.Energy
  /-- Compatibility of the energy-space and $L^2(\mathcal{S})$ eigenfunctions. -/
  toL2_basisEnergy : ∀ i : ℕ, op.toL2 (basisEnergy i) = basisL2 i
  /-- Nondecreasing eigenvalue sequence $(\mu_i)_{i \ge 0}$ of $-H_c + a$. -/
  eigenvalue : ℕ → ℝ
  /-- Monotonicity $\mu_0 \le \mu_1 \le \cdots$. -/
  eigenvalue_mono : Monotone eigenvalue
  /-- Divergence $\mu_i \to +\infty$ as $i \to \infty$. -/
  eigenvalue_tendsto_atTop : Tendsto eigenvalue atTop atTop
  /-- Density $\mathscr{E} = \overline{\bigoplus_{i \ge 0} \mathbb{R} e_i}$ in $\mathscr{E}$. -/
  dense_span_basisEnergy : (Submodule.span ℝ (Set.range basisEnergy)).topologicalClosure = ⊤
  /-- Strong measurability of the potential $a$. -/
  potential_aestronglyMeasurable : AEStronglyMeasurable a (TauCeti.riemannianVolume I S)
  /-- Relative form-bound constant $m > 0$ at threshold $\eta = 1/2$. -/
  formBoundConst : ℝ
  /-- Positivity of the relative form-bound constant. -/
  formBoundConst_pos : 0 < formBoundConst
  /-- Integrability of $|a| u^2$ for every $u \in \mathscr{E}$. -/
  integrable_abs_mul_sq : ∀ u : op.Energy,
    Integrable (fun x ↦ |a x| * (op.toL2 u x) ^ 2) (TauCeti.riemannianVolume I S)
  /-- Form bound $\int_{\mathcal{S}} |a| u^2 \le \frac{1}{2} \|u\|_{\mathscr{E}}^2 +
  m \|u\|_{L^2}^2$. -/
  integral_abs_mul_sq_le : ∀ u : op.Energy,
    ∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + formBoundConst * ‖op.toL2 u‖ ^ 2
  /-- Weak eigenvalue identity for $-H_c + a$ tested against any $w \in \mathscr{E}$. -/
  bilin_basisEnergy_left : ∀ (i : ℕ) (w : op.Energy),
    ⟪basisEnergy i, w⟫_ℝ +
      ∫ x, a x * op.toL2 (basisEnergy i) x * op.toL2 w x ∂(TauCeti.riemannianVolume I S) =
      eigenvalue i * ⟪basisL2 i, op.toL2 w⟫_ℝ

namespace SpectralDecomposition

variable {op : EllipticHeatKernelOperator I S} {a : S → ℝ}

/-- Every energy-space eigenfunction is nonzero. -/
theorem basisEnergy_ne_zero (sd : SpectralDecomposition op a) (i : ℕ) :
    sd.basisEnergy i ≠ 0 := by
  intro hzero
  have h1 : ‖sd.basisL2 i‖ = 1 := sd.basisL2.orthonormal.1 i
  rw [← sd.toL2_basisEnergy i, hzero, map_zero, norm_zero] at h1
  norm_num at h1

/-- Integrability of $a u v$ for all $u, v \in \mathscr{E}$. -/
theorem integrable_potential_mul (sd : SpectralDecomposition op a) (u v : op.Energy) :
    Integrable (fun x ↦ a x * op.toL2 u x * op.toL2 v x) (TauCeti.riemannianVolume I S) :=
  integrable_potential_mul_of_bound op sd.potential_aestronglyMeasurable
    sd.integrable_abs_mul_sq u v

/-- Energy-form orthogonality of distinct eigenfunctions. -/
theorem energy_orthogonal_of_ne (sd : SpectralDecomposition op a) {i j : ℕ} (hij : i ≠ j) :
    ⟪sd.basisEnergy i, sd.basisEnergy j⟫_ℝ +
      ∫ x, a x * op.toL2 (sd.basisEnergy i) x * op.toL2 (sd.basisEnergy j) x
        ∂(TauCeti.riemannianVolume I S) = 0 := by
  rw [sd.bilin_basisEnergy_left i (sd.basisEnergy j), sd.toL2_basisEnergy j,
    sd.basisL2.orthonormal.2 hij, mul_zero]

/-- Diagonal evaluation $\langle e_i, (-H_c + a) e_i \rangle = \mu_i$. -/
theorem energy_diag (sd : SpectralDecomposition op a) (i : ℕ) :
    ‖sd.basisEnergy i‖ ^ 2 +
      ∫ x, a x * (op.toL2 (sd.basisEnergy i) x) ^ 2 ∂(TauCeti.riemannianVolume I S) =
      sd.eigenvalue i := by
  have h := sd.bilin_basisEnergy_left i (sd.basisEnergy i)
  rw [real_inner_self_eq_norm_sq, sd.toL2_basisEnergy i, real_inner_self_eq_norm_sq,
    sd.basisL2.orthonormal.1 i, one_pow, mul_one] at h
  rw [sd.toL2_basisEnergy i]
  have hrw : (fun x ↦ a x * (sd.basisL2 i x) ^ 2) =
      (fun x ↦ a x * sd.basisL2 i x * sd.basisL2 i x) := by ext x; ring
  rw [hrw]
  exact h

private noncomputable def bilinCLM (sd : SpectralDecomposition op a) :
    op.Energy →L[ℝ] op.Energy →L[ℝ] ℝ :=
  schrodingerBilinCLM op sd.potential_aestronglyMeasurable sd.formBoundConst_pos
    sd.integrable_abs_mul_sq sd.integral_abs_mul_sq_le

private theorem bilinCLM_apply (sd : SpectralDecomposition op a) (u v : op.Energy) :
    sd.bilinCLM u v =
      ⟪u, v⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 v x ∂(TauCeti.riemannianVolume I S) :=
  schrodingerBilinCLM_apply op sd.potential_aestronglyMeasurable sd.formBoundConst_pos
    sd.integrable_abs_mul_sq sd.integral_abs_mul_sq_le u v

private theorem bilinCLM_diag (sd : SpectralDecomposition op a) (u : op.Energy) :
    sd.bilinCLM u u =
      ‖u‖ ^ 2 + ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) := by
  rw [sd.bilinCLM_apply, real_inner_self_eq_norm_sq]
  congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

private theorem bilinCLM_symm (sd : SpectralDecomposition op a) (u v : op.Energy) :
    sd.bilinCLM u v = sd.bilinCLM v u := by
  rw [sd.bilinCLM_apply, sd.bilinCLM_apply, real_inner_comm u v]
  congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- Continuity of the quadratic form $u \mapsto \|u\|_{\mathscr{E}}^2 + \int_{\mathcal{S}} a u^2$
on $\mathscr{E}$. -/
theorem continuous_quadForm (sd : SpectralDecomposition op a) :
    Continuous (fun u : op.Energy ↦
      ‖u‖ ^ 2 + ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S)) :=
  (sd.bilinCLM.continuous.clm_apply continuous_id).congr sd.bilinCLM_diag

/-- An element of $\mathscr{E}$ whose $L^2$ inner product with every eigenfunction vanishes is $0$.
-/
theorem eq_zero_of_forall_inner_toL2_eq_zero (sd : SpectralDecomposition op a) {u : op.Energy}
    (h : ∀ i : ℕ, ⟪sd.basisL2 i, op.toL2 u⟫_ℝ = 0) : u = 0 := by
  have hL2 : op.toL2 u = 0 := by
    apply sd.basisL2.repr.injective
    ext i
    rw [sd.basisL2.repr_apply_apply, h i, map_zero, lp.coeFn_zero, Pi.zero_apply]
  exact op.toL2_injective (by rw [hL2, map_zero])

/-- Shifting the potential $a \mapsto a - c$ shifts every eigenvalue by $-c$ while preserving the
exact same eigenbasis (connecting $-H_c + a$ and $-H + a = -H_c + (a - c)$). -/
noncomputable def shiftPotential (sd : SpectralDecomposition op a) (c : ℝ) :
    SpectralDecomposition op (fun x ↦ a x - c) where
  basisL2 := sd.basisL2
  basisEnergy := sd.basisEnergy
  toL2_basisEnergy := sd.toL2_basisEnergy
  eigenvalue := fun i ↦ sd.eigenvalue i - c
  eigenvalue_mono := fun _ _ hij ↦ sub_le_sub_right (sd.eigenvalue_mono hij) c
  eigenvalue_tendsto_atTop := by
    simpa only [sub_eq_add_neg] using
      sd.eigenvalue_tendsto_atTop.atTop_add (tendsto_const_nhds (x := -c))
  dense_span_basisEnergy := sd.dense_span_basisEnergy
  potential_aestronglyMeasurable := sd.potential_aestronglyMeasurable.sub aestronglyMeasurable_const
  formBoundConst := sd.formBoundConst + |c|
  formBoundConst_pos := add_pos_of_pos_of_nonneg sd.formBoundConst_pos (abs_nonneg c)
  integrable_abs_mul_sq := fun u ↦ by
    have hu_sq := (Lp.memLp (op.toL2 u)).integrable_sq
    refine ((sd.integrable_abs_mul_sq u).add (hu_sq.const_mul |c|)).mono'
      (((sd.potential_aestronglyMeasurable.sub aestronglyMeasurable_const).norm).mul
        ((Lp.aestronglyMeasurable (op.toL2 u)).pow 2)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), Pi.add_apply]
    linarith [mul_le_mul_of_nonneg_right (abs_sub (a x) c) (sq_nonneg (op.toL2 u x))]
  integral_abs_mul_sq_le := fun u ↦ by
    have hu_sq := (Lp.memLp (op.toL2 u)).integrable_sq
    have hdom := (sd.integrable_abs_mul_sq u).add (hu_sq.const_mul |c|)
    have hint_sub : Integrable (fun x ↦ |a x - c| * (op.toL2 u x) ^ 2)
        (TauCeti.riemannianVolume I S) :=
      hdom.mono' (((sd.potential_aestronglyMeasurable.sub aestronglyMeasurable_const).norm).mul
        ((Lp.aestronglyMeasurable (op.toL2 u)).pow 2)) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
            Pi.add_apply]
          linarith [mul_le_mul_of_nonneg_right (abs_sub (a x) c) (sq_nonneg (op.toL2 u x))])
    have hsq_eq : ∫ x, (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) = ‖op.toL2 u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])
    calc ∫ x, |a x - c| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S)
        ≤ ∫ x, (|a x| * (op.toL2 u x) ^ 2 + |c| * (op.toL2 u x) ^ 2)
            ∂(TauCeti.riemannianVolume I S) :=
          integral_mono hint_sub hdom fun x ↦ by
            linarith [mul_le_mul_of_nonneg_right (abs_sub (a x) c) (sq_nonneg (op.toL2 u x))]
      _ = (∫ x, |a x| * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S)) +
            |c| * ∫ x, (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) := by
          rw [integral_add (sd.integrable_abs_mul_sq u) (hu_sq.const_mul |c|), integral_const_mul]
      _ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (sd.formBoundConst + |c|) * ‖op.toL2 u‖ ^ 2 := by
          rw [hsq_eq]; linarith [sd.integral_abs_mul_sq_le u]
  bilin_basisEnergy_left := fun i w ↦ by
    have h1 := sd.integrable_potential_mul (sd.basisEnergy i) w
    have h2 : Integrable (fun x ↦ c * (op.toL2 (sd.basisEnergy i) x * op.toL2 w x))
        (TauCeti.riemannianVolume I S) :=
      ((Lp.memLp (op.toL2 (sd.basisEnergy i))).integrable_mul (Lp.memLp (op.toL2 w))).const_mul c
    have hinner : ∫ x, op.toL2 (sd.basisEnergy i) x * op.toL2 w x
        ∂(TauCeti.riemannianVolume I S) = ⟪sd.basisL2 i, op.toL2 w⟫_ℝ := by
      rw [← sd.toL2_basisEnergy i, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])
    have hsub_eq : ∫ x, (a x - c) * op.toL2 (sd.basisEnergy i) x * op.toL2 w x
        ∂(TauCeti.riemannianVolume I S) =
        (∫ x, a x * op.toL2 (sd.basisEnergy i) x * op.toL2 w x ∂(TauCeti.riemannianVolume I S)) -
          c * ⟪sd.basisL2 i, op.toL2 w⟫_ℝ := by
      calc ∫ x, (a x - c) * op.toL2 (sd.basisEnergy i) x * op.toL2 w x
              ∂(TauCeti.riemannianVolume I S)
          = ∫ x, (a x * op.toL2 (sd.basisEnergy i) x * op.toL2 w x -
              c * (op.toL2 (sd.basisEnergy i) x * op.toL2 w x))
              ∂(TauCeti.riemannianVolume I S) :=
            integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        _ = (∫ x, a x * op.toL2 (sd.basisEnergy i) x * op.toL2 w x
              ∂(TauCeti.riemannianVolume I S)) -
            c * ∫ x, op.toL2 (sd.basisEnergy i) x * op.toL2 w x
              ∂(TauCeti.riemannianVolume I S) := by rw [integral_sub h1 h2, integral_const_mul]
        _ = _ := by rw [hinner]
    rw [hsub_eq]
    linarith [sd.bilin_basisEnergy_left i w]

/-! #### Nonpositive eigenvalue count (`\eqref{EqDefnIndexm}`) -/

/-- Number of nonpositive eigenvalues of $-H_c + a$, i.e. $m + 1$ in the convention of
`\eqref{EqDefnIndexm}` ($\mu_0 \le \cdots \le \mu_m \le 0 < \mu_{m+1} \le \cdots$, with
`numNonpos = 0` corresponding to $m = -1$ when $\mu_0 > 0$). -/
noncomputable def numNonpos (sd : SpectralDecomposition op a) : ℕ :=
  Set.ncard {i : ℕ | sd.eigenvalue i ≤ 0}

/-- Definitional characterization of `SpectralDecomposition.numNonpos`. -/
theorem numNonpos_def (sd : SpectralDecomposition op a) :
    sd.numNonpos = Set.ncard {i : ℕ | sd.eigenvalue i ≤ 0} := by
  rfl

/-- The set of indices with nonpositive eigenvalue is finite. -/
theorem finite_nonpos_eigenvalues (sd : SpectralDecomposition op a) :
    {i : ℕ | sd.eigenvalue i ≤ 0}.Finite := by
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp sd.eigenvalue_tendsto_atTop) 1
  refine (Set.finite_Iio K).subset fun i hi ↦ ?_
  by_contra hge
  linarith [hK i (not_lt.mp hge), show sd.eigenvalue i ≤ 0 from hi]

/-- The set of nonpositive eigenvalue indices is exactly `{i | i < sd.numNonpos}`. -/
theorem setOf_eigenvalue_le_zero_eq_Iio (sd : SpectralDecomposition op a) :
    {i : ℕ | sd.eigenvalue i ≤ 0} = Set.Iio sd.numNonpos := by
  have hsub : Set.Iio sd.numNonpos ⊆ {i : ℕ | sd.eigenvalue i ≤ 0} := fun i hi ↦ by
    by_contra hnot
    have hpos : 0 < sd.eigenvalue i := lt_of_not_ge hnot
    have hle_i : {j : ℕ | sd.eigenvalue j ≤ 0} ⊆ Set.Iio i := fun j hj ↦ by
      by_contra hge
      linarith [sd.eigenvalue_mono (not_lt.mp hge), show sd.eigenvalue j ≤ 0 from hj]
    have hcard : sd.numNonpos ≤ i := by
      calc sd.numNonpos = {j : ℕ | sd.eigenvalue j ≤ 0}.ncard := rfl
        _ ≤ (Set.Iio i).ncard := Set.ncard_le_ncard hle_i (Set.finite_Iio i)
        _ = i := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_Iio, Nat.card_Iio]
    exact not_lt_of_ge hcard hi
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ sd.finite_nonpos_eigenvalues).symm
  have hIio : (Set.Iio sd.numNonpos).ncard = sd.numNonpos := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_Iio, Nat.card_Iio]
  rw [hIio, ← numNonpos_def]

/-- Characterization of nonpositive eigenvalues: $\mu_i \le 0 \iff i < \mathrm{numNonpos}$. -/
@[simp, grind =] theorem eigenvalue_le_zero_iff (sd : SpectralDecomposition op a) (i : ℕ) :
    sd.eigenvalue i ≤ 0 ↔ i < sd.numNonpos := by
  have h := Set.ext_iff.mp sd.setOf_eigenvalue_le_zero_eq_Iio i
  exact h

/-- Characterization of strictly positive eigenvalues: $0 < \mu_i \iff \mathrm{numNonpos} \le i$. -/
@[simp, grind =] theorem eigenvalue_pos_iff (sd : SpectralDecomposition op a) (i : ℕ) :
    0 < sd.eigenvalue i ↔ sd.numNonpos ≤ i := by
  rw [← not_le, sd.eigenvalue_le_zero_iff, not_lt]

/-- The smallest positive eigenvalue $\mu_{m+1} = \mu_{\mathrm{numNonpos}}$ is strictly positive. -/
theorem eigenvalue_numNonpos_pos (sd : SpectralDecomposition op a) :
    0 < sd.eigenvalue sd.numNonpos :=
  (sd.eigenvalue_pos_iff sd.numNonpos).mpr le_rfl

/-- When `0 < sd.numNonpos`, the largest nonpositive eigenvalue $\mu_m$ satisfies $\mu_m \le 0$. -/
theorem eigenvalue_sub_one_le_zero (sd : SpectralDecomposition op a) (hpos : 0 < sd.numNonpos) :
    sd.eigenvalue (sd.numNonpos - 1) ≤ 0 :=
  (sd.eigenvalue_le_zero_iff _).mpr (Nat.sub_lt hpos Nat.one_pos)

/-! #### Spectral subspaces $\mathscr{E}_{\le k}$ and $\mathscr{E}_{> k}$ -/

/-- Finite-dimensional spectral subspace spanned by the first $N$ eigenfunctions
$e_0, \dots, e_{N-1}$ (so `lowSubspace 0 = ⊥` and `lowSubspace (k + 1) = subspaceLE k`). -/
noncomputable def lowSubspace (sd : SpectralDecomposition op a) (N : ℕ) : Submodule ℝ op.Energy :=
  Submodule.span ℝ (sd.basisEnergy '' Set.Iio N)

/-- Definitional characterization of `SpectralDecomposition.lowSubspace`. -/
theorem lowSubspace_def (sd : SpectralDecomposition op a) (N : ℕ) :
    sd.lowSubspace N = Submodule.span ℝ (sd.basisEnergy '' Set.Iio N) := by
  rfl

/-- Closed tail spectral subspace $\overline{\bigoplus_{i \ge N} \mathbb{R} e_i}$ in $\mathscr{E}$
(so `highSubspace 0 = ⊤` and `highSubspace (k + 1) = subspaceGT k`). -/
noncomputable def highSubspace (sd : SpectralDecomposition op a) (N : ℕ) : Submodule ℝ op.Energy :=
  (Submodule.span ℝ (sd.basisEnergy '' Set.Ici N)).topologicalClosure

/-- Definitional characterization of `SpectralDecomposition.highSubspace`. -/
theorem highSubspace_def (sd : SpectralDecomposition op a) (N : ℕ) :
    sd.highSubspace N = (Submodule.span ℝ (sd.basisEnergy '' Set.Ici N)).topologicalClosure := by
  rfl

/-- Spectral subspace $\mathscr{E}_{\le k} = \bigoplus_{i=0}^k \mathbb{R} e_i$. -/
noncomputable def subspaceLE (sd : SpectralDecomposition op a) (k : ℕ) : Submodule ℝ op.Energy :=
  Submodule.span ℝ (sd.basisEnergy '' Set.Iic k)

/-- Definitional characterization of `SpectralDecomposition.subspaceLE`. -/
theorem subspaceLE_def (sd : SpectralDecomposition op a) (k : ℕ) :
    sd.subspaceLE k = Submodule.span ℝ (sd.basisEnergy '' Set.Iic k) := by
  rfl

/-- Spectral subspace $\mathscr{E}_{> k} = \overline{\bigoplus_{i \ge k+1} \mathbb{R} e_i}$. -/
noncomputable def subspaceGT (sd : SpectralDecomposition op a) (k : ℕ) : Submodule ℝ op.Energy :=
  (Submodule.span ℝ (sd.basisEnergy '' Set.Ioi k)).topologicalClosure

/-- Definitional characterization of `SpectralDecomposition.subspaceGT`. -/
theorem subspaceGT_def (sd : SpectralDecomposition op a) (k : ℕ) :
    sd.subspaceGT k = (Submodule.span ℝ (sd.basisEnergy '' Set.Ioi k)).topologicalClosure := by
  rfl

/-- $\mathscr{E}_{\le k}$ coincides with `lowSubspace (k + 1)`. -/
@[simp, grind =] theorem subspaceLE_eq_lowSubspace (sd : SpectralDecomposition op a) (k : ℕ) :
    sd.subspaceLE k = sd.lowSubspace (k + 1) := by
  rw [subspaceLE_def, lowSubspace_def]
  congr 2; ext i; exact Nat.le_iff_lt_add_one

/-- $\mathscr{E}_{> k}$ coincides with `highSubspace (k + 1)`. -/
@[simp, grind =] theorem subspaceGT_eq_highSubspace (sd : SpectralDecomposition op a) (k : ℕ) :
    sd.subspaceGT k = sd.highSubspace (k + 1) := by
  rw [subspaceGT_def, highSubspace_def]
  have hset : Set.Ioi k = Set.Ici (k + 1) := by ext i; exact Nat.succ_le_iff.symm
  rw [hset]

/-- `lowSubspace 0` is the trivial subspace `⊥`. -/
@[simp, grind =] theorem lowSubspace_zero (sd : SpectralDecomposition op a) :
    sd.lowSubspace 0 = ⊥ := by
  simp [lowSubspace_def]

/-- `highSubspace 0` is the whole energy space `⊤`. -/
@[simp, grind =] theorem highSubspace_zero (sd : SpectralDecomposition op a) :
    sd.highSubspace 0 = ⊤ := by
  rw [highSubspace_def]
  have hIci : Set.Ici (0 : ℕ) = Set.univ := by ext i; simp
  rw [hIci, Set.image_univ, sd.dense_span_basisEnergy]

/-- `lowSubspace` is monotone in the cutoff index $N$. -/
theorem lowSubspace_mono (sd : SpectralDecomposition op a) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    sd.lowSubspace N₁ ≤ sd.lowSubspace N₂ :=
  Submodule.span_mono (Set.image_mono fun _ hi ↦ lt_of_lt_of_le hi h)

/-- `highSubspace` is antitone in the cutoff index $N$. -/
theorem highSubspace_antitone (sd : SpectralDecomposition op a) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    sd.highSubspace N₂ ≤ sd.highSubspace N₁ :=
  Submodule.topologicalClosure_mono
    (Submodule.span_mono (Set.image_mono fun _ hi ↦ le_trans h hi))

/-- `highSubspace N` is a closed subspace of $\mathscr{E}$. -/
theorem isClosed_highSubspace (sd : SpectralDecomposition op a) (N : ℕ) :
    IsClosed (sd.highSubspace N : Set op.Energy) :=
  Submodule.isClosed_topologicalClosure _

/-- Every eigenfunction $e_i$ with $i < N$ lies in `lowSubspace N`. -/
theorem basisEnergy_mem_lowSubspace (sd : SpectralDecomposition op a) {N i : ℕ} (hi : i < N) :
    sd.basisEnergy i ∈ sd.lowSubspace N :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- Every eigenfunction $e_i$ with $N \le i$ lies in `highSubspace N`. -/
theorem basisEnergy_mem_highSubspace (sd : SpectralDecomposition op a) {N i : ℕ} (hi : N ≤ i) :
    sd.basisEnergy i ∈ sd.highSubspace N :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- The finite-dimensional subspace `lowSubspace N` has a basis indexed by `Fin N`. -/
private noncomputable def lowSubspaceBasis (sd : SpectralDecomposition op a) (N : ℕ) :
    Module.Basis (Fin N) ℝ (sd.lowSubspace N) := by
  have hli : LinearIndependent ℝ (fun i : Fin N ↦ sd.basisEnergy i.1) := by
    refine LinearIndependent.of_comp op.toL2.toLinearMap ?_
    have hcomp : (op.toL2.toLinearMap ∘ fun i : Fin N ↦ sd.basisEnergy i.1) =
        fun i : Fin N ↦ sd.basisL2 i.1 := by
      funext i; exact sd.toL2_basisEnergy i.1
    rw [hcomp]
    exact (sd.basisL2.orthonormal.comp Fin.val Fin.val_injective).linearIndependent
  have hrange : Set.range (fun i : Fin N ↦ sd.basisEnergy i.1) = sd.basisEnergy '' Set.Iio N := by
    ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩
  exact (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (by rw [lowSubspace_def, hrange]))

/-- `lowSubspace N` is finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_lowSubspace (sd : SpectralDecomposition op a) (N : ℕ) :
    FiniteDimensional ℝ (sd.lowSubspace N) :=
  Module.Finite.of_basis (sd.lowSubspaceBasis N)

/-- `lowSubspace N` has real dimension exactly $N$. -/
theorem finrank_lowSubspace (sd : SpectralDecomposition op a) (N : ℕ) :
    Module.finrank ℝ (sd.lowSubspace N) = N := by
  rw [Module.finrank_eq_card_basis (sd.lowSubspaceBasis N), Fintype.card_fin]

/-- Continuous spectral projection onto `lowSubspace N` along `highSubspace N`. -/
private noncomputable def lowProj (sd : SpectralDecomposition op a) (N : ℕ) :
    op.Energy →L[ℝ] op.Energy :=
  ∑ i ∈ Finset.range N,
    ((innerSL ℝ (sd.basisL2 i)).comp op.toL2).smulRight (sd.basisEnergy i)

private theorem lowProj_apply (sd : SpectralDecomposition op a) (N : ℕ) (w : op.Energy) :
    sd.lowProj N w = ∑ i ∈ Finset.range N, ⟪sd.basisL2 i, op.toL2 w⟫_ℝ • sd.basisEnergy i := by
  simp [lowProj]

private theorem lowProj_mem_lowSubspace (sd : SpectralDecomposition op a) (N : ℕ) (w : op.Energy) :
    sd.lowProj N w ∈ sd.lowSubspace N := by
  rw [lowProj_apply]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (sd.basisEnergy_mem_lowSubspace (Finset.mem_range.mp hi))

private theorem lowProj_basisEnergy_of_lt (sd : SpectralDecomposition op a) {N j : ℕ} (hj : j < N) :
    sd.lowProj N (sd.basisEnergy j) = sd.basisEnergy j := by
  rw [lowProj_apply, sd.toL2_basisEnergy j, Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, sd.basisL2.orthonormal.1 j, one_pow, one_smul]
  · intro i _ hij; rw [sd.basisL2.orthonormal.2 hij, zero_smul]
  · intro hj_not; exact absurd (Finset.mem_range.mpr hj) hj_not

private theorem lowProj_basisEnergy_of_ge (sd : SpectralDecomposition op a) {N j : ℕ} (hj : N ≤ j) :
    sd.lowProj N (sd.basisEnergy j) = 0 := by
  rw [lowProj_apply, sd.toL2_basisEnergy j]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have := Finset.mem_range.mp hi
  rw [sd.basisL2.orthonormal.2 (by omega), zero_smul]

private theorem sub_lowProj_mem_highSubspace (sd : SpectralDecomposition op a) (N : ℕ)
    (w : op.Energy) : w - sd.lowProj N w ∈ sd.highSubspace N := by
  let Q : op.Energy →L[ℝ] op.Energy := ContinuousLinearMap.id ℝ op.Energy - sd.lowProj N
  have hspan_sub : (Submodule.span ℝ (Set.range sd.basisEnergy) : Set op.Energy) ⊆
      Q ⁻¹' (sd.highSubspace N : Set op.Energy) := by
    intro v hv
    change Q v ∈ sd.highSubspace N
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      change sd.basisEnergy j - sd.lowProj N (sd.basisEnergy j) ∈ sd.highSubspace N
      rcases lt_or_ge j N with hj | hj
      · rw [sd.lowProj_basisEnergy_of_lt hj, sub_self]; exact Submodule.zero_mem _
      · rw [sd.lowProj_basisEnergy_of_ge hj, sub_zero]; exact sd.basisEnergy_mem_highSubspace hj
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hcl_sub :
      ((Submodule.span ℝ (Set.range sd.basisEnergy)).topologicalClosure : Set op.Energy) ⊆
        Q ⁻¹' (sd.highSubspace N : Set op.Energy) :=
    closure_minimal hspan_sub ((sd.isClosed_highSubspace N).preimage Q.continuous)
  rw [sd.dense_span_basisEnergy] at hcl_sub
  exact hcl_sub trivial

/-- Characterization of `highSubspace N`: $w \in \mathscr{E}_{\ge N}$ iff $w$ is $L^2$-orthogonal
to $e_0, \dots, e_{N-1}$. -/
theorem mem_highSubspace_iff (sd : SpectralDecomposition op a) (N : ℕ) (w : op.Energy) :
    w ∈ sd.highSubspace N ↔ ∀ i < N, ⟪sd.basisL2 i, op.toL2 w⟫_ℝ = 0 := by
  constructor
  · intro hw i hi
    have hclosed : IsClosed {v : op.Energy | ⟪sd.basisL2 i, op.toL2 v⟫_ℝ = 0} :=
      isClosed_eq ((innerSL ℝ (sd.basisL2 i)).comp op.toL2).continuous continuous_const
    have hsub : (Submodule.span ℝ (sd.basisEnergy '' Set.Ici N) : Set op.Energy) ⊆
        {v : op.Energy | ⟪sd.basisL2 i, op.toL2 v⟫_ℝ = 0} := by
      intro v hv
      change ⟪sd.basisL2 i, op.toL2 v⟫_ℝ = 0
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, hj, rfl⟩
        have hNj : N ≤ j := hj
        rw [sd.toL2_basisEnergy j]; exact sd.basisL2.orthonormal.2 (by omega)
      · rw [map_zero, inner_zero_right]
      · intro x y _ _ hx hy; rw [map_add, inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [map_smul, inner_smul_right, hx, mul_zero]
    exact closure_minimal hsub hclosed hw
  · intro horth
    have hproj0 : sd.lowProj N w = 0 := by
      rw [lowProj_apply]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [horth i (Finset.mem_range.mp hi), zero_smul]
    have hmem := sd.sub_lowProj_mem_highSubspace N w
    rwa [hproj0, sub_zero] at hmem

/-- Explicit eigenfunction expansion of any vector in `lowSubspace N`. -/
theorem eq_sum_of_mem_lowSubspace (sd : SpectralDecomposition op a) {N : ℕ} {y : op.Energy}
    (hy : y ∈ sd.lowSubspace N) :
    y = ∑ i ∈ Finset.range N, ⟪sd.basisL2 i, op.toL2 y⟫_ℝ • sd.basisEnergy i := by
  rw [← sd.lowProj_apply N y]
  have hfix : sd.lowProj N y = y := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, hj, rfl⟩; exact sd.lowProj_basisEnergy_of_lt hj
    · rw [map_zero]
    · intro x₁ x₂ _ _ h1 h2; rw [map_add, h1, h2]
    · intro c x _ hx; rw [map_smul, hx]
  exact hfix.symm

/-- Direct-sum splitting $\mathscr{E} = \mathrm{lowSubspace}\,N \oplus \mathrm{highSubspace}\,N$
for every cutoff $N \in \mathbb{N}$. -/
theorem isCompl_lowSubspace_highSubspace (sd : SpectralDecomposition op a) (N : ℕ) :
    IsCompl (sd.lowSubspace N) (sd.highSubspace N) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro w ⟨hw_low, hw_high⟩
    rw [sd.eq_sum_of_mem_lowSubspace hw_low]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [(sd.mem_highSubspace_iff N w).mp hw_high i (Finset.mem_range.mp hi), zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    have hsplit : w = sd.lowProj N w + (w - sd.lowProj N w) := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup (sd.lowProj_mem_lowSubspace N w)
      (sd.sub_lowProj_mem_highSubspace N w)

/-- $L^2$-orthogonality between `lowSubspace N` and `highSubspace N`. -/
theorem inner_toL2_eq_zero_of_mem_lowSubspace_highSubspace (sd : SpectralDecomposition op a)
    {N : ℕ} {y z : op.Energy} (hy : y ∈ sd.lowSubspace N) (hz : z ∈ sd.highSubspace N) :
    ⟪op.toL2 y, op.toL2 z⟫_ℝ = 0 := by
  rw [sd.eq_sum_of_mem_lowSubspace hy, map_sum, sum_inner]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [map_smul, sd.toL2_basisEnergy i, real_inner_smul_left,
      (sd.mem_highSubspace_iff N z).mp hz i (Finset.mem_range.mp hi), mul_zero]

/-- Pythagorean identity $\|y + z\|_{L^2}^2 = \|y\|_{L^2}^2 + \|z\|_{L^2}^2$ for
$y \in \mathrm{lowSubspace}\,N$ and $z \in \mathrm{highSubspace}\,N$. -/
theorem norm_toL2_add_sq_of_mem_lowSubspace_highSubspace (sd : SpectralDecomposition op a)
    {N : ℕ} {y z : op.Energy} (hy : y ∈ sd.lowSubspace N) (hz : z ∈ sd.highSubspace N) :
    ‖op.toL2 (y + z)‖ ^ 2 = ‖op.toL2 y‖ ^ 2 + ‖op.toL2 z‖ ^ 2 := by
  rw [map_add, norm_add_sq_real, sd.inner_toL2_eq_zero_of_mem_lowSubspace_highSubspace hy hz]; ring

/-- Energy-form orthogonality $\langle y, z \rangle_{\mathscr{E}} + \int_{\mathcal{S}} a y z = 0$
for $y \in \mathrm{lowSubspace}\,N$ and $z \in \mathrm{highSubspace}\,N$. -/
theorem bilin_eq_zero_of_mem_lowSubspace_highSubspace (sd : SpectralDecomposition op a)
    {N : ℕ} {y z : op.Energy} (hy : y ∈ sd.lowSubspace N) (hz : z ∈ sd.highSubspace N) :
    ⟪y, z⟫_ℝ + ∫ x, a x * op.toL2 y x * op.toL2 z x ∂(TauCeti.riemannianVolume I S) = 0 := by
  rw [← sd.bilinCLM_apply, sd.eq_sum_of_mem_lowSubspace hy, map_sum, sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, sd.bilinCLM_apply, sd.bilin_basisEnergy_left i z,
    (sd.mem_highSubspace_iff N z).mp hz i (Finset.mem_range.mp hi), mul_zero, mul_zero]

/-- Quadratic-form splitting across $\mathrm{lowSubspace}\,N \oplus \mathrm{highSubspace}\,N$. -/
theorem quadForm_add_of_mem_lowSubspace_highSubspace (sd : SpectralDecomposition op a)
    {N : ℕ} {y z : op.Energy} (hy : y ∈ sd.lowSubspace N) (hz : z ∈ sd.highSubspace N) :
    ‖y + z‖ ^ 2 + ∫ x, a x * (op.toL2 (y + z) x) ^ 2 ∂(TauCeti.riemannianVolume I S) =
      (‖y‖ ^ 2 + ∫ x, a x * (op.toL2 y x) ^ 2 ∂(TauCeti.riemannianVolume I S)) +
        (‖z‖ ^ 2 + ∫ x, a x * (op.toL2 z x) ^ 2 ∂(TauCeti.riemannianVolume I S)) := by
  have hyz : sd.bilinCLM y z = 0 := by
    rw [sd.bilinCLM_apply]; exact sd.bilin_eq_zero_of_mem_lowSubspace_highSubspace hy hz
  rw [← sd.bilinCLM_diag (y + z), ← sd.bilinCLM_diag y, ← sd.bilinCLM_diag z,
    map_add, map_add, add_apply, add_apply, sd.bilinCLM_symm z y, hyz]
  ring

/-- $L^2$-norm formula on `lowSubspace N`. -/
theorem norm_toL2_sq_of_mem_lowSubspace (sd : SpectralDecomposition op a) {N : ℕ} {y : op.Energy}
    (hy : y ∈ sd.lowSubspace N) :
    ‖op.toL2 y‖ ^ 2 = ∑ i ∈ Finset.range N, ⟪sd.basisL2 i, op.toL2 y⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hy_eq := sd.eq_sum_of_mem_lowSubspace hy
  calc ⟪op.toL2 y, op.toL2 y⟫_ℝ
      = ⟪op.toL2 (∑ i ∈ Finset.range N, ⟪sd.basisL2 i, op.toL2 y⟫_ℝ • sd.basisEnergy i),
          op.toL2 y⟫_ℝ := by rw [← hy_eq]
    _ = ∑ i ∈ Finset.range N, ⟪sd.basisL2 i, op.toL2 y⟫_ℝ ^ 2 := by
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, sd.toL2_basisEnergy i, real_inner_smul_left, sq]

/-- Diagonalized quadratic form on `lowSubspace N`. -/
theorem quadForm_of_mem_lowSubspace (sd : SpectralDecomposition op a) {N : ℕ} {y : op.Energy}
    (hy : y ∈ sd.lowSubspace N) :
    ‖y‖ ^ 2 + ∫ x, a x * (op.toL2 y x) ^ 2 ∂(TauCeti.riemannianVolume I S) =
      ∑ i ∈ Finset.range N, sd.eigenvalue i * ⟪sd.basisL2 i, op.toL2 y⟫_ℝ ^ 2 := by
  have hy_eq := sd.eq_sum_of_mem_lowSubspace hy
  calc ‖y‖ ^ 2 + ∫ x, a x * (op.toL2 y x) ^ 2 ∂(TauCeti.riemannianVolume I S)
      = sd.bilinCLM y y := (sd.bilinCLM_diag y).symm
    _ = sd.bilinCLM (∑ i ∈ Finset.range N, ⟪sd.basisL2 i, op.toL2 y⟫_ℝ • sd.basisEnergy i) y := by
        rw [← hy_eq]
    _ = ∑ i ∈ Finset.range N, sd.eigenvalue i * ⟪sd.basisL2 i, op.toL2 y⟫_ℝ ^ 2 := by
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul, sd.bilinCLM_apply, sd.bilin_basisEnergy_left i y]
        ring

/-- Lower spectral bound $\mu_0 \|y\|_{L^2}^2 \le \|y\|_{\mathscr{E}}^2 + \int_{\mathcal{S}} a y^2$
for all $y \in \mathrm{lowSubspace}\,N$. -/
theorem eigenvalue_zero_mul_norm_toL2_sq_le_of_mem_lowSubspace (sd : SpectralDecomposition op a)
    {N : ℕ} {y : op.Energy} (hy : y ∈ sd.lowSubspace N) :
    sd.eigenvalue 0 * ‖op.toL2 y‖ ^ 2 ≤
      ‖y‖ ^ 2 + ∫ x, a x * (op.toL2 y x) ^ 2 ∂(TauCeti.riemannianVolume I S) := by
  rw [sd.norm_toL2_sq_of_mem_lowSubspace hy, sd.quadForm_of_mem_lowSubspace hy, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (sd.eigenvalue_mono (Nat.zero_le i)) (sq_nonneg _)

/-- Upper spectral bound on `lowSubspace N`:
$\|y\|_{\mathscr{E}}^2 + \int_{\mathcal{S}} a y^2 \le \mu_{N-1} \|y\|_{L^2}^2$. -/
theorem quadForm_le_eigenvalue_mul_norm_toL2_sq_of_mem_lowSubspace (sd : SpectralDecomposition op a)
    {N : ℕ} {y : op.Energy} (hy : y ∈ sd.lowSubspace N) :
    ‖y‖ ^ 2 + ∫ x, a x * (op.toL2 y x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤
      sd.eigenvalue (N - 1) * ‖op.toL2 y‖ ^ 2 := by
  rw [sd.norm_toL2_sq_of_mem_lowSubspace hy, sd.quadForm_of_mem_lowSubspace hy, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_right
      (sd.eigenvalue_mono (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (sq_nonneg _)

/-- Nonpositivity of the quadratic form on the nonpositive spectral subspace $\mathscr{E}_{\le m}$.
-/
theorem quadForm_le_zero_of_mem_lowSubspace_numNonpos (sd : SpectralDecomposition op a)
    {y : op.Energy} (hy : y ∈ sd.lowSubspace sd.numNonpos) :
    ‖y‖ ^ 2 + ∫ x, a x * (op.toL2 y x) ^ 2 ∂(TauCeti.riemannianVolume I S) ≤ 0 := by
  rw [sd.quadForm_of_mem_lowSubspace hy]
  exact Finset.sum_nonpos fun i hi ↦
    mul_nonpos_of_nonpos_of_nonneg
      ((sd.eigenvalue_le_zero_iff i).mpr (Finset.mem_range.mp hi)) (sq_nonneg _)

/-- Rayleigh lower bound $\mu_N \|z\|_{L^2}^2 \le \|z\|_{\mathscr{E}}^2 + \int_{\mathcal{S}} a z^2$
on the tail subspace `highSubspace N`. -/
theorem eigenvalue_mul_norm_toL2_sq_le_of_mem_highSubspace (sd : SpectralDecomposition op a)
    {N : ℕ} {z : op.Energy} (hz : z ∈ sd.highSubspace N) :
    sd.eigenvalue N * ‖op.toL2 z‖ ^ 2 ≤
      ‖z‖ ^ 2 + ∫ x, a x * (op.toL2 z x) ^ 2 ∂(TauCeti.riemannianVolume I S) := by
  have hclosed : IsClosed {w : op.Energy |
      sd.eigenvalue N * ‖op.toL2 w‖ ^ 2 ≤
        ‖w‖ ^ 2 + ∫ x, a x * (op.toL2 w x) ^ 2 ∂(TauCeti.riemannianVolume I S)} :=
    isClosed_le (continuous_const.mul ((continuous_norm.comp op.toL2.continuous).pow 2))
      sd.continuous_quadForm
  have hspan : (Submodule.span ℝ (sd.basisEnergy '' Set.Ici N) : Set op.Energy) ⊆
      {w : op.Energy |
        sd.eigenvalue N * ‖op.toL2 w‖ ^ 2 ≤
          ‖w‖ ^ 2 + ∫ x, a x * (op.toL2 w x) ^ 2 ∂(TauCeti.riemannianVolume I S)} := by
    intro w hw
    change sd.eigenvalue N * ‖op.toL2 w‖ ^ 2 ≤
      ‖w‖ ^ 2 + ∫ x, a x * (op.toL2 w x) ^ 2 ∂(TauCeti.riemannianVolume I S)
    have hlow_exists : ∃ K : ℕ, w ∈ sd.lowSubspace K := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, _, rfl⟩
        exact ⟨j + 1, sd.basisEnergy_mem_lowSubspace (Nat.lt_succ_self j)⟩
      · exact ⟨0, Submodule.zero_mem _⟩
      · rintro x y _ _ ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
        exact ⟨max K₁ K₂, Submodule.add_mem _
          (sd.lowSubspace_mono (le_max_left K₁ K₂) hK₁)
          (sd.lowSubspace_mono (le_max_right K₁ K₂) hK₂)⟩
      · rintro c x _ ⟨K, hK⟩; exact ⟨K, Submodule.smul_mem _ c hK⟩
    obtain ⟨K, hK⟩ := hlow_exists
    have hw_high : w ∈ sd.highSubspace N := Submodule.le_topologicalClosure _ hw
    rw [sd.norm_toL2_sq_of_mem_lowSubspace hK, sd.quadForm_of_mem_lowSubspace hK, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases lt_or_ge i N with hi | hi
    · rw [(sd.mem_highSubspace_iff N w).mp hw_high i hi]; simp
    · exact mul_le_mul_of_nonneg_right (sd.eigenvalue_mono hi) (sq_nonneg _)
  exact closure_minimal hspan hclosed hz

/-- Any sequence $u_n \in \mathrm{highSubspace}\,n$ is eventually $L^2$-orthogonal to each fixed
eigenfunction $e_i$. -/
theorem eventually_inner_toL2_eq_zero_of_mem_highSubspace (sd : SpectralDecomposition op a)
    {u : ℕ → op.Energy} (hu : ∀ n, u n ∈ sd.highSubspace n) (i : ℕ) :
    ∀ᶠ n in atTop, ⟪sd.basisL2 i, op.toL2 (u n)⟫_ℝ = 0 :=
  Filter.eventually_atTop.mpr ⟨i + 1, fun n hn ↦
    (sd.mem_highSubspace_iff n (u n)).mp (hu n) i (by omega)⟩

/-! #### Lemma 6: Positive spectral gap on $\mathscr{E}_{>m}$ -/

/-- The infimum
$$\delta := \inf_{\substack{v \in \mathscr{E}_{>m} \\ \|v\|_{\mathscr{E}} = 1}}
  \left(\|v\|_{\mathscr{E}}^2 + \int_{\mathcal{S}} a v^2\right)$$
from Lemma 6. -/
noncomputable def posSpectralGap (sd : SpectralDecomposition op a) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ sd.highSubspace sd.numNonpos, ‖v‖ = 1 ∧
    r = ‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S)}

/-- Definitional characterization of `SpectralDecomposition.posSpectralGap`. -/
theorem posSpectralGap_def (sd : SpectralDecomposition op a) :
    sd.posSpectralGap =
      sInf {r : ℝ | ∃ v ∈ sd.highSubspace sd.numNonpos, ‖v‖ = 1 ∧
        r = ‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S)} := by
  rfl

/-- Explicit positive coercivity bound on $\mathscr{E}_{>m}$ for any Kato-class spectral
decomposition (Remark 1 and Lemma 6):
$$\frac{\mu_{m+1}}{2(\mu_{m+1} + m_{1/2})} \|v\|_{\mathscr{E}}^2 \le
  \|v\|_{\mathscr{E}}^2 + \int_{\mathcal{S}} a v^2.$$ -/
theorem explicit_pos_spectral_gap_le (sd : SpectralDecomposition op a) {v : op.Energy}
    (hv : v ∈ sd.highSubspace sd.numNonpos) :
    (sd.eigenvalue sd.numNonpos / (2 * (sd.eigenvalue sd.numNonpos + sd.formBoundConst))) *
        ‖v‖ ^ 2 ≤
      ‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S) := by
  set μ₀ : ℝ := sd.eigenvalue sd.numNonpos
  set m : ℝ := sd.formBoundConst
  have hμ₀ : 0 < μ₀ := sd.eigenvalue_numNonpos_pos
  have hm : 0 < m := sd.formBoundConst_pos
  have hden : 0 < 2 * (μ₀ + m) := by positivity
  have hneg : -(∫ x, |a x| * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S)) ≤
      ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S) := by
    rw [← integral_neg]
    have hint_v : Integrable (fun x ↦ a x * (op.toL2 v x) ^ 2) (TauCeti.riemannianVolume I S) :=
      (sd.integrable_potential_mul v v).congr (ae_of_all _ fun x ↦ by ring)
    refine integral_mono (sd.integrable_abs_mul_sq v).neg hint_v fun x ↦ ?_
    have := mul_le_mul_of_nonneg_right (neg_abs_le (a x)) (sq_nonneg (op.toL2 v x))
    linarith
  have h1 : (1 / 2 : ℝ) * ‖v‖ ^ 2 - m * ‖op.toL2 v‖ ^ 2 ≤
      ‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S) := by
    linarith [sd.integral_abs_mul_sq_le v]
  have h2 : μ₀ * ‖op.toL2 v‖ ^ 2 ≤
      ‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S) :=
    sd.eigenvalue_mul_norm_toL2_sq_le_of_mem_highSubspace hv
  have hcomb : μ₀ * ‖v‖ ^ 2 ≤
      2 * (μ₀ + m) * (‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S)) := by
    nlinarith
  rw [mul_comm (μ₀ / (2 * (μ₀ + m))), ← mul_div_assoc, mul_comm (‖v‖ ^ 2), div_le_iff₀ hden]
  linarith

/-- **Lemma 6**: the spectral gap $\delta$ on $\mathscr{E}_{>m}$ is
strictly positive. -/
theorem posSpectralGap_pos (sd : SpectralDecomposition op a) : 0 < sd.posSpectralGap := by
  set δ₀ : ℝ := sd.eigenvalue sd.numNonpos / (2 * (sd.eigenvalue sd.numNonpos + sd.formBoundConst))
  have hδ₀ : 0 < δ₀ := by
    have hμ₀ : 0 < sd.eigenvalue sd.numNonpos := sd.eigenvalue_numNonpos_pos
    have hm : 0 < sd.formBoundConst := sd.formBoundConst_pos
    positivity
  have hne : {r : ℝ | ∃ v ∈ sd.highSubspace sd.numNonpos, ‖v‖ = 1 ∧
      r = ‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S)}.Nonempty := by
    let e := sd.basisEnergy sd.numNonpos
    have he_norm : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr (sd.basisEnergy_ne_zero sd.numNonpos)
    let v : op.Energy := ‖e‖⁻¹ • e
    refine ⟨‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S), v,
      Submodule.smul_mem _ _ (sd.basisEnergy_mem_highSubspace le_rfl), ?_, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg e)), inv_mul_cancel₀ he_norm]
  have hlb : δ₀ ≤ sd.posSpectralGap := by
    refine le_csInf hne ?_
    rintro r ⟨v, hv, hv1, rfl⟩
    have h := sd.explicit_pos_spectral_gap_le hv
    rw [hv1, one_pow, mul_one] at h
    rw [hv1, one_pow]
    exact h
  exact lt_of_lt_of_le hδ₀ hlb

/-- Coercivity inequality $\delta \|v\|_{\mathscr{E}}^2 \le \|v\|_{\mathscr{E}}^2 +
\int_{\mathcal{S}} a v^2$ for all $v \in \mathscr{E}_{>m}$ using the exact constant
$\delta = \mathrm{posSpectralGap}$ of Lemma 6. -/
theorem posSpectralGap_mul_norm_sq_le (sd : SpectralDecomposition op a) {v : op.Energy}
    (hv : v ∈ sd.highSubspace sd.numNonpos) :
    sd.posSpectralGap * ‖v‖ ^ 2 ≤
      ‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S) := by
  by_cases hv0 : v = 0
  · subst hv0
    have hzero : (fun x ↦ a x * (op.toL2 (0 : op.Energy) x) ^ 2)
        =ᵐ[TauCeti.riemannianVolume I S] fun _ ↦ (0 : ℝ) := by
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (TauCeti.riemannianVolume I S)] with x hx
      rw [hx, Pi.zero_apply]; ring
    rw [norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
      integral_congr_ae hzero, integral_zero]
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let w : op.Energy := ‖v‖⁻¹ • v
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le), inv_mul_cancel₀ hvn_pos.ne']
  have hbdd : BddBelow {r : ℝ | ∃ u ∈ sd.highSubspace sd.numNonpos, ‖u‖ = 1 ∧
      r = ‖u‖ ^ 2 + ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨u, hu, _, rfl⟩
    have hμ₀ : 0 < sd.eigenvalue sd.numNonpos := sd.eigenvalue_numNonpos_pos
    have hm : 0 < sd.formBoundConst := sd.formBoundConst_pos
    exact le_trans (by positivity) (sd.explicit_pos_spectral_gap_le hu)
  have hle_w : sd.posSpectralGap ≤
      ‖w‖ ^ 2 + ∫ x, a x * (op.toL2 w x) ^ 2 ∂(TauCeti.riemannianVolume I S) :=
    csInf_le hbdd ⟨w, Submodule.smul_mem _ _ hv, hw_norm, rfl⟩
  have hscale : ∫ x, a x * (op.toL2 w x) ^ 2 ∂(TauCeti.riemannianVolume I S) =
      (‖v‖ ^ 2)⁻¹ * ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S) := by
    have hae : (fun x ↦ a x * (op.toL2 w x) ^ 2) =ᵐ[TauCeti.riemannianVolume I S]
        (fun x ↦ (‖v‖ ^ 2)⁻¹ * (a x * (op.toL2 v x) ^ 2)) := by
      dsimp only [w]
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul ‖v‖⁻¹ (op.toL2 v)] with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul]
      field_simp [hvn_pos.ne']
    rw [integral_congr_ae hae, integral_const_mul]
  rw [hw_norm, one_pow, hscale] at hle_w
  calc sd.posSpectralGap * ‖v‖ ^ 2
      ≤ (1 + (‖v‖ ^ 2)⁻¹ * ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S)) *
          ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hle_w (sq_nonneg ‖v‖)
    _ = ‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S) := by
        field_simp [hvn_pos.ne']

end SpectralDecomposition

/-- **Lemma 6**: given a spectral decomposition of $-H_c + a$, the
infimum $\delta = \inf_{v \in \mathscr{E}_{>m}, \|v\|_{\mathscr{E}} = 1}
(\|v\|_{\mathscr{E}}^2 + \int_{\mathcal{S}} a v^2)$ is strictly positive and yields the coercivity
estimate $\delta \|v\|_{\mathscr{E}}^2 \le \|v\|_{\mathscr{E}}^2 + \int_{\mathcal{S}} a v^2$
for all $v \in \mathscr{E}_{>m}$. -/
theorem lemma_pos_spectral_gap {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) :
    0 < sd.posSpectralGap ∧
      ∀ v ∈ sd.highSubspace sd.numNonpos,
        sd.posSpectralGap * ‖v‖ ^ 2 ≤
          ‖v‖ ^ 2 + ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S) :=
  ⟨sd.posSpectralGap_pos, fun _ hv ↦ sd.posSpectralGap_mul_norm_sq_le hv⟩

/-! ### Existence of `SpectralDecomposition` for Kato-class potentials -/

/-- Existence of an `ℕ`-indexed spectral decomposition of $-H_c + a$ for any Kato-class potential
$a$ when $\mathscr{E}$ is infinite-dimensional (Remark 1 and Theorem 2). -/
theorem nonempty_spectralDecomposition_of_kato
    [NullSingletonClass (TauCeti.riemannianVolume I S)]
    (op : EllipticHeatKernelOperator I S) {a : S → ℝ} (ha : IsKatoClass I a)
    (hinf : ¬ FiniteDimensional ℝ op.Energy) :
    Nonempty (SpectralDecomposition op a) := by
  have ha_meas : AEStronglyMeasurable a (TauCeti.riemannianVolume I S) :=
    ((isKatoClass_iff I a).mp ha).1
  obtain ⟨m, hm, hbound⟩ := kato_form_bound op ha (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨ι, b, f, ev, hcount, htoL2_f, hdense, hfin_ev, hbilin⟩ :=
    spectral_decomposition_of_form_bound op ha_meas hm
      (fun u ↦ (hbound u).1) (fun u ↦ (hbound u).2)
  have _ : Countable ι := hcount
  have _ : Infinite ι := by
    by_contra hnot_inf
    have _ : Finite ι := not_infinite_iff_finite.mp hnot_inf
    have hfd_span : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    have hclosed_span : IsClosed (Submodule.span ℝ (Set.range f) : Set op.Energy) :=
      Submodule.isClosed_of_finiteDimensional _
    have htop : Submodule.span ℝ (Set.range f) = ⊤ := by
      rw [← hclosed_span.submodule_topologicalClosure_eq, hdense]
    have _ : FiniteDimensional ℝ (⊤ : Submodule ℝ op.Energy) := htop ▸ hfd_span
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := op.Energy)))
  obtain ⟨σ, hmono, htend⟩ := exists_equiv_nat_monotone_of_finite_sublevel ev hfin_ev
  have hortho : Orthonormal ℝ (b ∘ σ) := b.orthonormal.comp σ σ.injective
  have hdense_bσ : ⊤ ≤ (Submodule.span ℝ (Set.range (b ∘ σ))).topologicalClosure := by
    rw [Set.range_comp, σ.range_eq_univ, Set.image_univ, b.dense_span]
  let bN : HilbertBasis ℕ ℝ (Lp ℝ 2 (TauCeti.riemannianVolume I S)) :=
    HilbertBasis.mk hortho hdense_bσ
  have hbN_coe : ∀ n : ℕ, bN n = b (σ n) := fun n ↦ by
    change (HilbertBasis.mk hortho hdense_bσ) n = b (σ n)
    rw [HilbertBasis.coe_mk]; rfl
  refine ⟨{
    basisL2 := bN
    basisEnergy := f ∘ σ
    toL2_basisEnergy := fun n ↦ by rw [Function.comp_apply, hbN_coe n]; exact htoL2_f (σ n)
    eigenvalue := ev ∘ σ
    eigenvalue_mono := hmono
    eigenvalue_tendsto_atTop := htend
    dense_span_basisEnergy := by rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]; exact hdense
    potential_aestronglyMeasurable := ha_meas
    formBoundConst := m
    formBoundConst_pos := hm
    integrable_abs_mul_sq := fun u ↦ (hbound u).1
    integral_abs_mul_sq_le := fun u ↦ (hbound u).2
    bilin_basisEnergy_left := fun n w ↦ by
      rw [Function.comp_apply, Function.comp_apply, hbN_coe n]
      exact hbilin (σ n) w
  }⟩

/-- Existence of an `ℕ`-indexed spectral decomposition of the unshifted operator
$-H + a = -H_c + (a - c)$ for any Kato-class potential $a$. -/
theorem nonempty_spectralDecomposition_unshifted_of_kato
    [NullSingletonClass (TauCeti.riemannianVolume I S)]
    (op : EllipticHeatKernelOperator I S) {a : S → ℝ} (ha : IsKatoClass I a)
    (hinf : ¬ FiniteDimensional ℝ op.Energy) :
    Nonempty (SpectralDecomposition op (fun x ↦ a x - op.shift)) :=
  (nonempty_spectralDecomposition_of_kato op ha hinf).map fun sd ↦ sd.shiftPotential op.shift

end SpectralDecompositionStruct

/-! ### Closed 2D Riemannian surfaces: Theorem 2 for $L^p(\mathcal{S})$ ($p > 1$) -/

section ClosedRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IB : ModelWithCorners ℝ E H} [IB.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold IB ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ E (fun x : M ↦ TangentSpace IB x)]
  [IsRiemannianManifold IB M]

/-- **Theorem 2 for $-H_c + a$**: for every
potential $a \in L^p(\mathcal{S})$ ($p > 1$) on a nonempty closed 2D Riemannian surface, $-H_c + a$
admits an `ℕ`-indexed spectral decomposition. -/
theorem nonempty_spectralDecomposition_of_memLp [Nonempty M] (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M)) :
    Nonempty (SpectralDecomposition op a) := by
  have _ : NullSingletonClass (TauCeti.riemannianVolume IB M) :=
    noAtoms_riemannianVolume (IB := IB) (M := M) (by omega)
  have hinf : ¬ FiniteDimensional ℝ op.Energy := not_finiteDimensional_energy op
  exact nonempty_spectralDecomposition_of_kato op (isKatoClass_of_memLp hdim hp ha) hinf

/-- **Theorem 2 for $-H + a$**: for every
potential $a \in L^p(\mathcal{S})$ ($p > 1$) on a nonempty closed 2D Riemannian surface, the
unshifted operator $-H + a = -H_c + (a - c)$ admits an `ℕ`-indexed spectral decomposition. -/
theorem nonempty_spectralDecomposition_unshifted_of_memLp [Nonempty M]
    (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M)) :
    Nonempty (SpectralDecomposition op (fun x ↦ a x - op.shift)) :=
  (nonempty_spectralDecomposition_of_memLp hdim op hp ha).map fun sd ↦
    sd.shiftPotential op.shift

/-- **Theorem 2**: given
$a \in L^p(\mathcal{S})$ with $p > 1$ on a nonempty closed 2D Riemannian surface, there exists an
orthonormal basis $(e_i)_{i \ge 0}$ of $L^2(\mathcal{S})$ lifted into $\mathscr{E}$ such that
$\mathscr{E} = \overline{\bigoplus_{i \ge 0} \mathbb{R} e_i}$ and
$\langle e_i, (-H + a) e_i \rangle_{L^2} = \mu_i$ for a nondecreasing sequence
$\mu_i \to +\infty$. -/
theorem thm_spectral_decomposition [Nonempty M] (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M)) :
    ∃ (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (TauCeti.riemannianVolume IB M)))
      (f : ℕ → op.Energy) (μ : ℕ → ℝ),
      (∀ i : ℕ, op.toL2 (f i) = e i) ∧
      (Submodule.span ℝ (Set.range f)).topologicalClosure = ⊤ ∧
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ (i : ℕ) (w : op.Energy),
        ⟪f i, w⟫_ℝ +
          ∫ x, (a x - op.shift) * op.toL2 (f i) x * op.toL2 w x
            ∂(TauCeti.riemannianVolume IB M) =
          μ i * ⟪e i, op.toL2 w⟫_ℝ) ∧
      (∀ i : ℕ,
        ‖f i‖ ^ 2 +
          ∫ x, (a x - op.shift) * (op.toL2 (f i) x) ^ 2
            ∂(TauCeti.riemannianVolume IB M) = μ i) := by
  obtain ⟨sd⟩ := nonempty_spectralDecomposition_unshifted_of_memLp hdim op hp ha
  exact ⟨sd.basisL2, sd.basisEnergy, sd.eigenvalue, sd.toL2_basisEnergy,
    sd.dense_span_basisEnergy, sd.eigenvalue_mono, sd.eigenvalue_tendsto_atTop,
    sd.bilin_basisEnergy_left, sd.energy_diag⟩

end ClosedRiemannian

end Papers.arxiv_2202_09628

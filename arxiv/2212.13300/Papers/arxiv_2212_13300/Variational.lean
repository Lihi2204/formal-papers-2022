module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.PenalizedEnergy
public import PaperLib.Analysis.CalculusOfVariations.FiniteGenusMultiplicity
public import PaperLib.Analysis.CalculusOfVariations.MountainPass

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Mountain Pass Geometry and Symmetric Multiplicity for the Penalized Functionals

Formalizes Mountain Pass geometry (Proposition 2.1 `\label{mpg}`, Remark 2.3 `\label{rem}`),
uniform Mountain Pass solutions and norm bounds (`\label{8}`, Corollary 2.4 `\label{2kd}`,
Remark 2.5 `\label{hypalso}`), abstract symmetric multiplicity (Theorem 5.1 `\label{simmpt}`),
even penalized geometry (Proposition 5.2 `\label{oddmpg}`), and uniform symmetric multiplicity
with norm estimates from `arXiv:2212.13300v2`.

## Implementation notes

* In equation `(5.4)` (`\label{estimateui}`, `main.tex:1196-1197`), `\|u_i\|` omits exponent `2`;
  `exists_uniform_penOdd_multiplicity` establishes the sharp bound on `‖u i‖ ^ 2`.
* In Proposition 5.2 (`\label{oddmpg}`, `main.tex:1172-1187`), `arXiv:2212.13300v2` uses
  `D_l = \sum_{i=1}^l d_i`; `penOddEnergy_geometry` and `exists_uniform_penOdd_multiplicity`
  take `D_l = (∑ i, d i) + 1` so `0 < D_l` holds uniformly for all `l : ℕ` (including `l = 0`)
  with strict `< D_l`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval NNReal Topology

section AuxVariationalGeometry

private theorem setIntegral_abs_rpow_pos_of_unit_int {N : ℕ} (hN : 1 ≤ N) (x₀ : RN N) {r₀ θ : ℝ}
    (hθ : 0 < θ) (φ : 𝓓((⊤ : Opens (RN N)), ℝ)) (hφ_supp : tsupport (φ : _ → ℝ) ⊆ ball x₀ r₀)
    (hφ_int : ∫ x, (φ : _ → ℝ) x = 1) : 0 < ∫ x in ball x₀ r₀, |(φ : _ → ℝ) x| ^ θ := by
  let _ : Nontrivial (RN N) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hrpow_cont : Continuous (fun x ↦ |(φ : _ → ℝ) x| ^ θ) :=
    φ.continuous.abs.rpow_const fun _ ↦ Or.inr hθ.le
  have hrpow_int : IntegrableOn (fun x ↦ |(φ : _ → ℝ) x| ^ θ) (ball x₀ r₀) volume :=
    (hrpow_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r₀)).mono_set ball_subset_closedBall
  obtain ⟨y₀, hy₀_ne⟩ : ∃ y₀, (φ : _ → ℝ) y₀ ≠ 0 := by
    by_contra! hall; linarith [show ∫ x, (φ : _ → ℝ) x = 0 by simp [hall] ]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hrpow_int]
  exact ((isOpen_ne_fun hrpow_cont continuous_const).inter isOpen_ball).measure_pos volume
    ⟨y₀, (Real.rpow_pos_of_pos (abs_pos.mpr hy₀_ne) θ).ne',
      hφ_supp (subset_tsupport _ (Function.mem_support.mpr hy₀_ne))⟩

private theorem exists_bump_ray_profile {N : ℕ} (hN : 1 ≤ N) (x₀ : RN N) {r₀ V_inf : ℝ}
    (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀)
    (φ : 𝓓((⊤ : Opens (RN N)), ℝ)) (hφ_supp : tsupport (φ : _ → ℝ) ⊆ ball x₀ r₀)
    (hφ_nn : ∀ x, 0 ≤ (φ : _ → ℝ) x) (hφ_int : ∫ x, (φ : _ → ℝ) x = 1) :
    ∃ d > 0, ∃ T₀ > 0, ∀ {R : ℝ}, 0 < R → ball x₀ r₀ ⊆ ball (0 : RN N) R →
      ∀ {V : RN N → ℝ} (hV : IsAdmissiblePot N V), (∀ x ∈ ball x₀ r₀, V x ≤ V_inf) →
        let e_φ := WeightedD12.ofTestFunctionₗ hV φ
        e_φ ≠ 0 ∧ (∀ t : ℝ, 0 ≤ t → penEnergy V f R θ (t • e_φ) ≤ d) ∧
        (∀ t : ℝ, T₀ ≤ t → penEnergy V f R θ (t • e_φ) ≤ -1) ∧
        (∀ t : ℝ, penOddEnergy V f R θ (t • e_φ) ≤ d) ∧
        (∀ t : ℝ, T₀ ≤ |t| → penOddEnergy V f R θ (t • e_φ) ≤ -1) := by
  let _ : Nontrivial (RN N) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hθ : 2 < θ := hf3.1; have hθ0 : 0 < θ := by linarith
  let B₀ : Set (RN N) := ball x₀ r₀
  obtain ⟨C₁, hC₁, C₂, hC₂, hF_lb⟩ := exists_primitive_ge_abs_rpow_sub hf2 hf3 hf1.continuous x₀ hr₀
  have hgrad_cont : Continuous (fun x ↦ ∇ (φ : _ → ℝ) x) :=
    (InnerProductSpace.toDual ℝ (RN N)).symm.continuous.comp
      ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hquad_int : IntegrableOn
      (fun x ↦ ‖∇ (φ : _ → ℝ) x‖ ^ 2 + V_inf * ((φ : _ → ℝ) x) ^ 2) B₀ volume :=
    (((hgrad_cont.norm.pow 2).add (continuous_const.mul (φ.continuous.pow 2))).continuousOn
      |>.integrableOn_compact (isCompact_closedBall x₀ r₀)).mono_set ball_subset_closedBall
  have hrpow_int : IntegrableOn (fun x ↦ |(φ : _ → ℝ) x| ^ θ) B₀ volume :=
    ((φ.continuous.abs.rpow_const fun _ ↦ Or.inr hθ0.le).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r₀)).mono_set ball_subset_closedBall
  let A_φ : ℝ := ∫ x in B₀, (‖∇ (φ : _ → ℝ) x‖ ^ 2 + V_inf * ((φ : _ → ℝ) x) ^ 2)
  have hA_nn : 0 ≤ A_φ := setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity
  let B_φ : ℝ := C₁ * ∫ x in B₀, |(φ : _ → ℝ) x| ^ θ
  have hB_pos : 0 < B_φ :=
    mul_pos hC₁ (setIntegral_abs_rpow_pos_of_unit_int hN x₀ hθ0 φ hφ_supp hφ_int)
  let E_0 : ℝ := C₂ * volume.real B₀
  have hE_pos : 0 < E_0 := mul_pos hC₂ (ENNReal.toReal_pos (isOpen_ball.measure_pos volume
    (nonempty_ball.mpr hr₀)).ne' isBounded_ball.measure_lt_top.ne)
  let ψ_φ : ℝ → ℝ := fun t ↦ (1 / 2) * A_φ * t ^ 2 - B_φ * |t| ^ θ + E_0
  let T₀ : ℝ := max 1 (((A_φ + E_0 + 1) / B_φ) ^ (1 / (θ - 2)))
  have hT₀_ge1 : 1 ≤ T₀ := le_max_left _ _; have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge1
  have hψ_neg : ∀ t : ℝ, T₀ ≤ |t| → ψ_φ t ≤ -1 := fun t ht ↦ by
    have ht_pos : 0 < |t| := hT₀_pos.trans_le ht
    have ht_sq : 1 ≤ t ^ 2 := by nlinarith [hT₀_ge1.trans ht, sq_abs t]
    have hrpow_ge : (A_φ + E_0 + 1) / B_φ ≤ |t| ^ (θ - 2) := by
      have h2 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans ht) (sub_pos.mpr hθ).le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hθ).ne',
        Real.rpow_one] at h2
    have hm := mul_le_mul_of_nonneg_left hrpow_ge hB_pos.le; rw [mul_div_cancel₀ _ hB_pos.ne'] at hm
    have ht_eq : |t| ^ (θ - 2) * t ^ 2 = |t| ^ θ := by
      rw [← sq_abs t, ← Real.rpow_ofNat |t| 2, ← Real.rpow_add ht_pos, sub_add_cancel]
    have hB_t : (A_φ + E_0 + 1) * t ^ 2 ≤ B_φ * |t| ^ θ :=
      (mul_le_mul_of_nonneg_right hm (sq_nonneg t)).trans_eq
        (by rw [← ht_eq]; ring : (B_φ * |t| ^ (θ - 2)) * t ^ 2 = B_φ * |t| ^ θ)
    dsimp [ψ_φ]; nlinarith
  have hψ_bdd : BddAbove (range ψ_φ) := ⟨(1 / 2) * A_φ * T₀ ^ 2 + E_0, by
    rintro _ ⟨t, rfl⟩; by_cases ht : |t| ≤ T₀
    · have htsq : t ^ 2 ≤ T₀ ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
      have hBnn : 0 ≤ B_φ * |t| ^ θ := mul_nonneg hB_pos.le (Real.rpow_nonneg (abs_nonneg t) θ)
      dsimp [ψ_φ]; nlinarith
    · have hnn : 0 ≤ (1 / 2) * A_φ * T₀ ^ 2 + E_0 := by positivity
      linarith [hψ_neg t (not_le.mp ht).le]⟩
  let d : ℝ := sSup (range ψ_φ)
  have hd_pos : 0 < d := (by dsimp [ψ_φ]; rw [abs_zero, Real.zero_rpow hθ0.ne']; linarith :
    0 < ψ_φ 0).trans_le (le_csSup hψ_bdd (mem_range_self 0))
  refine ⟨d, hd_pos, T₀, hT₀_pos, fun {R} hR hB₀_sub {V} hV hV_loc ↦ ?_⟩
  let e_φ : WeightedD12 N V hV := WeightedD12.ofTestFunctionₗ hV φ
  have he_ne : e_φ ≠ 0 := fun h0 ↦ by
    have h0' : e_φ.val =ᵐ[volume] 0 := h0 ▸ WeightedD12.val_zero_ae (hV := hV)
    linarith [integral_eq_zero_of_ae
      ((WeightedD12.val_ofTestFunctionₗ_ae hV φ).symm.trans h0')]
  have hnorm_le : ‖e_φ‖ ^ 2 ≤ A_φ := by
    have heq1 : ‖e_φ‖ ^ 2 = ∫ x, (‖∇ (φ : _ → ℝ) x‖ ^ 2 + V x * ((φ : _ → ℝ) x) ^ 2) := by
      rw [WeightedD12.norm_sq_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [WeightedD12.grad_ofTestFunctionₗ_ae hV φ,
        WeightedD12.val_ofTestFunctionₗ_ae hV φ] with x hg hv
      dsimp [e_φ] at hg hv ⊢; rw [hg, hv]
    have heq2 : (∫ x, (‖∇ (φ : _ → ℝ) x‖ ^ 2 + V x * ((φ : _ → ℝ) x) ^ 2)) =
        ∫ x in B₀, (‖∇ (φ : _ → ℝ) x‖ ^ 2 + V x * ((φ : _ → ℝ) x) ^ 2) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : _ → ℝ) := fun hm ↦ hx (hφ_supp hm)
        simp [gradient, image_eq_zero_of_notMem_tsupport hnot,
          image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_fderiv_subset ℝ hm)]).symm
    have hint_V : IntegrableOn
        (fun x ↦ ‖∇ (φ : _ → ℝ) x‖ ^ 2 + V x * ((φ : _ → ℝ) x) ^ 2) B₀ volume :=
      (((hgrad_cont.norm.pow 2).add (hV.continuous.mul (φ.continuous.pow 2))).continuousOn
        |>.integrableOn_compact (isCompact_closedBall x₀ r₀)).mono_set ball_subset_closedBall
    rw [heq1, heq2]; exact setIntegral_mono_on hint_V hquad_int measurableSet_ball fun x hx ↦
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (hV_loc x hx) (sq_nonneg _))
  have hF_int_lb :
      ∀ t : ℝ, B_φ * |t| ^ θ - E_0 ≤ ∫ x in B₀, primitive f x (t * (φ : _ → ℝ) x) := fun t ↦ by
    have hint_Ft : IntegrableOn (fun x ↦ primitive f x (t * (φ : _ → ℝ) x)) B₀ volume :=
      (((continuous_primitive hf1.continuous).comp (continuous_id.prodMk
        (continuous_const.mul φ.continuous))).continuousOn.integrableOn_compact
          (isCompact_closedBall x₀ r₀)).mono_set ball_subset_closedBall
    have hc_int : IntegrableOn (fun _ : RN N ↦ C₂) B₀ volume :=
      integrableOn_const (hs := isBounded_ball.measure_lt_top.ne)
    have hlb_int : IntegrableOn (fun x ↦ C₁ * |t| ^ θ * |(φ : _ → ℝ) x| ^ θ - C₂) B₀ volume :=
      (hrpow_int.const_mul (C₁ * |t| ^ θ)).sub hc_int
    have hmono := setIntegral_mono_on hlb_int hint_Ft measurableSet_ball fun x hx ↦ by
      have hlb := hF_lb x hx (t * (φ : _ → ℝ) x)
      rwa [abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg _), ← mul_assoc] at hlb
    rw [integral_sub (hrpow_int.const_mul _) hc_int, integral_const_mul, setIntegral_const,
      smul_eq_mul] at hmono
    dsimp [B_φ, E_0]; linarith
  have haux_le : ∀ (P : RN N → ℝ → ℝ) (t : ℝ), (∀ x, P x 0 = 0) →
      (∀ x ∈ B₀, P x (t * (φ : _ → ℝ) x) = primitive f x (t * (φ : _ → ℝ) x)) →
      (1 / 2) * ‖t • e_φ‖ ^ 2 - ∫ x, P x ((t • e_φ).val x) ≤ ψ_φ t := fun P t hP0 hPeq ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hae : (∫ x, P x ((t • e_φ).val x)) = ∫ x, P x (t * (φ : _ → ℝ) x) := by
      refine integral_congr_ae ?_
      filter_upwards [WeightedD12.val_smul_ae t e_φ,
        WeightedD12.val_ofTestFunctionₗ_ae hV φ] with x hs hv
      dsimp [e_φ] at hs ⊢; rw [hs, hv]
    have hset : (∫ x, P x (t * (φ : _ → ℝ) x)) = ∫ x in B₀, P x (t * (φ : _ → ℝ) x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hφ_supp hm)), mul_zero, hP0]).symm
    rw [hae, hset, setIntegral_congr_fun measurableSet_ball hPeq]; dsimp [ψ_φ]
    have hq := mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (sq_nonneg t))
    nlinarith [hq, hF_int_lb t]
  have hpen_le : ∀ t : ℝ, 0 ≤ t → penEnergy V f R θ (t • e_φ) ≤ ψ_φ t := fun t ht ↦
    (penEnergy_def V f R θ (t • e_φ)).trans_le
      (haux_le (penGPrim V f R (penK θ)) t (penGPrim_zero V f R (penK θ)) fun x hx ↦
        penGPrim_eq_primitive_of_le V f (penK θ) (mem_ball_zero_iff.mp (hB₀_sub hx)).le
          (mul_nonneg ht (hφ_nn x)))
  have hodd_le : ∀ t : ℝ, penOddEnergy V f R θ (t • e_φ) ≤ ψ_φ t := fun t ↦
    (penOddEnergy_def V f R θ (t • e_φ)).trans_le
      (haux_le (penGOddPrim V f R (penK θ)) t (penGOddPrim_zero V f R (penK θ)) fun x hx ↦
        penGOddPrim_eq_primitive_of_le V f (penK θ) (mem_ball_zero_iff.mp (hB₀_sub hx)).le _)
  exact ⟨he_ne, fun t ht ↦ (hpen_le t ht).trans (le_csSup hψ_bdd (mem_range_self t)),
    fun t ht ↦ (hpen_le t (hT₀_pos.le.trans ht)).trans (hψ_neg t (ht.trans (le_abs_self t))),
    fun t ↦ (hodd_le t).trans (le_csSup hψ_bdd (mem_range_self t)),
    fun t ht ↦ (hodd_le t).trans (hψ_neg t ht)⟩

private theorem ball_subset_ball_zero {N : ℕ} {x₀ : RN N} {r₀ R : ℝ} (hR : ‖x₀‖ + r₀ < R) :
    ball x₀ r₀ ⊆ ball (0 : RN N) R := fun x hx ↦ by
  rw [mem_ball_zero_iff]
  have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa only [sub_add_cancel] using norm_add_le (x - x₀) x₀
  have hdx : ‖x - x₀‖ < r₀ := by simpa only [dist_eq_norm] using mem_ball.mp hx
  linarith

private theorem penEnergy_mp_of_ray {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {R θ ρ β T₀ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hT₀ : 0 < T₀)
    (hbar : ∀ u : WeightedD12 N V hV, ‖u‖ = ρ → β ≤ penEnergy V f R θ u)
    {e_φ : WeightedD12 N V hV} (he_ne : e_φ ≠ 0)
    (hpen_neg : ∀ t : ℝ, T₀ ≤ t → penEnergy V f R θ (t • e_φ) ≤ -1) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ρ < ‖t₁ • e_φ‖ ∧ penEnergy V f R θ (t₁ • e_φ) < 0 ∧
      TauCeti.HasMountainPassGeometry (penEnergy V (hV := hV) f R θ) (t₁ • e_φ) ρ β := by
  have he_pos : 0 < ‖e_φ‖ := norm_pos_iff.mpr he_ne
  let t₁ : ℝ := max T₀ ((ρ + 1) / ‖e_φ‖); have ht₁_pos : 0 < t₁ := hT₀.trans_le (le_max_left _ _)
  have hnorm_e : ρ < ‖t₁ • e_φ‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht₁_pos.le]
    have hge := mul_le_mul_of_nonneg_right (le_max_right T₀ ((ρ + 1) / ‖e_φ‖)) he_pos.le
    rw [div_mul_cancel₀ _ he_pos.ne'] at hge; linarith
  have he_lt : penEnergy V f R θ (t₁ • e_φ) < 0 :=
    (hpen_neg t₁ (le_max_left _ _)).trans_lt (by norm_num)
  exact ⟨t₁, ht₁_pos, hnorm_e, he_lt,
    ⟨hρ, hβ, hnorm_e, (penEnergy_zero V hV f R θ).le, he_lt.le, hbar⟩⟩

end AuxVariationalGeometry

/-- **Remark 2.3 for Proposition 2.1**: Mountain Pass geometry of `penEnergy`
requiring only `IsAdmissiblePot N V` and `V > 0` outside `ball 0 R`. -/
theorem penEnergy_mountainPassGeometry_of_pot_pos {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {R : ℝ} (hR : 0 < R) (hV_pos : ∀ x, R ≤ ‖x‖ → 0 < V x) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ (ρ β : ℝ) (e : WeightedD12 N V hV), 0 < ρ ∧ 0 < β ∧ ρ < ‖e‖ ∧
      (∀ u : WeightedD12 N V hV, ‖u‖ = ρ → β ≤ penEnergy V f R θ u) ∧ penEnergy V f R θ e < 0 ∧
      TauCeti.HasMountainPassGeometry (penEnergy V (hV := hV) f R θ) e ρ β := by
  have hN1 : 1 ≤ N := by have := hV.dim_ge; omega
  obtain ⟨ρ, hρ, β, hβ, hbar⟩ :=
    penG_sphere_barrier hV hR (fun x hx ↦ (hV_pos x hx.le).le) hf3.1 hf1 hf2
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : RN N) (R / 2)).exists_bound_of_continuousOn
    hV.continuous.continuousOn
  obtain ⟨φ_fam, hφ_supp, hφ_nn, hφ_int, -⟩ :=
    exists_disjoint_support_nonneg_testFunctions hN1 (0 : RN N) (half_pos hR) 1
  obtain ⟨_, _, T₀, hT₀, hprof⟩ := exists_bump_ray_profile hN1 0 (half_pos hR)
    (le_max_right M₀ 0) hf1 hf2 hf3 (φ_fam 0) (hφ_supp 0) (hφ_nn 0) (hφ_int 0)
  have hV_loc : ∀ x ∈ ball (0 : RN N) (R / 2), V x ≤ max M₀ 0 := fun x hx ↦
    ((le_abs_self _).trans (by simpa using hM₀ x (ball_subset_closedBall hx))).trans
      (le_max_left _ _)
  obtain ⟨he_ne, -, hpen_neg, -, -⟩ := hprof hR (ball_subset_ball (by linarith)) hV hV_loc
  obtain ⟨t₁, -, hnorm_e, he_lt, hmp⟩ := penEnergy_mp_of_ray hρ hβ hT₀ hbar he_ne hpen_neg
  exact ⟨ρ, β, _, hρ, hβ, hnorm_e, hbar, he_lt, hmp⟩

/-- **Proposition 2.1**: Mountain Pass geometry of `penEnergy` under
`(V_1)`--`(V_2)` and `(f_1)`--`(f_3)`. -/
theorem penEnergy_mountainPassGeometry {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {q_V R Λ : ℝ} (hV2 : SatisfiesV2 N V q_V R Λ) {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ (ρ β : ℝ) (e : WeightedD12 N V hV), 0 < ρ ∧ 0 < β ∧ ρ < ‖e‖ ∧
      (∀ u : WeightedD12 N V hV, ‖u‖ = ρ → β ≤ penEnergy V f R θ u) ∧ penEnergy V f R θ e < 0 ∧
      TauCeti.HasMountainPassGeometry (penEnergy V (hV := hV) f R θ) e ρ β :=
  penEnergy_mountainPassGeometry_of_pot_pos hV hV2.2.1 (fun _ hx ↦ hV2.pot_pos_of_le_norm hx)
    hf1 hf2 hf3

/-- **Mountain Pass solution of `(\ref{AP})`**: existence of a
nontrivial nonnegative weak solution `u` at the positive Mountain Pass minimax level. -/
theorem exists_mountainPass_criticalPoint_penEnergy {N : ℕ} {V : RN N → ℝ}
    (hV : IsAdmissiblePot N V) {R : ℝ} (hR : 0 < R) (hV_pos : ∀ x, R ≤ ‖x‖ → 0 < V x)
    {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q)
    (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ (ρ β : ℝ) (e u : WeightedD12 N V hV),
      TauCeti.HasMountainPassGeometry (penEnergy V (hV := hV) f R θ) e ρ β ∧
      0 < TauCeti.originMountainPassLevel (penEnergy V (hV := hV) f R θ) e ∧ u ≠ 0 ∧
      penEnergy V f R θ u = TauCeti.originMountainPassLevel (penEnergy V (hV := hV) f R θ) e ∧
      fderiv ℝ (penEnergy V (hV := hV) f R θ) u = 0 ∧ IsWeakSol V (penG V f R (penK θ)) u ∧
      (∀ᵐ x, 0 ≤ u.val x) := by
  have hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x := fun x hx ↦ (hV_pos x hx.le).le
  obtain ⟨ρ, β, e, -, -, -, -, -, hmp⟩ :=
    penEnergy_mountainPassGeometry_of_pot_pos hV hR hV_pos hf1 hf2 hf3
  have hc1 := contDiff_penEnergy hV hR hf3.1 hV_ext hf1.continuous hf1.map_zero hf2
  obtain ⟨u, hu_ne, -, hu_lvl, hu_crit⟩ := hmp.exists_critical_point_of_isPalaisSmale hc1
    (isPalaisSmale_penEnergy_of_pot_pos hV hR hV_ext hf1 hf2 hf3)
  obtain ⟨hws, -, hae_nn⟩ :=
    criticalPoint_penEnergy_isWeakSol hR hf3.1 hV_ext hf1.continuous hf1.map_zero hf2 hu_crit
  exact ⟨ρ, β, e, u, hmp, hmp.mountainPassLevel_pos hc1.continuous, hu_ne, hu_lvl, hu_crit, hws,
    hae_nn⟩

/-- **Uniform Mountain Pass existence and norm estimate**: produces constants `K_unif > 0`,
`d_mp > 0`, and `C_ar ≥ 0` independent of
`R` and `V` (`S₀ = 0 → C_ar = 0`) together with a nontrivial nonnegative weak solution of
`(\ref{AP})` satisfying the uniform energy and norm bounds for every `R > ‖x₀‖ + r₀` and every `V`
satisfying `SatisfiesV1With N V x₀ r₀ V_inf α volBd` and `V > 0` outside `ball 0 R`. -/
theorem exists_uniform_mountainPass_bounds_and_sol {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) :
    ∃ K_unif > 0, ∃ d_mp > 0, ∃ C_ar ≥ 0, (S₀ = 0 → C_ar = 0) ∧
      ∀ {R : ℝ}, ‖x₀‖ + r₀ < R →
        ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
          (∀ x, R ≤ ‖x‖ → 0 < V x) →
            ∃ u : WeightedD12 N V (hVW.isAdmissiblePot hN), u ≠ 0 ∧ (∀ᵐ x, 0 ≤ u.val x) ∧
              IsWeakSol V (penG V f R (penK θ)) u ∧
              (0 < penEnergy V f R θ u ∧ penEnergy V f R θ u ≤ d_mp) ∧
              ‖u‖ ^ 2 ≤ K_unif⁻¹ * (d_mp + C_ar * volume.real (ball (0 : RN N) R)) ∧
              (S₀ = 0 → ‖u‖ ^ 2 ≤ K_unif⁻¹ * d_mp) := by
  obtain ⟨C_ar, hC_ar, hC_zero, har⟩ := exists_ar_lower_bound hf2 hf3
  obtain ⟨φ_fam, hφ_supp, hφ_nn, hφ_int, -⟩ :=
    exists_disjoint_support_nonneg_testFunctions (by omega : 1 ≤ N) x₀ hr₀ 1
  obtain ⟨d_mp, hd_mp, T₀, hT₀, hprof⟩ := exists_bump_ray_profile (by omega) x₀ hr₀ hV_inf
    hf1 hf2 hf3 (φ_fam 0) (hφ_supp 0) (hφ_nn 0) (hφ_int 0)
  refine ⟨arCoercivityK N θ α volBd, arCoercivityK_pos hN hf3.1 hsmall, d_mp, hd_mp, C_ar, hC_ar,
    hC_zero, fun {R} hR_gt {V} hVW hV_pos ↦ ?_⟩
  let hV : IsAdmissiblePot N V := hVW.isAdmissiblePot hN
  have hR_pos : 0 < R := by linarith [norm_nonneg x₀]
  have hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x := fun x hx ↦ (hV_pos x hx.le).le
  obtain ⟨he_ne, hpen_d, hpen_neg, -, -⟩ :=
    hprof hR_pos (ball_subset_ball_zero hR_gt) hV hVW.2.2.2.1
  obtain ⟨ρ, hρ, β, hβ, hbar⟩ := penG_sphere_barrier hV hR_pos hV_ext hf3.1 hf1 hf2
  obtain ⟨t₁, ht₁_pos, -, -, hmp⟩ := penEnergy_mp_of_ray hρ hβ hT₀ hbar he_ne hpen_neg
  have hc1 := contDiff_penEnergy hV hR_pos hf3.1 hV_ext hf1.continuous hf1.map_zero hf2
  obtain ⟨u, hu_ne, -, hu_lvl, hu_crit⟩ := hmp.exists_critical_point_of_isPalaisSmale hc1
    (isPalaisSmale_penEnergy_of_pot_pos hV hR_pos hV_ext hf1 hf2 hf3)
  obtain ⟨hws, -, hae_nn⟩ :=
    criticalPoint_penEnergy_isWeakSol hR_pos hf3.1 hV_ext hf1.continuous hf1.map_zero hf2 hu_crit
  have hlvl_le : penEnergy V f R θ u ≤ d_mp := by
    rw [hu_lvl]
    refine (TauCeti.mountainPassLevel_le_pathSupremum hc1.continuous
      (TauCeti.straightLinePath_mem_mountainPassPaths _)).trans ?_
    have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
    refine (TauCeti.pathSupremum_le_iff hc1.continuous).mpr fun s ↦ ?_
    rw [TauCeti.straightLinePath_apply, smul_smul]
    exact hpen_d ((s : ℝ) * t₁) (mul_nonneg s.2.1 ht₁_pos.le)
  have hnorm_u := norm_sq_le_of_fderiv_penEnergy_eq_zero hR_pos hV_ext hα hvol hsmall hf3.1
    hf1 hf2 hC_ar har hu_crit hlvl_le
  exact ⟨u, hu_ne, hae_nn, hws, ⟨hu_lvl.symm ▸ hmp.mountainPassLevel_pos hc1.continuous, hlvl_le⟩,
    hnorm_u, fun hS0 ↦ by simpa [hC_zero hS0] using hnorm_u⟩

/-! ### 3. Abstract symmetric multiplicity, even penalized geometry, and uniform multiplicity -/

/-- **Theorem 5.1**: Bartolo--Benci--Fortunato symmetric multiplicity theorem
for even `C^1` functionals satisfying Palais--Smale on a real Banach space `X = X₁ ⊕ X₂`. -/
theorem even_functional_multiplicity {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {X₁ X₂ : Submodule ℝ X} [FiniteDimensional ℝ X₁]
    (hcompl : IsCompl X₁ X₂) (hX₂_closed : IsClosed (X₂ : Set X))
    {I : X → ℝ} (hI : ContDiff ℝ 1 I) (hI_even : ∀ u, I (-u) = I u) (hI_zero : I 0 = 0)
    {β ρ : ℝ} (hβ_pos : 0 < β) (hρ_pos : 0 < ρ) (hI₁ : ∀ u ∈ X₂, ‖u‖ = ρ → β ≤ I u)
    {W : Submodule ℝ X} [FiniteDimensional ℝ W] {γ : ℝ} (hγ_pos : 0 < γ)
    (hI₂ : ∀ u ∈ W, I u ≤ γ) (hdim : Module.finrank ℝ X₁ < Module.finrank ℝ W)
    (hps : TauCeti.IsPalaisSmale I) :
    ∃ u : Fin (Module.finrank ℝ W - Module.finrank ℝ X₁) → X, (∀ i, u i ≠ 0) ∧
      (∀ i, fderiv ℝ I (u i) = 0) ∧ (∀ i, β ≤ I (u i) ∧ I (u i) ≤ γ) ∧
      (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) :=
  PaperLib.CalculusOfVariations.bartoloBenciFortunato_multiplicity_of_isPalaisSmale hcompl
    hX₂_closed hI hI_even hI_zero hβ_pos hρ_pos hI₁ hγ_pos hI₂ hdim hps

private theorem penOddEnergy_sum_disjoint {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf2 : SatisfiesF2 N f a₁ a₂ p) {l : ℕ} {φ : Fin l → 𝓓((⊤ : Opens (RN N)), ℝ)}
    (h_disj : ∀ i j, i ≠ j → Disjoint (tsupport (φ i : _ → ℝ)) (tsupport (φ j : _ → ℝ)))
    (τ : Fin l → ℝ) :
    let e := fun i ↦ WeightedD12.ofTestFunctionₗ hV (φ i)
    penOddEnergy V f R θ (∑ i : Fin l, τ i • e i) =
      ∑ i : Fin l, penOddEnergy V f R θ (τ i • e i) := by
  intro e
  have horth : ∀ i j : Fin l, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j hij ↦ by
    rw [WeightedD12.inner_eq_integral]; refine integral_eq_zero_of_ae ?_
    filter_upwards [WeightedD12.grad_ofTestFunctionₗ_ae hV (φ i),
      WeightedD12.grad_ofTestFunctionₗ_ae hV (φ j),
      WeightedD12.val_ofTestFunctionₗ_ae hV (φ i),
      WeightedD12.val_ofTestFunctionₗ_ae hV (φ j)] with x hgi hgj hvi hvj
    dsimp [e] at hgi hgj hvi hvj ⊢; rw [hgi, hgj, hvi, hvj]
    by_cases hxi : x ∈ tsupport (φ i : _ → ℝ)
    · have hnj := Disjoint.notMem_of_mem_left (h_disj i j hij) hxi
      simp [gradient, image_eq_zero_of_notMem_tsupport hnj,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnj (tsupport_fderiv_subset ℝ hm)]
    · simp [gradient, image_eq_zero_of_notMem_tsupport hxi,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hxi (tsupport_fderiv_subset ℝ hm)]
  have hnorm_sum : ‖∑ i : Fin l, τ i • e i‖ ^ 2 = ∑ i : Fin l, ‖τ i • e i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [inner_smul_left, inner_smul_right, horth i j hji.symm, mul_zero, mul_zero])
      (fun h ↦ (h (Finset.mem_univ i)).elim), real_inner_self_eq_norm_sq]
  have hval_each : ∀ i : Fin l,
      (τ i • e i).val =ᵐ[volume] fun x ↦ τ i * (φ i : _ → ℝ) x := fun i ↦ by
    filter_upwards [WeightedD12.val_smul_ae (τ i) (e i),
      WeightedD12.val_ofTestFunctionₗ_ae hV (φ i)] with x hs hv
    dsimp [e] at hs ⊢; rw [hs, hv]
  have hval_sum : ∀ s : Finset (Fin l),
      (∑ i ∈ s, τ i • e i).val =ᵐ[volume] fun x ↦ ∑ i ∈ s, τ i * (φ i : _ → ℝ) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => filter_upwards [WeightedD12.val_zero_ae (hV := hV)] with x hx; simpa using hx
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [WeightedD12.val_add_ae (hV := hV) _ _, hval_each a, ih] with x hadd h1 h2
      rw [hadd, h1, h2, Finset.sum_insert ha]
  have hint_sum : (∫ x, penGOddPrim V f R (penK θ) x ((∑ i : Fin l, τ i • e i).val x)) =
      ∑ i : Fin l, ∫ x, penGOddPrim V f R (penK θ) x ((τ i • e i).val x) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_penGOddPrim_comp hR hθ hV_ext hf_cont hf2 (τ i • e i)]
    refine integral_congr_ae ?_
    filter_upwards [hval_sum Finset.univ, ae_all_iff.mpr hval_each] with x hs ha; rw [hs]
    have hpt : penGOddPrim V f R (penK θ) x (∑ i : Fin l, τ i * (φ i : _ → ℝ) x) =
        ∑ i : Fin l, penGOddPrim V f R (penK θ) x (τ i * (φ i : _ → ℝ) x) := by
      by_cases hex : ∃ i₀ : Fin l, x ∈ tsupport (φ i₀ : _ → ℝ)
      · obtain ⟨i₀, hi₀⟩ := hex
        have hzero : ∀ i : Fin l, i ≠ i₀ → (φ i : _ → ℝ) x = 0 := fun i hi ↦
          image_eq_zero_of_notMem_tsupport (Disjoint.notMem_of_mem_left (h_disj i₀ i hi.symm) hi₀)
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hzero i hi, mul_zero])
            (fun h ↦ (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hzero i hi, mul_zero, penGOddPrim_zero])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · push Not at hex; simp [fun i ↦ image_eq_zero_of_notMem_tsupport (hex i)]
    rw [hpt]; exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i]
  simp only [penOddEnergy_def, hnorm_sum, hint_sum, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem penOddEnergy_subspace_of_bumps {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {f : RN N → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf2 : SatisfiesF2 N f a₁ a₂ p) {l : ℕ} {φ : Fin l → 𝓓((⊤ : Opens (RN N)), ℝ)}
    (h_int : ∀ i, ∫ x, (φ i : _ → ℝ) x = 1)
    (h_disj : ∀ i j, i ≠ j → Disjoint (tsupport (φ i : _ → ℝ)) (tsupport (φ j : _ → ℝ)))
    {d : Fin l → ℝ} (hd_bd : ∀ i (t : ℝ),
      penOddEnergy V f R θ (t • WeightedD12.ofTestFunctionₗ hV (φ i)) ≤ d i) :
    let W := Submodule.span ℝ (Set.range fun i ↦ WeightedD12.ofTestFunctionₗ hV (φ i))
    FiniteDimensional ℝ W ∧ Module.finrank ℝ W = l ∧
      ∀ u ∈ W, penOddEnergy V f R θ u < (∑ i : Fin l, d i) + 1 := by
  let e : Fin l → WeightedD12 N V hV := fun i ↦ WeightedD12.ofTestFunctionₗ hV (φ i)
  refine ⟨Module.Finite.span_of_finite ℝ (Set.finite_range e), by
    rw [finrank_span_eq_card (linearIndependent_ofTestFunction_disjoint_support hV h_int h_disj),
      Fintype.card_fin], fun u hu ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  rw [penOddEnergy_sum_disjoint hV hR hθ hV_ext hf_cont hf2 h_disj τ]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hd_bd i (τ i)]

/-- **Remark 2.3 for Proposition 5.2**: sphere barrier and finite-dimensional
upper-bound geometry for `penOddEnergy` requiring only `IsAdmissiblePot N V` and `V > 0`
outside `ball 0 R`. -/
theorem penOddEnergy_geometry_of_pot_pos {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {R : ℝ} (hR : 0 < R) (hV_pos : ∀ x, R ≤ ‖x‖ → 0 < V x) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) :
    (∃ ρ > 0, ∃ β > 0, ∀ u : WeightedD12 N V hV, ‖u‖ = ρ → β ≤ penOddEnergy V f R θ u) ∧
    (∀ l : ℕ, ∃ (W : Submodule ℝ (WeightedD12 N V hV)) (D_l : ℝ),
      FiniteDimensional ℝ W ∧ Module.finrank ℝ W = l ∧ 0 < D_l ∧
      ∀ u ∈ W, penOddEnergy V f R θ u < D_l) := by
  have hN1 : 1 ≤ N := by have := hV.dim_ge; omega
  have hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x := fun x hx ↦ (hV_pos x hx.le).le
  refine ⟨penGOdd_sphere_barrier hV hR hV_ext hf3.1 hf1 hf2, fun l ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : RN N) (R / 2)).exists_bound_of_continuousOn
    hV.continuous.continuousOn
  obtain ⟨φ, hφ_supp, hφ_nn, hφ_int, hφ_disj⟩ :=
    exists_disjoint_support_nonneg_testFunctions hN1 (0 : RN N) (half_pos hR) l
  choose d hd_pos _ _ hprof using fun i : Fin l ↦
    exists_bump_ray_profile hN1 0 (half_pos hR) (le_max_right M₀ 0) hf1 hf2 hf3
      (φ i) (hφ_supp i) (hφ_nn i) (hφ_int i)
  have hV_loc : ∀ x ∈ ball (0 : RN N) (R / 2), V x ≤ max M₀ 0 := fun x hx ↦
    ((le_abs_self _).trans (by simpa using hM₀ x (ball_subset_closedBall hx))).trans
      (le_max_left _ _)
  obtain ⟨hfin, hrank, hlt⟩ := penOddEnergy_subspace_of_bumps hV hR hf3.1 hV_ext hf1.continuous
    hf2 hφ_int hφ_disj fun i t ↦ (hprof i hR (ball_subset_ball (by linarith)) hV hV_loc).2.2.2.1 t
  exact ⟨_, (∑ i : Fin l, d i) + 1, hfin, hrank,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hd_pos i).le) zero_lt_one, hlt⟩

/-- **Proposition 5.2**: sphere barrier and finite-dimensional upper-bound
geometry of `penOddEnergy` under `(V_1)`--`(V_2)` and `(f_1)`--`(f_3)`. -/
theorem penOddEnergy_geometry {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V)
    {q_V R Λ : ℝ} (hV2 : SatisfiesV2 N V q_V R Λ) {f : RN N → ℝ → ℝ} {q a₁ a₂ p θ S₀ : ℝ}
    (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p) (hf3 : SatisfiesF3 N f θ S₀) :
    (∃ ρ > 0, ∃ β > 0, ∀ u : WeightedD12 N V hV, ‖u‖ = ρ → β ≤ penOddEnergy V f R θ u) ∧
    (∀ l : ℕ, ∃ (W : Submodule ℝ (WeightedD12 N V hV)) (D_l : ℝ),
      FiniteDimensional ℝ W ∧ Module.finrank ℝ W = l ∧ 0 < D_l ∧
      ∀ u ∈ W, penOddEnergy V f R θ u < D_l) :=
  penOddEnergy_geometry_of_pot_pos hV hV2.2.1 (fun _ hx ↦ hV2.pot_pos_of_le_norm hx) hf1 hf2 hf3

/-- **Uniform symmetric multiplicity and norm estimate**: produces constants `K_unif > 0`, `D_l
> 0`, and `C_ar ≥ 0` independent of
`R` and `V` (`S₀ = 0 → C_ar = 0`) together with `l` pairs of nontrivial weak solutions of
`(\ref{ODDAP})` satisfying the uniform norm bound `(5.4)` for every `R > ‖x₀‖ + r₀` and every `V`
satisfying `SatisfiesV1With N V x₀ r₀ V_inf α volBd` and `V > 0` outside `ball 0 R`. -/
theorem exists_uniform_penOdd_multiplicity {N : ℕ} (hN : 3 ≤ N) (x₀ : RN N)
    {r₀ V_inf α volBd : ℝ} (hr₀ : 0 < r₀) (hV_inf : 0 ≤ V_inf) (hα : 0 ≤ α) (hvol : 0 ≤ volBd)
    (hsmall : α * volBd ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) {f : RN N → ℝ → ℝ}
    {q a₁ a₂ p θ S₀ : ℝ} (hf1 : SatisfiesF1 N f q) (hf2 : SatisfiesF2 N f a₁ a₂ p)
    (hf3 : SatisfiesF3 N f θ S₀) (hf4 : SatisfiesF4 N f) (l : ℕ) :
    ∃ K_unif > 0, ∃ D_l > 0, ∃ C_ar ≥ 0, (S₀ = 0 → C_ar = 0) ∧
      ∀ {R : ℝ}, ‖x₀‖ + r₀ < R →
        ∀ {V : RN N → ℝ} (hVW : SatisfiesV1With N V x₀ r₀ V_inf α volBd),
          (∀ x, R ≤ ‖x‖ → 0 < V x) →
            ∃ u : Fin l → WeightedD12 N V (hVW.isAdmissiblePot hN), (∀ i, u i ≠ 0) ∧
              (∀ i, IsWeakSol V (penGOdd V f R (penK θ)) (u i)) ∧
              (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) ∧
              (∀ i, ‖u i‖ ^ 2 ≤ K_unif⁻¹ * (D_l + C_ar * volume.real (ball (0 : RN N) R))) ∧
              (S₀ = 0 → ∀ i, ‖u i‖ ^ 2 ≤ K_unif⁻¹ * D_l) := by
  obtain ⟨C_ar, hC_ar, hC_zero, har⟩ := exists_ar_lower_bound hf2 hf3
  obtain ⟨φ, hφ_supp, hφ_nn, hφ_int, hφ_disj⟩ :=
    exists_disjoint_support_nonneg_testFunctions (by omega : 1 ≤ N) x₀ hr₀ l
  choose d hd_pos _ _ hprof using fun i : Fin l ↦ exists_bump_ray_profile
    (by omega) x₀ hr₀ hV_inf hf1 hf2 hf3 (φ i) (hφ_supp i) (hφ_nn i) (hφ_int i)
  let D_l : ℝ := (∑ i : Fin l, d i) + 1
  have hD_pos : 0 < D_l :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hd_pos i).le) zero_lt_one
  refine ⟨arCoercivityK N θ α volBd, arCoercivityK_pos hN hf3.1 hsmall, D_l, hD_pos, C_ar, hC_ar,
    hC_zero, fun {R} hR_gt {V} hVW hV_pos ↦ ?_⟩
  let hV : IsAdmissiblePot N V := hVW.isAdmissiblePot hN
  have hR_pos : 0 < R := by linarith [norm_nonneg x₀]
  have hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x := fun x hx ↦ (hV_pos x hx.le).le
  obtain ⟨ρ, hρ, β, hβ, hbar⟩ := penGOdd_sphere_barrier hV hR_pos hV_ext hf3.1 hf1 hf2
  obtain ⟨hfin, hrank, hW_lt⟩ := penOddEnergy_subspace_of_bumps hV hR_pos hf3.1 hV_ext
    hf1.continuous hf2 hφ_int hφ_disj fun i t ↦
      (hprof i hR_pos (ball_subset_ball_zero hR_gt) hV hVW.2.2.2.1).2.2.2.1 t
  have hps := isPalaisSmale_penOddEnergy_of_pot_pos hV hR_pos hV_ext hf1 hf2 hf3
  obtain ⟨u_raw, hu_ne, hu_crit, hu_lvl, hu_dist⟩ :=
    PaperLib.CalculusOfVariations.bartoloBenciFortunato_multiplicity_of_sphere_barrier
      (contDiff_penOddEnergy hV hR_pos hf3.1 hV_ext hf1.continuous hf2)
      (penOddEnergy_even hf3.1 hV_ext hf4) (penOddEnergy_zero V hV f R θ) hβ hρ hbar hD_pos
      (fun u hu ↦ (hW_lt u hu).le) (fun c _ ↦ hps.isPalaisSmaleAt c)
  let u : Fin l → WeightedD12 N V hV := fun i ↦ u_raw (Fin.cast hrank.symm i)
  have hnorm_u : ∀ i, ‖u i‖ ^ 2 ≤ (arCoercivityK N θ α volBd)⁻¹ *
      (D_l + C_ar * volume.real (ball (0 : RN N) R)) := fun i ↦
    norm_sq_le_of_fderiv_penOddEnergy_eq_zero hR_pos hV_ext hα hvol hsmall hf3.1
      hf1.continuous hf2 har (hu_crit _) (hu_lvl _).2
  exact ⟨u, fun i ↦ hu_ne _, fun i ↦
      criticalPoint_penOddEnergy_isWeakSol hR_pos hf3.1 hV_ext hf1.continuous hf2 (hu_crit _),
    fun i j hij ↦ hu_dist _ _ (fun h ↦ hij (Fin.cast_injective hrank.symm h)), hnorm_u,
    fun hS0 i ↦ by simpa [hC_zero hS0] using hnorm_u i⟩

end Papers.arxiv_2212_13300

end

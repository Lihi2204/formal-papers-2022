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


public import Papers.arxiv_2212_13300.MoserEstimates

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Continuity, Exterior Decay, and Positivity Estimates

Formalizes `main.tex` (`arXiv:2212.13300v2`, Section 3):
global De Giorgi continuity, exterior $|x|^{2-N}$ decay, and strong positivity
via an annular Gaussian barrier.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300
open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology
private lemma IsWeakSol.integral_grad_inner_eq {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {u : WeightedD12 N V hV} (hu : IsWeakSol V g u)
    (w : WeightedD12 N V hV) : Integrable (fun
    x ↦ (g x (u.val x) - V x * u.val x) * w.val x) volume ∧ ∫ x, ⟪u.grad x, w.grad x⟫_ℝ = ∫ x, (g x
    (u.val x) - V x * u.val x) * w.val x := by
  obtain ⟨hg, hid⟩ := hu w; have hpot := WeightedD12.integrable_pot_mul_mul u w
  have hu_gr : Integrable (fun x ↦ ⟪u.grad x, w.grad x⟫_ℝ) volume := (memLp_d12Grad
    u.toD12).integrable_inner (memLp_d12Grad w.toD12)
  rw [WeightedD12.inner_eq_integral, integral_add hu_gr hpot] at hid
  rw [show (fun x ↦ (g x (u.val x) - V x * u.val x) * w.val x) =
    fun x ↦ g x (u.val x) * w.val x - V x * u.val x * w.val x by ext x; ring]
  exact ⟨hg.sub hpot, by rw [integral_sub hg hpot]; linarith⟩
/-! ### 2. Moser iteration `L^∞` estimate -/
private lemma holderTriple_ofReal_one {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hq
  exact ⟨by rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hq0.le),
    ← one_div, ← one_div, hpq, ENNReal.ofReal_one, inv_one]⟩

/-! ### 3. Global continuous representative via De Giorgi regularity -/
private theorem ae_abs_le_toReal_eLpNorm_top {N : ℕ} {f : RN N → ℝ} (hf : MemLp f ⊤ volume) :
    ∀ᵐ x : RN N, |f x| ≤ (eLpNorm f ⊤ volume).toReal := by
  have htop : eLpNormEssSup f volume ≠ ⊤ := eLpNorm_exponent_top hf.aestronglyMeasurable ▸
    hf.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
  simpa [toReal_eNorm, ← eLpNorm_exponent_top hf.aestronglyMeasurable] using
    ENNReal.toReal_mono htop hx
/-- Any `L^∞` weak solution with locally bounded `g(x, u(x))` has a unique global continuous
representative on `ℝ^N`. -/
theorem weakSol_exists_continuous_ae_eq_of_local_bound {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot
    N V} {g : RN N → ℝ → ℝ} {u : WeightedD12 N V hV} (hu : IsWeakSol V g u) (hu_top : MemLp u.val ⊤
    volume) (hg_loc : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ᵐ x : RN N, x ∈ ball 0 r → |g x (u.val x)| ≤ C) :
    ∃! u_cont : RN N → ℝ, Continuous u_cont ∧ u.val =ᵐ[volume] u_cont := by
  have hN := hV.dim_ge; let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  let _ : Nontrivial (RN N) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  have hdist := hu.isDistributionalSol; have hu_abs := ae_abs_le_toReal_eLpNorm_top hu_top
  let rhs : RN N → ℝ := fun x ↦ g x (u.val x) - V x * u.val x
  have hloc_ball : ∀ n : ℕ, ∃ fn : RN N → ℝ, ContinuousOn fn (ball (0 : RN N) ((n : ℝ) + 1)) ∧ u.val
    =ᵐ[volume.restrict (ball (0 : RN N) ((n : ℝ) + 1))] fn := fun n ↦ by
    set L : ℝ := (n : ℝ) + 1; have hL : 0 < L := by positivity
    let ΩL : Opens (RN N) := ⟨ball 0 L, isOpen_ball⟩
    let _ : IsFiniteMeasure (volume.restrict (ΩL : Set (RN N))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
    have hu_mem2 : MemLp u.val 2 (volume.restrict (ΩL : Set (RN N))) := (u.memLp_val.mono_measure
      Measure.restrict_le_self).mono_exponent (two_le_d12Exp hN)
    have hg_mem2 : MemLp u.grad 2 (volume.restrict (ΩL : Set (RN N))) := u.memLp_grad.mono_measure
      Measure.restrict_le_self
    let uL : TauCeti.W1p volume ΩL 2 := TauCeti.W1p.mk (hu_mem2.toLp u.val) (hg_mem2.toLp u.grad)
      ((((TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL d12Exp_ne_top (d12Exp_eq hN) u.toD12 ).mono
      (le_top : ΩL ≤ ⊤)).congr_ae hu_mem2.coeFn_toLp.symm).congr_ae_deriv
      (hg_mem2.coeFn_toLp.symm.mono fun _ hx ↦ congrArg (innerSL ℝ) hx))
    obtain ⟨_, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := RN N)
    obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_supp, _, -⟩ := hcut 0 hL.le (by linarith : L < 2 * L)
    let ψ_tf : 𝓓((⊤ : Opens (RN N)), ℝ) := ⟨ψ, hψ_cd, HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (2 * L)) (fun _ hx ↦ hψ_supp (subset_tsupport ψ hx)), subset_univ _⟩
    have hg_meas_L : AEStronglyMeasurable (fun x ↦ g x (u.val x)) (volume.restrict (ΩL : Set (RN
      N))) := by
      refine (((hdist ψ_tf).2.1).aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx ↦ ?_)
      have hψ1 : ψ x = 1 := hψ_one (ball_subset_closedBall hx)
      change g x (d12Val hN u.toD12 x) * ψ x = g x (u.val x); rw [hψ1, mul_one, WeightedD12.val_def]
    obtain ⟨Cg, hCg⟩ := hg_loc L hL
    obtain ⟨CV, hCV⟩ := (isCompact_closedBall (0 : RN N) L).exists_bound_of_continuousOn
      hV.continuous.continuousOn
    have hrhs_K : ∀ K : Set (RN N), IsCompact K → K ⊆ (ΩL : Set (RN N)) → MemLp rhs (N : ℝ≥0)
      (volume.restrict K) := fun K hK hKΩ ↦ by
      let _ : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      have hmeas_K : AEStronglyMeasurable rhs (volume.restrict K) := (hg_meas_L.mono_measure
        (Measure.restrict_mono hKΩ le_rfl)).sub ((hV.continuous.aestronglyMeasurable.mul
        u.memLp_val.aestronglyMeasurable).mono_measure Measure.restrict_le_self)
      refine (memLp_top_of_bound hmeas_K (|Cg| + |CV| * (eLpNorm u.val ⊤ volume).toReal) ?_
        ).mono_exponent le_top
      rw [ae_restrict_iff' hK.measurableSet]; filter_upwards [hCg, hu_abs] with x hxg hxu hxK
      have hxB : x ∈ ball (0 : RN N) L := hKΩ hxK
      have hVx : |V x| ≤ |CV| := (Real.norm_eq_abs (V x) ▸ hCV x (ball_subset_closedBall hxB)).trans
        (le_abs_self CV)
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by
        rw [abs_mul]; exact add_le_add ((hxg hxB).trans (le_abs_self Cg)) (mul_le_mul hVx hxu
          (abs_nonneg _) (abs_nonneg _)))
    have huL_eq : ∀ φ : 𝓓(ΩL, ℝ), ∫ x in ΩL, ⟪TauCeti.W1p.gradient uL x, ∇ (φ : RN N → ℝ) x⟫_ℝ = ∫ x
      in ΩL, rhs x * (φ : RN N → ℝ) x := fun φ ↦ by
      obtain ⟨hint1, hint2, heq⟩ := hdist ⟨(φ : RN N → ℝ), φ.contDiff, φ.hasCompactSupport,
        subset_univ _⟩
      have hint_gr : Integrable (fun x ↦ ⟪u.grad x, ∇ (φ : RN N → ℝ) x⟫_ℝ) volume :=
        (memLp_d12Grad u.toD12).integrable_inner ((φ.contDiff.continuous_gradient
          (by simp)).memLp_of_hasCompactSupport φ.hasCompactSupport.gradient)
      have hint_pot : Integrable (fun x ↦ V x * u.val x * (φ : RN N → ℝ) x) volume := (hint1.sub
        hint_gr).congr (.of_forall fun x ↦ by
          change (⟪u.grad x, ∇ (φ : RN N → ℝ) x⟫_ℝ + V x * u.val x * (φ : RN N → ℝ) x) - ⟪u.grad x,
            ∇ (φ : RN N → ℝ) x⟫_ℝ = V x * u.val x * (φ : RN N → ℝ) x; ring)
      have hg_uL : TauCeti.W1p.gradient uL =ᵐ[volume.restrict (ΩL : Set (RN N))] u.grad := by
        rw [TauCeti.W1p.gradient_mk]; exact hg_mem2.coeFn_toLp
      have hlhs : ∫ x in ΩL, ⟪TauCeti.W1p.gradient uL x, ∇ (φ : RN N → ℝ) x⟫_ℝ = ∫ x, ⟪u.grad x, ∇
        (φ : RN N → ℝ) x⟫_ℝ := (integral_congr_ae (hg_uL.mono fun x hx ↦ congrArg (⟪·, ∇ (φ : RN N →
        ℝ) x⟫_ℝ) hx)).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            have hf0 : fderiv ℝ (φ : RN N → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx
              (φ.tsupport_subset (tsupport_fderiv_subset ℝ h))
            simp [gradient, hf0])
      have hrhs : ∫ x in ΩL, rhs x * (φ : RN N → ℝ) x = ∫ x, (g x (u.val x) * (φ : RN N → ℝ) x - V x
        * u.val x * (φ : RN N → ℝ) x) := by
        rw [show (fun x ↦ rhs x * (φ : RN N → ℝ) x) =
            fun x ↦ g x (u.val x) * (φ : RN N → ℝ) x - V x * u.val x * (φ : RN N → ℝ) x by
          ext x; dsimp [rhs]; ring]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [φ.zero_on_compl hx]
      have hint2' : Integrable (fun x ↦ g x (u.val x) * (φ : RN N → ℝ) x) volume := hint2
      have hadd := integral_add hint_gr hint_pot
      change (∫ x, (⟪u.grad x, ∇ (φ : RN N → ℝ) x⟫_ℝ + V x * u.val x * (φ : RN N → ℝ) x)) = ∫ x, g x
        (u.val x) * (φ : RN N → ℝ) x at heq
      change (∫ x, (⟪u.grad x, ∇ (φ : RN N → ℝ) x⟫_ℝ + V x * u.val x * (φ : RN N → ℝ) x)) =
        _ at hadd
      rw [hlhs, hrhs, integral_sub hint2' hint_pot]; linarith
    obtain ⟨fn, hfn_cont, hfn_ae⟩ :=
      TauCeti.PDE.exists_continuousOn_ae_eq_of_forall_integral_inner_gradient_eq (r := (N : ℝ≥0))
      (by exact_mod_cast (by omega : 2 ≤ N))
      (by rw [finrank_euclideanSpace_fin, NNReal.coe_natCast]
          exact_mod_cast (by omega : N < 2 * N))
      hrhs_K huL_eq
    have hv_uL : u.val =ᵐ[volume.restrict (ΩL : Set (RN N))] TauCeti.W1p.value uL := by
      rw [TauCeti.W1p.value_mk]; exact hu_mem2.coeFn_toLp.symm
    exact ⟨fn, hfn_cont, hv_uL.trans hfn_ae⟩
  choose fn hfn_cont hfn_ae using hloc_ball
  have hfn_agree : ∀ {m n : ℕ}, m ≤ n → EqOn (fn m) (fn n) (ball (0 : RN N) ((m : ℝ) + 1)) := fun {m
    n} hmn ↦ by
    have hsub : ball (0 : RN N) ((m : ℝ) + 1) ⊆ ball (0 : RN N) ((n : ℝ) + 1) := ball_subset_ball
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact Measure.eqOn_open_of_ae_eq ((hfn_ae m).symm.trans (ae_restrict_of_ae_restrict_of_subset
      hsub (hfn_ae n))) isOpen_ball (hfn_cont m) ((hfn_cont n).mono hsub)
  let u_cont : RN N → ℝ := fun x ↦ fn (Nat.floor ‖x‖) x
  have hu_eq_on : ∀ n : ℕ, EqOn u_cont (fn n) (ball (0 : RN N) ((n : ℝ) + 1)) := fun n x hx ↦
    hfn_agree (Nat.lt_succ_iff.mp ((Nat.floor_lt (norm_nonneg x)).mpr
      (by exact_mod_cast mem_ball_zero_iff.mp hx)))
      (mem_ball_zero_iff.mpr (Nat.lt_floor_add_one ‖x‖))
  have hcont : Continuous u_cont := continuous_iff_continuousAt.mpr fun x ↦ ((hfn_cont (Nat.floor
    ‖x‖)).congr (hu_eq_on (Nat.floor ‖x‖))).continuousAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (Nat.lt_floor_add_one ‖x‖)))
  have hae_all : u.val =ᵐ[volume] u_cont := by
    filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ ((ae_restrict_iff' isOpen_ball.measurableSet).mp
      (hfn_ae n)).mono fun x hx hxB ↦ (hx hxB).trans (hu_eq_on n hxB).symm] with x hx
    exact hx (Nat.floor ‖x‖) (mem_ball_zero_iff.mpr (Nat.lt_floor_add_one ‖x‖))
  exact ⟨u_cont, ⟨hcont, hae_all⟩, fun v ⟨hv_cont, hv_ae⟩ ↦ (hv_cont.ae_eq_iff_eq volume hcont).mp
    (hv_ae.symm.trans hae_all)⟩
/-- Under `(g_2)`, any `L^∞` weak solution in `WeightedD12 N V hV` has a unique continuous rep. -/
theorem weakSol_exists_continuous_ae_eq {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {a₁ a₂ p : ℝ} (hg2 : SatisfiesG2 N g a₁ a₂ p) {u : WeightedD12 N V hV}
    (hu : IsWeakSol V g u) (hu_top : MemLp u.val ⊤ volume) :
    ∃! u_cont : RN N → ℝ, Continuous u_cont ∧ u.val =ᵐ[volume]
    u_cont := by
  rcases hg2 with ⟨ha₁, _, hp2, _, hg_bd⟩
  refine weakSol_exists_continuous_ae_eq_of_local_bound hu hu_top fun _ _ ↦ ⟨a₁ * (eLpNorm u.val ⊤
    volume).toReal ^ (p - 1) + a₂, ?_⟩
  filter_upwards [hg_bd, ae_abs_le_toReal_eLpNorm_top hu_top] with x hxg hxu _
  exact (hxg (u.val x)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxu (by linarith)) ha₁.le) le_rfl)
/-! ### 4. Exterior `|x|^{2-N}` decay estimate -/
private lemma memLp_of_cont_and_inv_norm_pow {N k : ℕ} {E : Type*} [NormedAddCommGroup E] {f : RN N
    → E} {R C q : ℝ} (hf : Continuous f) (hR : 0 < R) (hq : 0 < q) (hexp : (finrank ℝ (RN N) : ℝ) <
    (k : ℝ) * q) (hge : ∀ x : RN N, R < ‖x‖ → ‖f x‖ ≤ C * (R / ‖x‖) ^ k) : MemLp f (ENNReal.ofReal
    q) volume := by
  have hmeas : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le]
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : RN N) R).exists_bound_of_continuousOn hf.continuousOn
  let A : ℝ := max (max B 0) C * (1 + R) ^ k; have hA_nn : 0 ≤ A := by positivity
  have hpt : ∀ x : RN N, ‖f x‖ ≤ A * (1 + ‖x‖) ^ (-(k : ℝ)) := fun x ↦ by
    have h1x : 0 < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x _)]
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact mul_le_mul ((hB x (mem_closedBall_zero_iff.mpr hx)).trans ((le_max_left B 0).trans
        (le_max_left _ C))) (pow_le_pow_left₀ h1x.le (by linarith) _) (pow_nonneg h1x.le _)
        (by positivity)
    · have hx_pos : 0 < ‖x‖ := hR.trans hx; have hprod : R / ‖x‖ * (1 + ‖x‖) ≤ 1 + R := by
        have hd : R / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr hx.le
        have he : R / ‖x‖ * (1 + ‖x‖) = R / ‖x‖ + R := by field_simp [hx_pos.ne']
        linarith
      exact (mul_le_mul_of_nonneg_right (hge x hx) (pow_nonneg h1x.le _)).trans (by
        rw [mul_assoc, ← mul_pow]; exact mul_le_mul (le_max_right _ _)
          (pow_le_pow_left₀ (by positivity) hprod _) (by positivity) (by positivity))
  refine ((integrable_one_add_norm hexp).const_mul (A ^ q)).mono' (hmeas.norm.aemeasurable.pow_const
    _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (Real.rpow_le_rpow (norm_nonneg _) (hpt x) hq.le).trans_eq
    (by rw [Real.mul_rpow hA_nn (by positivity), ← Real.rpow_mul (by positivity), neg_mul])
private lemma exists_extDecay_d12 {N : ℕ} (hN : 3 ≤ N) {R : ℝ} (hR : 0 < R) : ∃ (Z : D12 N) (z : RN
    N → ℝ), d12Val hN Z =ᵐ[volume] z ∧ (∀ x, 0 ≤ z x) ∧ (∀ x, ‖x‖ ≤ R → 1 ≤ z x) ∧ (∀ x, R ≤ ‖x‖ → z
    x = (R / ‖x‖) ^ (N - 2) ∧ z x = R ^ (N - 2) * ‖x‖ ^ (2 - (N : ℝ))) := by
  obtain ⟨_, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := RN N)
  obtain ⟨ψ, hψ_cd, hψ_range, hψ_one, hψ_supp, _, -⟩ := hcut 0 (by positivity : 0 ≤ R / 2)
    (by linarith : R / 2 < 3 * R / 4)
  let raw : RN N → ℝ := fun x ↦ R ^ (N - 2) * ‖x‖ ^ (2 - (N : ℝ))
  let z : RN N → ℝ := fun x ↦ ψ x + (1 - ψ x) * raw x
  have hraw_eq : ∀ {x : RN N}, x ≠ 0 → raw x = (R / ‖x‖) ^ (N - 2) := fun {x} _ ↦ by
    dsimp [raw]; rw [show 2 - (N : ℝ) = -(((N - 2 : ℕ) : ℝ)) by
        rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]; ring,
      Real.rpow_neg (norm_nonneg x), Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  have hz_cd : ContDiff ℝ 1 z := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : ‖x‖ < R / 2
    · refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
      have hψ1 : ψ y = 1 := hψ_one (ball_subset_closedBall hy); dsimp [z]; rw [hψ1]; ring
    · have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith [not_lt.mp hx])
      have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
      exact hψ1.contDiffAt.add ((contDiffAt_const.sub hψ1.contDiffAt).mul (contDiffAt_const.mul
        ((contDiffAt_norm ℝ hx0).rpow_const_of_ne (norm_ne_zero_iff.mpr hx0))))
  have hz_eq_ge : ∀ x : RN N, 3 * R / 4 < ‖x‖ → z x = raw x := fun x hx ↦ by
    have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (not_le_of_gt hx)
      (mem_closedBall_zero_iff.mp (hψ_supp h))
    dsimp [z]; rw [hψ0]; ring
  have hz_memLp : MemLp z (d12Exp N) volume := by
    rw [d12Exp_def]; refine memLp_of_cont_and_inv_norm_pow (k := N - 2) (C := 1) hz_cd.continuous hR
      (zero_lt_two.trans (two_lt_sobolevConjugate_two hN)) ?_ fun x hx ↦ ?_
    · rw [finrank_euclideanSpace_fin, TauCeti.sobolevConjugate_def,
        Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat,
        mul_div_cancel₀ _ (sub_pos.mpr (two_lt_cast_of_three_le hN)).ne']
      linarith [show (0 : ℝ) < N by exact_mod_cast (by omega : 0 < N)]
    · rw [hz_eq_ge x (by linarith), hraw_eq (norm_pos_iff.mp (hR.trans hx)),
        Real.norm_of_nonneg (by positivity), one_mul]
  have hgz_memLp : MemLp (∇ z) 2 volume := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_of_cont_and_inv_norm_pow (k := N - 1)
      (C := ((N : ℝ) - 2) / R) (q := 2) (hz_cd.continuous_gradient one_ne_zero) hR zero_lt_two
      (by rw [finrank_euclideanSpace_fin, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          linarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]) fun x hx ↦ by
        have hx_pos : 0 < ‖x‖ := hR.trans hx; have hev : z =ᶠ[𝓝 x] raw := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (by linarith : 3 * R / 4 < ‖x‖)] with y hy; exact hz_eq_ge y hy
        have hfd := ((TauCeti.hasFDerivAt_norm_rpow_of_ne (2 - (N : ℝ)) (norm_pos_iff.mp
          hx_pos)).const_mul (R ^ (N - 2))).congr_of_eventuallyEq hev
        refine le_of_eq ?_; rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd.fderiv, norm_smul,
          norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
          abs_mul, show |2 - (N : ℝ)| = (N : ℝ) - 2 by
            rw [abs_of_nonpos (by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN])]; ring,
          abs_of_nonneg (by positivity), show 2 - (N : ℝ) - 2 = -(N : ℝ) by ring, mul_assoc,
          ← Real.rpow_add_one hx_pos.ne', show -(N : ℝ) + 1 = -(((N - 1 : ℕ) : ℝ)) by
            rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring,
          Real.rpow_neg hx_pos.le, Real.rpow_natCast, div_pow, show R ^ (N - 2) = R ^ (N - 1) / R by
            rw [show N - 1 = (N - 2) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ hR.ne']]
        field_simp [hR.ne', (pow_pos hx_pos (N - 1)).ne']
  obtain ⟨Z, hZ_val, _⟩ := D12.ofContDiff hN hz_cd hz_memLp hgz_memLp
  refine ⟨Z, z, hZ_val, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := hψ_range (mem_range_self x)
    dsimp [z]; nlinarith [show 0 ≤ raw x by dsimp [raw]; positivity]
  · obtain ⟨h0, h1⟩ := hψ_range (mem_range_self x); by_cases h2 : ‖x‖ ≤ R / 2
    · have hψ1 : ψ x = 1 := hψ_one (mem_closedBall_zero_iff.mpr h2); dsimp [z]; rw [hψ1]; linarith
    · have hx_pos : 0 < ‖x‖ := by linarith [not_le.mp h2]
      have hraw_ge1 : 1 ≤ raw x := by
        rw [hraw_eq (norm_pos_iff.mp hx_pos)]; exact one_le_pow₀ ((one_le_div hx_pos).mpr hx)
      dsimp [z]; nlinarith
  · have h2 : z x = raw x := hz_eq_ge x (by linarith)
    exact ⟨h2.trans (hraw_eq (norm_pos_iff.mp (hR.trans_le hx))), h2⟩
private theorem d12_inner_extDecay_eq_zero {N : ℕ} (hN : 3 ≤ N) {R R₁ : ℝ} (hR : 0 < R)
    (hRR₁ : R < R₁) {Z w : D12 N} {z : RN N → ℝ} (hZ_val : d12Val hN Z =ᵐ[volume] z)
    (hz_eq : ∀ x, R ≤ ‖x‖ → z x = R ^ (N - 2) * ‖x‖ ^ (2 - (N : ℝ)))
    (hw_zero : ∀ᵐ x : RN N, x ∈ ball (0 : RN N) R₁ → d12Val hN w x = 0) : ⟪Z, w⟫_ℝ = 0 := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  obtain ⟨Φ, hΦ_supp, hΦ_tend⟩ := D12.exists_testFunction_approx_of_ae_zero_ball hN hR.le hRR₁
    hw_zero
  have htend_in : Tendsto (fun k ↦ ⟪Z, TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (Φ k)⟫_ℝ) atTop (𝓝
    ⟪Z, w⟫_ℝ) := ((innerSL ℝ Z).continuous.tendsto w).comp hΦ_tend
  have hweak_Z : TauCeti.HasWeakFDerivOn volume ⊤ (d12Val hN Z) (fun x ↦ innerSL ℝ (d12Grad Z x)) :=
    TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL d12Exp_ne_top (d12Exp_eq hN) Z
  have hzero_k : ∀ k : ℕ, ⟪Z, TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (Φ k)⟫_ℝ = 0 := fun k ↦ by
    have hg_congr : ∫ x, ⟪d12Grad Z x, d12Grad (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (Φ k)) x⟫_ℝ
      = ∫ x, ⟪∇ (Φ k : RN N → ℝ) x, d12Grad Z x⟫_ℝ := integral_congr_ae ((d12Grad_ofTestFunctionₗ_ae
      (Φ k)).mono fun x hx ↦ by
        dsimp only; rw [hx, real_inner_comm])
    rw [d12_inner_eq_integral, hg_congr]
    have hibp := hweak_Z.integral_laplacian_smul_eq_neg_integral_inner (Φ k)
    have hcongr_Z : ∫ x, Δ (Φ k : RN N → ℝ) x • d12Val hN Z x = ∫ x, Δ (Φ k : RN N → ℝ) x • z x :=
      integral_congr_ae (hZ_val.mono fun x hx ↦ congrArg (Δ (Φ k : RN N → ℝ) x • ·) hx)
    let Ω_ext : Opens (RN N) := ⟨{x | R < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
    let Φ_ext : 𝓓(Ω_ext, ℝ) := ⟨(Φ k : RN N → ℝ), (Φ k).contDiff, (Φ k).hasCompactSupport, hΦ_supp
      k⟩
    let f_pow : RN N → ℝ := fun x ↦ ‖x‖ ^ (2 - Module.finrank ℝ (RN N) : ℝ)
    have hharm : HarmonicOnNhd f_pow Ω_ext := fun _ hx ↦
      TauCeti.harmonicAt_norm_rpow_two_sub_finrank (norm_pos_iff.mp (hR.trans hx))
    have hlap_zero : ∫ x, Δ (Φ k : RN N → ℝ) x • z x = 0 := by
      have hpt_lap : ∀ x : RN N, Δ (Φ k : RN N → ℝ) x • z x = R ^ (N - 2) * (Δ (Φ_ext : RN N → ℝ) x
        • f_pow x) := fun x ↦ by
        change Δ (Φ k : RN N → ℝ) x * z x = R ^ (N - 2) * (Δ (Φ k : RN N → ℝ) x * f_pow x)
        by_cases hx : R < ‖x‖
        · dsimp only [f_pow]; rw [finrank_euclideanSpace_fin, hz_eq x hx.le]; ring
        · have hΔ0 : Δ (Φ k : RN N → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx
            (hΦ_supp k (TauCeti.tsupport_laplacian_subset (Φ k : RN N → ℝ) h))
          rw [hΔ0]; ring
      rw [integral_congr_ae (.of_forall hpt_lap), integral_const_mul,
        hharm.integral_laplacian_smul_eq_zero Φ_ext, mul_zero]
    linarith [hibp, hcongr_Z, hlap_zero]
  exact tendsto_nhds_unique htend_in (tendsto_const_nhds.congr fun k ↦ (hzero_k k).symm)
private theorem weakSol_upper_exterior_decay_ae {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k M : ℝ} (hg1 : SatisfiesG1 N V g R k) {u : WeightedD12 N V hV}
    (hu : IsWeakSol V g u) (hM : 0 ≤ M) (hu_le : ∀ᵐ x : RN N, u.val x ≤ M) :
    ∀ᵐ x : RN N, R ≤ ‖x‖ → u.val x ≤ M * (R / ‖x‖) ^ (N - 2) := by
  have hN := hV.dim_ge; let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · exact hu_le.mono fun _ hx _ ↦ by rw [zero_mul]; exact hx
  have hV_nn := pot_nonneg_of_satisfiesG1 hV.continuous hg1; rcases hg1 with ⟨hR, hk, hg1_ae⟩
  obtain ⟨Z, z, hZ_val, hz_nn, hz_ge1, hz_ge⟩ := exists_extDecay_d12 hN hR
  have hn_bound : ∀ n : ℕ, ∀ᵐ x : RN N, R ≤ ‖x‖ → u.val x ≤ (1 + 1 / ((n : ℝ) + 1)) * M * (R / ‖x‖)
    ^ (N - 2) := fun n ↦ by
    let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
    let c : ℝ := (1 + ε) * M; have hc_pos : 0 < c := by positivity
    have hN2_pos : 0 < (N : ℝ) - 2 := sub_pos.mpr (two_lt_cast_of_three_le hN)
    let R₁ : ℝ := R * (1 + ε) ^ (1 / ((N : ℝ) - 2))
    have hRR₁ : R < R₁ := lt_mul_of_one_lt_right hR (Real.one_lt_rpow (by linarith) (by positivity))
    obtain ⟨w_d12, hw_val, hw_grad⟩ := D12.exists_posPartAbove hN le_rfl (u.toD12 - c • Z)
    have hw_val_eq : d12Val hN w_d12 =ᵐ[volume] fun x ↦ max (u.val x - c * z x) 0 := by
      filter_upwards [hw_val, d12Val_sub_ae hN u.toD12 (c • Z), d12Val_smul_ae hN c Z, hZ_val] with
        x hwx hsub hsm hzx; rw [hwx, sub_zero, hsub, hsm, hzx, WeightedD12.val_def]
    have hw_zero_ball : ∀ᵐ x : RN N, x ∈ ball (0 : RN N) R₁ → d12Val hN w_d12 x = 0 := by
      filter_upwards [hw_val_eq, hu_le] with x hwx hux hxB
      rw [hwx, max_eq_right_iff, sub_nonpos]; have hnorm_lt : ‖x‖ < R₁ := mem_ball_zero_iff.mp hxB
      rcases le_or_gt ‖x‖ R with hxR | hxR
      · exact hux.trans
          ((by nlinarith : M ≤ c).trans (le_mul_of_one_le_right hc_pos.le (hz_ge1 x hxR)))
      · rw [(hz_ge x hxR.le).1]; have hx_pos : 0 < ‖x‖ := hR.trans hxR
        have hdiv_lt : ‖x‖ / R < (1 + ε) ^ (1 / ((N : ℝ) - 2)) := (div_lt_iff₀ hR).mpr
          (by dsimp [R₁] at hnorm_lt; linarith)
        have hpow_lt : (‖x‖ / R) ^ (N - 2) < 1 + ε := by
          calc (‖x‖ / R) ^ (N - 2) = (‖x‖ / R) ^ (((N - 2 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
            _ < ((1 + ε) ^ (1 / ((N : ℝ) - 2))) ^ (((N - 2 : ℕ) : ℝ)) :=
                Real.rpow_lt_rpow (by positivity) hdiv_lt (by exact_mod_cast (by omega : 0 < N - 2))
            _ = 1 + ε := by rw [← Real.rpow_mul (by positivity), Nat.cast_sub (by omega : 2 ≤ N),
                Nat.cast_ofNat, one_div_mul_cancel hN2_pos.ne', Real.rpow_one]
        have h1_lt : 1 < (1 + ε) * (R / ‖x‖) ^ (N - 2) := by
          rw [show (R / ‖x‖) ^ (N - 2) = ((‖x‖ / R) ^ (N - 2))⁻¹ by rw [← inv_pow, inv_div],
            ← div_eq_mul_inv, one_lt_div (pow_pos (div_pos hx_pos hR) _)]; exact hpow_lt
        exact (hux.trans (le_mul_of_one_le_right hM_pos.le h1_lt.le)).trans_eq (by dsimp [c]; ring)
    have hw_mem : MemWeightedD12 N hN V w_d12 := by
      refine MemWeightedD12.of_abs_le hV u.mem (M := 1) (hw_val_eq.mono fun x hwx ↦ ?_)
      rw [hwx, one_mul, abs_of_nonneg (le_max_right _ _)]
      exact (max_le_max (sub_le_self _ (mul_nonneg hc_pos.le (hz_nn x))) le_rfl).trans (max_le
        (le_abs_self _) (abs_nonneg _))
    let wPlus : WeightedD12 N V hV := ⟨w_d12, hw_mem⟩; have hz_orth : ⟪c • Z, w_d12⟫_ℝ = 0 := by
      rw [real_inner_smul_left, d12_inner_extDecay_eq_zero hN hR hRR₁ hZ_val (fun x hx ↦ (hz_ge x
        hx).2) hw_zero_ball, mul_zero]
    have hnorm_w_eq : ‖w_d12‖ ^ 2 = ∫ x, ⟪u.grad x, wPlus.grad x⟫_ℝ := by
      have h1 : ‖w_d12‖ ^ 2 = ⟪u.toD12 - c • Z, w_d12⟫_ℝ := by
        rw [d12_norm_sq_eq_integral, d12_inner_eq_integral]
        refine integral_congr_ae (hw_grad.mono fun x hgx ↦ ?_)
        dsimp only; rw [hgx]; by_cases hp : 0 < d12Val hN (u.toD12 - c • Z) x <;> simp [hp]
      rw [h1, inner_sub_left, hz_orth, sub_zero, d12_inner_eq_integral]; rfl
    have hnsq_np : ‖w_d12‖ ^ 2 ≤ 0 := by
      rw [hnorm_w_eq, (hu.integral_grad_inner_eq wPlus).2]; refine integral_nonpos_of_ae ?_
      filter_upwards [hw_val_eq, hw_zero_ball, hg1_ae] with x hwx hzb hgx; rw [Pi.zero_apply]
      change (g x (u.val x) - V x * u.val x) * d12Val hN w_d12 x ≤ 0
      by_cases hxB : x ∈ ball (0 : RN N) R₁
      · rw [hzb hxB, mul_zero]
      · have hRx : R ≤ ‖x‖ := hRR₁.le.trans (not_lt.mp (mt mem_ball_zero_iff.mpr hxB))
        rw [hwx]; rcases le_or_gt (u.val x - c * z x) 0 with hnp | hpos_d
        · rw [max_eq_right hnp, mul_zero]
        · rw [max_eq_left hpos_d.le]
          have hu_pos : 0 < u.val x := lt_of_le_of_lt (mul_nonneg hc_pos.le (hz_nn x)) (sub_pos.mp
            hpos_d)
          have hg_le : g x (u.val x) ≤ (1 / k) * V x * u.val x := (le_abs_self _).trans
            ((hgx hRx (u.val x)).trans_eq (by rw [abs_of_pos hu_pos]))
          have hcoef : g x (u.val x) - V x * u.val x ≤ 0 := (sub_le_sub_right hg_le _).trans (by
            rw [show 1 / k * V x * u.val x - V x * u.val x = (1 / k - 1) * (V x * u.val x) by ring]
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_one (zero_lt_one.trans
              hk)).mpr hk.le)) (mul_nonneg (hV_nn x hRx) hu_pos.le))
          exact mul_nonpos_of_nonpos_of_nonneg hcoef hpos_d.le
    have hw_eq_zero : w_d12 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnsq_np
      (sq_nonneg _)))
    filter_upwards [hw_val_eq, hw_eq_zero ▸ d12Val_zero_ae hN] with x hwx hz0 hRx
    have hle_c : u.val x ≤ c * z x := sub_nonpos.mp (max_eq_right_iff.mp (hwx.symm.trans hz0))
    rwa [(hz_ge x hRx).1] at hle_c
  filter_upwards [ae_all_iff.mpr hn_bound] with x hx hRx
  have htend : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * M * (R / ‖x‖) ^ (N - 2)) atTop (𝓝 (M *
    (R / ‖x‖) ^ (N - 2))) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const M).mul_const
        ((R / ‖x‖) ^ (N - 2))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (.of_forall fun n ↦ hx n hRx)
/-- **Lemma 3.3 (a.e.)**: under `(g_1)` and `|u| ≤ M` a.e., weak solutions satisfy
`|u(x)| ≤ M (R / ‖x‖)^{N - 2}` a.e. on `{R ≤ ‖x‖}`. -/
theorem weakSol_exterior_decay_ae_of_ae_le {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k M : ℝ} (hg1 : SatisfiesG1 N V g R k) {u : WeightedD12 N V hV}
    (hu : IsWeakSol V g u) (hM : 0 ≤ M) (hu_abs : ∀ᵐ x : RN N, |u.val x| ≤ M) :
    ∀ᵐ x : RN N, R ≤ ‖x‖ → |u.val x| ≤ M *
    (R / ‖x‖) ^ (N - 2) := by
  have hpos_bd := weakSol_upper_exterior_decay_ae hg1 hu hM (hu_abs.mono fun _ hx ↦ (le_abs_self
    _).trans hx)
  have hg1_neg : SatisfiesG1 N V (fun x s ↦ -g x (-s)) R k := ⟨hg1.1, hg1.2.1,
    hg1.2.2.mono fun _ hx hRx s ↦ by rw [abs_neg]; simpa [abs_neg] using hx hRx (-s)⟩
  have hneg_bd := weakSol_upper_exterior_decay_ae hg1_neg hu.neg hM (by
    filter_upwards [WeightedD12.val_neg_ae u, hu_abs] with _ hnx hx
    rw [hnx]; exact (neg_le_abs _).trans hx)
  filter_upwards [hpos_bd, hneg_bd, WeightedD12.val_neg_ae u] with x hp hn hnx hRx
  have hn' := hn hRx; rw [hnx] at hn'; exact abs_le.mpr ⟨by linarith, hp hRx⟩
/-- **Lemma 3.3 (continuous)**: under `(g_1)`, the continuous representative
`u_cont` satisfies `|u_cont x| ≤ M (R / ‖x‖)^{N - 2}` for all `x` with `R ≤ ‖x‖`. -/
theorem weakSol_exterior_decay_cont_of_ae_le {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {R k M : ℝ} (hg1 : SatisfiesG1 N V g R k) {u : WeightedD12 N V hV}
    (hu : IsWeakSol V g u) (hM : 0 ≤ M) (hu_abs : ∀ᵐ x : RN N, |u.val x| ≤ M) {u_cont : RN N → ℝ}
    (hcont : Continuous
    u_cont) (hu_ae : u.val =ᵐ[volume] u_cont) : ∀ x : RN N, R ≤ ‖x‖ → |u_cont x| ≤ M * (R / ‖x‖) ^
    (N - 2) := by
  have hR : 0 < R := hg1.1
  have hae_c : ∀ᵐ x : RN N, R ≤ ‖x‖ → |u_cont x| ≤ M * (R / ‖x‖) ^ (N - 2) := by
    filter_upwards [weakSol_exterior_decay_ae_of_ae_le hg1 hu hM hu_abs, hu_ae] with _ hbd hux hRx
    rw [← hux]; exact hbd hRx
  have hgt_pt : ∀ y : RN N, R < ‖y‖ → |u_cont y| ≤ M * (R / ‖y‖) ^ (N - 2) := fun y hy ↦ by
    by_contra hgt; push Not at hgt; have hy_pow_pos : 0 < ‖y‖ ^ (N - 2) := pow_pos (hR.trans hy) _
    let U : Set (RN N) := {z | R < ‖z‖} ∩ {z | M * R ^ (N - 2) < |u_cont z| * ‖z‖ ^ (N - 2)}
    have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt
      continuous_const ((continuous_abs.comp hcont).mul (continuous_norm.pow (N - 2))))
    have hy_U : y ∈ U := ⟨hy, by
      have hmul := mul_lt_mul_of_pos_right hgt hy_pow_pos
      rwa [div_pow, mul_assoc, div_mul_cancel₀ _ hy_pow_pos.ne'] at hmul⟩
    refine (hU_open.measure_pos volume ⟨y, hy_U⟩).ne' (measure_mono_null (t := {z | ¬ (R ≤ ‖z‖ →
      |u_cont z| ≤ M * (R / ‖z‖) ^ (N - 2))}) (fun z ⟨hzR, hz_lt⟩ h ↦ ?_) (ae_iff.mp hae_c))
    have hz_pow_pos : 0 < ‖z‖ ^ (N - 2) := pow_pos (hR.trans hzR) _
    have hle := mul_le_mul_of_nonneg_right (h hzR.le) hz_pow_pos.le
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ hz_pow_pos.ne'] at hle; exact not_lt.mpr hle hz_lt
  intro x hx; rcases lt_or_eq_of_le hx with hlt | heq
  · exact hgt_pt x hlt
  · have hx_pos : 0 < ‖x‖ := heq ▸ hR; let seq : ℕ → RN N := fun n ↦ (1 + 1 / ((n : ℝ) + 1)) • x
    have hseq_tend : Tendsto seq atTop (𝓝 x) := by
      simpa [seq, one_smul] using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).smul_const x
    have hseq_gt : ∀ n : ℕ, R < ‖seq n‖ := fun n ↦ by
      dsimp [seq]; rw [norm_smul, Real.norm_of_nonneg (by positivity), ← heq]
      nlinarith [mul_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hx_pos]
    exact le_of_tendsto_of_tendsto ((continuous_abs.comp hcont).continuousAt.tendsto.comp hseq_tend)
      ((continuousAt_const.mul ((continuousAt_const.div continuous_norm.continuousAt hx_pos.ne').pow
      (N - 2))).tendsto.comp hseq_tend) (.of_forall fun n ↦ hgt_pt (seq n) (hseq_gt n))
/-- **Lemma 3.3**: under `(V_1)` and `(g_1)`--`(g_2)`, every weak solution
satisfies uniform `L^∞` and exterior `(R / ‖x‖)^{N - 2}` decay estimates (a.e. and continuous). -/
theorem weakSol_exterior_decay {N : ℕ} {V : RN N → ℝ} (hV : IsAdmissiblePot N V) (hV1 : SatisfiesV1
    N V) {a₁ a₂ p k : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hp2 : 2 < p) (hp_lt : p <
    TauCeti.sobolevConjugate N 2) (hk : 1 < k) : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ C₃ ≥ 0, (a₂ = 0 → C₂ = 0) ∧ ∀
    {R : ℝ} {g : RN N → ℝ → ℝ} (_ : SatisfiesG1 N V g R k) (_ : SatisfiesG2 N g a₁ a₂ p) {u :
    WeightedD12 N V hV} (_ : IsWeakSol V g u),
    let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩; let L := ‖WeightedD12.toL2StarL u‖
    let M := (C₁ * L ^ (p - 2) + C₂ * L ^ (p - 1) + C₃) ^
      (1 / (TauCeti.sobolevConjugate N 2 - p)) * (1 + L); (∀ᵐ x : RN N, R ≤ ‖x‖ → |u.val x| ≤ M *
      (R / ‖x‖) ^ (N - 2)) ∧ (∃! u_cont : RN N → ℝ, Continuous u_cont ∧ u.val =ᵐ[volume] u_cont) ∧
      (∀ u_cont : RN N → ℝ, Continuous u_cont → u.val =ᵐ[volume] u_cont → ∀ x : RN N, R ≤ ‖x‖ →
      |u_cont x| ≤ M * (R / ‖x‖) ^ (N - 2)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, ha₂0, hbd⟩ :=
    weakSol_memLp_top_and_bound hV hV1 ha₁ ha₂ hp2 hp_lt hk
  refine ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, ha₂0, fun {R g} hg1 hg2 {u} hu ↦ ?_⟩
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hV.dim_ge⟩
  obtain ⟨hu_top, hu_abs, _⟩ := hbd hg1 hg2 hu
  have hM_nn : 0 ≤ (C₁ * ‖WeightedD12.toL2StarL u‖ ^ (p - 2) +
      C₂ * ‖WeightedD12.toL2StarL u‖ ^ (p - 1) + C₃) ^
        (1 / (TauCeti.sobolevConjugate N 2 - p)) * (1 + ‖WeightedD12.toL2StarL u‖) := by positivity
  exact ⟨weakSol_exterior_decay_ae_of_ae_le hg1 hu hM_nn hu_abs, weakSol_exists_continuous_ae_eq hg2
    hu hu_top, fun _ hcont hu_ae ↦ weakSol_exterior_decay_cont_of_ae_le hg1 hu hM_nn hu_abs hcont
    hu_ae⟩
/-! ### 5. Strong maximum principle via annular Gaussian barrier -/
private theorem exists_shifted_gaussian_annulus_barrier {N : ℕ} (x₁ z₀ : RN N) {r m₀ c₀ : ℝ}
    (hr : 0 < r) (hm₀ : 0 < m₀) (hc₀ : 0 < c₀) (hz₀ : ‖z₀ - x₁‖ = r) :
    ∃ W_tf : 𝓓((⊤ : Opens (RN N)), ℝ), 0 < (W_tf : RN N → ℝ) z₀ ∧
      (∀ x : RN N, ‖x - x₁‖ < 3 * r / 4 → (W_tf : RN N → ℝ) x < m₀) ∧
      (∀ x : RN N, 5 * r / 4 < ‖x - x₁‖ → (W_tf : RN N → ℝ) x ≤ 0) ∧
      (∀ x : RN N, 3 * r / 4 ≤ ‖x - x₁‖ → ‖x - x₁‖ ≤ 5 * r / 4 →
        x ∈ ball x₁ (2 * r) ∧ -Δ (W_tf : RN N → ℝ) x ≤ -c₀ * (W_tf : RN N → ℝ) x) := by
  let r₁ : ℝ := 5 * r / 4; let α : ℝ := (2 * (N : ℝ) + c₀ + 1) / (r ^ 2) + 1
  have hα_ge1 : 1 ≤ α := by
    dsimp [α]; linarith [div_pos (by positivity : 0 < 2 * (N : ℝ) + c₀ + 1) (sq_pos_of_pos hr)]
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
  let ψ_raw : RN N → ℝ := fun x ↦ Real.exp (-α * ‖x - x₁‖ ^ 2) - Real.exp (-α * r₁ ^ 2)
  have hψ_z₀ : 0 < ψ_raw z₀ := by
    dsimp [ψ_raw]; rw [hz₀, sub_pos]; exact Real.exp_lt_exp.mpr (by dsimp [r₁]; nlinarith)
  let ε : ℝ := m₀ / 2; have hε_pos : 0 < ε := half_pos hm₀
  let δ : ℝ := ε * ψ_raw z₀ / 2; have hδ_pos : 0 < δ := half_pos (mul_pos hε_pos hψ_z₀)
  let w_bar : RN N → ℝ := fun x ↦ ε * ψ_raw x - δ
  have hw_bar_cd : ContDiff ℝ (⊤ : ℕ∞) w_bar := ((contDiff_const.mul ((Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).sub
    contDiff_const)).sub contDiff_const)
  obtain ⟨_, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := RN N)
  obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_supp, _, -⟩ := hcut x₁ (by positivity : 0 ≤ 3 * r / 2)
    (by linarith : 3 * r / 2 < 7 * r / 4)
  let w_ext : RN N → ℝ := fun x ↦ χ x * w_bar x
  have hw_ext_cpt : HasCompactSupport w_ext := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x₁ (7 * r / 4)) fun _ hx ↦ hχ_supp
    (subset_tsupport χ (Function.mem_support.mpr fun h0 ↦ hx (by dsimp [w_ext]; rw [h0, zero_mul])))
  refine ⟨⟨w_ext, hχ_cd.mul hw_bar_cd, hw_ext_cpt, subset_univ _⟩, ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx_lo hx_hi ↦ ⟨mem_ball.mpr (by rw [dist_eq_norm]; linarith), ?_⟩⟩
  · have hχz : χ z₀ = 1 := hχ_one (mem_closedBall.mpr (by rw [dist_eq_norm, hz₀]; linarith))
    change 0 < w_ext z₀; rw [show w_ext z₀ = δ by dsimp [w_ext, w_bar, δ]; rw [hχz]; ring]
    exact hδ_pos
  · have hχ1 : χ x = 1 := hχ_one (mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))
    have hexp1 : Real.exp (-α * ‖x - x₁‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [sq_nonneg ‖x - x₁‖])
    have hψ_le : ψ_raw x ≤ 1 := by dsimp [ψ_raw]; linarith [Real.exp_pos (-α * r₁ ^ 2)]
    change w_ext x < m₀; dsimp [w_ext, w_bar, ε]; rw [hχ1, one_mul]
    linarith [hδ_pos, hm₀, mul_le_of_le_one_right (half_pos hm₀).le hψ_le]
  · have hψ_np : ψ_raw x ≤ 0 := by
      dsimp [ψ_raw, r₁]; rw [sub_nonpos]
      exact Real.exp_le_exp.mpr (by nlinarith [pow_lt_pow_left₀ hx (by positivity) two_ne_zero])
    exact mul_nonpos_of_nonneg_of_nonpos (hχ_range (mem_range_self x)).1
      (by dsimp [w_bar]; nlinarith)
  · have hU_open : IsOpen {y : RN N | r / 2 < ‖y - x₁‖ ∧ ‖y - x₁‖ < 3 * r / 2} := (isOpen_lt
      continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter (isOpen_lt
      (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
    have hev_w : w_ext =ᶠ[𝓝 x] w_bar := by
      filter_upwards [hU_open.mem_nhds ⟨by linarith, by linarith⟩] with y hy
      have hχy : χ y = 1 := hχ_one (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy.2.le))
      dsimp [w_ext]; rw [hχy, one_mul]
    change -Δ w_ext x ≤ -c₀ * w_ext x
    rw [(laplacian_congr_nhds hev_w).eq_of_nhds, hev_w.self_of_nhds]
    let ρ : ℝ → ℝ := fun t ↦ ε * (Real.exp (-α * t) - Real.exp (-α * r₁ ^ 2)) - δ
    have hρ_cd : ContDiff ℝ 2 ρ := ((contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_const.mul
      contDiff_id)).sub contDiff_const)).sub contDiff_const)
    have hlin : ∀ t, HasDerivAt (fun s ↦ -α * s) (-α) t := fun t ↦ by
      simpa [mul_one] using (hasDerivAt_id t).const_mul (-α)
    have hd1 : ∀ t, HasDerivAt ρ (ε * (-α * Real.exp (-α * t))) t := fun t ↦
      (((((Real.hasDerivAt_exp _).comp t (hlin t)).sub_const _).const_mul ε).sub_const δ
      ).congr_deriv (by ring)
    have hderiv1 : deriv ρ = fun t ↦ -(ε * α) * Real.exp (-α * t) :=
      funext fun t ↦ by rw [(hd1 t).deriv]; ring
    have hd2 : ∀ t, HasDerivAt (deriv ρ) (ε * α ^ 2 * Real.exp (-α * t)) t := fun t ↦ by
      rw [hderiv1]
      exact (((Real.hasDerivAt_exp _).comp t (hlin t)).const_mul (-(ε * α))).congr_deriv (by ring)
    have hlap_bar : Δ w_bar x = (4 * α ^ 2 * ‖x - x₁‖ ^ 2 - 2 * (N : ℝ) * α) * ε * Real.exp (-α * ‖x
      - x₁‖ ^ 2) := by
      rw [show w_bar = fun y ↦ (fun z ↦ ρ (‖z‖ ^ 2)) (y + (-x₁)) by
          ext y; simp [w_bar, ψ_raw, ρ, sub_eq_add_neg],
        TauCeti.laplacian_comp_add_right (fun z : RN N ↦ ρ (‖z‖ ^ 2)) (-x₁)]
      dsimp only; rw [hρ_cd.laplacian_comp_norm_sq (x + -x₁), finrank_euclideanSpace_fin,
        show x + -x₁ = x - x₁ from (sub_eq_add_neg x x₁).symm, (hd2 (‖x - x₁‖ ^ 2)).deriv, hderiv1]
      ring
    rw [hlap_bar]; have hα_r : 2 * (N : ℝ) + c₀ ≤ α * r ^ 2 := by
      have heq_r : α * r ^ 2 = 2 * (N : ℝ) + c₀ + 1 + r ^ 2 := by
        dsimp [α]; field_simp [(sq_pos_of_pos hr).ne']
      linarith [sq_pos_of_pos hr]
    have hquad : 4 * α ^ 2 * ‖x - x₁‖ ^ 2 - 2 * (N : ℝ) * α - c₀ ≥ 0 := by
      have h4 : 4 * α ^ 2 * ‖x - x₁‖ ^ 2 ≥ α * (α * r ^ 2) := by
        nlinarith [sq_nonneg α,
          pow_le_pow_left₀ (by positivity : 0 ≤ r / 2) (by linarith : r / 2 ≤ ‖x - x₁‖) 2]
      linarith [mul_le_mul_of_nonneg_left hα_r hα_pos.le, le_mul_of_one_le_left hc₀.le hα_ge1]
    dsimp [w_bar, ψ_raw]
    nlinarith [mul_nonneg (mul_nonneg hquad hε_pos.le) (Real.exp_pos (-α * ‖x - x₁‖ ^ 2)).le,
      mul_pos hε_pos (mul_pos hc₀ (Real.exp_pos (-α * r₁ ^ 2))), mul_pos hc₀ hδ_pos]
/-- **Strong maximum principle (local form)**: a nontrivial a.e.-nonnegative weak solution with
continuous representative `u_cont` and local linear lower bound on `g` satisfies `0 < u_cont`. -/
theorem weakSol_pos_everywhere_of_local_lower {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {u : WeightedD12 N V hV} (hu_sol : IsWeakSol V g u) (hu_ne : u ≠ 0)
    (hu_nn : ∀ᵐ x :
    RN N, 0 ≤ u.val x) {u_cont : RN N → ℝ} (hcont : Continuous u_cont) (hu_ae : u.val =ᵐ[volume]
    u_cont) (hg_loc : ∀ (x₁ : RN N) (r : ℝ), 0 < r → ∃ C_loc ≥ 0, ∀ᵐ x : RN N, x ∈ ball x₁ r →
    -C_loc * u_cont x ≤ g x (u.val x)) : ∀ x : RN N, 0 < u_cont x := by
  have hN := hV.dim_ge; let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  have hu_cont_nn : ∀ x : RN N, 0 ≤ u_cont x := fun x ↦ by
    by_contra hlt; push Not at hlt; have hae_c : ∀ᵐ y : RN N, 0 ≤ u_cont y := by
      filter_upwards [hu_ae, hu_nn] with _ hy1 hy2; linarith
    exact ((isOpen_lt hcont continuous_const).measure_pos volume ⟨x, hlt⟩).ne'
      (by simpa only [not_le] using ae_iff.mp hae_c)
  obtain ⟨y₀, hy₀_pos⟩ : ∃ y₀ : RN N, 0 < u_cont y₀ := by
    by_contra hall; push Not at hall; apply hu_ne; refine WeightedD12.ext (D12.ext_val hN ?_)
    filter_upwards [hu_ae, d12Val_zero_ae hN] with x hx h0
    rw [← WeightedD12.val_def, hx, le_antisymm (hall x) (hu_cont_nn x), WeightedD12.toD12_zero, h0,
      Pi.zero_apply]
  intro x_target; rcases lt_or_eq_of_le (hu_cont_nn x_target) with hpos_t | hzero_t
  · exact hpos_t
  exfalso
  obtain ⟨z₀, ⟨hz₀_Z, hz₀_cb⟩, hz₀_min⟩ := ((isCompact_closedBall y₀ (dist x_target y₀)).inter_left
    (isClosed_eq hcont continuous_const) ).exists_isMinOn ⟨x_target, hzero_t.symm,
    mem_closedBall.mpr le_rfl⟩ (continuous_const.dist continuous_id).continuousOn
  have hz₀_min_Z : ∀ z, u_cont z = 0 → dist y₀ z₀ ≤ dist y₀ z := fun z hz ↦ by
    rcases le_or_gt (dist z y₀) (dist x_target y₀) with hle | hgt
    · exact isMinOn_iff.mp hz₀_min z ⟨hz, mem_closedBall.mpr hle⟩
    · exact (dist_comm y₀ z₀).trans_le ((mem_closedBall.mp hz₀_cb).trans (dist_comm y₀ z ▸ hgt.le))
  have hd_pos : 0 < dist y₀ z₀ := dist_pos.mpr fun heq ↦ by
    have h0 : u_cont z₀ = 0 := hz₀_Z; rw [← heq] at h0; linarith
  have hball_pos : ∀ x ∈ ball y₀ (dist y₀ z₀), 0 < u_cont x := fun x hx ↦ (lt_or_eq_of_le
    (hu_cont_nn x)).resolve_right fun hz ↦ not_le_of_gt (dist_comm x y₀ ▸ mem_ball.mp hx) (hz₀_min_Z
    x hz.symm)
  let x₁ : RN N := (1 / 2 : ℝ) • (y₀ + z₀); let r : ℝ := dist y₀ z₀ / 2
  have hr_pos : 0 < r := half_pos hd_pos; have hz₀_x₁ : ‖z₀ - x₁‖ = r := by
    rw [show z₀ - x₁ = (1 / 2 : ℝ) • (z₀ - y₀) by dsimp [x₁]; rw [smul_add]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm]; dsimp [r]; ring
  have hx₁_y₀ : dist x₁ y₀ = r := by
    rw [dist_eq_norm, show x₁ - y₀ = z₀ - x₁ by dsimp [x₁]; rw [smul_add]; module, hz₀_x₁]
  have hcb_sub : closedBall x₁ (3 * r / 4) ⊆ ball y₀ (dist y₀ z₀) := fun x hx ↦ mem_ball.mpr
    (by dsimp [r] at hx hx₁_y₀; linarith [mem_closedBall.mp hx, dist_triangle x x₁ y₀])
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := (isCompact_closedBall x₁ (3 * r / 4)).exists_isMinOn
    (nonempty_closedBall.mpr (by positivity)) hcont.continuousOn
  obtain ⟨MV_raw, hMV_raw⟩ := (isCompact_closedBall x₁ (2 * r)).exists_bound_of_continuousOn
    hV.continuous.continuousOn
  obtain ⟨C_loc, hC_loc_nn, hC_loc⟩ := hg_loc x₁ (2 * r) (by positivity); set MV : ℝ := max MV_raw 0
  have hV_le : ∀ x ∈ closedBall x₁ (2 * r), V x ≤ MV := fun x hx ↦ (le_abs_self (V x)).trans
    ((Real.norm_eq_abs (V x) ▸ hMV_raw x hx).trans (le_max_left _ _))
  obtain ⟨W_tf, hW_z₀, hW_in, hW_out, hW_ann⟩ := exists_shifted_gaussian_annulus_barrier x₁ z₀
    hr_pos (hball_pos p_min (hcb_sub hp_min_mem)) (by positivity : 0 < MV + C_loc + 1) hz₀_x₁
  let W : WeightedD12 N V hV := WeightedD12.ofTestFunctionₗ hV W_tf
  let v_pos : WeightedD12 N V hV := (W - u).posPart
  have hv_val_ae : v_pos.val =ᵐ[volume] fun x ↦ max ((W_tf : RN N → ℝ) x - u_cont x) 0 := by
    filter_upwards [(W - u).val_posPart_ae, WeightedD12.val_sub_ae W u,
      WeightedD12.val_ofTestFunctionₗ_ae hV W_tf, hu_ae] with x hp hs hw hu_x
    change (W - u).posPart.val x = _; rw [hp, hs, hw, hu_x]
  have hv_grad_ae : v_pos.grad =ᵐ[volume] fun x ↦ {y | 0 < (W - u).val y}.indicator (fun y ↦ ∇ (W_tf
    : RN N → ℝ) y - u.grad y) x := by
    filter_upwards [(W - u).grad_posPart_ae, WeightedD12.grad_sub_ae W u,
      WeightedD12.grad_ofTestFunctionₗ_ae hV W_tf] with x hp hs hw
    change (W - u).posPart.grad x = _; rw [hp]
    by_cases hx : 0 < (W - u).val x <;> [rw [indicator_of_mem hx, indicator_of_mem hx, hs, hw];
      rw [indicator_of_notMem hx, indicator_of_notMem hx]]
  have hibp : ∫ x, ⟪∇ (W_tf : RN N → ℝ) x, v_pos.grad x⟫_ℝ = ∫ x, (-Δ (W_tf : RN N → ℝ) x) *
    v_pos.val x := by
    have hweak_v : TauCeti.HasWeakFDerivOn volume ⊤ v_pos.val (fun x ↦ innerSL ℝ (v_pos.grad x)) :=
      TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL d12Exp_ne_top (d12Exp_eq hN) v_pos.toD12
    rw [show (∫ x, (-Δ (W_tf : RN N → ℝ) x) * v_pos.val x) =
        -∫ x, Δ (W_tf : RN N → ℝ) x • v_pos.val x by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun _ ↦ neg_mul _ _),
      hweak_v.integral_laplacian_smul_eq_neg_integral_inner W_tf, neg_neg]
  obtain ⟨hint_gp, hu_eq⟩ := hu_sol.integral_grad_inner_eq v_pos
  have hint_ugrad : Integrable (fun x ↦ ⟪u.grad x, v_pos.grad x⟫_ℝ) volume := (memLp_d12Grad
    u.toD12).integrable_inner (memLp_d12Grad v_pos.toD12)
  have hint_wgrad : Integrable (fun x ↦ ⟪∇ (W_tf : RN N → ℝ) x, v_pos.grad x⟫_ℝ) volume :=
    ((W_tf.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      W_tf.hasCompactSupport.gradient).integrable_inner (memLp_d12Grad v_pos.toD12)
  let q_conj : ℝ≥0∞ := ENNReal.ofReal (TauCeti.sobolevConjugate N 2 / (TauCeti.sobolevConjugate N 2
    - 1))
  have hint_lap : Integrable (fun x ↦ (-Δ (W_tf : RN N → ℝ) x) * v_pos.val x) volume := by
    have h2s := two_lt_sobolevConjugate_two hN
    let _ : ENNReal.HolderTriple q_conj (d12Exp N) 1 := by
      dsimp [q_conj]; rw [d12Exp_def]
      exact holderTriple_ofReal_one ((one_lt_div (by linarith)).mpr (by linarith)) (one_lt_two.trans
        h2s) (by field_simp [show TauCeti.sobolevConjugate N 2 ≠ 0 by linarith]; ring)
    exact (((W_tf.contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      ).continuous_laplacian.neg).memLp_of_hasCompactSupport (p := q_conj)
        W_tf.hasCompactSupport.laplacian.neg).integrable_mul v_pos.memLp_val
  have hcomb : ∫ x, ‖v_pos.grad x‖ ^ 2 = ∫ x, (-Δ (W_tf : RN N → ℝ) x + V x * u.val x - g x (u.val
    x)) * v_pos.val x := by
    have hgrad_sq : ∫ x, ‖v_pos.grad x‖ ^ 2 = ∫ x, (⟪∇ (W_tf : RN N → ℝ) x, v_pos.grad x⟫_ℝ -
      ⟪u.grad x, v_pos.grad x⟫_ℝ) := integral_congr_ae (hv_grad_ae.mono fun x hx ↦ by
        dsimp only; rw [← inner_sub_left, hx]; by_cases hp : 0 < (W - u).val x <;> simp [hp])
    rw [hgrad_sq, integral_sub hint_wgrad hint_ugrad, hibp, hu_eq, ← integral_sub hint_lap hint_gp]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  have hgrad_le_zero : ∫ x, ‖v_pos.grad x‖ ^ 2 ≤ 0 := by
    rw [hcomb]; refine integral_nonpos_of_ae ?_
    filter_upwards [hv_val_ae, hu_ae, hC_loc] with x hvx hux hgx; rw [Pi.zero_apply, hvx]
    by_cases h_ann : 3 * r / 4 ≤ ‖x - x₁‖ ∧ ‖x - x₁‖ ≤ 5 * r / 4
    · obtain ⟨hx_ball2, hlap_x⟩ := hW_ann x h_ann.1 h_ann.2
      have hV_x : V x * u.val x ≤ MV * u_cont x := hux.symm ▸ mul_le_mul_of_nonneg_right (hV_le x
        (ball_subset_closedBall hx_ball2)) (hu_cont_nn x)
      have hsum_x : -Δ (W_tf : RN N → ℝ) x + V x * u.val x - g x (u.val x) ≤ -(MV + C_loc + 1) *
        ((W_tf : RN N → ℝ) x - u_cont x) := by
        linarith [hgx hx_ball2, hu_cont_nn x]
      rcases le_or_gt ((W_tf : RN N → ℝ) x - u_cont x) 0 with hnp | hpos_d
      · rw [max_eq_right hnp, mul_zero]
      · rw [max_eq_left hpos_d.le]; have hc₀_pos : 0 < MV + C_loc + 1 := by positivity
        exact (mul_le_mul_of_nonneg_right hsum_x hpos_d.le).trans
          (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hpos_d.le)
    · rw [not_and_or, not_le, not_le] at h_ann
      have hw_np : (W_tf : RN N → ℝ) x - u_cont x ≤ 0 := by
        rcases h_ann with h_in | h_out
        · linarith [hW_in x h_in,
            isMinOn_iff.mp hp_min x (mem_closedBall.mpr (by rw [dist_eq_norm]; exact h_in.le))]
        · linarith [hW_out x h_out, hu_cont_nn x]
      rw [max_eq_right hw_np, mul_zero]
  have hv_zero_d12 : v_pos.toD12 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by rw [d12_norm_sq_eq_integral]; exact hgrad_le_zero) (sq_nonneg _)))
  have hv_zero_pt : ∀ x, max ((W_tf : RN N → ℝ) x - u_cont x) 0 = 0 := congrFun
    ((((W_tf.continuous.sub hcont).max continuous_const).ae_eq_iff_eq volume continuous_const).mp
      (hv_val_ae.symm.trans (by rw [WeightedD12.val_def, hv_zero_d12]; exact d12Val_zero_ae hN)))
  have h0 : u_cont z₀ = 0 := hz₀_Z
  linarith [hv_zero_pt z₀, show 0 < max ((W_tf : RN N → ℝ) z₀ - u_cont z₀) 0 by
    rw [h0, sub_zero, max_eq_left hW_z₀.le]; exact hW_z₀]
/-- **Strong maximum principle**: any nontrivial a.e.-nonnegative `L^∞` weak solution with
continuous representative `u_cont` and `g(x, s) ≥ -C_loc * s` on balls satisfies `0 < u_cont`. -/
theorem weakSol_pos_everywhere_of_nonneg_ne_zero {N : ℕ} {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {g : RN N → ℝ → ℝ} {u : WeightedD12 N V hV} (hu_sol : IsWeakSol V g u) (hu_ne : u ≠ 0)
    (hu_nn : ∀ᵐ
    x : RN N, 0 ≤ u.val x) (hu_top : MemLp u.val ⊤ volume) {u_cont : RN N → ℝ} (hcont : Continuous
    u_cont) (hu_ae : u.val =ᵐ[volume] u_cont) (hg_lin : ∀ (x₁ : RN N) (r : ℝ), 0 < r → ∃ C_loc ≥ 0,
    ∀ᵐ x : RN N, x ∈ ball x₁ r → ∀ s : ℝ, 0 ≤ s → s ≤ (eLpNorm u.val ⊤ volume).toReal → -C_loc * s ≤
    g x s) : ∀ x : RN N, 0 < u_cont x := by
  have hu_le := (ae_abs_le_toReal_eLpNorm_top hu_top).mono fun _ hx ↦ (le_abs_self _).trans hx
  refine weakSol_pos_everywhere_of_local_lower hu_sol hu_ne hu_nn hcont hu_ae fun x₁ r hr ↦ ?_
  obtain ⟨C_loc, hC_nn, hC⟩ := hg_lin x₁ r hr; refine ⟨C_loc, hC_nn, ?_⟩
  filter_upwards [hC, hu_ae, hu_nn, hu_le] with x hx hux hnn hle hxB
  rw [← hux]; exact hx hxB (u.val x) hnn hle
end Papers.arxiv_2212_13300

end

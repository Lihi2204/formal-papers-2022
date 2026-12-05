module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04406.RadiiAndReduction

import PaperLib.Geometry.Sphere.AsymptoticCovering
import PaperLib.Geometry.SpherePacking.BlichfeldtCounting
import PaperLib.Geometry.SpherePacking.LatticeDensity
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.Dirichlet
import Papers.arxiv_2211_04406.Preliminaries
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Lower Bounds via Reduction to Sphere Packing

This module formalizes Section 13 (`\label{sec:lb-blachman-few}`) of `arXiv:2211.04406` under
standard Lean axioms:

1. **Sphere-packing-to-multiple-packing reductions (`\label{lem:pack-to-multipack}`,
   `\label{lem:pack-to-avgrad-multipack}`)**: every `(N, 1)`-sphere packing (equivalently
   pairwise separation `> 2 √(n N)`) is both an `(N', L - 1)`-average-radius packing and an
   `(N', L)`-average-radius packing (as well as regular multiple packings) for every `L ≥ 2` and
   `N' ≤ (2 * (L - 1) / L) * N`, in both unbounded and bounded settings.
2. **Bounded Blachman–Few lower bounds (`\label{thm:gv}`, `\label{thm:lb-blachman-few}`,
   `\label{thm:lb-blachman-few-avgrad}`)**: Blachman's (1962) spherical packing lower bound via
   `Metric.exists_blachman_spherical_packing` and its dilation to `L ≥ 2` for both
   `boundedAvgRadCapacity` and `boundedCapacity`.
3. **Unbounded Minkowski and Blachman–Few lower bounds (`\label{thm:gv-unbdd}`,
   `\label{thm:lb-blachman-few-unbdd}`, `\label{thm:lb-blachman-few-avgrad-unbdd}`)**: Minkowski's
   unbounded sphere-packing density lower bound `(1 / 2) * log (1 / (8πeN))` deduced from
   `EuclideanGeometry.exists_unimodularLattice_spherePacking_ball_density` and fundamental-domain
   counting, together with its dilation to `L ≥ 2`.
4. **Section 13 remarks**: `L → ∞` limits, `L = 2` recovery, Plotkin-point vanishing, and
   `N → 0⁺` divergence of the bounded and unbounded Blachman–Few bounds.

## Main declarations

- `Papers.«arxiv-2211.04406».pack_to_avgrad_multipack_unbounded`,
  `Papers.«arxiv-2211.04406».pack_to_avgrad_multipack`: average-radius sphere-packing reductions
  (`\label{lem:pack-to-avgrad-multipack}`).
- `Papers.«arxiv-2211.04406».pack_to_multipack_unbounded`,
  `Papers.«arxiv-2211.04406».pack_to_multipack`: regular multiple-packing reductions
  (`\label{lem:pack-to-multipack}`).
- `Papers.«arxiv-2211.04406».gv_bounded_sphere_packing_codes`,
  `Papers.«arxiv-2211.04406».gv_bounded_sphere_packing`: Blachman's spherical packing lower bound
  (`\label{thm:gv}`).
- `Papers.«arxiv-2211.04406».lb_blachman_few_avgrad`, `Papers.«arxiv-2211.04406».lb_blachman_few`:
  bounded Blachman–Few lower bounds (`\label{thm:lb-blachman-few-avgrad}`,
  `\label{thm:lb-blachman-few}`).
- `Papers.«arxiv-2211.04406».gv_unbounded_sphere_packing`: Minkowski's unbounded sphere-packing
  lower bound (`\label{thm:gv-unbdd}`).
- `Papers.«arxiv-2211.04406».lb_blachman_few_avgrad_unbounded`,
  `Papers.«arxiv-2211.04406».lb_blachman_few_unbounded`: unbounded Blachman–Few lower bounds
  (`\label{thm:lb-blachman-few-avgrad-unbdd}`, `\label{thm:lb-blachman-few-unbdd}`).

## Source correspondence

Corresponds to Section 13 (`\label{sec:lb-blachman-few}`, `\label{sec:lb-blachman-few-bdd}`,
`\label{sec:lb-blachman-few-unbdd}`, `\label{sec:lb-blachman-few-avgrad}`,
`\label{lem:pack-to-multipack}`, `\label{thm:gv}`, `\label{thm:lb-blachman-few}`,
`\label{thm:gv-unbdd}`, `\label{thm:lb-blachman-few-unbdd}`,
`\label{lem:pack-to-avgrad-multipack}`, `\label{thm:lb-blachman-few-avgrad}`,
`\label{thm:lb-blachman-few-avgrad-unbdd}`, and both Section 13 remarks) of `arXiv:2211.04406`.

## Formalization notes

None in this module. Note that `\label{lem:pack-to-multipack}` and
`\label{lem:pack-to-avgrad-multipack}` state `(P, N', L)` in the lemma lines while their proof
establishes the stronger `(P, N', L - 1)` property (used in `\label{thm:lb-blachman-few}` and
`\label{thm:lb-blachman-few-avgrad}`); both the stronger `(L - 1)` conclusion and the literal `L`
conclusion are proved here.
-/

namespace Papers.arxiv_2211_04406

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal MatrixGroups Pointwise

/-! ### Private Arithmetic, Zeta, and Fundamental-Domain Helpers -/

private lemma offDiag_univ_card_real (L : ℕ) :
    (((Finset.univ : Finset (Fin L)).offDiag.card : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self L),
    Nat.cast_mul]; ring

private lemma smul_closedBall_zero_one {n : ℕ} {K : ℝ} (hK : 0 < K) :
    K • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) K := by
  ext x; simp only [Set.mem_smul_set, mem_closedBall_zero_iff]
  refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun hx ↦ ⟨K⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hK.ne',
    one_smul]⟩⟩
  · subst h; rw [norm_smul, Real.norm_of_nonneg hK.le]; nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK.le), inv_mul_le_iff₀ hK]; simpa using hx

private lemma one_le_riemannZeta_re_nat {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ (riemannZeta (n : ℂ)).re := by
  have hn1 : (1 : ℝ) < ((n : ℂ)).re := by
    simpa using (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < (n : ℝ))
  have hsum : HasSum (fun k : ℕ ↦ 1 / (k : ℂ) ^ (n : ℂ)) (riemannZeta (n : ℂ)) :=
    (zeta_eq_tsum_one_div_nat_cpow hn1).symm ▸ (Complex.summable_one_div_nat_cpow.2 hn1).hasSum
  have hre := Complex.reCLM.hasSum hsum
  have hnn : ∀ k : ℕ, 0 ≤ (1 / (k : ℂ) ^ (n : ℂ)).re := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Nat.cast_zero, Complex.zero_cpow (by exact_mod_cast (by omega : n ≠ 0)), div_zero,
        Complex.zero_re]
    · rw [Complex.cpow_natCast, show (1 : ℂ) / (k : ℂ) ^ n = (((1 / (k : ℝ) ^ n : ℝ)) : ℂ) by
        push_cast; rfl, Complex.ofReal_re]; positivity
  simpa using (hre.summable.le_tsum 1 fun k _ ↦ hnn k).trans_eq hre.tsum_eq

private lemma exists_zspan_basis_of_smul_unimodular {n : ℕ} (g : SL(n, ℝ)) {s : ℝ} (hs : 0 < s) :
    ∃ v : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin n))) =
        s • (Dynamics.unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin n))) ∧
      volume.real (ZSpan.fundamentalDomain v) = s ^ n := by
  let eLp : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let LgPi : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin g.1) (Matrix.mulVecLin g⁻¹.1)
      (LinearMap.ext fun x ↦ by
        dsimp [Matrix.mulVecLin]
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, g.2, one_smul, Matrix.one_mulVec])
      (LinearMap.ext fun x ↦ by
        dsimp [Matrix.mulVecLin]
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, g.2, one_smul, Matrix.one_mulVec])
  let Lg : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    eLp.trans (LgPi.trans eLp.symm)
  let v₀ : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let v₁ := v₀.map Lg
  let v := v₁.unitsSMul (fun _ ↦ Units.mk0 s hs.ne')
  have hvec : ∀ z : Fin n → ℤ,
      ∑ j : Fin n, z j • v₁ j = WithLp.toLp 2 (g.1.mulVec (fun j : Fin n ↦ (z j : ℝ))) := fun z ↦ by
    have hsum0 : WithLp.toLp 2 (fun j : Fin n ↦ (z j : ℝ)) = ∑ j : Fin n, (z j : ℝ) • v₀ j := by
      ext k; simp [v₀, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply, Pi.single_apply]
    have h1 : ∑ j : Fin n, z j • v₁ j = Lg (WithLp.toLp 2 (fun j : Fin n ↦ (z j : ℝ))) := by
      rw [hsum0, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Int.cast_smul_eq_zsmul ℝ]; rfl
    exact h1
  have hspan_v₁ : (Submodule.span ℤ (Set.range v₁) : Set (EuclideanSpace ℝ (Fin n))) =
      (Dynamics.unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x; simp only [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun,
      Dynamics.mem_unimodularLatticeOfMatrix_iff]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, (hvec z).symm.trans hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, (hvec z).trans hz⟩⟩
  have hspan_v : (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin n))) =
      s • (Dynamics.unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← hspan_v₁]; ext x
    simp only [SetLike.mem_coe, Set.mem_smul_set, Submodule.mem_span_range_iff_exists_fun,
      v, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨∑ i, z i • v₁ i, ⟨z, rfl⟩, ?_⟩, fun ⟨_, ⟨z, rfl⟩, hz⟩ ↦ ⟨z, ?_⟩⟩
    · simp only [Finset.smul_sum, smul_comm s, hz]
    · simp only [Finset.smul_sum, smul_comm s] at hz; exact hz
  have hvol_v₀ : volume.real (ZSpan.fundamentalDomain v₀) = 1 := by
    have hpre : WithLp.toLp 2 ⁻¹' ZSpan.fundamentalDomain v₀ =
        ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n)) := by
      ext c; simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, v₀,
        EuclideanSpace.basisFun_toBasis]; rfl
    have hvol : volume (ZSpan.fundamentalDomain v₀) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
          (ZSpan.fundamentalDomain_measurableSet v₀).nullMeasurableSet, hpre,
        ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
      simp [Real.volume_Ico]
    rw [measureReal_def, hvol, ENNReal.toReal_one]
  have hvol_v₁ : volume.real (ZSpan.fundamentalDomain v₁) = 1 := by
    rw [ZSpan.measureReal_fundamentalDomain v₁ volume v₀, hvol_v₀, mul_one, Module.Basis.det_apply]
    have hmat : v₀.toMatrix v₁ = g.1 := by
      ext i j; rw [Module.Basis.toMatrix_apply]; change (v₁ j).ofLp i = g.1 i j
      simp [v₁, v₀, Lg, LgPi, eLp, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply]
    rw [hmat, g.2, abs_one]
  exact ⟨v, hspan_v, by rw [EuclideanGeometry.volume_real_zspan_fundamentalDomain_smul v₁ hs,
    hvol_v₁, mul_one]⟩

private lemma volume_ball_sub_le_encard_mul_covolume {n : ℕ}
    (v : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {D K : ℝ}
    (hFD : ZSpan.fundamentalDomain v ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) D) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - D)) ≤
      ENat.toENNReal (((Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin n))) ∩
        closedBall 0 K).encard) * volume (ZSpan.fundamentalDomain v) := by
  classical
  let G := (Submodule.span ℤ (Set.range v)).toAddSubgroup
  let Λ : Set (EuclideanSpace ℝ (Fin n)) := (G : Set (EuclideanSpace ℝ (Fin n)))
  let F := ZSpan.fundamentalDomain v
  let B := closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - D)
  let _ : Countable G := inferInstanceAs (Countable (Submodule.span ℤ (Set.range v)))
  have hF : IsAddFundamentalDomain G F volume := EuclideanGeometry.isAddFundamentalDomain_zspan v
  rw [hF.measure_eq_tsum B, ← (Equiv.neg G).tsum_eq (fun g : G ↦ volume ((g +ᵥ B) ∩ F))]
  let S : Set G := {g : G | (g : EuclideanSpace ℝ (Fin n)) ∈ Λ ∩ closedBall 0 K}
  have hterm : ∀ g : G, volume (((-g) +ᵥ B) ∩ F) ≤ S.indicator (fun _ ↦ volume F) g := fun g ↦ by
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg]; exact measure_mono Set.inter_subset_right
    · rw [Set.indicator_of_notMem hg]
      have hemp : ((-g) +ᵥ B) ∩ F = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ hg <| by
        refine ⟨g.2, ?_⟩
        rcases hy.1 with ⟨b, hbB, hby⟩
        dsimp only at hby
        have hge : (g : EuclideanSpace ℝ (Fin n)) = b - y := by
          rw [AddSubgroup.vadd_def, vadd_eq_add, AddSubgroup.coe_neg] at hby; rw [← hby]; abel
        rw [mem_closedBall_zero_iff, hge]
        have hyD : ‖y‖ ≤ D := by simpa [mem_closedBall_zero_iff] using hFD hy.2
        have hbKD : ‖b‖ ≤ K - D := by simpa [B, mem_closedBall_zero_iff] using hbB
        linarith [norm_sub_le b y]
      rw [hemp, measure_empty]
  have hS_encard : S.encard = (Λ ∩ closedBall 0 K).encard := by
    have himg : Subtype.val '' S = Λ ∩ closedBall 0 K := by
      ext x; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨g, hg, hgx⟩ ↦ hgx ▸ hg, fun ⟨hxΛ, hxK⟩ ↦ ⟨⟨x, hxΛ⟩, ⟨hxΛ, hxK⟩, rfl⟩⟩
    rw [← himg, Subtype.val_injective.encard_image]
  calc ∑' g : G, volume (((-g) +ᵥ B) ∩ F)
      ≤ ∑' g : G, S.indicator (fun _ ↦ volume F) g := tsum_le_tsum hterm
    _ = ∑' g : G, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) g * volume F :=
        tsum_congr fun g ↦ by by_cases hg : g ∈ S <;> simp [hg]
    _ = (∑' g : G, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) g) * volume F := ENNReal.tsum_mul_right
    _ = ENat.toENNReal (Λ ∩ closedBall 0 K).encard * volume F := by
        rw [ENNReal.tsum_indicator_one, hS_encard]

private lemma neg_log_covolume_le_unboundedRate_zspan {n : ℕ} (hn : 1 ≤ n)
    (v : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {V : ℝ} (hV : 0 < V)
    (hvol : volume.real (ZSpan.fundamentalDomain v) = V) :
    ((-(n : ℝ)⁻¹ * Real.log V : ℝ) : EReal) ≤
      unboundedRate n (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin n))) := by
  let Λ : Set (EuclideanSpace ℝ (Fin n)) :=
    (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin n)))
  let F := ZSpan.fundamentalDomain v
  have hF_fin : volume F ≠ ⊤ := (EuclideanGeometry.volume_lt_top_zspan_fundamentalDomain v).ne
  have hF_vol : volume F = ENNReal.ofReal V := by
    rw [← hvol, measureReal_def, ENNReal.ofReal_toReal hF_fin]
  obtain ⟨D₀, hFD₀⟩ := (ZSpan.fundamentalDomain_isBounded v).subset_closedBall 0
  set D : ℝ := max D₀ 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
  have hFD : F ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) D :=
    hFD₀.trans (closedBall_subset_closedBall (le_max_left D₀ 1))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hrate_K : ∀ K : ℝ, D < K →
      (((Real.log ((K - D) / K) - (n : ℝ)⁻¹ * Real.log V : ℝ)) : EReal) ≤
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (ENat.toENNReal (Λ ∩ (K • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).encard /
              volume (K • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := fun K hKD ↦ by
    have hK_pos : 0 < K := hD_pos.trans hKD
    have hKsub : 0 < K - D := sub_pos.2 hKD
    rw [smul_closedBall_zero_one hK_pos]
    have hvolB : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - D)) =
        ENNReal.ofReal ((K - D) ^ n * Metric.unitBallVolume n) := by
      rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
        volume_real_closedBall_eq n hKsub.le]
    have hvolK : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K) =
        ENNReal.ofReal (K ^ n * Metric.unitBallVolume n) := by
      rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
        volume_real_closedBall_eq n hK_pos.le]
    have hV_ball_pos : 0 < Metric.unitBallVolume n := Metric.unitBallVolume_pos n
    have hdiv_le : ENNReal.ofReal (((K - D) / K) ^ n / V) ≤
        ENat.toENNReal (Λ ∩ closedBall 0 K).encard /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by rw [hvolK]; exact (ENNReal.ofReal_pos.2
          (by positivity)).ne')) (Or.inl measure_closedBall_lt_top.ne)]
      refine (ENNReal.mul_le_mul_iff_left (by rw [hF_vol]; exact (ENNReal.ofReal_pos.2 hV).ne')
        hF_fin).1 ?_
      have hmul_eq : ENNReal.ofReal (((K - D) / K) ^ n / V) *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K) * volume F =
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K - D)) := by
        rw [hvolK, hF_vol, hvolB, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [div_pow]; field_simp [hK_pos.ne', hV.ne']
      rw [hmul_eq]; exact volume_ball_sub_le_encard_mul_covolume v hFD
    have hlog := ENNReal.logOrderIso.monotone hdiv_le
    dsimp [ENNReal.logOrderIso] at hlog
    rw [ENNReal.log_ofReal_of_pos (by positivity)] at hlog
    have hmul_log : (((n : ℝ)⁻¹ * Real.log (((K - D) / K) ^ n / V) : ℝ) : EReal) ≤
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ENat.toENNReal (Λ ∩ closedBall 0 K).encard /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)) := by
      rcases hv : ENNReal.log (ENat.toENNReal (Λ ∩ closedBall 0 K).encard /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)) with _ | (_ | r)
      · rw [hv] at hlog; exact absurd hlog (not_le_of_gt (EReal.bot_lt_coe _))
      · change (((n : ℝ)⁻¹ * Real.log (((K - D) / K) ^ n / V) : ℝ) : EReal) ≤
          (((n : ℝ)⁻¹ : ℝ) : EReal) * (⊤ : EReal)
        rw [EReal.coe_mul_top_of_pos (inv_pos.2 hn_pos)]; exact le_top
      · change (((n : ℝ)⁻¹ * Real.log (((K - D) / K) ^ n / V) : ℝ) : EReal) ≤
          (((n : ℝ)⁻¹ : ℝ) : EReal) * (r : EReal)
        rw [hv] at hlog; rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 hlog) (inv_nonneg.2 hn_pos.le)
    have halg : (n : ℝ)⁻¹ * Real.log (((K - D) / K) ^ n / V) =
        Real.log ((K - D) / K) - (n : ℝ)⁻¹ * Real.log V := by
      rw [Real.log_div (pow_ne_zero n (div_pos hKsub hK_pos).ne') hV.ne', Real.log_pow]
      field_simp [hn_pos.ne']
    rwa [halg] at hmul_log
  have hlim : Tendsto (fun K : ℝ ↦ Real.log ((K - D) / K) - (n : ℝ)⁻¹ * Real.log V)
      atTop (nhds (-(n : ℝ)⁻¹ * Real.log V)) := by
    have hratio : Tendsto (fun K : ℝ ↦ (K - D) / K) atTop (nhds 1) := by
      have h1 : Tendsto (fun K : ℝ ↦ 1 - D / K) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_id)
      exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun K hK ↦ by field_simp [hK.ne'])
    simpa [Real.log_one, zero_sub, neg_mul] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).sub tendsto_const_nhds
  rw [unboundedRate_def, unboundedRateWith_def]
  have hstep : ∀ m : ℝ, m < -(n : ℝ)⁻¹ * Real.log V →
      (m : EReal) ≤ Filter.limsup (fun K : ℝ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENat.toENNReal (Λ ∩ (K • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).encard /
          volume (K • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) Filter.atTop := fun m hm ↦ by
    refine Filter.le_limsup_of_frequently_le ?_
    exact ((eventually_gt_atTop D).and (hlim.eventually (Ioi_mem_nhds hm))).frequently.mono
      fun K ⟨hKD, hKlt⟩ ↦ (EReal.coe_le_coe_iff.2 hKlt.le).trans (hrate_K K hKD)
  refine le_of_forall_lt fun a ha ↦ ?_
  induction a using EReal.rec with
  | bot => exact (EReal.bot_lt_coe _).trans_le (hstep (-(n : ℝ)⁻¹ * Real.log V - 1) (by linarith))
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    have hr := EReal.coe_lt_coe_iff.1 ha
    exact (EReal.coe_lt_coe_iff.2 (by linarith : r < (r + -(n : ℝ)⁻¹ * Real.log V) / 2)).trans_le
      (hstep _ (by linarith))

public section

/-! ### 1. Sphere-Packing Characterization and Monotonicity in List Size -/

/-- A code `C ⊆ ℝⁿ` is an `(N, 1)`-sphere packing (`IsUnboundedMultiplePacking n N 2 C`, `0 ≤ N`)
if and only if every pair of distinct codewords has Euclidean distance strictly greater than
`2 √(n * N)`. -/
theorem isUnboundedMultiplePacking_two_iff_pairwise_dist_gt {n : ℕ} {N : ℝ} (hN : 0 ≤ N)
    {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsUnboundedMultiplePacking n N 2 C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * Real.sqrt ((n : ℝ) * N) < ‖x - y‖ := by
  have hnN : 0 ≤ (n : ℝ) * N := mul_nonneg (Nat.cast_nonneg n) hN
  constructor
  · intro hC a ha b hb hab
    let pair : Fin 2 → EuclideanSpace ℝ (Fin n) := ![a, b]
    have hinj : Function.Injective pair := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [pair]
    have hcheb_gt : (n : ℝ) * N < chebRadSq pair :=
      (isUnboundedMultiplePacking_iff_forall_chebRadSq_gt (by decide : 1 ≤ 2) hN).1 hC
        pair hinj (fun i ↦ by fin_cases i <;> simpa [pair])
    let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (a + b)
    have hcheb_le : chebRadSq pair ≤ (1 / 4 : ℝ) * ‖a - b‖ ^ 2 := by
      refine chebRadSq_le_of_forall_norm_sub_sq_le (by decide : 1 ≤ 2) (y := mid) fun i ↦ ?_
      fin_cases i
      · have h0 : pair ⟨0, by decide⟩ = a := rfl
        have hsub : a - mid = (1 / 2 : ℝ) • (a - b) := by
          dsimp [mid]; rw [smul_add, smul_sub, sub_add_eq_sub_sub]; module
        rw [h0, hsub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]; linarith
      · have h1 : pair ⟨1, by decide⟩ = b := rfl
        have hsub : b - mid = -(1 / 2 : ℝ) • (a - b) := by
          dsimp [mid]; rw [smul_add, smul_sub, neg_smul, sub_add_eq_sub_sub]; module
        rw [h1, hsub, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]; linarith
    have hsq : (2 * Real.sqrt ((n : ℝ) * N)) ^ 2 < ‖a - b‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnN]; linarith
    exact (sq_lt_sq₀ (by positivity) (norm_nonneg _)).1 hsq
  · rw [isUnboundedMultiplePacking_iff]
    intro h y
    have hsub : (C ∩ closedBall y (Real.sqrt ((n : ℝ) * N))).Subsingleton := fun a ha b hb ↦ by
      by_contra hab
      have hgt := h a ha.1 b hb.1 hab
      have hle : ‖a - b‖ ≤ 2 * Real.sqrt ((n : ℝ) * N) := by
        rw [← dist_eq_norm]
        calc dist a b ≤ dist a y + dist b y := by rw [dist_comm b y]; exact dist_triangle a y b
          _ ≤ Real.sqrt ((n : ℝ) * N) + Real.sqrt ((n : ℝ) * N) :=
              add_le_add (mem_closedBall.1 ha.2) (mem_closedBall.1 hb.2)
          _ = 2 * Real.sqrt ((n : ℝ) * N) := by ring
      linarith
    exact Set.encard_le_one_iff_subsingleton.2 hsub

/-- Monotonicity of average-radius multiple packing in the list-size parameter `L`: for
`1 ≤ L₁ ≤ L₂`, every `(N, L₁ - 1)`-average-radius packing is an `(N, L₂ - 1)`-average-radius
packing. -/
theorem IsUnboundedAvgRadPacking.mono_list {n L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂) {N : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsUnboundedAvgRadPacking n N L₁ C) :
    IsUnboundedAvgRadPacking n N L₂ C := by
  have hstep : ∀ {L : ℕ}, 1 ≤ L → IsUnboundedAvgRadPacking n N L C →
      IsUnboundedAvgRadPacking n N (L + 1) C := fun {L} h1L hCL ↦ by
    rw [isUnboundedAvgRadPacking_iff] at hCL ⊢
    intro x hinj hx
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 h1L
    have hL1pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hlt_sum : ((L : ℝ) + 1) * ((n : ℝ) * N) <
        ∑ k : Fin (L + 1), avgRadSq (x ∘ k.succAbove) := by
      have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (L + 1))))
        ⟨0, Finset.mem_univ 0⟩ fun k _ ↦
          hCL (x ∘ k.succAbove) (hinj.comp Fin.succAbove_right_injective) (fun i ↦ hx _)
      simpa [Finset.sum_const, nsmul_eq_mul] using hlt
    have hle_sum : ∑ k : Fin (L + 1), avgRadSq (x ∘ k.succAbove) ≤
        ((L : ℝ) + 1) * avgRadSq x := by
      have hterm : ∀ k : Fin (L + 1), avgRadSq (x ∘ k.succAbove) ≤
          (L : ℝ)⁻¹ * ((∑ j : Fin (L + 1), ‖x j - centroid x‖ ^ 2) - ‖x k - centroid x‖ ^ 2) :=
        fun k ↦ by
          refine (avgRadSq_le_mean_norm_sub_sq h1L (x ∘ k.succAbove) (centroid x)).trans_eq ?_
          congr 1
          have hsucc := Fin.sum_univ_succAbove (fun j : Fin (L + 1) ↦ ‖x j - centroid x‖ ^ 2) k
          simp only [Function.comp_apply] at hsucc ⊢
          linarith
      calc ∑ k : Fin (L + 1), avgRadSq (x ∘ k.succAbove)
          ≤ ∑ k : Fin (L + 1), (L : ℝ)⁻¹ *
              ((∑ j : Fin (L + 1), ‖x j - centroid x‖ ^ 2) - ‖x k - centroid x‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (L : ℝ)⁻¹ * (((L : ℝ) + 1) * (∑ j : Fin (L + 1), ‖x j - centroid x‖ ^ 2) -
              ∑ k : Fin (L + 1), ‖x k - centroid x‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        _ = ∑ j : Fin (L + 1), ‖x j - centroid x‖ ^ 2 := by field_simp [hLpos.ne']; ring
        _ = ((L : ℝ) + 1) * avgRadSq x := by
            rw [avgRadSq_def]; push_cast; field_simp [hL1pos.ne']
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt_sum hle_sum) hL1pos.le
  induction hL with
  | refl => exact hC
  | @step m hLm ih => exact hstep (le_trans hL₁ hLm) ih

/-- Bounded monotonicity of average-radius multiple packing in the list-size parameter `L`. -/
theorem IsBoundedAvgRadPacking.mono_list {n L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂) {P N : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedAvgRadPacking n P N L₁ C) :
    IsBoundedAvgRadPacking n P N L₂ C :=
  isBoundedAvgRadPacking_iff.2
    ⟨(isBoundedAvgRadPacking_iff.1 hC).1, (isBoundedAvgRadPacking_iff.1 hC).2.mono_list hL₁ hL⟩

/-! ### 2. Reduction from Sphere Packing to Multiple Packing
(`\label{lem:pack-to-multipack}`, `\label{lem:pack-to-avgrad-multipack}`) -/

/-- Unbounded average-radius reduction from sphere packing (`\label{lem:pack-to-avgrad-multipack}`):
any `(N, 1)`-sphere packing `C ⊆ ℝⁿ` (`0 ≤ N`) is both an `(N', L - 1)`-average-radius packing
(the stronger conclusion established in the proof) and an `(N', L)`-average-radius packing
(matching the literal `(N', L)` statement via list-size monotonicity) for every `L ≥ 2` and
`N' ≤ (2 * (L - 1) / L) * N`. -/
theorem pack_to_avgrad_multipack_unbounded {n L : ℕ} (hL : 2 ≤ L) {N N' : ℝ} (hN : 0 ≤ N)
    (hN' : N' ≤ (2 * ((L : ℝ) - 1) / (L : ℝ)) * N)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsUnboundedMultiplePacking n N 2 C) :
    IsUnboundedAvgRadPacking n N' L C ∧ IsUnboundedAvgRadPacking n N' (L + 1) C := by
  have hstrong : IsUnboundedAvgRadPacking n N' L C := by
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
    have hpair := (isUnboundedMultiplePacking_two_iff_pairwise_dist_gt hN).1 hC
    rw [isUnboundedAvgRadPacking_iff]
    intro x hinj hx
    rw [avgRadSq_eq_pairwise_dist_sq (by omega : 1 ≤ L) x]
    have hne : ((Finset.univ : Finset (Fin L)).offDiag).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
    have hsum_gt : ((L : ℝ) * ((L : ℝ) - 1)) * (4 * ((n : ℝ) * N)) <
        ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.1 - x p.2‖ ^ 2 := by
      have hlt := Finset.sum_lt_sum_of_nonempty hne fun p hp ↦ by
        have hdist := hpair (x p.1) (hx p.1) (x p.2) (hx p.2)
          (hinj.ne (Finset.mem_offDiag.1 hp).2.2)
        have hsq := pow_lt_pow_left₀ hdist (by positivity) two_ne_zero
        rwa [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hN),
          show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
      rwa [Finset.sum_const, nsmul_eq_mul, offDiag_univ_card_real L] at hlt
    have havg_gt : (2 * ((L : ℝ) - 1) / (L : ℝ)) * ((n : ℝ) * N) <
        (1 / (2 * (L : ℝ) ^ 2)) *
          ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.1 - x p.2‖ ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left hsum_gt (by positivity : (0 : ℝ) < 1 / (2 * (L : ℝ) ^ 2))
      have halg : (1 / (2 * (L : ℝ) ^ 2)) * (((L : ℝ) * ((L : ℝ) - 1)) * (4 * ((n : ℝ) * N))) =
          (2 * ((L : ℝ) - 1) / (L : ℝ)) * ((n : ℝ) * N) := by field_simp [hLpos.ne']; ring
      rwa [halg] at hmul
    have hle : (n : ℝ) * N' ≤ (2 * ((L : ℝ) - 1) / (L : ℝ)) * ((n : ℝ) * N) := by
      have := mul_le_mul_of_nonneg_left hN' (Nat.cast_nonneg n); linarith
    exact lt_of_le_of_lt hle havg_gt
  exact ⟨hstrong, hstrong.mono_list (by omega) (Nat.le_succ L)⟩

/-- Bounded average-radius reduction from sphere packing (`\label{lem:pack-to-avgrad-multipack}`):
any bounded `(P, N, 1)`-sphere packing `C ⊆ Bⁿ(√(n P))` is both a `(P, N', L - 1)`- and a
`(P, N', L)`-average-radius packing for every `L ≥ 2` and `N' ≤ (2 * (L - 1) / L) * N`. -/
theorem pack_to_avgrad_multipack {n L : ℕ} (hL : 2 ≤ L) {P N N' : ℝ} (hN : 0 ≤ N)
    (hN' : N' ≤ (2 * ((L : ℝ) - 1) / (L : ℝ)) * N)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedMultiplePacking n P N 2 C) :
    IsBoundedAvgRadPacking n P N' L C ∧ IsBoundedAvgRadPacking n P N' (L + 1) C := by
  have h := pack_to_avgrad_multipack_unbounded hL hN hN' (isBoundedMultiplePacking_iff.1 hC).2
  exact ⟨isBoundedAvgRadPacking_iff.2 ⟨(isBoundedMultiplePacking_iff.1 hC).1, h.1⟩,
    isBoundedAvgRadPacking_iff.2 ⟨(isBoundedMultiplePacking_iff.1 hC).1, h.2⟩⟩

/-- Unbounded multiple-packing reduction from sphere packing (`\label{lem:pack-to-multipack}`):
any `(N, 1)`-sphere packing `C ⊆ ℝⁿ` is both an `(N', L - 1)`- and an `(N', L)`-multiple packing
for every `L ≥ 2` and `0 ≤ N' ≤ (2 * (L - 1) / L) * N`. -/
theorem pack_to_multipack_unbounded {n L : ℕ} (hL : 2 ≤ L) {N N' : ℝ} (hN : 0 ≤ N)
    (hN'0 : 0 ≤ N') (hN' : N' ≤ (2 * ((L : ℝ) - 1) / (L : ℝ)) * N)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsUnboundedMultiplePacking n N 2 C) :
    IsUnboundedMultiplePacking n N' L C ∧ IsUnboundedMultiplePacking n N' (L + 1) C := by
  have h := pack_to_avgrad_multipack_unbounded hL hN hN' hC
  exact ⟨h.1.toMultiplePacking (by omega) hN'0, h.2.toMultiplePacking (by omega) hN'0⟩

/-- Bounded multiple-packing reduction from sphere packing (`\label{lem:pack-to-multipack}`):
any bounded `(P, N, 1)`-sphere packing `C ⊆ Bⁿ(√(n P))` is both a `(P, N', L - 1)`- and a
`(P, N', L)`-multiple packing for every `L ≥ 2` and `0 ≤ N' ≤ (2 * (L - 1) / L) * N`. -/
theorem pack_to_multipack {n L : ℕ} (hL : 2 ≤ L) {P N N' : ℝ} (hN : 0 ≤ N)
    (hN'0 : 0 ≤ N') (hN' : N' ≤ (2 * ((L : ℝ) - 1) / (L : ℝ)) * N)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedMultiplePacking n P N 2 C) :
    IsBoundedMultiplePacking n P N' L C ∧ IsBoundedMultiplePacking n P N' (L + 1) C := by
  have h := pack_to_avgrad_multipack hL hN hN' hC
  exact ⟨h.1.toMultiplePacking (by omega) hN'0, h.2.toMultiplePacking (by omega) hN'0⟩

/-- For `L = 2` and `0 ≤ N`, average-radius `(N, 1)`-packing coincides with regular
`(N, 1)`-sphere packing (Section 13.3). -/
theorem isUnboundedAvgRadPacking_two_iff_isUnboundedMultiplePacking_two {n : ℕ} {N : ℝ}
    (hN : 0 ≤ N) {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsUnboundedAvgRadPacking n N 2 C ↔ IsUnboundedMultiplePacking n N 2 C :=
  ⟨fun h ↦ h.toMultiplePacking (by decide) hN,
    fun h ↦ (pack_to_avgrad_multipack_unbounded (L := 2) le_rfl hN (by norm_num) h).1⟩

/-- For `L = 2` and `0 ≤ N`, bounded average-radius capacity equals bounded sphere-packing
capacity. -/
theorem boundedAvgRadCapacity_two_eq {P N : ℝ} (hN : 0 ≤ N) :
    boundedAvgRadCapacity P N 2 = boundedCapacity P N 2 := by
  refine le_antisymm (boundedAvgRadCapacity_le_boundedCapacity hN (by decide)) ?_
  rw [boundedCapacity_def, boundedAvgRadCapacity_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ sSup_le ?_)
  rintro r ⟨C, hC, rfl⟩
  exact le_sSup ⟨C, (pack_to_avgrad_multipack (L := 2) le_rfl hN (by norm_num) hC).1, rfl⟩

/-- For `L = 2` and `0 ≤ N`, unbounded average-radius capacity equals unbounded sphere-packing
capacity. -/
theorem unboundedAvgRadCapacity_two_eq {N : ℝ} (hN : 0 ≤ N) :
    unboundedAvgRadCapacity N 2 = unboundedCapacity N 2 := by
  refine le_antisymm (unboundedAvgRadCapacity_le_unboundedCapacity hN (by decide)) ?_
  rw [unboundedCapacity_def, unboundedAvgRadCapacity_def,
    unboundedCapacityWith_def, unboundedAvgRadCapacityWith_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ sSup_le ?_)
  rintro r ⟨C, hC, rfl⟩
  exact le_sSup ⟨C, (pack_to_avgrad_multipack_unbounded (L := 2) le_rfl hN (by norm_num) hC).1,
    rfl⟩

/-! ### 3. Bounded Blachman and Blachman–Few Lower Bounds
(`\label{thm:gv}`, `\label{thm:lb-blachman-few}`, `\label{thm:lb-blachman-few-avgrad}`) -/

/-- Blachman's (1962) spherical packing code-existence theorem (`\label{thm:gv}`): for
`0 < P`, `0 < N`, `N ≤ P / 2`, and every `ε > 0`, for all sufficiently large `n`, there exists a
spherical `(P, N, 1)`-packing on `S^{n-1}(√(n P))` achieving rate at least
`(1 / 2) * log (P ^ 2 / (4 * N * (P - N))) - ε`. -/
theorem gv_bounded_sphere_packing_codes {P N : ℝ} (hP : 0 < P) (hN : 0 < N) (hNP : N ≤ P / 2) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : Set (EuclideanSpace ℝ (Fin n)),
        IsSphericalCode n P C ∧
        IsBoundedAvgRadPacking n P N 2 C ∧
        IsBoundedMultiplePacking n P N 2 C ∧
        ((((1 / 2 : ℝ) * Real.log (P ^ 2 / (4 * N * (P - N))) - ε : ℝ)) : EReal) ≤
          boundedRate n C := by
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop 1,
    Metric.exists_blachman_spherical_packing hP hN hNP ε hε] with n hn ⟨C₀, hsph, hsep, hcard⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let C : Set (EuclideanSpace ℝ (Fin n)) := (C₀ : Set (EuclideanSpace ℝ (Fin n)))
  have hC_sph : IsSphericalCode n P C :=
    isSphericalCode_iff.2 fun x hx ↦ mem_sphere_zero_iff_norm.2 (hsph x hx)
  have hC_ball : C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) :=
    (isSphericalCode_iff.1 hC_sph).trans sphere_subset_closedBall
  have hC_unbdd : IsUnboundedMultiplePacking n N 2 C :=
    (isUnboundedMultiplePacking_two_iff_pairwise_dist_gt hN.le).2 fun x hx y hy hxy ↦
      hsep x hx y hy hxy
  have hC_ne : C.Nonempty := Finset.coe_nonempty.2
    (Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (Real.exp_pos _) hcard)))
  have hrate : ((((1 / 2 : ℝ) * Real.log (P ^ 2 / (4 * N * (P - N))) - ε : ℝ)) : EReal) ≤
      boundedRate n C := by
    rw [boundedRate_eq_of_finite_nonempty C₀.finite_toSet hC_ne, EReal.coe_le_coe_iff,
      Set.ncard_coe_finset]
    have hlog := Real.log_le_log (Real.exp_pos _) hcard
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hn_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
  exact ⟨C, hC_sph, isBoundedAvgRadPacking_iff.2 ⟨hC_ball,
    (isUnboundedAvgRadPacking_two_iff_isUnboundedMultiplePacking_two hN.le).2 hC_unbdd⟩,
    isBoundedMultiplePacking_iff.2 ⟨hC_ball, hC_unbdd⟩, hrate⟩

/-- Capacity corollary of Blachman's (1962) theorem (`\label{thm:gv}`): for `0 < P`, `0 < N`, and
`N ≤ P / 2`, both `boundedAvgRadCapacity P N 2` and `boundedCapacity P N 2` are at least
`(1 / 2) * log (P ^ 2 / (4 * N * (P - N)))`. -/
theorem gv_bounded_sphere_packing {P N : ℝ} (hP : 0 < P) (hN : 0 < N) (hNP : N ≤ P / 2) :
    (((1 / 2 : ℝ) * Real.log (P ^ 2 / (4 * N * (P - N))) : ℝ) : EReal) ≤
        boundedAvgRadCapacity P N 2 ∧
      (((1 / 2 : ℝ) * Real.log (P ^ 2 / (4 * N * (P - N))) : ℝ) : EReal) ≤
        boundedCapacity P N 2 := by
  have havg : (((1 / 2 : ℝ) * Real.log (P ^ 2 / (4 * N * (P - N))) : ℝ) : EReal) ≤
      boundedAvgRadCapacity P N 2 :=
    le_boundedAvgRadCapacity_of_eventually fun ε hε ↦
      (gv_bounded_sphere_packing_codes hP hN hNP ε hε).mono fun _ ⟨C, _, havg, _, hrate⟩ ↦
        ⟨C, havg, hrate⟩
  exact ⟨havg, havg.trans (boundedAvgRadCapacity_le_boundedCapacity hN.le (by decide))⟩

/-- Bounded average-radius Blachman–Few lower bound (`\label{thm:lb-blachman-few-avgrad}`): for
`2 ≤ L`, `0 < P`, `0 < N`, and `N ≤ ((L - 1) / L) * P`,
`(1 / 2) * log ((L - 1)^2 P^2 / (L N (2 (L - 1) P - L N))) ≤ boundedAvgRadCapacity P N L`. -/
theorem lb_blachman_few_avgrad {L : ℕ} (hL : 2 ≤ L) {P N : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hNP : N ≤ ((L : ℝ) - 1) / (L : ℝ) * P) :
    (((1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) ^ 2 * P ^ 2 /
        ((L : ℝ) * N * (2 * ((L : ℝ) - 1) * P - (L : ℝ) * N))) : ℝ) : EReal) ≤
      boundedAvgRadCapacity P N L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hLN_le : (L : ℝ) * N ≤ ((L : ℝ) - 1) * P := by
    have h1 := mul_le_mul_of_nonneg_left hNP hLpos.le
    have h2 : (L : ℝ) * (((L : ℝ) - 1) / (L : ℝ) * P) = ((L : ℝ) - 1) * P := by
      field_simp [hLpos.ne']
    linarith
  set N₀ : ℝ := (L : ℝ) * N / (2 * ((L : ℝ) - 1))
  have hN₀_pos : 0 < N₀ := by positivity
  have hN₀_le : N₀ ≤ P / 2 := by
    dsimp [N₀]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hN_eq : N = (2 * ((L : ℝ) - 1) / (L : ℝ)) * N₀ := by
    dsimp [N₀]; field_simp [hLpos.ne', hL1pos.ne']
  have hcap_le : boundedCapacity P N₀ 2 ≤ boundedAvgRadCapacity P N L := by
    rw [boundedCapacity_def, boundedAvgRadCapacity_def]
    refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ sSup_le ?_)
    rintro r ⟨C, hC, rfl⟩
    exact le_sSup ⟨C, (pack_to_avgrad_multipack hL hN₀_pos.le hN_eq.le hC).1, rfl⟩
  have hgv := (gv_bounded_sphere_packing hP hN₀_pos hN₀_le).2
  have harg : P ^ 2 / (4 * N₀ * (P - N₀)) =
      ((L : ℝ) - 1) ^ 2 * P ^ 2 / ((L : ℝ) * N * (2 * ((L : ℝ) - 1) * P - (L : ℝ) * N)) := by
    dsimp [N₀]
    have hden : 2 * ((L : ℝ) - 1) * P - (L : ℝ) * N ≠ 0 := by nlinarith
    field_simp [hL1pos.ne', hLpos.ne', hN.ne', hden]; ring
  rw [harg] at hgv
  exact hgv.trans hcap_le

/-- Bounded regular Blachman–Few lower bound (`\label{thm:lb-blachman-few}`): for `2 ≤ L`,
`0 < P`, `0 < N`, and `N ≤ ((L - 1) / L) * P`,
`(1 / 2) * log ((L - 1)^2 P^2 / (L N (2 (L - 1) P - L N))) ≤ boundedCapacity P N L`. -/
theorem lb_blachman_few {L : ℕ} (hL : 2 ≤ L) {P N : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hNP : N ≤ ((L : ℝ) - 1) / (L : ℝ) * P) :
    (((1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) ^ 2 * P ^ 2 /
        ((L : ℝ) * N * (2 * ((L : ℝ) - 1) * P - (L : ℝ) * N))) : ℝ) : EReal) ≤
      boundedCapacity P N L :=
  (lb_blachman_few_avgrad hL hP hN hNP).trans
    (boundedAvgRadCapacity_le_boundedCapacity hN.le (by omega))

/-! ### 4. Unbounded Minkowski and Blachman–Few Lower Bounds
(`\label{thm:gv-unbdd}`, `\label{thm:lb-blachman-few-unbdd}`,
`\label{thm:lb-blachman-few-avgrad-unbdd}`) -/

/-- Minkowski's unbounded sphere-packing density lower bound (`\label{thm:gv-unbdd}`): for every
`0 < N`, both `unboundedAvgRadCapacity N 2` and `unboundedCapacity N 2` are at least
`(1 / 2) * log (1 / (8πeN))`. -/
theorem gv_unbounded_sphere_packing {N : ℝ} (hN : 0 < N) :
    (((1 / 2 : ℝ) * Real.log (1 / (8 * Real.pi * Real.exp 1 * N)) : ℝ) : EReal) ≤
        unboundedAvgRadCapacity N 2 ∧
      (((1 / 2 : ℝ) * Real.log (1 / (8 * Real.pi * Real.exp 1 * N)) : ℝ) : EReal) ≤
        unboundedCapacity N 2 := by
  have havg : (((1 / 2 : ℝ) * Real.log (1 / (8 * Real.pi * Real.exp 1 * N)) : ℝ) : EReal) ≤
      unboundedAvgRadCapacity N 2 := by
    rw [unboundedAvgRadCapacity_def]
    refine le_unboundedAvgRadCapacityWith_of_eventually fun ε hε ↦ ?_
    set c : ℝ := Real.exp (ε / 2)
    have hc_gt : 1 < c := Real.one_lt_exp_iff.2 (half_pos hε)
    have hc_pos : 0 < c := zero_lt_one.trans hc_gt
    filter_upwards [Filter.eventually_ge_atTop 2,
      (tendsto_log_closedBall_volume hN).eventually (Iio_mem_nhds (by linarith :
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * N) <
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * N) + ε / 2))] with n hn hvol_lt
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    obtain ⟨x, r, hr, hpack, hvol_r⟩ :=
      EuclideanGeometry.exists_unimodularLattice_spherePacking_ball_density hn
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [Dynamics.unimodularLatticeOfCoset_mk] at hpack
    set s : ℝ := c * Real.sqrt ((n : ℝ) * N) / r
    have hs_pos : 0 < s := by positivity
    obtain ⟨v, hv_span, hv_vol⟩ := exists_zspan_basis_of_smul_unimodular g hs_pos
    let Λ' : Set (EuclideanSpace ℝ (Fin n)) :=
      (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin n)))
    have hΛ'_pack : IsUnboundedMultiplePacking n N 2 Λ' := by
      rw [isUnboundedMultiplePacking_two_iff_pairwise_dist_gt hN.le]
      intro a ha b hb hab
      change a ∈ (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin n))) at ha
      change b ∈ (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin n))) at hb
      rw [hv_span] at ha hb
      rcases ha with ⟨a₀, ha₀, rfl⟩; rcases hb with ⟨b₀, hb₀, rfl⟩
      have hdist := hpack.dist_le ha₀ hb₀ (fun h ↦ hab (congrArg (s • ·) h))
      rw [dist_eq_norm] at hdist
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le]
      have hsr : s * (2 * r) = c * (2 * Real.sqrt ((n : ℝ) * N)) := by
        dsimp [s]; field_simp [hr.ne']
      exact (lt_mul_of_one_lt_left (by positivity) hc_gt).trans_le
        (hsr.symm.trans_le (mul_le_mul_of_nonneg_left hdist hs_pos.le))
    have hvol_r_ge : ((2 : ℝ) ^ n)⁻¹ ≤
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
      have hzeta := one_le_riemannZeta_re_nat hn
      have hn2 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2pow : (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
      refine le_trans ?_ hvol_r
      rw [h2pow]
      have h1 : (1 : ℝ) ≤ 2 * ((n : ℝ) - 1) * (riemannZeta (n : ℂ)).re := by nlinarith
      nlinarith [inv_nonneg.2 (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n)]
    set V_N : ℝ :=
      (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * N)))).toReal
    have hVN_pos : 0 < V_N := by
      dsimp [V_N]; rw [volume_real_closedBall_eq n (Real.sqrt_nonneg _) 0]
      exact mul_pos (pow_pos (Real.sqrt_pos.2 (mul_pos hn_pos hN)) n)
        (Metric.unitBallVolume_pos n)
    have hs_pow_le : s ^ n ≤ (c * 2) ^ n * V_N := by
      have hvol_r_eq : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) =
          r ^ n * Metric.unitBallVolume n := volume_real_closedBall_eq n hr.le 0
      have hmul : 1 ≤ (2 : ℝ) ^ n * (r ^ n * Metric.unitBallVolume n) := by
        have := mul_le_mul_of_nonneg_left (hvol_r_eq ▸ hvol_r_ge)
          (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n)
        rwa [mul_inv_cancel₀ (pow_ne_zero n two_ne_zero)] at this
      dsimp [V_N, s]
      rw [volume_real_closedBall_eq n (Real.sqrt_nonneg _) 0, div_pow, mul_pow, mul_pow,
        div_le_iff₀ (pow_pos hr n)]
      have h1 := mul_le_mul_of_nonneg_left hmul
        (by positivity : 0 ≤ c ^ n * (Real.sqrt ((n : ℝ) * N)) ^ n)
      linarith
    have hlog_s : (n : ℝ)⁻¹ * Real.log (s ^ n) ≤
        ε / 2 + Real.log 2 + (n : ℝ)⁻¹ * Real.log V_N := by
      have hlog := Real.log_le_log (pow_pos hs_pos n) hs_pow_le
      rw [Real.log_mul (by positivity) hVN_pos.ne', Real.log_pow, Real.log_pow,
        Real.log_mul hc_pos.ne' two_ne_zero, Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hn_pos.le)
      rw [Real.log_pow]
      field_simp [hn_pos.ne'] at hmul ⊢
      linarith
    have hconst_id : -Real.log 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * N) =
        (1 / 2 : ℝ) * Real.log (1 / (8 * Real.pi * Real.exp 1 * N)) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      have h8 : 8 * Real.pi * Real.exp 1 * N = (2 : ℝ) ^ (2 : ℕ) * (2 * Real.pi * Real.exp 1 * N) :=
        by norm_num; ring
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, h8,
        Real.log_mul (pow_ne_zero 2 two_ne_zero) (by positivity), Real.log_pow]
      push_cast; ring
    dsimp [V_N] at hlog_s
    have hbound : (1 / 2 : ℝ) * Real.log (1 / (8 * Real.pi * Real.exp 1 * N)) - ε ≤
        -(n : ℝ)⁻¹ * Real.log (s ^ n) := by linarith
    refine ⟨Λ', (isUnboundedAvgRadPacking_two_iff_isUnboundedMultiplePacking_two hN.le).2 hΛ'_pack,
      (EReal.coe_le_coe_iff.2 hbound).trans ?_⟩
    simpa [unboundedRate_def] using
      neg_log_covolume_le_unboundedRate_zspan hn1 v (pow_pos hs_pos n) hv_vol
  exact ⟨havg, havg.trans (unboundedAvgRadCapacity_le_unboundedCapacity hN.le (by decide))⟩

/-- Unbounded average-radius Blachman–Few lower bound (`\label{thm:lb-blachman-few-avgrad-unbdd}`):
for `2 ≤ L` and `0 < N`,
`(1 / 2) * log ((L - 1) / (4πeLN)) ≤ unboundedAvgRadCapacity N L`. -/
theorem lb_blachman_few_avgrad_unbounded {L : ℕ} (hL : 2 ≤ L) {N : ℝ} (hN : 0 < N) :
    (((1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) / (4 * Real.pi * Real.exp 1 * (L : ℝ) * N)) : ℝ) :
        EReal) ≤
      unboundedAvgRadCapacity N L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  set N₀ : ℝ := (L : ℝ) * N / (2 * ((L : ℝ) - 1))
  have hN₀_pos : 0 < N₀ := by positivity
  have hN_eq : N = (2 * ((L : ℝ) - 1) / (L : ℝ)) * N₀ := by
    dsimp [N₀]; field_simp [hLpos.ne', hL1pos.ne']
  have hcap_le : unboundedCapacity N₀ 2 ≤ unboundedAvgRadCapacity N L := by
    rw [unboundedCapacity_def, unboundedAvgRadCapacity_def,
      unboundedCapacityWith_def, unboundedAvgRadCapacityWith_def]
    refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ sSup_le ?_)
    rintro r ⟨C, hC, rfl⟩
    exact le_sSup ⟨C, (pack_to_avgrad_multipack_unbounded hL hN₀_pos.le hN_eq.le hC).1, rfl⟩
  have hgv := (gv_unbounded_sphere_packing hN₀_pos).2
  have harg : 1 / (8 * Real.pi * Real.exp 1 * N₀) =
      ((L : ℝ) - 1) / (4 * Real.pi * Real.exp 1 * (L : ℝ) * N) := by
    dsimp [N₀]
    field_simp [hL1pos.ne', hLpos.ne', hN.ne', Real.pi_pos.ne', (Real.exp_pos 1).ne']; ring
  rw [harg] at hgv
  exact hgv.trans hcap_le

/-- Unbounded regular Blachman–Few lower bound (`\label{thm:lb-blachman-few-unbdd}`): for `2 ≤ L`
and `0 < N`, `(1 / 2) * log ((L - 1) / (4πeLN)) ≤ unboundedCapacity N L`. -/
theorem lb_blachman_few_unbounded {L : ℕ} (hL : 2 ≤ L) {N : ℝ} (hN : 0 < N) :
    (((1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) / (4 * Real.pi * Real.exp 1 * (L : ℝ) * N)) : ℝ) :
        EReal) ≤
      unboundedCapacity N L :=
  (lb_blachman_few_avgrad_unbounded hL hN).trans
    (unboundedAvgRadCapacity_le_unboundedCapacity hN.le (by omega))

/-! ### 5. Section 13 Remark Limits and Specializations -/

/-- Large-`L` limit of the bounded Blachman–Few lower bound (Section 13.1 Remark): for `0 < P`
and `0 < N < 2 * P`, the bound converges to `(1 / 2) * log (P ^ 2 / (N * (2 * P - N)))` as
`L → ∞`. -/
theorem tendsto_lb_blachman_few_atTop {P N : ℝ} (hP : 0 < P) (hN : 0 < N) (hNP : N < 2 * P) :
    Filter.Tendsto
      (fun L : ℕ ↦ (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) ^ 2 * P ^ 2 /
        ((L : ℝ) * N * (2 * ((L : ℝ) - 1) * P - (L : ℝ) * N))))
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.log (P ^ 2 / (N * (2 * P - N))))) := by
  have h2PN : 0 < 2 * P - N := sub_pos.2 hNP
  have hinv : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun L : ℕ ↦ (1 - (L : ℝ)⁻¹) ^ 2 * P ^ 2)
      Filter.atTop (nhds (P ^ 2)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 2).mul_const (P ^ 2)
  have h2 : Filter.Tendsto (fun L : ℕ ↦ N * (2 * (1 - (L : ℝ)⁻¹) * P - N))
      Filter.atTop (nhds (N * (2 * P - N))) := by
    have hsub : Filter.Tendsto (fun L : ℕ ↦ 2 * (1 - (L : ℝ)⁻¹) * P - N)
        Filter.atTop (nhds (2 * P - N)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul 2 |>.mul_const P).sub
        tendsto_const_nhds
    exact hsub.const_mul N
  have hquot := h1.div h2 (mul_pos hN h2PN).ne'
  have harg_ne : P ^ 2 / (N * (2 * P - N)) ≠ 0 := (div_pos (sq_pos_of_pos hP) (mul_pos hN h2PN)).ne'
  have hlog := ((Real.continuousAt_log harg_ne).tendsto.comp hquot).const_mul (1 / 2 : ℝ)
  refine hlog.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only [Function.comp_apply, Pi.div_apply]; congr 2; field_simp [hLne, hN.ne']

/-- Strict gap between the large-`L` limit of the bounded Blachman–Few bound and the large-`L`
list-decoding capacity `(1 / 2) * log (P / N)` for `0 < N < P` (Section 13.1 Remark). -/
theorem lb_blachman_few_limit_lt_capacity {P N : ℝ} (hP : 0 < P) (hN : 0 < N) (hNP : N < P) :
    (1 / 2 : ℝ) * Real.log (P ^ 2 / (N * (2 * P - N))) < (1 / 2 : ℝ) * Real.log (P / N) := by
  have h2PN : 0 < 2 * P - N := by linarith
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_) (by norm_num)
  rw [div_lt_div_iff₀ (mul_pos hN h2PN) hN]
  nlinarith [mul_pos (mul_pos hP hN) (sub_pos.2 hNP)]

/-- At `L = 2`, the bounded Blachman–Few lower bound recovers Blachman's sphere-packing bound
`(1 / 2) * log (P ^ 2 / (4 * N * (P - N)))` (Section 13.1 Remark). -/
theorem lb_blachman_few_two_eq (P N : ℝ) :
    (1 / 2 : ℝ) * Real.log ((((2 : ℕ) : ℝ) - 1) ^ 2 * P ^ 2 /
      (((2 : ℕ) : ℝ) * N * (2 * (((2 : ℕ) : ℝ) - 1) * P - ((2 : ℕ) : ℝ) * N))) =
      (1 / 2 : ℝ) * Real.log (P ^ 2 / (4 * N * (P - N))) := by
  congr 2; push_cast; ring

/-- At the Plotkin point `N = ((L - 1) / L) * P`, the bounded Blachman–Few lower bound vanishes
(Section 13.1 Remark). -/
theorem lb_blachman_few_plotkin_point_eq_zero {L : ℕ} (hL : 2 ≤ L) {P : ℝ} (hP : 0 < P) :
    let N := ((L : ℝ) - 1) / (L : ℝ) * P
    (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) ^ 2 * P ^ 2 /
      ((L : ℝ) * N * (2 * ((L : ℝ) - 1) * P - (L : ℝ) * N))) = 0 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  intro N
  have h1 : ((L : ℝ) - 1) ^ 2 * P ^ 2 /
      ((L : ℝ) * N * (2 * ((L : ℝ) - 1) * P - (L : ℝ) * N)) = 1 := by
    dsimp [N]; field_simp [hLpos.ne', hL1pos.ne', hP.ne']; ring
  rw [h1, Real.log_one, mul_zero]

/-- As `N → 0⁺`, the bounded Blachman–Few lower bound diverges to `+∞` (Section 13.1 Remark). -/
theorem tendsto_lb_blachman_few_zero {L : ℕ} (hL : 2 ≤ L) {P : ℝ} (hP : 0 < P) :
    Filter.Tendsto
      (fun N : ℝ ↦ (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) ^ 2 * P ^ 2 /
        ((L : ℝ) * N * (2 * ((L : ℝ) - 1) * P - (L : ℝ) * N))))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hden_lim : Filter.Tendsto
      (fun N : ℝ ↦ (L : ℝ) * N * (2 * ((L : ℝ) - 1) * P - (L : ℝ) * N))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous
          (fun N : ℝ ↦ (L : ℝ) * N * (2 * ((L : ℝ) - 1) * P - (L : ℝ) * N)) := by fun_prop
      have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h0
    · filter_upwards [Ioo_mem_nhdsGT (by positivity :
        (0 : ℝ) < 2 * ((L : ℝ) - 1) * P / (L : ℝ))] with N hN
      have := (lt_div_iff₀ hLpos).1 hN.2
      exact mul_pos (mul_pos hLpos hN.1) (by linarith)
  have hinv_top := Filter.Tendsto.const_mul_atTop (r := ((L : ℝ) - 1) ^ 2 * P ^ 2)
    (by positivity) (tendsto_inv_nhdsGT_zero.comp hden_lim)
  simpa [div_eq_mul_inv] using
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.tendsto_log_atTop.comp hinv_top)

/-- Large-`L` limit of the unbounded Blachman–Few lower bound (Section 13.2 Remark): for `0 < N`,
the bound converges to `(1 / 2) * log (1 / (4πeN))` as `L → ∞`. -/
theorem tendsto_lb_blachman_few_unbounded_atTop {N : ℝ} (hN : 0 < N) :
    Filter.Tendsto
      (fun L : ℕ ↦ (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) /
        (4 * Real.pi * Real.exp 1 * (L : ℝ) * N)))
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.log (1 / (4 * Real.pi * Real.exp 1 * N)))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have harg : Filter.Tendsto
      (fun L : ℕ ↦ (1 - (L : ℝ)⁻¹) / (4 * Real.pi * Real.exp 1 * N))
      Filter.atTop (nhds (1 / (4 * Real.pi * Real.exp 1 * N))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div_const
      (4 * Real.pi * Real.exp 1 * N)
  have hlog := ((Real.continuousAt_log (by positivity)).tendsto.comp harg).const_mul (1 / 2 : ℝ)
  refine hlog.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Function.comp_apply]; congr 2; field_simp [hLne, hpi.ne', he.ne', hN.ne']

/-- Strict gap between the large-`L` limit of the unbounded Blachman–Few bound and the large-`L`
unbounded list-decoding capacity `(1 / 2) * log (1 / (2πeN))` (Section 13.2 Remark). -/
theorem lb_blachman_few_unbounded_limit_lt_capacity {N : ℝ} (hN : 0 < N) :
    (1 / 2 : ℝ) * Real.log (1 / (4 * Real.pi * Real.exp 1 * N)) <
      (1 / 2 : ℝ) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_) (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos hpi he) hN]

/-- At `L = 2`, the unbounded Blachman–Few lower bound recovers Minkowski's sphere-packing bound
`(1 / 2) * log (1 / (8πeN))` (Section 13.2 Remark). -/
theorem lb_blachman_few_unbounded_two_eq (N : ℝ) :
    (1 / 2 : ℝ) * Real.log ((((2 : ℕ) : ℝ) - 1) /
      (4 * Real.pi * Real.exp 1 * ((2 : ℕ) : ℝ) * N)) =
      (1 / 2 : ℝ) * Real.log (1 / (8 * Real.pi * Real.exp 1 * N)) := by
  congr 2; push_cast; ring

end

end Papers.arxiv_2211_04406

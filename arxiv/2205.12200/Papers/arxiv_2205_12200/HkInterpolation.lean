module

public import Papers.arxiv_2205_12200.Defs
public import TauCeti.Analysis.Normed.Interpolation.RealMethod

import PaperLib.Analysis.Interpolation.HilbertMultiscale.Spectral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Unconstrained Sobolev Real Interpolation on the Unit Interval

Smooth density in `H^k(I)` together with the unconstrained Hilbert / Peetre `K`-method real
interpolation equivalence `(L²(I), H^5(I))_{k/5, 2} ≃L[ℝ] H^k(I)` (`1 ≤ k ≤ 4`) on `I = (0, 1)`:

* `exists_contDiff_infty_ofContDiffHk_dist_lt`: density of smooth functions on `ℝ` inside
  `HkSpace m` for every `m : ℕ`.
* `smoothSubmodule`, `smoothToHkₗ`, `denseRange_smoothToHkₗ`: linear embedding of `C^∞(ℝ)` into
  `HkSpace m` with dense range and explicit trace/norm formulas.
* `hkFullCouple`, `hkFullKMethodEquiv`, `sumSpaceEmbed_hkFullKMethodEquiv`: Peetre `K`-method
  identification `(L²(I), H^5(I))_{k/5, 2} ≃L[ℝ] H^k(I)` (`1 ≤ k ≤ 4`) via 5-term Hestenes
  reflection across `0` and `1` and periodic Fourier spectral diagonalization on `(-1, 3)`.

Every declaration in this module uses only standard Lean axioms.

## Source correspondence

* Section 2.2 (`main.tex` L364–370): unconstrained Sobolev scale
  backbone underlying the real interpolation step between `L²(I)` and `H^5_α(I)`.

## Formalization Notes

None in this module.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff Distributions lp

namespace Papers.arxiv_2205_12200

/-! ### 1. Smooth (`C^∞(ℝ)`) Density in `H^k(I)` -/

theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i₀ s hi₀ ih =>
      simp_rw [Finset.sum_insert hi₀]
      exact (hf i₀ (Finset.mem_insert_self i₀ s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
      simp_rw [Finset.sum_insert hi₀]
      have hs : Continuous fun x ↦ ∑ i ∈ s, f i x :=
        continuous_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add ((hf i₀ (Finset.mem_insert_self i₀ s)).intervalIntegrable
        a b) (hs.intervalIntegrable a b), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_Ioo_sq_le_of_abs_le {g : ℝ → ℝ} {B : ℝ}
    (hg : IntegrableOn (fun x ↦ (g x) ^ 2) (Ioo (0 : ℝ) 1) volume)
    (hle : ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ B) : ∫ x in Ioo (0 : ℝ) 1, (g x) ^ 2 ≤ B ^ 2 := by
  refine (setIntegral_mono_on hg (integrableOn_const (C := B ^ 2) (hs := by simp))
    measurableSet_Ioo fun x hx ↦ ?_).trans_eq (by simp)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hle x hx) 2

theorem norm_l2Space_sq_eq_integral (f : L2Space) :
    ‖f‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in a..b, g x = ∫ x in Ioo a b, g x := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

theorem valueHkL_zero (u : HkSpace 0) : valueHkL 0 u = u := by
  rw [valueHkL_apply, TauCeti.Wkp.value_zero]

private lemma abs_intervalIntegral_le_norm_l2Space (f : L2Space) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |∫ s in (0 : ℝ)..x, (f : ℝ → ℝ) s| ≤ ‖f‖ := by
  have hmem : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := Lp.memLp f
  have hsub : Ioo (0 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hx.2
  let I : ℝ := ∫ s in (0 : ℝ)..x, (f : ℝ → ℝ) s
  have hI : I = ∫ s in Ioo (0 : ℝ) x, (f : ℝ → ℝ) s := intervalIntegral_eq_setIntegral_Ioo hx.1 _
  have hlin : ∫ s in Ioo (0 : ℝ) x, (2 * I) * f s = 2 * I ^ 2 := by
    rw [integral_const_mul, ← hI]; ring
  have hc_x : IntegrableOn (fun _ : ℝ ↦ I ^ 2) (Ioo (0 : ℝ) x) volume :=
    integrableOn_const (hs := by simp)
  have hsq_x := IntegrableOn.mono_set hmem.integrable_sq hsub
  have hquad : 2 * I ^ 2 ≤ (∫ _ in Ioo (0 : ℝ) x, I ^ 2) + ∫ s in Ioo (0 : ℝ) x, (f s) ^ 2 := by
    rw [← hlin, ← integral_add hc_x hsq_x]
    exact setIntegral_mono_on ((IntegrableOn.mono_set (hmem.integrable one_le_two) hsub).const_mul
      _) (hc_x.add hsq_x) measurableSet_Ioo fun s _ ↦ by nlinarith [sq_nonneg (f s - I)]
  have hsub_c : ∫ _ in Ioo (0 : ℝ) x, I ^ 2 ≤ I ^ 2 :=
    (setIntegral_mono_set (integrableOn_const (hs := by simp) :
        IntegrableOn (fun _ : ℝ ↦ I ^ 2) (Ioo (0 : ℝ) 1) volume)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hs ↦ hsub hs)).trans_eq (by simp)
  have hsub_f : ∫ s in Ioo (0 : ℝ) x, (f s) ^ 2 ≤ ∫ s in Ioo (0 : ℝ) 1, (f s) ^ 2 :=
    setIntegral_mono_set hmem.integrable_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hs ↦ hsub hs)
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg f) ?_
  rw [sq_abs, norm_l2Space_sq_eq_integral]; linarith

private lemma ofContDiffHk_congr {k : ℕ} {f g : ℝ → ℝ} {hf : ContDiff ℝ k f}
    {hg : ContDiff ℝ k g} (hfg : ∀ x ∈ Ioo (0 : ℝ) 1, f x = g x) :
    ofContDiffHk k f hf = ofContDiffHk k g hg := by
  apply valueHkL_injective k; apply Lp.ext_iff.mpr
  have hae : (f : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)] g :=
    (ae_restrict_iff' isOpen_Ioo.measurableSet).mpr (Filter.Eventually.of_forall hfg)
  exact (valueHkL_ofContDiffHk_ae k f hf).trans (hae.trans (valueHkL_ofContDiffHk_ae k g hg).symm)

private lemma contDiff_infty_of_hasDerivAt {F f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hF : ∀ x, HasDerivAt F (f x) x) : ContDiff ℝ (⊤ : ℕ∞) F := by
  have hdf : deriv F = f := funext fun x ↦ (hF x).deriv
  have hdiff : Differentiable ℝ F := fun x ↦ (hF x).differentiableAt
  refine contDiff_infty.mpr fun n ↦ ?_
  induction n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ n _ =>
      push_cast; rw [contDiff_succ_iff_deriv]
      exact ⟨hdiff, by simp, hdf ▸ hf.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))⟩

/-- Smooth functions on `ℝ` embedded via `ofContDiffHk m` are dense in `HkSpace m`. -/
theorem exists_contDiff_infty_ofContDiffHk_dist_lt :
    ∀ (m : ℕ) (u : HkSpace m) {ε : ℝ}, 0 < ε →
      ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
        ‖ofContDiffHk m f (hf.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))) - u‖ < ε
  | 0, u, ε, hε => by
      obtain ⟨w0, hw0⟩ := Metric.denseRange_iff.mp
        (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := unitIntervalOpen))
        (valueHkL 0 u) (ε / 2) (half_pos hε)
      obtain ⟨phi, hphi⟩ := Metric.mem_closure_range_iff.mp
        (show (w0 : H1Space) ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume
          unitIntervalOpen 2)) by rw [← TauCeti.coe_w1p0Submodule]; exact w0.2)
        (ε / 2) (half_pos hε)
      have hphi_top : ContDiff ℝ (⊤ : ℕ∞) (phi : ℝ → ℝ) := phi.contDiff.of_le (by simp)
      refine ⟨(phi : ℝ → ℝ), hphi_top, ?_⟩
      have hval_phi : valueHkL 0 (ofContDiffHk 0 (phi : ℝ → ℝ)
            (hphi_top.of_le (by exact_mod_cast (le_top : (0 : ℕ∞) ≤ ⊤)))) =
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 phi) := by
        rw [ofContDiffHk_congr (hg := phi.contDiff.of_le (by simp)) fun _ _ ↦ rfl,
          ← ofTestFunction_eq_ofContDiffHk 0 phi, valueHkL_apply,
          TauCeti.Wkp.value_ofTestFunctionₗ, TauCeti.W1p.value_ofTestFunctionₗ]
      rw [show ∀ z : HkSpace 0, ‖z‖ = ‖valueHkL 0 z‖ from fun z ↦ by rw [valueHkL_zero],
        map_sub, hval_phi]
      have hle1 : ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 phi) -
          TauCeti.W1p0.valueL w0‖ < ε / 2 := by
        rw [TauCeti.W1p0.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
          ← map_sub, TauCeti.W1p.valueL_apply]
        exact (TauCeti.W1p.norm_value_le _).trans_lt (by simpa [dist_eq_norm'] using hphi)
      exact (norm_sub_le_norm_sub_add_norm_sub _ (TauCeti.W1p0.valueL w0) _).trans_lt
        ((add_lt_add hle1 (by simpa [dist_eq_norm'] using hw0)).trans_eq (add_halves ε))
  | m + 1, u, ε, hε => by
      obtain ⟨f, hf, hdist⟩ :=
        exists_contDiff_infty_ofContDiffHk_dist_lt m (derivStepL m u) (half_pos hε)
      let F : ℝ → ℝ := fun x ↦ traceZeroL 0 (m + 1) (Nat.succ_pos m) u + ∫ s in (0 : ℝ)..x, f s
      have hF_deriv : ∀ x, HasDerivAt F (f x) x := fun x ↦ by
        simpa only [zero_add] using (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
          |>.const_add (traceZeroL 0 (m + 1) (Nat.succ_pos m) u)
      have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_infty_of_hasDerivAt hf hF_deriv
      refine ⟨F, hF, ?_⟩
      let w : HkSpace (m + 1) :=
        ofContDiffHk (m + 1) F (hF.of_le (by exact_mod_cast (le_top : (m + 1 : ℕ∞) ≤ ⊤))) - u
      have hdw : derivStepL m w =
          ofContDiffHk m f (hf.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))) -
            derivStepL m u := by
        rw [map_sub, derivStepL_ofContDiffHk]; congr 1
        exact ofContDiffHk_congr fun x _ ↦ (hF_deriv x).deriv
      have htr0 : traceZeroL 0 (m + 1) (Nat.succ_pos m) w = 0 := by
        rw [map_sub, traceZeroL_ofContDiffHk]; simp [F, iteratedDeriv_zero]
      have hrep_le : ∀ x : Icc (0 : ℝ) 1,
          |iteratedRepL 0 (m + 1) (Nat.succ_pos m) w x| ≤ ‖derivStepL m w‖ := fun x ↦ by
        have hftc := integral_iteratedDerivLpL_eq_iteratedRepL_sub 0 (m + 1) (Nat.succ_pos m)
          w leftEnd x
        rw [← traceZeroL_apply, htr0, sub_zero, coe_leftEnd] at hftc
        rw [← hftc, iteratedDerivLpL_succ_succ, iteratedDerivLpL_zero]
        exact (abs_intervalIntegral_le_norm_l2Space _ x.2).trans (norm_valueHkL_apply_le m _)
      have hval_sq : ‖valueHkL (m + 1) w‖ ^ 2 ≤ ‖derivStepL m w‖ ^ 2 := by
        rw [norm_l2Space_sq_eq_integral]
        have hae := iteratedDerivLpL_ae_eq_iteratedRepL 0 (m + 1) (Nat.succ_pos m) w
        rw [iteratedDerivLpL_zero] at hae
        rw [show ∫ x in Ioo (0 : ℝ) 1, (valueHkL (m + 1) w x) ^ 2 = ∫ x in Ioo (0 : ℝ) 1,
            (iteratedRepL 0 (m + 1) (Nat.succ_pos m) w (projIcc 0 1 zero_le_one x)) ^ 2 from
          integral_congr_ae (hae.mono fun _ hx ↦ by dsimp only; rw [hx])]
        exact integral_Ioo_sq_le_of_abs_le
          ((((iteratedRepL 0 (m + 1) (Nat.succ_pos m) w).continuous.comp
            continuous_projIcc).pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          fun _ _ ↦ hrep_le _
      refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
      change ‖w‖ ^ 2 < ε ^ 2; rw [norm_sq_eq_norm_value_sq_add_norm_derivStepL_sq m w]
      have hd_sq := pow_lt_pow_left₀ (hdw ▸ hdist) (norm_nonneg (derivStepL m w)) two_ne_zero
      nlinarith

/-- Real vector space of `C^∞` functions on `ℝ`, used as a common dense core across `H^m(I)`. -/
def smoothSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f}
  zero_mem' := by rw [Set.mem_ofPred_eq]; exact contDiff_const
  add_mem' {f g} hf hg := by rw [Set.mem_ofPred_eq] at hf hg ⊢; exact hf.add hg
  smul_mem' c f hf := by rw [Set.mem_ofPred_eq] at hf ⊢; exact hf.const_smul c

@[simp] theorem mem_smoothSubmodule_iff (f : ℝ → ℝ) :
    f ∈ smoothSubmodule ↔ ContDiff ℝ (⊤ : ℕ∞) f := (Iff.rfl)

theorem contDiff_smoothSubmodule (f : smoothSubmodule) : ContDiff ℝ (⊤ : ℕ∞) f.1 := (f.2)

/-- Restriction linear map embedding `smoothSubmodule` into `HkSpace m`. -/
def smoothToHkₗ (m : ℕ) : smoothSubmodule →ₗ[ℝ] HkSpace m where
  toFun f := ofContDiffHk m f.1
    ((contDiff_smoothSubmodule f).of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)))
  map_add' f g := by
    have hle : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    apply valueHkL_injective m; rw [map_add]; apply Lp.ext_iff.mpr
    filter_upwards [valueHkL_ofContDiffHk_ae m (f + g).1
        ((contDiff_smoothSubmodule (f + g)).of_le hle),
      Lp.coeFn_add (valueHkL m (ofContDiffHk m f.1 ((contDiff_smoothSubmodule f).of_le hle)))
        (valueHkL m (ofContDiffHk m g.1 ((contDiff_smoothSubmodule g).of_le hle))),
      valueHkL_ofContDiffHk_ae m f.1 ((contDiff_smoothSubmodule f).of_le hle),
      valueHkL_ofContDiffHk_ae m g.1 ((contDiff_smoothSubmodule g).of_le hle)]
      with x hfg hadd hf hg
    rw [hfg, hadd, Submodule.coe_add, Pi.add_apply, Pi.add_apply, hf, hg]
  map_smul' c f := by
    have hle : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    apply valueHkL_injective m; rw [RingHom.id_apply, map_smul]; apply Lp.ext_iff.mpr
    filter_upwards [valueHkL_ofContDiffHk_ae m (c • f).1
        ((contDiff_smoothSubmodule (c • f)).of_le hle),
      Lp.coeFn_smul c (valueHkL m (ofContDiffHk m f.1 ((contDiff_smoothSubmodule f).of_le hle))),
      valueHkL_ofContDiffHk_ae m f.1 ((contDiff_smoothSubmodule f).of_le hle)] with x hcf hsmul hf
    rw [hcf, hsmul, Submodule.coe_smul_of_tower, Pi.smul_apply, Pi.smul_apply, hf]

theorem smoothToHkₗ_apply (m : ℕ) (f : smoothSubmodule) : smoothToHkₗ m f = ofContDiffHk m f.1
    ((contDiff_smoothSubmodule f).of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))) := (rfl)

theorem denseRange_smoothToHkₗ (m : ℕ) : DenseRange (smoothToHkₗ m) :=
  Metric.denseRange_iff.mpr fun v ε hε ↦ by
    obtain ⟨f, hf, hd⟩ := exists_contDiff_infty_ofContDiffHk_dist_lt m v hε
    exact ⟨⟨f, hf⟩, by simpa only [dist_eq_norm', smoothToHkₗ_apply] using hd⟩

theorem traceZeroL_smoothToHkₗ (j m : ℕ) (h : j < m) (f : smoothSubmodule) :
    traceZeroL j m h (smoothToHkₗ m f) = iteratedDeriv j f.1 0 :=
  traceZeroL_ofContDiffHk j m h f.1 _

theorem traceOneL_smoothToHkₗ (j m : ℕ) (h : j < m) (f : smoothSubmodule) :
    traceOneL j m h (smoothToHkₗ m f) = iteratedDeriv j f.1 1 :=
  traceOneL_ofContDiffHk j m h f.1 _

theorem valueHkL_smoothToHkₗ_ae (m : ℕ) (f : smoothSubmodule) :
    ∀ᵐ x ∂volume.restrict (unitIntervalOpen : Set ℝ),
      (valueHkL m (smoothToHkₗ m f) : ℝ → ℝ) x = f.1 x := valueHkL_ofContDiffHk_ae m f.1 _

theorem valueHkL_smoothToHkₗ (m : ℕ) (f : smoothSubmodule) :
    valueHkL m (smoothToHkₗ m f) = smoothToHkₗ 0 f := by
  rw [← valueHkL_zero (smoothToHkₗ 0 f)]; apply Lp.ext_iff.mpr
  filter_upwards [valueHkL_smoothToHkₗ_ae m f, valueHkL_smoothToHkₗ_ae 0 f] with _ hm h0
  exact hm.trans h0.symm

theorem lowerOrderHkL_smoothToHkₗ (m : ℕ) (f : smoothSubmodule) :
    lowerOrderHkL m (smoothToHkₗ (m + 1) f) = smoothToHkₗ m f := by
  apply valueHkL_injective m
  rw [lowerOrderHkL_apply, valueHkL_apply, ← TauCeti.Wkp.value_succ, ← valueHkL_apply,
    valueHkL_smoothToHkₗ, valueHkL_smoothToHkₗ]

theorem norm_smoothToHkₗ_sq (m : ℕ) (f : smoothSubmodule) :
    ‖smoothToHkₗ m f‖ ^ 2 =
      ∑ k : Fin (m + 1), ∫ y in Ioo (0 : ℝ) 1, (iteratedDeriv k.1 f.1 y) ^ 2 := by
  have hle : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
  rw [norm_hkSpace_sq_eq_sum m]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_l2Space_sq_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [iteratedDerivLpL_ofContDiffHk_ae k.1 m (Nat.lt_succ_iff.mp k.2) f.1
    ((contDiff_smoothSubmodule f).of_le hle)] with y hy
  rw [smoothToHkₗ_apply]; exact congr_arg (· ^ 2) hy

theorem iteratedDeriv_sum_contDiff {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (g i)) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, iteratedDeriv j (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
      have hle_j : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
      have h0 : ContDiff ℝ j (g i₀) := (hg i₀ (Finset.mem_insert_self i₀ s)).of_le hle_j
      have hs : ContDiff ℝ j (fun y ↦ ∑ i ∈ s, g i y) :=
        (ContDiff.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)).of_le hle_j
      have hfn : (fun y ↦ ∑ i ∈ insert i₀ s, g i y) = g i₀ + fun y ↦ ∑ i ∈ s, g i y := by
        ext y; simp [Finset.sum_insert hi₀]
      rw [hfn, iteratedDeriv_add h0.contDiffAt hs.contDiffAt, Finset.sum_insert hi₀,
        ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

theorem iteratedDeriv_fin_poly {N : ℕ} (c : Fin N → ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y : ℝ ↦ ∑ i : Fin N, c i * y ^ i.1) x =
      ∑ i : Fin N, c i * (i.1.descFactorial j : ℝ) * x ^ (i.1 - j) := by
  rw [iteratedDeriv_sum_contDiff (g := fun (i : Fin N) y ↦ c i * y ^ i.1) Finset.univ
    (fun i _ ↦ contDiff_const.mul (contDiff_id.pow i.1)) j x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y : ℝ ↦ c i * y ^ i.1) = c i • fun y : ℝ ↦ y ^ i.1 from
      funext fun y ↦ by simp [smul_eq_mul],
    iteratedDeriv_const_smul_field, smul_eq_mul, iteratedDeriv_pow, mul_assoc]

theorem iteratedDeriv_comp_affine :
    ∀ (j : ℕ) (a b : ℝ) {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ∀ x : ℝ,
      iteratedDeriv j (fun y ↦ g (a * y + b)) x = a ^ j * iteratedDeriv j g (a * x + b)
  | 0, _, _, _, _, _ => by simp
  | j + 1, a, b, g, hg, x => by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hd : deriv (fun y ↦ g (a * y + b)) = a • fun y ↦ deriv g (a * y + b) := by
        ext y
        have h1 : HasDerivAt g (deriv g (a * y + b)) (a * y + b) :=
          ((hg.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable
            one_ne_zero (a * y + b)).hasDerivAt
        have hc : HasDerivAt (fun z ↦ g (a * z + b)) (deriv g (a * y + b) * (a * 1 + 0)) y :=
          h1.comp y (((hasDerivAt_id y).const_mul a).add (hasDerivAt_const y b))
        rw [Pi.smul_apply, smul_eq_mul, hc.deriv]; ring
      have hdg : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := contDiff_infty.mpr fun n ↦
        ((by exact_mod_cast hg.of_le (by exact_mod_cast (le_top : (n + 1 : ℕ∞) ≤ ⊤)) :
          ContDiff ℝ ((n : ℕ∞ω) + 1) g).deriv')
      rw [hd, iteratedDeriv_const_smul_field, smul_eq_mul,
        iteratedDeriv_comp_affine j a b hdg x]; ring

private lemma iteratedDeriv_comp_one_sub (j : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : ℝ) :
    iteratedDeriv j (fun y ↦ g (1 - y)) x = (-1 : ℝ) ^ j * iteratedDeriv j g (1 - x) := by
  simpa [sub_eq_neg_add] using iteratedDeriv_comp_affine j (-1) 1 hg x

/-! ### 2. Hestenes Reflection and Periodic Fourier Spectral Retract -/

private def hestenesWeight : Fin 5 → ℝ := ![15, -40, 45, -24, 5]

private lemma sum_hestenesWeight_pow {j : ℕ} (hj : j < 5) :
    ∑ r : Fin 5, hestenesWeight r * (-((r.1 : ℝ) + 1)) ^ j = 1 := by
  interval_cases j <;> simp [Fin.sum_univ_five, hestenesWeight] <;> norm_num

private def cutoffPoly (y : ℝ) : ℝ :=
  (1 + 5 * y + 15 * y ^ 2 + 35 * y ^ 3 + 70 * y ^ 4) * (1 - y) ^ 5

private lemma contDiff_cutoffPoly : ContDiff ℝ (⊤ : ℕ∞) cutoffPoly := by
  unfold cutoffPoly; fun_prop

private lemma iteratedDeriv_cutoffPoly_endpoints {j : ℕ} (hj : j < 5) :
    iteratedDeriv j cutoffPoly 0 = (if j = 0 then 1 else 0) ∧
      iteratedDeriv j cutoffPoly 1 = 0 := by
  let c : Fin 10 → ℝ := ![1, 0, 0, 0, 0, -126, 420, -540, 315, -70]
  rw [show cutoffPoly = fun y : ℝ ↦ ∑ i : Fin 10, c i * y ^ i.1 by
    ext y; unfold cutoffPoly; simp [Fin.sum_univ_succ, c]; ring,
    iteratedDeriv_fin_poly, iteratedDeriv_fin_poly]
  interval_cases j <;> simp [Fin.sum_univ_succ, c, Nat.descFactorial] <;> norm_num

private def hestenesLeft (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  cutoffPoly (-6 * x) * ∑ r : Fin 5, hestenesWeight r * f (-((r.1 : ℝ) + 1) * x)

private def hestenesRight (f : ℝ → ℝ) (x : ℝ) : ℝ := hestenesLeft (fun y ↦ f (1 - y)) (1 - x)

private lemma contDiff_hestenesLeft {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (hestenesLeft f) := by
  unfold hestenesLeft; exact (contDiff_cutoffPoly.comp (contDiff_const.mul contDiff_id)).mul
    (ContDiff.sum fun _ _ ↦ contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id)))

private lemma contDiff_hestenesRight {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (hestenesRight f) :=
  (contDiff_hestenesLeft (hf.comp (contDiff_const.sub contDiff_id))).comp
    (contDiff_const.sub contDiff_id)

private lemma iteratedDeriv_hestenesLeft_formula {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (j : ℕ) (x : ℝ) : iteratedDeriv j (hestenesLeft f) x = ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ((-6 : ℝ) ^ i * iteratedDeriv i cutoffPoly (-6 * x)) *
        ∑ r : Fin 5, hestenesWeight r * (-((r.1 : ℝ) + 1)) ^ (j - i) *
          iteratedDeriv (j - i) f (-((r.1 : ℝ) + 1) * x) := by
  have hle_j : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  let s : ℝ → ℝ := fun z ↦ ∑ r : Fin 5, hestenesWeight r * f (-((r.1 : ℝ) + 1) * z)
  have hc_top : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ cutoffPoly (-6 * z)) :=
    contDiff_cutoffPoly.comp (contDiff_const.mul contDiff_id)
  have hs_top : ContDiff ℝ (⊤ : ℕ∞) s :=
    ContDiff.sum fun _ _ ↦ contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))
  change iteratedDeriv j ((fun z ↦ cutoffPoly (-6 * z)) * s) x = _
  rw [iteratedDeriv_mul (hc_top.of_le hle_j).contDiffAt (hs_top.of_le hle_j).contDiffAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show iteratedDeriv i (fun z ↦ cutoffPoly (-6 * z)) x =
      (-6 : ℝ) ^ i * iteratedDeriv i cutoffPoly (-6 * x) by
    simpa using iteratedDeriv_comp_affine i (-6) 0 contDiff_cutoffPoly x]; congr 1
  dsimp only [s]; rw [iteratedDeriv_sum_contDiff (g := fun (r : Fin 5) z ↦
      hestenesWeight r * f (-((r.1 : ℝ) + 1) * z)) Finset.univ
    (fun _ _ ↦ contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))) (j - i) x]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show (fun z ↦ hestenesWeight r * f (-((r.1 : ℝ) + 1) * z)) =
      hestenesWeight r • fun z ↦ f (-((r.1 : ℝ) + 1) * z + 0) by ext z; simp [smul_eq_mul],
    iteratedDeriv_const_smul_field, smul_eq_mul,
    iteratedDeriv_comp_affine (j - i) (-((r.1 : ℝ) + 1)) 0 hf x, add_zero]; ring

private lemma iteratedDeriv_hestenesLeft_endpoints {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {j : ℕ} (hj : j < 5) : iteratedDeriv j (hestenesLeft f) 0 = iteratedDeriv j f 0 ∧
      iteratedDeriv j (hestenesLeft f) (-1 / 6) = 0 := by
  rw [iteratedDeriv_hestenesLeft_formula hf j 0, iteratedDeriv_hestenesLeft_formula hf j (-1 / 6)]
  refine ⟨?_, Finset.sum_eq_zero fun i hi ↦ ?_⟩
  · rw [Finset.sum_eq_single 0]
    · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_zero,
        (iteratedDeriv_cutoffPoly_endpoints (by norm_num : 0 < 5)).1, ↓reduceIte, mul_one,
        Nat.sub_zero, one_mul, ← Finset.sum_mul, sum_hestenesWeight_pow hj]
    · exact fun i hi hi0 ↦ by simp [(iteratedDeriv_cutoffPoly_endpoints
        (Nat.lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hi) hj)).1, hi0]
    · simp
  · rw [show (-6 : ℝ) * (-1 / 6) = 1 by norm_num, (iteratedDeriv_cutoffPoly_endpoints
      (Nat.lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hi) hj)).2]; ring

private lemma iteratedDeriv_hestenesRight_endpoints {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {j : ℕ} (hj : j < 5) : iteratedDeriv j (hestenesRight f) 1 = iteratedDeriv j f 1 ∧
      iteratedDeriv j (hestenesRight f) (7 / 6) = 0 := by
  let g : ℝ → ℝ := fun y ↦ f (1 - y)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_const.sub contDiff_id)
  unfold hestenesRight
  rw [iteratedDeriv_comp_one_sub j (contDiff_hestenesLeft hg) 1,
    iteratedDeriv_comp_one_sub j (contDiff_hestenesLeft hg) (7 / 6), sub_self,
    show (1 : ℝ) - 7 / 6 = -1 / 6 by norm_num, (iteratedDeriv_hestenesLeft_endpoints hg hj).1,
    (iteratedDeriv_hestenesLeft_endpoints hg hj).2, mul_zero]
  refine ⟨?_, rfl⟩
  rw [iteratedDeriv_comp_one_sub j hf 0, sub_zero, ← mul_assoc, ← mul_pow,
    show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]

private def hestenesExtDeriv (j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < -1 / 6 then 0 else if x < 0 then iteratedDeriv j (hestenesLeft f) x
  else if x < 1 then iteratedDeriv j f x
  else if x < 7 / 6 then iteratedDeriv j (hestenesRight f) x else 0

private abbrev hestenesExt (f : ℝ → ℝ) : ℝ → ℝ := hestenesExtDeriv 0 f

private lemma continuous_piecewise_lt {a : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (ha : g₁ a = g₂ a) :
    Continuous fun x ↦ if x < a then g₁ x else g₂ x := by
  rw [show (fun x ↦ if x < a then g₁ x else g₂ x) = fun x ↦ if x ≤ a then g₁ x else g₂ x from
    funext fun x ↦ by
      rcases lt_trichotomy x a with h | rfl | h
      · simp [h, h.le]
      · simp [ha]
      · simp [not_lt.mpr h.le, not_le.mpr h]]
  exact Continuous.if_le hg₁ hg₂ continuous_id continuous_const fun _ hx ↦ hx ▸ ha

private lemma continuous_hestenesExtDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {j : ℕ} (hj : j < 5) : Continuous (hestenesExtDeriv j f) := by
  have hle : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  obtain ⟨hL0, hLm⟩ := iteratedDeriv_hestenesLeft_endpoints hf hj
  obtain ⟨hR1, hRp⟩ := iteratedDeriv_hestenesRight_endpoints hf hj
  unfold hestenesExtDeriv
  refine continuous_piecewise_lt continuous_const (continuous_piecewise_lt
    ((contDiff_hestenesLeft hf).continuous_iteratedDeriv j hle)
    (continuous_piecewise_lt (hf.continuous_iteratedDeriv j hle)
      (continuous_piecewise_lt ((contDiff_hestenesRight hf).continuous_iteratedDeriv j hle)
        continuous_const hRp) (by split_ifs <;> first | exact hR1.symm | linarith))
    (by split_ifs <;> first | exact hL0 | linarith))
    (by split_ifs <;> first | exact hLm.symm | linarith)

private lemma measurable_hestenesExtDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) :
    Measurable (hestenesExtDeriv j f) := by
  have hle : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  unfold hestenesExtDeriv
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iio
    ((contDiff_hestenesLeft hf).continuous_iteratedDeriv j hle).measurable
    (Measurable.ite measurableSet_Iio (hf.continuous_iteratedDeriv j hle).measurable
      (Measurable.ite measurableSet_Iio
        ((contDiff_hestenesRight hf).continuous_iteratedDeriv j hle).measurable
        measurable_const)))

private lemma intervalIntegrable_hestenesExtDeriv_sq {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (j : ℕ) (a b : ℝ) : IntervalIntegrable (fun x ↦ (hestenesExtDeriv j f x) ^ 2) volume a b := by
  have hle : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  obtain ⟨B₁, hB₁⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    ((contDiff_hestenesLeft hf).continuous_iteratedDeriv j hle).continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv j hle).continuousOn
  obtain ⟨B₃, hB₃⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    ((contDiff_hestenesRight hf).continuous_iteratedDeriv j hle).continuousOn
  let M : ℝ := max 0 (max B₁ (max B₂ B₃))
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M ^ 2))
    ((measurable_hestenesExtDeriv hf j).pow_const 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_)
  have hxK : x ∈ uIcc a b := uIoc_subset_uIcc hx
  have habs : |hestenesExtDeriv j f x| ≤ M := by
    unfold hestenesExtDeriv; split_ifs
    · rw [abs_zero]; exact le_max_left _ _
    · exact (Real.norm_eq_abs _ ▸ hB₁ x hxK).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (Real.norm_eq_abs _ ▸ hB₂ x hxK).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (Real.norm_eq_abs _ ▸ hB₃ x hxK).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · rw [abs_zero]; exact le_max_left _ _
  dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma intervalIntegrable_hestenesExtDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (j : ℕ) (a b : ℝ) : IntervalIntegrable (hestenesExtDeriv j f) volume a b := by
  refine IntervalIntegrable.mono_fun' ((intervalIntegrable_const (c := (1 : ℝ))).add
    (intervalIntegrable_hestenesExtDeriv_sq hf j a b))
    (measurable_hestenesExtDeriv hf j).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_uIoc fun x _ ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, ← sq_abs]
  nlinarith [sq_nonneg (|hestenesExtDeriv j f x| - 1), abs_nonneg (hestenesExtDeriv j f x)]

private lemma hasDerivWithinAt_right_of_eq_on_Ico {g h : ℝ → ℝ} {g' x b : ℝ} (hxb : x < b)
    (hg : HasDerivAt g g' x) (heq : ∀ y ∈ Ico x b, h y = g y) :
    HasDerivWithinAt h g' (Ioi x) x :=
  hg.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hxb) fun y hy ↦ heq y (Ioo_subset_Ico_self hy))
    (heq x (left_mem_Ico.mpr hxb))

private lemma hasDerivWithinAt_hestenesExtDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (j : ℕ) (x : ℝ) :
    HasDerivWithinAt (hestenesExtDeriv j f) (hestenesExtDeriv (j + 1) f x) (Ioi x) x := by
  have hle1 : ((j + 1 : ℕ) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) :=
    by exact_mod_cast (le_top : (j + 1 : ℕ∞) ≤ ⊤)
  have hd : ∀ {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x := fun {g} hg ↦ by
    rw [iteratedDeriv_succ]
    exact ((hg.of_le hle1).differentiable_iteratedDeriv j
      (by exact_mod_cast Nat.lt_succ_self j) x).hasDerivAt
  by_cases h1 : x < -1 / 6
  · rw [show hestenesExtDeriv (j + 1) f x = 0 by unfold hestenesExtDeriv; split_ifs <;> linarith]
    exact hasDerivWithinAt_right_of_eq_on_Ico h1 (hasDerivAt_const x (0 : ℝ)) fun y hy ↦ by
      unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith [hy.1, hy.2]
  · by_cases h2 : x < 0
    · rw [show hestenesExtDeriv (j + 1) f x = iteratedDeriv (j + 1) (hestenesLeft f) x by
        unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith]
      exact hasDerivWithinAt_right_of_eq_on_Ico h2 (hd (contDiff_hestenesLeft hf)) fun y hy ↦ by
        unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith [hy.1, hy.2]
    · by_cases h3 : x < 1
      · rw [show hestenesExtDeriv (j + 1) f x = iteratedDeriv (j + 1) f x by
          unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith]
        exact hasDerivWithinAt_right_of_eq_on_Ico h3 (hd hf) fun y hy ↦ by
          unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith [hy.1, hy.2]
      · by_cases h4 : x < 7 / 6
        · rw [show hestenesExtDeriv (j + 1) f x = iteratedDeriv (j + 1) (hestenesRight f) x by
            unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith]
          exact hasDerivWithinAt_right_of_eq_on_Ico h4 (hd (contDiff_hestenesRight hf))
            fun y hy ↦ by
              unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith [hy.1, hy.2]
        · rw [show hestenesExtDeriv (j + 1) f x = 0 by
            unfold hestenesExtDeriv; simp [h1, h2, h3, h4]]
          exact hasDerivWithinAt_right_of_eq_on_Ico (lt_add_one x) (hasDerivAt_const x (0 : ℝ))
            fun y hy ↦ by
              unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith [hy.1, hy.2]

private lemma hab4_lt : (-1 : ℝ) < 3 := by norm_num

private lemma fourierCoeffOn_hestenesExt_norm_sq {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ {m : ℕ}, m ≤ 5 → ∀ n : ℤ,
      (((n : ℝ) * Real.pi / 2) ^ 2) ^ m *
        ‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt f x : ℂ)) n‖ ^ 2 ≤
      ‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExtDeriv m f x : ℂ)) n‖ ^ 2
  | 0, _, _ => by simp [hestenesExt]
  | m + 1, hm, n => by
      by_cases hn : n = 0
      · subst hn; simp [zero_pow (Nat.succ_ne_zero m)]
      · have hm_lt : m < 5 := Nat.lt_of_succ_le hm
        have hstep : fourierCoeffOn hab4_lt (fun x ↦ (hestenesExtDeriv m f x : ℂ)) n =
            (2 / (Real.pi * Complex.I * n)) *
              fourierCoeffOn hab4_lt (fun x ↦ (hestenesExtDeriv (m + 1) f x : ℂ)) n := by
          have hc : ContinuousOn (fun x ↦ (hestenesExtDeriv m f x : ℂ)) (uIcc (-1) 3) :=
            (Complex.continuous_ofReal.comp (continuous_hestenesExtDeriv hf hm_lt)).continuousOn
          have hd : ∀ x ∈ Ioo (min (-1 : ℝ) 3) (max (-1 : ℝ) 3),
              HasDerivWithinAt (fun y ↦ (hestenesExtDeriv m f y : ℂ))
                (hestenesExtDeriv (m + 1) f x : ℂ) (Ioi x) x :=
            fun x _ ↦ (hasDerivWithinAt_hestenesExtDeriv hf m x).ofReal_comp
          have hi : IntervalIntegrable (fun x ↦ (hestenesExtDeriv (m + 1) f x : ℂ))
              volume (-1) 3 :=
            IntervalIntegrable.mono_fun'
              (intervalIntegrable_hestenesExtDeriv hf (m + 1) (-1) 3).abs
              (Complex.continuous_ofReal.measurable.comp
                (measurable_hestenesExtDeriv hf (m + 1))).aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_uIoc fun x _ ↦ by simp [Complex.norm_real])
          rw [fourierCoeffOn_of_hasDeriv_right hab4_lt hn hc hd hi,
            show hestenesExtDeriv m f (-1) = 0 by unfold hestenesExtDeriv; norm_num,
            show hestenesExtDeriv m f 3 = 0 by unfold hestenesExtDeriv; norm_num,
            Complex.ofReal_zero, sub_self, mul_zero, zero_sub,
            show ((3 : ℝ) : ℂ) - ((-1 : ℝ) : ℂ) = 4 by norm_num]
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Int.cast_ne_zero.mpr hn,
            Complex.I_ne_zero]; ring
        have hnorm_step : (((n : ℝ) * Real.pi / 2) ^ 2) *
            ‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExtDeriv m f x : ℂ)) n‖ ^ 2 =
            ‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExtDeriv (m + 1) f x : ℂ)) n‖ ^ 2 := by
          rw [hstep, norm_mul, mul_pow]
          have hcoef : ‖(2 : ℂ) / ((Real.pi : ℂ) * Complex.I * (n : ℂ))‖ ^ 2 =
              1 / (((n : ℝ) * Real.pi / 2) ^ 2) := by
            rw [norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le,
              Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_ofNat, div_pow, mul_pow,
              sq_abs]
            field_simp [Real.pi_pos.ne', (Int.cast_ne_zero (α := ℝ)).mpr hn]
          rw [hcoef]; field_simp [Real.pi_pos.ne', (Int.cast_ne_zero (α := ℝ)).mpr hn]
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (fourierCoeffOn_hestenesExt_norm_sq hf (Nat.le_of_succ_le hm) n)
          (sq_nonneg _)).trans_eq hnorm_step

private lemma integral_hestenesLeft_sq_le (m : ℕ) {j : ℕ} (hj : j ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g →
      ∫ x in (-1 / 6 : ℝ)..0, (iteratedDeriv j (hestenesLeft g) x) ^ 2 ≤
        C * ∑ k : Fin (m + 1), ∫ y in Ioo (0 : ℝ) 1, (iteratedDeriv k.1 g y) ^ 2 := by
  let cCoef : ℕ → ℝ → ℝ := fun i x ↦
    (j.choose i : ℝ) * ((-6 : ℝ) ^ i * iteratedDeriv i cutoffPoly (-6 * x))
  have hc_cont : Continuous fun x : ℝ ↦ ∑ i ∈ Finset.range (j + 1), (cCoef i x) ^ 2 :=
    continuous_sum_finset _ fun i _ ↦ (continuous_const.mul (continuous_const.mul
      ((contDiff_cutoffPoly.continuous_iteratedDeriv i
        (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).comp
          (continuous_const.mul continuous_id)))).pow 2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 / 6 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hc_cont.continuousOn
  let W : ℝ := ∑ i ∈ Finset.range (j + 1), ∑ r : Fin 5,
    (hestenesWeight r * (-((r.1 : ℝ) + 1)) ^ (j - i)) ^ 2
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let K : ℝ := max 0 B * (W + 1)
  have hK_nn : 0 ≤ K := mul_nonneg (le_max_left _ _) (by linarith)
  refine ⟨K * (5 * (j + 1 : ℝ)), by positivity, fun g hg ↦ ?_⟩
  have hle_j : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have hint_lhs : IntervalIntegrable (fun x ↦ (iteratedDeriv j (hestenesLeft g) x) ^ 2)
      volume (-1 / 6) 0 :=
    (((contDiff_hestenesLeft hg).continuous_iteratedDeriv j hle_j).pow 2).intervalIntegrable _ _
  have hpt : ∀ x ∈ Icc (-1 / 6 : ℝ) 0, (iteratedDeriv j (hestenesLeft g) x) ^ 2 ≤ K *
      ∑ i ∈ Finset.range (j + 1), ∑ r : Fin 5,
        (iteratedDeriv (j - i) g (-((r.1 : ℝ) + 1) * x)) ^ 2 := fun x hx ↦ by
    rw [iteratedDeriv_hestenesLeft_formula hg j x]
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (j + 1)) (fun i ↦ cCoef i x)
      (fun i ↦ ∑ r : Fin 5, hestenesWeight r * (-((r.1 : ℝ) + 1)) ^ (j - i) *
        iteratedDeriv (j - i) g (-((r.1 : ℝ) + 1) * x))
    have hc_le : ∑ i ∈ Finset.range (j + 1), (cCoef i x) ^ 2 ≤ max 0 B := by
      have h1 := hB x hx
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      exact h1.trans (le_max_right 0 B)
    have hcs2 : ∑ i ∈ Finset.range (j + 1),
        (∑ r : Fin 5, hestenesWeight r * (-((r.1 : ℝ) + 1)) ^ (j - i) *
          iteratedDeriv (j - i) g (-((r.1 : ℝ) + 1) * x)) ^ 2 ≤
        (W + 1) * ∑ i ∈ Finset.range (j + 1), ∑ r : Fin 5,
          (iteratedDeriv (j - i) g (-((r.1 : ℝ) + 1) * x)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun r : Fin 5 ↦ hestenesWeight r * (-((r.1 : ℝ) + 1)) ^ (j - i))
        (fun r : Fin 5 ↦ iteratedDeriv (j - i) g (-((r.1 : ℝ) + 1) * x))
      have hleW : ∑ r : Fin 5, (hestenesWeight r * (-((r.1 : ℝ) + 1)) ^ (j - i)) ^ 2 ≤ W :=
        Finset.single_le_sum
          (f := fun k ↦ ∑ r : Fin 5, (hestenesWeight r * (-((r.1 : ℝ) + 1)) ^ (j - k)) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hi
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact hcs1.trans ((mul_le_mul hc_le hcs2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (le_max_left 0 B)).trans_eq (mul_assoc _ _ _).symm)
  let S : ℝ := ∑ k : Fin (m + 1), ∫ y in Ioo (0 : ℝ) 1, (iteratedDeriv k.1 g y) ^ 2
  have hle_ji : ∀ i : ℕ, ((j - i : ℕ) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) :=
    fun _ ↦ WithTop.coe_le_coe.mpr le_top
  have hcont_term : ∀ (i : ℕ) (r : Fin 5),
      Continuous fun x : ℝ ↦ (iteratedDeriv (j - i) g (-((r.1 : ℝ) + 1) * x)) ^ 2 := fun i r ↦
    ((hg.continuous_iteratedDeriv (j - i) (hle_ji i)).comp
      (continuous_const.mul continuous_id)).pow 2
  have hcont_sum : Continuous fun x : ℝ ↦ ∑ i ∈ Finset.range (j + 1), ∑ r : Fin 5,
      (iteratedDeriv (j - i) g (-((r.1 : ℝ) + 1) * x)) ^ 2 :=
    continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun r _ ↦ hcont_term i r
  calc ∫ x in (-1 / 6 : ℝ)..0, (iteratedDeriv j (hestenesLeft g) x) ^ 2
      ≤ ∫ x in (-1 / 6 : ℝ)..0, K * ∑ i ∈ Finset.range (j + 1), ∑ r : Fin 5,
          (iteratedDeriv (j - i) g (-((r.1 : ℝ) + 1) * x)) ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num) hint_lhs
          ((continuous_const.mul hcont_sum).intervalIntegrable _ _) hpt
    _ = K * ∑ i ∈ Finset.range (j + 1), ∑ r : Fin 5,
          ∫ x in (-1 / 6 : ℝ)..0, (iteratedDeriv (j - i) g (-((r.1 : ℝ) + 1) * x)) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral_sum_finset _
          (fun i _ ↦ continuous_sum_finset _ fun r _ ↦ hcont_term i r)]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦
          intervalIntegral_sum_finset _ (fun r _ ↦ hcont_term i r) (-1 / 6) 0
    _ ≤ K * ∑ _i ∈ Finset.range (j + 1), ∑ _r : Fin 5, S := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_) hK_nn
        let a : ℝ := (r.1 : ℝ) + 1
        have ha1 : 1 ≤ a := by dsimp [a]; linarith
        have ha_lt : a ≤ 5 := by
          dsimp [a]; linarith [show (r.1 : ℝ) ≤ 4 by exact_mod_cast Nat.le_of_lt_succ r.2]
        rw [intervalIntegral.integral_comp_mul_left
          (f := fun y ↦ (iteratedDeriv (j - i) g y) ^ 2) (a := (-1 / 6 : ℝ)) (b := 0)
          (by linarith : -a ≠ 0), smul_eq_mul, show -a * (-1 / 6 : ℝ) = a / 6 by ring, mul_zero,
          intervalIntegral.integral_symm 0 (a / 6), inv_neg, neg_mul, mul_neg, neg_neg,
          intervalIntegral_eq_setIntegral_Ioo (by positivity)]
        have hset_le : ∫ y in Ioo (0 : ℝ) (a / 6), (iteratedDeriv (j - i) g y) ^ 2 ≤
            ∫ y in Ioo (0 : ℝ) 1, (iteratedDeriv (j - i) g y) ^ 2 :=
          setIntegral_mono_set (((hg.continuous_iteratedDeriv (j - i) (hle_ji i)).pow
            2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall fun _ hy ↦ Ioo_subset_Ioo_right (by linarith) hy)
        let idx : Fin (m + 1) := ⟨j - i, Nat.lt_succ_of_le ((Nat.sub_le j i).trans hj)⟩
        exact ((mul_le_of_le_one_left (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
          (inv_le_one_of_one_le₀ ha1)).trans hset_le).trans (Finset.single_le_sum
            (f := fun k : Fin (m + 1) ↦ ∫ y in Ioo (0 : ℝ) 1, (iteratedDeriv k.1 g y) ^ 2)
            (fun _ _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ idx))
    _ = K * (5 * (j + 1 : ℝ)) * S := by simp; ring

private lemma integral_hestenesExtDeriv_sq_le (m : ℕ) {j : ℕ} (hj : j ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : smoothSubmodule,
      ∫ x in (-1 : ℝ)..3, (hestenesExtDeriv j f.1 x) ^ 2 ≤ C * ‖smoothToHkₗ m f‖ ^ 2 := by
  obtain ⟨CL, hCL_nn, hCL⟩ := integral_hestenesLeft_sq_le m hj
  refine ⟨2 * CL + 1, by positivity, fun f ↦ ?_⟩
  have hf := contDiff_smoothSubmodule f
  have hi := fun a b ↦ intervalIntegrable_hestenesExtDeriv_sq hf j a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-1 / 6)) (hi (-1 / 6) 3),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-1 / 6) 0) (hi 0 3),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 3),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 1 (7 / 6)) (hi (7 / 6) 3)]
  have hz1 : ∫ x in (-1 : ℝ)..(-1 / 6), (hestenesExtDeriv j f.1 x) ^ 2 = 0 :=
    (intervalIntegral_eq_setIntegral_Ioo (by norm_num) _).trans
      (setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        unfold hestenesExtDeriv; split_ifs <;>
          first | exact zero_pow two_ne_zero | linarith [hx.1, hx.2])
  have hz2 : ∫ x in (7 / 6 : ℝ)..3, (hestenesExtDeriv j f.1 x) ^ 2 = 0 :=
    (intervalIntegral_eq_setIntegral_Ioo (by norm_num) _).trans
      (setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        unfold hestenesExtDeriv; split_ifs <;>
          first | exact zero_pow two_ne_zero | linarith [hx.1, hx.2])
  have hL_le : ∫ x in (-1 / 6 : ℝ)..0, (hestenesExtDeriv j f.1 x) ^ 2 ≤
      CL * ‖smoothToHkₗ m f‖ ^ 2 := by
    rw [show ∫ x in (-1 / 6 : ℝ)..0, (hestenesExtDeriv j f.1 x) ^ 2 =
        ∫ x in (-1 / 6 : ℝ)..0, (iteratedDeriv j (hestenesLeft f.1) x) ^ 2 by
      rw [intervalIntegral_eq_setIntegral_Ioo (by norm_num),
        intervalIntegral_eq_setIntegral_Ioo (by norm_num)]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith [hx.1, hx.2],
      norm_smoothToHkₗ_sq m f]; exact hCL f.1 hf
  have hmid : ∫ x in (0 : ℝ)..1, (hestenesExtDeriv j f.1 x) ^ 2 ≤ ‖smoothToHkₗ m f‖ ^ 2 := by
    rw [intervalIntegral_eq_setIntegral_Ioo zero_le_one, norm_smoothToHkₗ_sq m f]
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, (hestenesExtDeriv j f.1 x) ^ 2 =
        ∫ x in Ioo (0 : ℝ) 1, (iteratedDeriv j f.1 x) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith [hx.1, hx.2]
    rw [hcongr]
    exact Finset.single_le_sum
      (f := fun k : Fin (m + 1) ↦ ∫ y in Ioo (0 : ℝ) 1, (iteratedDeriv k.1 f.1 y) ^ 2)
      (fun _ _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
  have hmR : ∫ x in (1 : ℝ)..(7 / 6), (hestenesExtDeriv j f.1 x) ^ 2 ≤
      CL * ‖smoothToHkₗ m f‖ ^ 2 := by
    let g : ℝ → ℝ := fun y ↦ f.1 (1 - y)
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_const.sub contDiff_id)
    have hcongr : ∫ x in (1 : ℝ)..(7 / 6), (hestenesExtDeriv j f.1 x) ^ 2 =
        ∫ x in (1 : ℝ)..(7 / 6), (iteratedDeriv j (hestenesLeft g) (1 - x)) ^ 2 := by
      rw [intervalIntegral_eq_setIntegral_Ioo (by norm_num),
        intervalIntegral_eq_setIntegral_Ioo (by norm_num)]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hex : hestenesExtDeriv j f.1 x = iteratedDeriv j (hestenesRight f.1) x := by
        unfold hestenesExtDeriv; split_ifs <;> first | rfl | linarith [hx.1, hx.2]
      rw [hex]; unfold hestenesRight
      rw [iteratedDeriv_comp_one_sub j (contDiff_hestenesLeft hg) x, mul_pow, ← pow_mul,
        Even.neg_one_pow ⟨j, by ring⟩, one_mul]
    rw [hcongr, intervalIntegral.integral_comp_sub_left
      (fun z ↦ (iteratedDeriv j (hestenesLeft g) z) ^ 2) 1,
      show (1 : ℝ) - 7 / 6 = -1 / 6 by norm_num, sub_self]
    refine (hCL g hg).trans ?_
    rw [norm_smoothToHkₗ_sq m f]
    refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) hCL_nn
    rw [← intervalIntegral_eq_setIntegral_Ioo zero_le_one,
      ← intervalIntegral_eq_setIntegral_Ioo zero_le_one,
      show (fun y ↦ (iteratedDeriv k.1 g y) ^ 2) = fun y ↦ (iteratedDeriv k.1 f.1 (1 - y)) ^ 2
        from funext fun y ↦ by rw [iteratedDeriv_comp_one_sub k.1 hf y, mul_pow, ← pow_mul,
          Even.neg_one_pow ⟨k.1, by ring⟩, one_mul],
      intervalIntegral.integral_comp_sub_left (fun z ↦ (iteratedDeriv k.1 f.1 z) ^ 2) 1,
      sub_self, sub_zero]
  linarith

private abbrev Period4 : ℝ := 3 - (-1 : ℝ)
private lemma fact_period4_pos : Fact (0 < Period4) := ⟨by dsimp [Period4]; norm_num⟩
private def fourierFreq (n : ℤ) : ℝ := (n : ℝ) * Real.pi / 2
private def fourierSpectralWeight (p : ℤ × Bool) : ℝ := 1 + (fourierFreq p.1) ^ 2
private lemma fourierSpectralWeight_pos (p : ℤ × Bool) : 0 < fourierSpectralWeight p := by
  unfold fourierSpectralWeight; positivity
private lemma one_le_fourierSpectralWeight (p : ℤ × Bool) : 1 ≤ fourierSpectralWeight p := by
  unfold fourierSpectralWeight; linarith [sq_nonneg (fourierFreq p.1)]
private def fourierRealPair (g : ℝ → ℝ) (p : ℤ × Bool) : ℝ :=
  if p.2 then (fourierCoeffOn hab4_lt (fun x ↦ (g x : ℂ)) p.1).im
  else (fourierCoeffOn hab4_lt (fun x ↦ (g x : ℂ)) p.1).re

private lemma sq_fourierRealPair_add (g : ℝ → ℝ) (n : ℤ) :
    (fourierRealPair g (n, false)) ^ 2 + (fourierRealPair g (n, true)) ^ 2 =
      ‖fourierCoeffOn hab4_lt (fun x ↦ (g x : ℂ)) n‖ ^ 2 := by
  simp only [fourierRealPair, Bool.false_eq_true, ↓reduceIte]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma one_add_pow_le_two_pow_mul {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (1 + a) ^ m ≤ (2 : ℝ) ^ m * (1 + a ^ m) := by
  rcases le_total a 1 with ha1 | ha1
  · exact (pow_le_pow_left₀ (by linarith) (by linarith) m).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ha m]))
  · exact (pow_le_pow_left₀ (by linarith) (by linarith : 1 + a ≤ 2 * a) m).trans
      ((mul_pow 2 a m).le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

private lemma memLp_hestenesExtDeriv_Ioc (f : smoothSubmodule) (j : ℕ) :
    MemLp (fun x ↦ (hestenesExtDeriv j f.1 x : ℂ)) 2 (volume.restrict (Ioc (-1 : ℝ) 3)) := by
  have hf := contDiff_smoothSubmodule f
  have hsq : IntegrableOn (fun x ↦ (hestenesExtDeriv j f.1 x) ^ 2) (Ioc (-1 : ℝ) 3) volume := by
    simpa [uIoc_of_le hab4_lt.le] using (intervalIntegrable_hestenesExtDeriv_sq hf j (-1) 3).1
  have hm : Measurable fun x ↦ (hestenesExtDeriv j f.1 x : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (measurable_hestenesExtDeriv hf j)
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  rw [show (fun x ↦ ‖(hestenesExtDeriv j f.1 x : ℂ)‖ ^ 2) =
    fun x ↦ (hestenesExtDeriv j f.1 x) ^ 2 from funext fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]]
  exact hsq.integrable

private lemma sum_sq_fourierCoeffOn_hestenesExtDeriv_le (f : smoothSubmodule) (j : ℕ)
    (s : Finset ℤ) :
    ∑ n ∈ s, ‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExtDeriv j f.1 x : ℂ)) n‖ ^ 2 ≤
      ∫ x in (-1 : ℝ)..3, (hestenesExtDeriv j f.1 x) ^ 2 := by
  have hparseval := hasSum_sq_fourierCoeffOn hab4_lt (memLp_hestenesExtDeriv_Ioc f j)
  have hle_tsum := hparseval.summable.sum_le_tsum s fun _ _ ↦ sq_nonneg _
  rw [hparseval.tsum_eq, smul_eq_mul, intervalIntegral.integral_congr fun x _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]] at hle_tsum
  have hnn : 0 ≤ ∫ x in (-1 : ℝ)..3, (hestenesExtDeriv j f.1 x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab4_lt.le]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  nlinarith

private lemma sum_fourierRealPair_smooth_le {m : ℕ} (hm : m ≤ 5) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : smoothSubmodule) (s : Finset (ℤ × Bool)),
      ∑ p ∈ s, ‖(fourierSpectralWeight p) ^ ((m : ℝ) / 2) *
        fourierRealPair (hestenesExt f.1) p‖ ^ (2 : ℝ) ≤ M * ‖smoothToHkₗ m f‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hb₀⟩ := integral_hestenesExtDeriv_sq_le m (Nat.zero_le m)
  obtain ⟨Cₘ, hCₘ, hbₘ⟩ := integral_hestenesExtDeriv_sq_le m le_rfl
  refine ⟨(2 : ℝ) ^ m * (C₀ + Cₘ), by positivity, fun f s ↦ ?_⟩
  classical
  let sZ : Finset ℤ := s.image Prod.fst
  have hsub : s ⊆ sZ ×ˢ (Finset.univ : Finset Bool) := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
  have hterm_eq : ∀ p : ℤ × Bool,
      ‖(fourierSpectralWeight p) ^ ((m : ℝ) / 2) *
        fourierRealPair (hestenesExt f.1) p‖ ^ (2 : ℝ) =
      (fourierSpectralWeight p) ^ m * (fourierRealPair (hestenesExt f.1) p) ^ 2 := fun p ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Real.rpow_natCast ((fourierSpectralWeight p) ^ ((m : ℝ) / 2)) 2,
      ← Real.rpow_mul (fourierSpectralWeight_pos p).le,
      show (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
  calc ∑ p ∈ s, ‖(fourierSpectralWeight p) ^ ((m : ℝ) / 2) *
          fourierRealPair (hestenesExt f.1) p‖ ^ (2 : ℝ)
      ≤ ∑ p ∈ sZ ×ˢ (Finset.univ : Finset Bool),
          ‖(fourierSpectralWeight p) ^ ((m : ℝ) / 2) *
            fourierRealPair (hestenesExt f.1) p‖ ^ (2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ n ∈ sZ, (1 + (fourierFreq n) ^ 2) ^ m *
          ‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt f.1 x : ℂ)) n‖ ^ 2 := by
        rw [Finset.sum_product]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Fintype.sum_bool, hterm_eq (n, true), hterm_eq (n, false)]
        dsimp [fourierSpectralWeight]
        rw [← mul_add, add_comm ((fourierRealPair _ (n, true)) ^ 2), sq_fourierRealPair_add]
    _ ≤ ∑ n ∈ sZ, (2 : ℝ) ^ m *
          (‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt f.1 x : ℂ)) n‖ ^ 2 +
            ‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExtDeriv m f.1 x : ℂ)) n‖ ^ 2) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have h1 := mul_le_mul_of_nonneg_right
          (one_add_pow_le_two_pow_mul (sq_nonneg (fourierFreq n)) m)
          (sq_nonneg ‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt f.1 x : ℂ)) n‖)
        have h2 := fourierCoeffOn_hestenesExt_norm_sq (contDiff_smoothSubmodule f) hm n
        dsimp only [fourierFreq] at h1 ⊢
        nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
    _ = (2 : ℝ) ^ m *
          ((∑ n ∈ sZ, ‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt f.1 x : ℂ)) n‖ ^ 2) +
            ∑ n ∈ sZ,
              ‖fourierCoeffOn hab4_lt (fun x ↦ (hestenesExtDeriv m f.1 x : ℂ)) n‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (2 : ℝ) ^ m * (C₀ * ‖smoothToHkₗ m f‖ ^ 2 + Cₘ * ‖smoothToHkₗ m f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add ((sum_sq_fourierCoeffOn_hestenesExtDeriv_le f 0 sZ).trans (hb₀ f))
            ((sum_sq_fourierCoeffOn_hestenesExtDeriv_le f m sZ).trans (hbₘ f))) (by positivity)
    _ = (2 : ℝ) ^ m * (C₀ + Cₘ) * ‖smoothToHkₗ m f‖ ^ 2 := by ring

private lemma hestenesExt_add (f g : ℝ → ℝ) :
    hestenesExt (f + g) = hestenesExt f + hestenesExt g := by
  ext x; simp only [hestenesExt, hestenesExtDeriv, Pi.add_apply, iteratedDeriv_zero,
    hestenesRight, hestenesLeft, mul_add, Finset.sum_add_distrib]
  split_ifs <;> ring

private lemma hestenesExt_smul (c : ℝ) (f : ℝ → ℝ) :
    hestenesExt (c • f) = c • hestenesExt f := by
  ext x; unfold hestenesExt hestenesExtDeriv hestenesRight hestenesLeft
  simp only [Pi.smul_apply, smul_eq_mul, iteratedDeriv_zero]
  split_ifs <;> simp [Finset.mul_sum, mul_left_comm]

private lemma lp_two_norm_le_of_sum_sq_le {ι : Type*} (v : ℓ^2(ι, ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ s : Finset ι, ∑ i ∈ s, (v i) ^ 2 ≤ B ^ 2) : ‖v‖ ≤ B := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hB ?_
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (2 : ℝ≥0∞).toReal) v]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat,
    ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ two_ne_zero,
    Real.rpow_one]
  exact Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦ by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs s

private lemma fourierCoeffOn_hestenesExt_add (f g : smoothSubmodule) (n : ℤ) :
    fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt (f + g).1 x : ℂ)) n =
      fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt f.1 x : ℂ)) n +
        fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt g.1 x : ℂ)) n := by
  have hint : ∀ h : smoothSubmodule, IntervalIntegrable
      (fun x : ℝ ↦ @fourier Period4 (-n) (x : AddCircle Period4) • (hestenesExt h.1 x : ℂ))
      volume (-1) 3 := fun h ↦
    (((@fourier Period4 (-n)).continuous.comp (AddCircle.continuous_mk' Period4)).smul
      (Complex.continuous_ofReal.comp (continuous_hestenesExtDeriv (contDiff_smoothSubmodule h)
        (by norm_num : 0 < 5)))).intervalIntegrable _ _
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
    ← smul_add, ← intervalIntegral.integral_add (hint f) (hint g)]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  change @fourier Period4 (-n) (x : AddCircle Period4) • (hestenesExt (f + g).1 x : ℂ) = _ + _
  rw [Submodule.coe_add, hestenesExt_add, Pi.add_apply, Complex.ofReal_add, smul_add]

private lemma fourierCoeffOn_hestenesExt_smul (c : ℝ) (f : smoothSubmodule) (n : ℤ) :
    fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt (c • f).1 x : ℂ)) n =
      (c : ℂ) * fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt f.1 x : ℂ)) n := by
  rw [show (fun x : ℝ ↦ (hestenesExt (c • f).1 x : ℂ)) =
    fun x : ℝ ↦ (c : ℂ) * (hestenesExt f.1 x : ℂ) by ext x; simp [hestenesExt_smul],
    fourierCoeffOn.const_mul]

private def smoothToSpectralₗ (m : ℕ) (hm : m ≤ 5) : smoothSubmodule →ₗ[ℝ] ℓ^2(ℤ × Bool, ℝ) where
  toFun f := ⟨fun p ↦ (fourierSpectralWeight p) ^ ((m : ℝ) / 2) *
      fourierRealPair (hestenesExt f.1) p, by
    obtain ⟨M, _, hM⟩ := sum_fourierRealPair_smooth_le hm
    exact memℓp_gen' (C := M * ‖smoothToHkₗ m f‖ ^ 2) fun s ↦ by
      simpa [ENNReal.toReal_ofNat] using hM f s⟩
  map_add' f g := lp.ext <| funext fun p ↦ by
    simp only [lp.coeFn_add, Pi.add_apply]; dsimp only [fourierRealPair]
    rw [fourierCoeffOn_hestenesExt_add]; split_ifs <;> simp [mul_add]
  map_smul' c f := lp.ext <| funext fun p ↦ by
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [fourierRealPair]
    rw [fourierCoeffOn_hestenesExt_smul]; split_ifs <;> simp <;> ring

private lemma exists_norm_smoothToSpectralₗ_le (m : ℕ) (hm : m ≤ 5) :
    ∃ C : ℝ, ∀ f : smoothSubmodule, ‖smoothToSpectralₗ m hm f‖ ≤ C * ‖smoothToHkₗ m f‖ := by
  obtain ⟨M, hM_nn, hM⟩ := sum_fourierRealPair_smooth_le hm
  refine ⟨Real.sqrt M, fun f ↦ lp_two_norm_le_of_sum_sq_le _ (by positivity) fun s ↦ ?_⟩
  rw [mul_pow, Real.sq_sqrt hM_nn]
  exact (le_of_eq (Finset.sum_congr rfl fun p _ ↦ by
    dsimp [smoothToSpectralₗ]; rw [Real.rpow_two, sq_abs])).trans (hM f s)

private def hkToSpectralL (m : ℕ) (hm : m ≤ 5) : HkSpace m →L[ℝ] ℓ^2(ℤ × Bool, ℝ) :=
  (smoothToSpectralₗ m hm).extendOfNorm (smoothToHkₗ m)

private lemma hkToSpectralL_smooth (m : ℕ) (hm : m ≤ 5) (f : smoothSubmodule) :
    hkToSpectralL m hm (smoothToHkₗ m f) = smoothToSpectralₗ m hm f :=
  LinearMap.extendOfNorm_eq (denseRange_smoothToHkₗ m) (exists_norm_smoothToSpectralₗ_le m hm) f

private lemma hkToSpectralL_apply (m : ℕ) (hm : m ≤ 5) (u : HkSpace m) (p : ℤ × Bool) :
    hkToSpectralL m hm u p = (fourierSpectralWeight p) ^ ((m : ℝ) / 2) *
      hkToSpectralL 0 (Nat.zero_le 5) (valueHkL m u) p := by
  have heval := (lp.evalCLM ℝ (fun _ : ℤ × Bool ↦ ℝ) 2 p).continuous
  refine (denseRange_smoothToHkₗ m).induction_on u
    (isClosed_eq (heval.comp (hkToSpectralL m hm).continuous) (continuous_const.mul (heval.comp
      ((hkToSpectralL 0 (Nat.zero_le 5)).continuous.comp (valueHkL m).continuous)))) fun f ↦ ?_
  rw [valueHkL_smoothToHkₗ, hkToSpectralL_smooth, hkToSpectralL_smooth]
  dsimp [smoothToSpectralₗ]; simp

private def modeRe (p : ℤ × Bool) (x : ℝ) : ℝ :=
  if p.2 then -Real.sin (fourierFreq p.1 * x) else Real.cos (fourierFreq p.1 * x)

private lemma contDiff_modeRe (p : ℤ × Bool) : ContDiff ℝ (⊤ : ℕ∞) (modeRe p) := by
  unfold modeRe; split_ifs <;> fun_prop

private lemma fourier_period4_coe (n : ℤ) (x : ℝ) :
    @fourier Period4 n (x : AddCircle Period4) =
      (Real.cos (fourierFreq n * x) : ℂ) + (Real.sin (fourierFreq n * x) : ℂ) * Complex.I := by
  rw [fourier_coe_apply, show (2 : ℂ) * ↑Real.pi * Complex.I * ↑n * ↑x / ↑Period4 =
      ((fourierFreq n * x : ℝ) : ℂ) * Complex.I by dsimp [fourierFreq, Period4]; push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private def trigPair (w a b x : ℝ) : ℝ := a * Real.cos (w * x) - b * Real.sin (w * x)

private lemma trigPair_eq_re_fourier (n : ℤ) (a b x : ℝ) : trigPair (fourierFreq n) a b x =
    (((a : ℂ) + (b : ℂ) * Complex.I) * @fourier Period4 n (x : AddCircle Period4)).re := by
  rw [fourier_period4_coe]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, trigPair]; ring

private lemma modeRe_pair_sum (n : ℤ) (a b x : ℝ) :
    a * modeRe (n, false) x + b * modeRe (n, true) x = trigPair (fourierFreq n) a b x := by
  simp [modeRe, trigPair]; ring

private lemma deriv_trigPair (w a b : ℝ) :
    deriv (trigPair w a b) = trigPair w (-w * b) (w * a) := by
  ext x; have h1 : HasDerivAt (fun y : ℝ ↦ w * y) (w * 1) x := (hasDerivAt_id x).const_mul w
  have hd : HasDerivAt (trigPair w a b)
      (a * (-Real.sin (w * x) * (w * 1)) - b * (Real.cos (w * x) * (w * 1))) x :=
    (((Real.hasDerivAt_cos (w * x)).comp x h1).const_mul a).sub
      (((Real.hasDerivAt_sin (w * x)).comp x h1).const_mul b)
  rw [hd.deriv]; dsimp [trigPair]; ring

private lemma exists_iteratedDeriv_trigPair (w a b : ℝ) :
    ∀ k : ℕ, ∃ aₖ bₖ : ℝ, iteratedDeriv k (trigPair w a b) = trigPair w aₖ bₖ ∧
      aₖ ^ 2 + bₖ ^ 2 = (w ^ 2) ^ k * (a ^ 2 + b ^ 2)
  | 0 => ⟨a, b, by simp, by simp⟩
  | k + 1 => by
      obtain ⟨aₖ, bₖ, hk, hsq⟩ := exists_iteratedDeriv_trigPair w a b k
      refine ⟨-w * bₖ, w * aₖ, by rw [iteratedDeriv_succ, hk, deriv_trigPair], ?_⟩
      calc (-w * bₖ) ^ 2 + (w * aₖ) ^ 2 = w ^ 2 * (aₖ ^ 2 + bₖ ^ 2) := by ring
        _ = (w ^ 2) ^ (k + 1) * (a ^ 2 + b ^ 2) := by rw [hsq, pow_succ']; ring

private lemma coeFn_sum_fourierLp (s : Finset ℤ) (d : ℤ → ℂ) :
    let _ : Fact (0 < Period4) := fact_period4_pos
    ((∑ n ∈ s, d n • @fourierLp Period4 fact_period4_pos 2 _ n :
      Lp ℂ 2 (@AddCircle.haarAddCircle Period4 fact_period4_pos)) : AddCircle Period4 → ℂ)
      =ᵐ[@AddCircle.haarAddCircle Period4 fact_period4_pos]
    fun z ↦ ∑ n ∈ s, d n * @fourier Period4 n z := by
  let _ : Fact (0 < Period4) := fact_period4_pos; classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 (@AddCircle.haarAddCircle Period4 fact_period4_pos)]
        with _ hz; exact hz
  | @insert n₀ s hn₀ ih =>
      rw [Finset.sum_insert hn₀]
      filter_upwards [Lp.coeFn_add (d n₀ • @fourierLp Period4 fact_period4_pos 2 _ n₀)
          (∑ n ∈ s, d n • @fourierLp Period4 fact_period4_pos 2 _ n),
        Lp.coeFn_smul (d n₀) (@fourierLp Period4 fact_period4_pos 2 _ n₀),
        @coeFn_fourierLp Period4 fact_period4_pos 2 _ n₀, ih] with z hadd hsmul hf hs
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf, hs, Finset.sum_insert hn₀]

private lemma norm_sum_fourierLp_sq (s : Finset ℤ) (d : ℤ → ℂ) :
    let _ : Fact (0 < Period4) := fact_period4_pos
    ‖∑ n ∈ s, d n • @fourierLp Period4 fact_period4_pos 2 _ n‖ ^ 2 = ∑ n ∈ s, ‖d n‖ ^ 2 := by
  let _ : Fact (0 < Period4) := fact_period4_pos; classical
  have hon := @orthonormal_fourier Period4 fact_period4_pos
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n₀ s hn₀ ih =>
      rw [Finset.sum_insert hn₀, Finset.sum_insert hn₀]
      let u := d n₀ • @fourierLp Period4 fact_period4_pos 2 _ n₀
      let v := ∑ n ∈ s, d n • @fourierLp Period4 fact_period4_pos 2 _ n
      have horth : ⟪u, v⟫_ℂ = 0 := by
        dsimp only [u, v]; rw [inner_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [inner_smul_left, inner_smul_right, hon.2 (fun h : n₀ = n ↦ hn₀ (h ▸ hn))]; simp
      have hpyth := @norm_add_sq ℂ _ _ _ _ u v
      rw [horth, map_zero, mul_zero, add_zero] at hpyth
      rw [show ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 by simpa [sq] using hpyth,
        show ‖u‖ ^ 2 = ‖d n₀‖ ^ 2 by dsimp only [u]; rw [norm_smul, hon.1 n₀, mul_one], ih]

private lemma norm_lp_haarAddCircle_sq_eq {G : AddCircle Period4 → ℂ}
    (hG : MemLp G 2 (@AddCircle.haarAddCircle Period4 fact_period4_pos)) :
    ‖hG.toLp G‖ ^ 2 = (1 / 4 : ℝ) * ∫ x in (-1 : ℝ)..3, ‖G (x : AddCircle Period4)‖ ^ 2 := by
  let _ : Fact (0 < Period4) := fact_period4_pos
  have h1 := congr_arg RCLike.re (@L2.inner_def (AddCircle Period4) ℂ ℂ _ _ _ _ _
    (hG.toLp G) (hG.toLp G))
  rw [← integral_re (L2.integrable_inner (hG.toLp G) (hG.toLp G))] at h1
  simp only [← norm_sq_eq_re_inner] at h1
  have hcongr : ∫ z : AddCircle Period4, ‖(hG.toLp G : AddCircle Period4 → ℂ) z‖ ^ 2
        ∂(@AddCircle.haarAddCircle Period4 fact_period4_pos) =
      ∫ z : AddCircle Period4, ‖G z‖ ^ 2 ∂(@AddCircle.haarAddCircle Period4 fact_period4_pos) :=
    integral_congr_ae (hG.coeFn_toLp.mono fun _ hz ↦ by dsimp only; rw [hz])
  rw [h1, hcongr, @AddCircle.integral_haarAddCircle Period4 fact_period4_pos,
    ← AddCircle.intervalIntegral_preimage Period4 (-1) (fun z ↦ ‖G z‖ ^ 2),
    show (-1 : ℝ) + Period4 = 3 by dsimp [Period4]; ring, smul_eq_mul]
  dsimp [Period4]; ring

private def finsuppToLpₗ : (ℤ × Bool →₀ ℝ) →ₗ[ℝ] ℓ^2(ℤ × Bool, ℝ) where
  toFun c := ⟨fun p ↦ c p, memℓp_gen' (C := ∑ p ∈ c.support, ‖c p‖ ^ (2 : ℝ)) fun s ↦ by
    classical
    calc ∑ p ∈ s, ‖c p‖ ^ (2 : ℝ) = ∑ p ∈ s ∩ c.support, ‖c p‖ ^ (2 : ℝ) :=
          (Finset.sum_subset Finset.inter_subset_left fun p _ hp ↦ by
            have h0 : c p = 0 := by
              by_contra hne
              exact hp (Finset.mem_inter.mpr ⟨‹_›, Finsupp.mem_support_iff.mpr hne⟩)
            simp [h0]).symm
      _ ≤ ∑ p ∈ c.support, ‖c p‖ ^ (2 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
          Finset.inter_subset_right fun _ _ _ ↦ by positivity⟩
  map_add' _ _ := lp.ext <| funext fun _ ↦ rfl
  map_smul' _ _ := lp.ext <| funext fun _ ↦ rfl
private lemma finsuppToLpₗ_apply (c : ℤ × Bool →₀ ℝ) (p : ℤ × Bool) :
    finsuppToLpₗ c p = c p := rfl
private def truncateLp (s : Finset (ℤ × Bool)) (v : ℓ^2(ℤ × Bool, ℝ)) : ℤ × Bool →₀ ℝ :=
  Finsupp.onFinset s (fun p ↦ if p ∈ s then v p else 0) fun _ hp ↦ by by_contra h; simp [h] at hp
private lemma truncateLp_apply (s : Finset (ℤ × Bool)) (v : ℓ^2(ℤ × Bool, ℝ)) (p : ℤ × Bool) :
    truncateLp s v p = if p ∈ s then v p else 0 := rfl
private def symmIcc (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma tendsto_finsuppToLpₗ_truncateLp_nat (v : ℓ^2(ℤ × Bool, ℝ)) :
    Tendsto (fun N : ℕ ↦ finsuppToLpₗ (truncateLp (symmIcc N ×ˢ Finset.univ) v)) atTop (𝓝 v) := by
  have hsum : HasSum (fun p : ℤ × Bool ↦ lp.single 2 p (v p)) v := lp.hasSum_single (by simp) v
  rw [HasSum] at hsum
  have hcof : Tendsto (fun N : ℕ ↦ symmIcc N ×ˢ (Finset.univ : Finset Bool)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun t ↦ ⟨(t.image Prod.fst).sup Int.natAbs, fun N hN p hp ↦ by
      have hle := (Finset.le_sup (f := Int.natAbs) (Finset.mem_image_of_mem Prod.fst hp)).trans hN
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_univ p.2⟩⟩
  refine (hsum.comp hcof).congr fun _ ↦ lp.ext <| funext fun _ ↦ ?_
  simp only [Function.comp_apply, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply,
    Finset.sum_pi_single, finsuppToLpₗ_apply, truncateLp_apply]

private lemma denseRange_finsuppToLpₗ : DenseRange finsuppToLpₗ := fun v ↦
  mem_closure_of_tendsto (tendsto_finsuppToLpₗ_truncateLp_nat v)
    (Filter.Eventually.of_forall fun N ↦ ⟨truncateLp (symmIcc N ×ˢ Finset.univ) v, rfl⟩)

private def finsuppToSmoothₗ (m : ℕ) : (ℤ × Bool →₀ ℝ) →ₗ[ℝ] smoothSubmodule where
  toFun c := ⟨fun x ↦ c.sum fun p a ↦ a * (fourierSpectralWeight p) ^ (-(m : ℝ) / 2) * modeRe p x,
    ContDiff.sum fun p _ ↦ contDiff_const.mul (contDiff_modeRe p)⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by
    dsimp only [Submodule.coe_add, Pi.add_apply]
    exact Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ by
    dsimp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ by ring), Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma finsuppToSmoothₗ_apply (m : ℕ) (c : ℤ × Bool →₀ ℝ) (x : ℝ) :
    (finsuppToSmoothₗ m c).1 x =
      c.sum fun p a ↦ a * (fourierSpectralWeight p) ^ (-(m : ℝ) / 2) * modeRe p x := rfl

private lemma sum_sq_lp_two_le_norm_sq {ι : Type*} (v : ℓ^2(ι, ℝ)) (s : Finset ι) :
    ∑ i ∈ s, (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
  have hnorm : ‖v‖ ^ 2 = ∑' i : ι, ‖v i‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
  have hs : Summable fun i : ι ↦ ‖v i‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp v)
  rw [hnorm]; exact (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs])).trans
    (hs.sum_le_tsum s fun _ _ ↦ sq_nonneg _)

private lemma norm_smoothToHkₗ_finsuppToSmoothₗ_le (m : ℕ) (c : ℤ × Bool →₀ ℝ) :
    ‖smoothToHkₗ m (finsuppToSmoothₗ m c)‖ ≤ (2 * Real.sqrt (m + 1 : ℝ)) * ‖finsuppToLpₗ c‖ := by
  let _ : Fact (0 < Period4) := fact_period4_pos; classical
  let sZ : Finset ℤ := c.support.image Prod.fst
  let wgt : ℤ → ℝ := fun n ↦ (1 + (fourierFreq n) ^ 2) ^ (-(m : ℝ) / 2)
  have hfn_eq : (finsuppToSmoothₗ m c).1 = fun x ↦
      ∑ n ∈ sZ, trigPair (fourierFreq n) (c (n, false) * wgt n) (c (n, true) * wgt n) x := by
    ext x; rw [finsuppToSmoothₗ_apply]
    have hsub : c.support ⊆ sZ ×ˢ (Finset.univ : Finset Bool) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
    rw [Finsupp.sum_of_support_subset c hsub _ (fun _ _ ↦ by ring), Finset.sum_product]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [Fintype.sum_bool, add_comm, ← modeRe_pair_sum]; rfl
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [norm_smoothToHkₗ_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    show (2 : ℝ) ^ 2 * (m + 1 : ℝ) * ‖finsuppToLpₗ c‖ ^ 2 =
      ∑ _k : Fin (m + 1), 4 * ‖finsuppToLpₗ c‖ ^ 2 by simp; ring]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
  choose aₖ bₖ hderiv hsq using fun n : ℤ ↦
    exists_iteratedDeriv_trigPair (fourierFreq n) (c (n, false) * wgt n) (c (n, true) * wgt n) k.1
  have hiter_eq : ∀ x : ℝ, iteratedDeriv k.1 (finsuppToSmoothₗ m c).1 x =
      ∑ n ∈ sZ, trigPair (fourierFreq n) (aₖ n) (bₖ n) x := fun x ↦ by
    rw [hfn_eq, iteratedDeriv_sum_contDiff sZ (fun _ _ ↦ by unfold trigPair; fun_prop) k.1 x]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hderiv n]
  let d : ℤ → ℂ := fun n ↦ (aₖ n : ℂ) + (bₖ n : ℂ) * Complex.I
  let G : C(AddCircle Period4, ℂ) := ∑ n ∈ sZ, d n • @fourier Period4 n
  have hG_mem := G.memLp (p := (2 : ℝ≥0∞)) (@AddCircle.haarAddCircle Period4 fact_period4_pos) ℂ
  have htoLp_eq : hG_mem.toLp G = ∑ n ∈ sZ, d n • @fourierLp Period4 fact_period4_pos 2 _ n := by
    apply Lp.ext_iff.mpr
    filter_upwards [hG_mem.coeFn_toLp, coeFn_sum_fourierLp sZ d] with z h1 h2
    rw [h1, h2]; simp [G]
  have hpt : ∀ x : ℝ, (iteratedDeriv k.1 (finsuppToSmoothₗ m c).1 x) ^ 2 ≤
      ‖G (x : AddCircle Period4)‖ ^ 2 := fun x ↦ by
    have hre : iteratedDeriv k.1 (finsuppToSmoothₗ m c).1 x = (G (x : AddCircle Period4)).re := by
      rw [hiter_eq x]
      simp only [G, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_eq_mul, Complex.re_sum, trigPair_eq_re_fourier, d]
    rw [hre, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hle_int : ∫ y in Ioo (0 : ℝ) 1, (iteratedDeriv k.1 (finsuppToSmoothₗ m c).1 y) ^ 2 ≤
      ∫ x in (-1 : ℝ)..3, ‖G (x : AddCircle Period4)‖ ^ 2 := by
    have hG_cont : Continuous fun x : ℝ ↦ ‖G (x : AddCircle Period4)‖ ^ 2 :=
      ((G.continuous.comp (AddCircle.continuous_mk' Period4)).norm).pow 2
    have hle_k : (k.1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
    rw [intervalIntegral_eq_setIntegral_Ioo hab4_lt.le]
    exact (setIntegral_mono_on
      ((((contDiff_smoothSubmodule (finsuppToSmoothₗ m c)).continuous_iteratedDeriv k.1
        hle_k).pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun y _ ↦ hpt y).trans (setIntegral_mono_set
        (hG_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  have hG_norm : ∫ x in (-1 : ℝ)..3, ‖G (x : AddCircle Period4)‖ ^ 2 =
      4 * ∑ n ∈ sZ, ‖d n‖ ^ 2 := by
    have h1 := norm_lp_haarAddCircle_sq_eq hG_mem
    rw [htoLp_eq, norm_sum_fourierLp_sq] at h1; linarith
  have hd_le : ∑ n ∈ sZ, ‖d n‖ ^ 2 ≤ ‖finsuppToLpₗ c‖ ^ 2 := by
    have hterm : ∀ n : ℤ, ‖d n‖ ^ 2 ≤ (c (n, false)) ^ 2 + (c (n, true)) ^ 2 := fun n ↦ by
      rw [show ‖d n‖ ^ 2 = (aₖ n) ^ 2 + (bₖ n) ^ 2 by
        dsimp only [d]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I], hsq n]
      have hw_sq : (wgt n) ^ 2 = (1 + (fourierFreq n) ^ 2) ^ (-(m : ℝ)) := by
        dsimp only [wgt]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      have hexp : ((fourierFreq n) ^ 2) ^ k.1 * (wgt n) ^ 2 ≤ 1 := by
        rw [hw_sq]
        have hbase : ((fourierFreq n) ^ 2) ^ k.1 ≤ (1 + (fourierFreq n) ^ 2) ^ m :=
          (pow_le_pow_left₀ (sq_nonneg _) (by linarith) k.1).trans
            (pow_le_pow_right₀ (by linarith [sq_nonneg (fourierFreq n)]) hk_le)
        calc ((fourierFreq n) ^ 2) ^ k.1 * (1 + (fourierFreq n) ^ 2) ^ (-(m : ℝ))
            ≤ (1 + (fourierFreq n) ^ 2) ^ m * (1 + (fourierFreq n) ^ 2) ^ (-(m : ℝ)) :=
              mul_le_mul_of_nonneg_right hbase (by positivity)
          _ = 1 := by rw [← Real.rpow_natCast _ m, ← Real.rpow_add (by positivity),
              add_neg_cancel, Real.rpow_zero]
      calc ((fourierFreq n) ^ 2) ^ k.1 * ((c (n, false) * wgt n) ^ 2 + (c (n, true) * wgt n) ^ 2)
          = (((fourierFreq n) ^ 2) ^ k.1 * (wgt n) ^ 2) *
              ((c (n, false)) ^ 2 + (c (n, true)) ^ 2) := by ring
        _ ≤ 1 * ((c (n, false)) ^ 2 + (c (n, true)) ^ 2) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (c (n, false)) ^ 2 + (c (n, true)) ^ 2 := one_mul _
    refine (Finset.sum_le_sum fun n _ ↦ hterm n).trans ?_
    rw [show ∑ n ∈ sZ, ((c (n, false)) ^ 2 + (c (n, true)) ^ 2) =
      ∑ p ∈ sZ ×ˢ (Finset.univ : Finset Bool), (finsuppToLpₗ c p) ^ 2 by
        rw [Finset.sum_product]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Fintype.sum_bool, add_comm]; rfl]
    exact sum_sq_lp_two_le_norm_sq (finsuppToLpₗ c) _
  exact hle_int.trans (hG_norm ▸ mul_le_mul_of_nonneg_left hd_le (by positivity))

private def spectralToHkL (m : ℕ) : ℓ^2(ℤ × Bool, ℝ) →L[ℝ] HkSpace m :=
  ((smoothToHkₗ m).comp (finsuppToSmoothₗ m)).extendOfNorm finsuppToLpₗ

private lemma spectralToHkL_finsupp (m : ℕ) (c : ℤ × Bool →₀ ℝ) :
    spectralToHkL m (finsuppToLpₗ c) = smoothToHkₗ m (finsuppToSmoothₗ m c) :=
  LinearMap.extendOfNorm_eq denseRange_finsuppToLpₗ
    ⟨2 * Real.sqrt (m + 1 : ℝ), norm_smoothToHkₗ_finsuppToSmoothₗ_le m⟩ c

private lemma fourierSpectralWeight_rpow_neg_le_one (m : ℕ) (p : ℤ × Bool) :
    (fourierSpectralWeight p) ^ (-(m : ℝ) / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_fourierSpectralWeight p)
    (by linarith [Nat.cast_nonneg (α := ℝ) m])

private def spectralNegDiagL (m : ℕ) : ℓ^2(ℤ × Bool, ℝ) →L[ℝ] ℓ^2(ℤ × Bool, ℝ) :=
  LinearMap.mkContinuous
    { toFun v := ⟨fun p ↦ (fourierSpectralWeight p) ^ (-(m : ℝ) / 2) * v p,
        memℓp_gen' (C := ‖v‖ ^ 2) fun s ↦ by
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
          refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (sum_sq_lp_two_le_norm_sq v s)
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (Real.rpow_pos_of_pos (fourierSpectralWeight_pos p) _).le
              (fourierSpectralWeight_rpow_neg_le_one m p))⟩
      map_add' _ _ := lp.ext <| funext fun _ ↦ by simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' _ _ := lp.ext <| funext fun _ ↦ by
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    1 fun v ↦ by
      rw [one_mul]; refine lp_two_norm_le_of_sum_sq_le _ (norm_nonneg v) fun s ↦
        (Finset.sum_le_sum fun p _ ↦ ?_).trans (sum_sq_lp_two_le_norm_sq v s)
      change ((fourierSpectralWeight p) ^ (-(m : ℝ) / 2) * v p) ^ 2 ≤ (v p) ^ 2
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (Real.rpow_pos_of_pos (fourierSpectralWeight_pos p) _).le
          (fourierSpectralWeight_rpow_neg_le_one m p))

private lemma spectralNegDiagL_apply (m : ℕ) (v : ℓ^2(ℤ × Bool, ℝ)) (p : ℤ × Bool) :
    spectralNegDiagL m v p = (fourierSpectralWeight p) ^ (-(m : ℝ) / 2) * v p := rfl

private lemma valueHkL_spectralToHkL (m : ℕ) (w : ℓ^2(ℤ × Bool, ℝ)) :
    valueHkL m (spectralToHkL m w) = spectralToHkL 0 (spectralNegDiagL m w) := by
  refine denseRange_finsuppToLpₗ.induction_on w
    (isClosed_eq ((valueHkL m).continuous.comp (spectralToHkL m).continuous)
      ((spectralToHkL 0).continuous.comp (spectralNegDiagL m).continuous)) fun c ↦ ?_
  let c' : ℤ × Bool →₀ ℝ := Finsupp.onFinset c.support
    (fun p ↦ (fourierSpectralWeight p) ^ (-(m : ℝ) / 2) * c p) fun _ hp ↦
      Finsupp.mem_support_iff.mpr fun hc0 ↦ hp (by simp [hc0])
  have hsm : finsuppToSmoothₗ m c = finsuppToSmoothₗ 0 c' := Subtype.ext <| funext fun x ↦ by
    rw [finsuppToSmoothₗ_apply, finsuppToSmoothₗ_apply,
      Finsupp.sum_of_support_subset c le_rfl _ (fun _ _ ↦ by ring),
      Finsupp.sum_of_support_subset c' Finsupp.support_onFinset_subset _ (fun _ _ ↦ by ring)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [c', mul_comm]
  rw [spectralToHkL_finsupp, valueHkL_smoothToHkₗ,
    show spectralNegDiagL m (finsuppToLpₗ c) = finsuppToLpₗ c' from lp.ext (funext fun _ ↦ rfl),
    spectralToHkL_finsupp, hsm]

private lemma leftInverse_hkToSpectralL_zero :
    Function.LeftInverse (spectralToHkL 0) (hkToSpectralL 0 (Nat.zero_le 5)) := fun u ↦ by
  refine (denseRange_smoothToHkₗ 0).induction_on u
    (isClosed_eq ((spectralToHkL 0).continuous.comp (hkToSpectralL 0 (Nat.zero_le 5)).continuous)
      continuous_id) fun f ↦ ?_
  let _ : Fact (0 < Period4) := fact_period4_pos; rw [hkToSpectralL_smooth]
  let v := smoothToSpectralₗ 0 (Nat.zero_le 5) f
  have hL2 : MemLp (AddCircle.liftIoc Period4 (-1) (fun x ↦ (hestenesExt f.1 x : ℂ))) 2
      (@AddCircle.haarAddCircle Period4 fact_period4_pos) :=
    (by simpa [Period4] using memLp_hestenesExtDeriv_Ioc f 0 :
      MemLp _ 2 (volume.restrict (Ioc (-1 : ℝ) (-1 + Period4)))).memLp_liftIoc.haarAddCircle
  let F := hL2.toLp
  have hF_coeff : ∀ n : ℤ, fourierCoeff F n =
      fourierCoeffOn hab4_lt (fun x ↦ (hestenesExt f.1 x : ℂ)) n := fun n ↦ by
    rw [fourierCoeff_congr_ae hL2.coeFn_toLp,
      @fourierCoeff_liftIoc_eq Period4 fact_period4_pos (-1)]
    congr 1; dsimp [Period4]; ring
  have ht1 := ((spectralToHkL 0).continuous.tendsto v).comp
    (tendsto_finsuppToLpₗ_truncateLp_nat v)
  have ht2 : Tendsto (fun N : ℕ ↦
      spectralToHkL 0 (finsuppToLpₗ (truncateLp (symmIcc N ×ˢ Finset.univ) v)))
      atTop (𝓝 (smoothToHkₗ 0 f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend_symm : Tendsto symmIcc atTop atTop := tendsto_atTop_atTop.mpr fun t ↦
      ⟨t.sup Int.natAbs, fun _ hN n hn ↦ by
        have hle := (Finset.le_sup (f := Int.natAbs) hn).trans hN
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hparseval := (tendsto_iff_norm_sub_tendsto_zero.mp (hasSum_fourier_series_L2 F)).comp
      htend_symm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using hparseval.const_mul 2)
    let sZ := symmIcc N; let c_sZ := truncateLp (sZ ×ˢ Finset.univ) v
    let g_sZ : smoothSubmodule := finsuppToSmoothₗ 0 c_sZ - f
    rw [spectralToHkL_finsupp, ← map_sub]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [norm_smoothToHkₗ_sq 0 g_sZ, Fin.sum_univ_one]
    simp only [Fin.val_zero, iteratedDeriv_zero, mul_pow]
    let Gc : C(AddCircle Period4, ℂ) := ∑ n ∈ sZ, fourierCoeff F n • @fourier Period4 n
    let H_raw : AddCircle Period4 → ℂ := fun z ↦
      Gc z - AddCircle.liftIoc Period4 (-1) (fun x ↦ (hestenesExt f.1 x : ℂ)) z
    have hH_mem : MemLp H_raw 2 (@AddCircle.haarAddCircle Period4 fact_period4_pos) :=
      (Gc.memLp (p := (2 : ℝ≥0∞)) (@AddCircle.haarAddCircle Period4 fact_period4_pos) ℂ).sub hL2
    have hH_toLp : hH_mem.toLp H_raw =
        (∑ n ∈ sZ, fourierCoeff F n • @fourierLp Period4 fact_period4_pos 2 _ n) - F := by
      apply Lp.ext_iff.mpr
      filter_upwards [hH_mem.coeFn_toLp, Lp.coeFn_sub
        (∑ n ∈ sZ, fourierCoeff F n • @fourierLp Period4 fact_period4_pos 2 _ n) F,
        coeFn_sum_fourierLp sZ (fourierCoeff F), hL2.coeFn_toLp] with z h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4]; simp [H_raw, Gc]
    rw [show (2 : ℝ) ^ 2 *
        ‖(∑ n ∈ sZ, fourierCoeff F n • @fourierLp Period4 fact_period4_pos 2 _ n) - F‖ ^ 2 =
        ∫ x in (-1 : ℝ)..3, ‖H_raw (x : AddCircle Period4)‖ ^ 2 by
      rw [← hH_toLp, norm_lp_haarAddCircle_sq_eq hH_mem]; ring,
      intervalIntegral.integral_of_le hab4_lt.le]
    let K_cont : ℝ → ℂ := fun x ↦ Gc (x : AddCircle Period4) - (hestenesExt f.1 x : ℂ)
    have hK_cont : Continuous K_cont :=
      (Gc.continuous.comp (AddCircle.continuous_mk' Period4)).sub (Complex.continuous_ofReal.comp
        (continuous_hestenesExtDeriv (contDiff_smoothSubmodule f) (by norm_num : 0 < 5)))
    have hIoc_eq : ∫ x in Ioc (-1 : ℝ) 3, ‖H_raw (x : AddCircle Period4)‖ ^ 2 =
        ∫ x in Ioc (-1 : ℝ) 3, ‖K_cont x‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        dsimp only [H_raw, K_cont]; rw [AddCircle.liftIoc_coe_apply (by simpa [Period4] using hx)]
    rw [hIoc_eq]
    have hpt_Ioo : ∀ y ∈ Ioo (0 : ℝ) 1, (g_sZ.1 y) ^ 2 ≤ ‖K_cont y‖ ^ 2 := fun y hy ↦ by
      have hc_val : (finsuppToSmoothₗ 0 c_sZ).1 y =
          ∑ n ∈ sZ, (fourierCoeff F n * @fourier Period4 n (y : AddCircle Period4)).re := by
        rw [finsuppToSmoothₗ_apply,
          Finsupp.sum_of_support_subset c_sZ Finsupp.support_onFinset_subset _
            (fun _ _ ↦ by ring), Finset.sum_product]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Fintype.sum_bool, add_comm]
        have hv_f : c_sZ (n, false) = (fourierCoeff F n).re := by
          rw [truncateLp_apply, ite_eq_left_iff.mpr fun h ↦
            (h (Finset.mem_product.mpr ⟨hn, Finset.mem_univ _⟩)).elim]
          dsimp [v, smoothToSpectralₗ, fourierRealPair]; simp [hF_coeff n]
        have hv_t : c_sZ (n, true) = (fourierCoeff F n).im := by
          rw [truncateLp_apply, ite_eq_left_iff.mpr fun h ↦
            (h (Finset.mem_product.mpr ⟨hn, Finset.mem_univ _⟩)).elim]
          dsimp [v, smoothToSpectralₗ, fourierRealPair]; simp [hF_coeff n]
        simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one, hv_f, hv_t,
          modeRe_pair_sum, trigPair_eq_re_fourier, Complex.re_add_im]
      have hf_val : f.1 y = hestenesExt f.1 y := by
        unfold hestenesExt hestenesExtDeriv; split_ifs <;> first | rfl | linarith [hy.1, hy.2]
      have hre : g_sZ.1 y = (K_cont y).re := by
        change (finsuppToSmoothₗ 0 c_sZ).1 y - f.1 y = _
        rw [hc_val, hf_val]; simp [K_cont, Gc, Complex.re_sum]
      rw [hre, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    exact (setIntegral_mono_on
      ((((contDiff_smoothSubmodule g_sZ).continuous).pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      ((hK_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo hpt_Ioo).trans (setIntegral_mono_set
        ((hK_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  exact tendsto_nhds_unique ht1 ht2

/-! ### 3. Unconstrained Compatible Couple `(L²(I), H^5(I))` and `K`-Method Equivalence -/

/-- Canonical unconstrained compatible couple `(L²(I), H^5(I))` inside `L²(I)`. -/
def hkFullCouple : TauCeti.CompatibleCouple ℝ L2Space (HkSpace 5) L2Space where
  embed₀ := ContinuousLinearMap.id ℝ L2Space
  embed₁ := valueHkL 5
  embed₀_injective := Function.injective_id
  embed₁_injective := valueHkL_injective 5

theorem hkFullCouple_embed₀ : hkFullCouple.embed₀ = ContinuousLinearMap.id ℝ L2Space := (rfl)
theorem hkFullCouple_embed₁ : hkFullCouple.embed₁ = valueHkL 5 := (rfl)
@[simp] theorem hkFullCouple_embed₀_apply (f : L2Space) : hkFullCouple.embed₀ f = f := (rfl)
theorem hkFullCouple_embed₁_apply (u : HkSpace 5) :
    hkFullCouple.embed₁ u = valueHkL 5 u := (rfl)

private abbrev spectralCouple5 := lp.spectralScaleCouple fourierSpectralWeight_pos 0 5
private def fullToSpectralSumₗ : hkFullCouple.SumSpace →ₗ[ℝ] spectralCouple5.SumSpace :=
  spectralCouple5.fstToSum.toLinearMap.comp
    ((hkToSpectralL 0 (Nat.zero_le 5)).comp hkFullCouple.sumSpaceEmbed).toLinearMap
private lemma fullToSpectralSumₗ_fst (f : L2Space) :
    fullToSpectralSumₗ (hkFullCouple.fstToSum f) =
      spectralCouple5.fstToSum (hkToSpectralL 0 (Nat.zero_le 5) f) := by
  simp [fullToSpectralSumₗ]
private lemma fullToSpectralSumₗ_snd (u : HkSpace 5) :
    fullToSpectralSumₗ (hkFullCouple.sndToSum u) =
      spectralCouple5.sndToSum (hkToSpectralL 5 le_rfl u) := by
  apply spectralCouple5.sumSpace_ext; ext p
  simp only [fullToSpectralSumₗ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum,
    hkFullCouple_embed₁, TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
    lp.spectralScaleCouple_embed₀_apply, lp.spectralScaleCouple_embed₁_apply,
    hkToSpectralL_apply 5 le_rfl u p, neg_zero, zero_div, Real.rpow_zero, one_mul]
  rw [← mul_assoc, ← Real.rpow_add (fourierSpectralWeight_pos p),
    show -(5 / 2 : ℝ) + (5 : ℕ) / 2 = 0 by push_cast; ring, Real.rpow_zero, one_mul]
private def spectralToFullSumL : spectralCouple5.SumSpace →L[ℝ] hkFullCouple.SumSpace :=
  spectralCouple5.sumLift (hkFullCouple.fstToSum.comp (spectralToHkL 0))
    (hkFullCouple.sndToSum.comp (spectralToHkL 5)) fun x ↦ by
      apply hkFullCouple.sumSpace_ext
      simp only [ContinuousLinearMap.comp_apply, TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
        TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum, hkFullCouple_embed₀_apply,
        hkFullCouple_embed₁]
      rw [valueHkL_spectralToHkL]
      refine congr_arg (spectralToHkL 0) <| lp.ext <| funext fun p ↦ ?_
      have hx := congr_fun (spectralCouple5.embed₀_interFst x) p
      simpa [lp.spectralScaleCouple_embed₀_apply, lp.spectralScaleCouple_embed₁_apply,
        spectralNegDiagL_apply, neg_div] using hx
private lemma ratio_mem_Ioo {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : (k : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 :=
  ⟨by positivity, by linarith [show (k : ℝ) ≤ 4 by exact_mod_cast hk4]⟩

private def hkFullKMethodFwd (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    hkFullCouple.KMethodSpace ((k : ℝ) / 5) 2 →L[ℝ] HkSpace k :=
  (spectralToHkL k).comp ((lp.spectralScaleKMethodEquiv fourierSpectralWeight_pos 0 5
    (ratio_mem_Ioo hk1 hk4)).toContinuousLinearMap.comp
      (TauCeti.CompatibleCouple.KMethodSpace.map fullToSpectralSumₗ
        fullToSpectralSumₗ_fst fullToSpectralSumₗ_snd))

private def hkFullKMethodBwd (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    HkSpace k →L[ℝ] hkFullCouple.KMethodSpace ((k : ℝ) / 5) 2 :=
  (TauCeti.CompatibleCouple.KMethodSpace.map spectralToFullSumL.toLinearMap
    (T₀ := spectralToHkL 0) (T₁ := spectralToHkL 5)
    (fun y ↦ by simp [spectralToFullSumL]) (fun y ↦ by simp [spectralToFullSumL])).comp
    ((lp.spectralScaleKMethodEquiv fourierSpectralWeight_pos 0 5
      (ratio_mem_Ioo hk1 hk4)).symm.toContinuousLinearMap.comp (hkToSpectralL k (by omega)))

private lemma valueHkL_hkFullKMethodFwd (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (w : hkFullCouple.KMethodSpace ((k : ℝ) / 5) 2) :
    valueHkL k (hkFullKMethodFwd k hk1 hk4 w) =
      hkFullCouple.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ w) := by
  dsimp only [hkFullKMethodFwd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [valueHkL_spectralToHkL]
  let f : L2Space := hkFullCouple.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ w)
  have hw_eq : TauCeti.CompatibleCouple.KMethodSpace.toSumₗ w = hkFullCouple.fstToSum f :=
    hkFullCouple.sumSpace_ext (by simp [f])
  have hdiag : spectralNegDiagL k (lp.spectralScaleKMethodEquiv fourierSpectralWeight_pos 0 5
      (ratio_mem_Ioo hk1 hk4) (TauCeti.CompatibleCouple.KMethodSpace.map fullToSpectralSumₗ
        fullToSpectralSumₗ_fst fullToSpectralSumₗ_snd w)) =
      hkToSpectralL 0 (Nat.zero_le 5) f := by
    apply lp.ext; ext p
    rw [spectralNegDiagL_apply, lp.spectralScaleKMethodEquiv_apply,
      TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_map, hw_eq, fullToSpectralSumₗ_fst,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum, lp.spectralScaleCouple_embed₀_apply]
    simp only [mul_zero, zero_add, neg_zero, zero_div, Real.rpow_zero, one_mul,
      show (k : ℝ) / 5 * 5 / 2 = (k : ℝ) / 2 by ring]
    rw [← mul_assoc, ← Real.rpow_add (fourierSpectralWeight_pos p),
      show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  rw [hdiag, leftInverse_hkToSpectralL_zero f]

private lemma sumSpaceEmbed_hkFullKMethodBwd (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (u : HkSpace k) :
    hkFullCouple.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ
      (hkFullKMethodBwd k hk1 hk4 u)) = valueHkL k u := by
  dsimp only [hkFullKMethodBwd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_map]
  let y := (lp.spectralScaleKMethodEquiv fourierSpectralWeight_pos 0 5
    (ratio_mem_Ioo hk1 hk4)).symm (hkToSpectralL k (by omega) u)
  have hy_eq : TauCeti.CompatibleCouple.KMethodSpace.toSumₗ y =
      spectralCouple5.fstToSum (hkToSpectralL 0 (Nat.zero_le 5) (valueHkL k u)) := by
    apply spectralCouple5.sumSpace_ext; ext p
    rw [lp.sumSpaceEmbed_toSumₗ_spectralScaleKMethodEquiv_symm_apply,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum, lp.spectralScaleCouple_embed₀_apply,
      hkToSpectralL_apply k (by omega) u p]
    simp only [mul_zero, zero_add, neg_zero, zero_div, Real.rpow_zero, one_mul,
      show (k : ℝ) / 5 * 5 / 2 = (k : ℝ) / 2 by ring]
    rw [← mul_assoc, ← Real.rpow_add (fourierSpectralWeight_pos p), neg_add_cancel,
      Real.rpow_zero, one_mul]
  change hkFullCouple.sumSpaceEmbed
    (spectralToFullSumL (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ y)) = valueHkL k u
  rw [hy_eq, spectralToFullSumL, TauCeti.CompatibleCouple.sumLift_fstToSum,
    ContinuousLinearMap.comp_apply, TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
    hkFullCouple_embed₀_apply, leftInverse_hkToSpectralL_zero (valueHkL k u)]

/-- Continuous linear equivalence `(L²(I), H^5(I))_{k/5, 2} ≃L[ℝ] H^k(I)` for `1 ≤ k ≤ 4`. -/
def hkFullKMethodEquiv (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    hkFullCouple.KMethodSpace ((k : ℝ) / 5) 2 ≃L[ℝ] HkSpace k :=
  ContinuousLinearEquiv.equivOfInverse (hkFullKMethodFwd k hk1 hk4) (hkFullKMethodBwd k hk1 hk4)
    (fun w ↦ TauCeti.CompatibleCouple.KMethodSpace.ext <| hkFullCouple.sumSpace_ext <| by
      rw [sumSpaceEmbed_hkFullKMethodBwd, valueHkL_hkFullKMethodFwd])
    (fun u ↦ valueHkL_injective k <| by
      rw [valueHkL_hkFullKMethodFwd, sumSpaceEmbed_hkFullKMethodBwd])

theorem sumSpaceEmbed_hkFullKMethodEquiv (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (w : hkFullCouple.KMethodSpace ((k : ℝ) / 5) 2) :
    hkFullCouple.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ w) =
      valueHkL k (hkFullKMethodEquiv k hk1 hk4 w) := (valueHkL_hkFullKMethodFwd k hk1 hk4 w).symm

theorem sumSpaceEmbed_hkFullKMethodEquiv_symm (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (u : HkSpace k) : hkFullCouple.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ
      ((hkFullKMethodEquiv k hk1 hk4).symm u)) = valueHkL k u :=
  sumSpaceEmbed_hkFullKMethodBwd k hk1 hk4 u

end Papers.arxiv_2205_12200

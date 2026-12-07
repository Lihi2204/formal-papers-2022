module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pongpisit Thanasutives, Takashi Morita,
   Masayuki Numao, Ken-ichi Fukui, "Noise-aware Physics-informed Machine Learning for Robust PDE
   Discovery", arXiv:2206.12901v5, https://arxiv.org/abs/2206.12901, DOI:
   https://doi.org/10.1088/2632-2153/acb1f0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ViscousBurgers
public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws
public import PaperLib.Analysis.SpecialFunctions.HarmonicOscillator
public import Papers.arxiv_2206_12901.SolverPreselector

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Canonical PDE Benchmarks, Analytical Witnesses, and Dynamical-System Bridges

Formalizes the 5 canonical PDE benchmarks (`burgers`, `kdv`, `ks`, `qho`, `nls`), complex Re/Im
derivative distributivity, verified exact solutions and negative non-solution witnesses, and
instantiations of `SatisfiesDynamicalForm` / `SatisfiesComplexDynamicalForm` (`method.tex`
eq. `eq:dynamical_system`) from `arXiv:2206.12901`.

## Main declarations

- **Complex Re/Im derivative distributivity**:
  `Papers.arxiv_2206_12901.hasDerivAt_complex_iff`,
  `Papers.arxiv_2206_12901.differentiableAt_complex_iff`,
  `Papers.arxiv_2206_12901.deriv_complex_eq_re_add_im_mul_I`,
  `Papers.arxiv_2206_12901.iteratedDeriv_complex_eq_re_add_im_mul_I`,
  `Papers.arxiv_2206_12901.iteratedDeriv_complex_eq_re_add_im_mul_I_of_contDiff`,
  `Papers.arxiv_2206_12901.deriv_space_complex_eq_re_add_im_mul_I`,
  `Papers.arxiv_2206_12901.not_deriv_complex_eq_of_nondiff`.
- **Canonical domains and training subsets**:
  `Papers.arxiv_2206_12901.canonicalSpatialDomain`,
  `Papers.arxiv_2206_12901.canonicalTimeDomain`,
  `Papers.arxiv_2206_12901.ksStableTrainSpace`,
  `Papers.arxiv_2206_12901.ksStableTrainTime`,
  `Papers.arxiv_2206_12901.ksNoisyTrainTime`,
  `Papers.arxiv_2206_12901.nlsMetaTime`.
- **Burgers**: `Papers.arxiv_2206_12901.burgersNu`,
  `Papers.arxiv_2206_12901.IsCanonicalBurgersSolution`,
  `Papers.arxiv_2206_12901.HasBurgersDirichletBC`,
  `Papers.arxiv_2206_12901.isCanonicalBurgersSolution_woodBurgersSol`,
  `Papers.arxiv_2206_12901.hasBurgersDirichletBC_woodBurgersSol`,
  `Papers.arxiv_2206_12901.exists_nontrivial_canonicalBurgersSolution`,
  `Papers.arxiv_2206_12901.not_isCanonicalBurgersSolution_id_space`.
- **KdV**: `Papers.arxiv_2206_12901.kdvResidual`,
  `Papers.arxiv_2206_12901.IsCanonicalKdVSolutionOn`,
  `Papers.arxiv_2206_12901.isCanonicalKdVSolutionOn_of_tauCeti`,
  `Papers.arxiv_2206_12901.IsCanonicalKdVSolution`,
  `Papers.arxiv_2206_12901.canonicalKdVSoliton`,
  `Papers.arxiv_2206_12901.canonicalKdVSoliton_nonconstant`,
  `Papers.arxiv_2206_12901.isCanonicalKdVSolution_canonicalKdVSoliton`,
  `Papers.arxiv_2206_12901.isCanonicalKdVSolution_cutoff_soliton`,
  `Papers.arxiv_2206_12901.not_isCanonicalKdVSolution_add`.
- **Kuramoto–Sivashinsky**: `Papers.arxiv_2206_12901.ksResidual`,
  `Papers.arxiv_2206_12901.IsCanonicalKSSolutionOn`,
  `Papers.arxiv_2206_12901.IsCanonicalKSSolution`,
  `Papers.arxiv_2206_12901.ksInitialCondition`,
  `Papers.arxiv_2206_12901.ksInitialCondition_periodic`,
  `Papers.arxiv_2206_12901.ksWaveK`,
  `Papers.arxiv_2206_12901.ksTravelingWave`,
  `Papers.arxiv_2206_12901.isCanonicalKSSolution_ksTravelingWave`,
  `Papers.arxiv_2206_12901.isCanonicalKSSolution_cutoff_travelingWave`,
  `Papers.arxiv_2206_12901.ksTravelingWave_nonconstant`,
  `Papers.arxiv_2206_12901.not_isCanonicalKSSolution_sin`.
- **Quantum Harmonic Oscillator**: `Papers.arxiv_2206_12901.qhoResidual`,
  `Papers.arxiv_2206_12901.IsCanonicalQHOSolutionOn`,
  `Papers.arxiv_2206_12901.IsCanonicalQHOSolution`,
  `Papers.arxiv_2206_12901.qhoEigenstate`,
  `Papers.arxiv_2206_12901.isCanonicalQHOSolution_qhoEigenstate`,
  `Papers.arxiv_2206_12901.isCanonicalQHOSolution_cutoff_eigenstate`,
  `Papers.arxiv_2206_12901.qhoEigenstate_zero_nontrivial`,
  `Papers.arxiv_2206_12901.deriv_qhoEigenstate_one_zero_ne_zero`,
  `Papers.arxiv_2206_12901.not_isCanonicalQHOSolution_ofReal_time`.
- **Nonlinear Schrödinger**: `Papers.arxiv_2206_12901.nlsResidual`,
  `Papers.arxiv_2206_12901.IsCanonicalNLSSolutionOn`,
  `Papers.arxiv_2206_12901.IsCanonicalNLSSolution`,
  `Papers.arxiv_2206_12901.nlsBrightSoliton`,
  `Papers.arxiv_2206_12901.isCanonicalNLSSolution_nlsBrightSoliton`,
  `Papers.arxiv_2206_12901.isCanonicalNLSSolution_cutoff_brightSoliton`,
  `Papers.arxiv_2206_12901.nlsBrightSoliton_nontrivial`,
  `Papers.arxiv_2206_12901.not_isCanonicalNLSSolution_const_one`.
- **Dynamical-system bridges**:
  `Papers.arxiv_2206_12901.isCanonicalBurgersSolution_satisfiesDynamicalForm`,
  `Papers.arxiv_2206_12901.isCanonicalKdVSolution_satisfiesDynamicalForm`,
  `Papers.arxiv_2206_12901.isCanonicalKSSolution_satisfiesDynamicalForm`,
  `Papers.arxiv_2206_12901.isCanonicalQHOSolution_satisfiesComplexDynamicalForm`,
  `Papers.arxiv_2206_12901.isCanonicalNLSSolution_satisfiesComplexDynamicalForm`.

## Source correspondence

From `method.tex` and `result.tex`:

- `result.tex` lines 6–14: Burgers PDE and Dirichlet witness.
- `result.tex` lines 15–22: KdV PDE and soliton witness.
- `result.tex` lines 24–32, 133: KS PDE, periodic IC, training subsets, traveling wave.
- `result.tex` lines 33–40, 156: QHO PDE and eigenstate witnesses.
- `result.tex` lines 42–49, 170: NLS PDE, metadata subset, bright soliton witness.
- `result.tex` lines 74–76: complex Re/Im derivative distributivity.
- `method.tex` lines 4–7: dynamical-system bridges for all 5 PDEs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12901

open Filter Set Topology

private lemma hasDerivAt_ofReal {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y : ℂ)) (f' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma isLocalSolutionOn_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} {res : (ℝ → ℝ → F) → ℝ → ℝ → F} {u v : ℝ → ℝ → F} {Ω I U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hΩ : Ω ⊆ U) (hI : I ⊆ V)
    (huv : ∀ x ∈ U, ∀ t ∈ V, u x t = v x t)
    (hv1 : ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ k (fun y ↦ v y t) x)
    (hv2 : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ v x s) t ∧ res v x t = 0)
    (hres : ∀ x ∈ Ω, ∀ t ∈ I,
      ((fun y ↦ u y t) =ᶠ[𝓝 x] (fun y ↦ v y t)) →
      ((fun s ↦ u x s) =ᶠ[𝓝 t] (fun s ↦ v x s)) →
      u x t = v x t → res u x t = res v x t) :
    (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ k (fun y ↦ u y t) x) ∧
      ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ res u x t = 0 := by
  refine ⟨fun t ht x hx ↦ ?_, fun x hx t ht ↦ ?_⟩
  · exact (hv1 t ht x hx).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds (hΩ hx)) fun y hy ↦ huv y hy t (hI ht))
  · have heqx : (fun y ↦ u y t) =ᶠ[𝓝 x] (fun y ↦ v y t) :=
      eventually_of_mem (hU.mem_nhds (hΩ hx)) fun y hy ↦ huv y hy t (hI ht)
    have heqt : (fun s ↦ u x s) =ᶠ[𝓝 t] (fun s ↦ v x s) :=
      eventually_of_mem (hV.mem_nhds (hI ht)) fun s hs ↦ huv x (hΩ hx) s hs
    exact ⟨(hv2 x hx t ht).1.congr_of_eventuallyEq heqt,
      (hres x hx t ht heqx heqt (huv x (hΩ hx) t (hI ht))).trans (hv2 x hx t ht).2⟩

/-! ### 1. Complex Real and Imaginary Derivative Distributivity -/

section ComplexDerivatives

/-- A real-to-complex curve `f : ℝ → ℂ` has derivative `z'` at `t` if and only if its real and
imaginary parts have derivatives `z'.re` and `z'.im` at `t`. -/
theorem hasDerivAt_complex_iff (f : ℝ → ℂ) (z' : ℂ) (t : ℝ) :
    HasDerivAt f z' t ↔
      HasDerivAt (fun s ↦ (f s).re) z'.re t ∧ HasDerivAt (fun s ↦ (f s).im) z'.im t := by
  constructor
  · intro hf
    exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf,
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf⟩
  · rintro ⟨hre, him⟩
    convert (hasDerivAt_ofReal hre).add ((hasDerivAt_ofReal him).mul_const Complex.I) using 1
    · ext s; exact (Complex.re_add_im (f s)).symm
    · exact (Complex.re_add_im z').symm

/-- A real-to-complex curve `f : ℝ → ℂ` is differentiable at `t` if and only if both its real and
imaginary parts are differentiable at `t`. -/
theorem differentiableAt_complex_iff (f : ℝ → ℂ) (t : ℝ) :
    DifferentiableAt ℝ f t ↔
      DifferentiableAt ℝ (fun s ↦ (f s).re) t ∧ DifferentiableAt ℝ (fun s ↦ (f s).im) t := by
  constructor
  · intro hf
    obtain ⟨hre, him⟩ := (hasDerivAt_complex_iff f (deriv f t) t).mp hf.hasDerivAt
    exact ⟨hre.differentiableAt, him.differentiableAt⟩
  · rintro ⟨hre, him⟩
    exact ((hasDerivAt_complex_iff f
      ⟨deriv (fun s ↦ (f s).re) t, deriv (fun s ↦ (f s).im) t⟩ t).mpr
      ⟨hre.hasDerivAt, him.hasDerivAt⟩).differentiableAt

/-- Distributive derivative formula for a differentiable curve `f : ℝ → ℂ`:
`deriv f t = deriv (re ∘ f) t + deriv (im ∘ f) t * Complex.I`. -/
theorem deriv_complex_eq_re_add_im_mul_I {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv f t = ((deriv (fun s ↦ (f s).re) t : ℝ) : ℂ) +
      ((deriv (fun s ↦ (f s).im) t : ℝ) : ℂ) * Complex.I := by
  obtain ⟨hre, him⟩ := (hasDerivAt_complex_iff f (deriv f t) t).mp hf.hasDerivAt
  rw [← Complex.re_add_im (deriv f t), hre.deriv, him.deriv]

private lemma clm_iteratedDeriv_comp {L : ℂ →L[ℝ] ℝ} :
    ∀ (n : ℕ) (f : ℝ → ℂ) (t : ℝ), ContDiffAt ℝ n f t →
      L (iteratedDeriv n f t) = iteratedDeriv n (fun s ↦ L (f s)) t
  | 0, _, _, _ => rfl
  | n + 1, f, t, hf => by
    have hnhds : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ n f s :=
      (hf.of_le (by norm_cast; exact Nat.le_succ n)).eventually (by simp)
    have heq : (⇑L ∘ iteratedDeriv n f) =ᶠ[𝓝 t]
        fun s ↦ iteratedDeriv n (fun y ↦ L (f y)) s :=
      hnhds.mono fun s hs ↦ clm_iteratedDeriv_comp n f s hs
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) t := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n)
        ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t
        (hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n))
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      ((L.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv).symm, heq.deriv_eq]

/-- Higher-order distributive derivative formula for a `ContDiffAt ℝ n` curve `f : ℝ → ℂ`. -/
theorem iteratedDeriv_complex_eq_re_add_im_mul_I {n : ℕ} {f : ℝ → ℂ} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) :
    iteratedDeriv n f t = ((iteratedDeriv n (fun s ↦ (f s).re) t : ℝ) : ℂ) +
      ((iteratedDeriv n (fun s ↦ (f s).im) t : ℝ) : ℂ) * Complex.I := by
  have hre : (iteratedDeriv n f t).re = iteratedDeriv n (fun s ↦ (f s).re) t :=
    clm_iteratedDeriv_comp (L := Complex.reCLM) n f t hf
  have him : (iteratedDeriv n f t).im = iteratedDeriv n (fun s ↦ (f s).im) t :=
    clm_iteratedDeriv_comp (L := Complex.imCLM) n f t hf
  rw [← Complex.re_add_im (iteratedDeriv n f t), hre, him]

/-- Global `ContDiff ℝ n` variant of `iteratedDeriv_complex_eq_re_add_im_mul_I`. -/
theorem iteratedDeriv_complex_eq_re_add_im_mul_I_of_contDiff {n : ℕ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ n f) (t : ℝ) :
    iteratedDeriv n f t = ((iteratedDeriv n (fun s ↦ (f s).re) t : ℝ) : ℂ) +
      ((iteratedDeriv n (fun s ↦ (f s).im) t : ℝ) : ℂ) * Complex.I :=
  iteratedDeriv_complex_eq_re_add_im_mul_I hf.contDiffAt

/-- Space-time partial derivative distributivity (`result.tex`, Section 3.2). -/
theorem deriv_space_complex_eq_re_add_im_mul_I {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    deriv (fun y ↦ u y t) x = ((deriv (fun y ↦ (u y t).re) x : ℝ) : ℂ) +
      ((deriv (fun y ↦ (u y t).im) x : ℝ) : ℂ) * Complex.I :=
  deriv_complex_eq_re_add_im_mul_I hu

/-- Sharpness witness for `deriv_complex_eq_re_add_im_mul_I`: when the imaginary part is
discontinuous at `0` while the real part is differentiable, totalized `deriv f 0 = 0` disagrees
with the Re/Im sum `1`. -/
theorem not_deriv_complex_eq_of_nondiff :
    let f : ℝ → ℂ := fun s ↦ ⟨s, if s = 0 then 0 else 1⟩
    ¬ DifferentiableAt ℝ f 0 ∧
      deriv f 0 ≠ ((deriv (fun s ↦ (f s).re) 0 : ℝ) : ℂ) +
        ((deriv (fun s ↦ (f s).im) 0 : ℝ) : ℂ) * Complex.I := by
  intro f
  have hre : HasDerivAt (fun s ↦ (f s).re) 1 0 := hasDerivAt_id 0
  have hnim : ¬ ContinuousAt (fun s ↦ (f s).im) 0 := by
    intro hc
    have ht : Tendsto (fun s : ℝ ↦ (f s).im) (𝓝[≠] 0) (nhds 0) := by
      simpa [f] using hc.continuousWithinAt.tendsto
    have h1 : (fun s : ℝ ↦ (f s).im) =ᶠ[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hne : s ≠ 0 := hs
      simp [f, hne]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (ht.congr' h1))
  have hndiff_im : ¬ DifferentiableAt ℝ (fun s ↦ (f s).im) 0 := fun hd ↦ hnim hd.continuousAt
  have hndiff : ¬ DifferentiableAt ℝ f 0 :=
    fun hf ↦ hndiff_im ((differentiableAt_complex_iff f 0).mp hf).2
  refine ⟨hndiff, ?_⟩
  rw [deriv_zero_of_not_differentiableAt hndiff, hre.deriv,
    deriv_zero_of_not_differentiableAt hndiff_im]
  norm_num

end ComplexDerivatives

/-! ### 2. Canonical Spatial and Temporal Domains -/

section CanonicalDomains

/-- Canonical spatial domain `Ω ⊂ ℝ` for each of the 5 benchmark PDEs (`result.tex` §3.1). -/
@[expose] noncomputable def canonicalSpatialDomain : CanonicalPDE → Set ℝ
  | .burgers => Set.Icc (-1) 1
  | .kdv => Set.Icc 0 50
  | .ks => Set.Icc 0 100
  | .qho => Set.Icc (-7.5) 7.5
  | .nls => Set.Icc (-5) 5

lemma canonicalSpatialDomain_def (p : CanonicalPDE) :
    canonicalSpatialDomain p = match p with
      | .burgers => Set.Icc (-1) 1
      | .kdv => Set.Icc 0 50
      | .ks => Set.Icc 0 100
      | .qho => Set.Icc (-7.5) 7.5
      | .nls => Set.Icc (-5) 5 := by cases p <;> rfl

@[simp, grind =] lemma canonicalSpatialDomain_burgers :
    canonicalSpatialDomain .burgers = Set.Icc (-1) 1 := rfl
@[simp, grind =] lemma canonicalSpatialDomain_kdv :
    canonicalSpatialDomain .kdv = Set.Icc 0 50 := rfl
@[simp, grind =] lemma canonicalSpatialDomain_ks :
    canonicalSpatialDomain .ks = Set.Icc 0 100 := rfl
@[simp, grind =] lemma canonicalSpatialDomain_qho :
    canonicalSpatialDomain .qho = Set.Icc (-7.5) 7.5 := rfl
@[simp, grind =] lemma canonicalSpatialDomain_nls :
    canonicalSpatialDomain .nls = Set.Icc (-5) 5 := rfl

/-- Canonical temporal domain `I ⊂ ℝ` for each of the 5 benchmark PDEs (`result.tex` §3.1). -/
@[expose] noncomputable def canonicalTimeDomain : CanonicalPDE → Set ℝ
  | .burgers => Set.Icc 0 1
  | .kdv => Set.Icc 0 50
  | .ks => Set.Icc 0 100
  | .qho => Set.Icc 0 4
  | .nls => Set.Icc 0 (Real.pi / 2)

lemma canonicalTimeDomain_def (p : CanonicalPDE) :
    canonicalTimeDomain p = match p with
      | .burgers => Set.Icc 0 1
      | .kdv => Set.Icc 0 50
      | .ks => Set.Icc 0 100
      | .qho => Set.Icc 0 4
      | .nls => Set.Icc 0 (Real.pi / 2) := by cases p <;> rfl

@[simp, grind =] lemma canonicalTimeDomain_burgers :
    canonicalTimeDomain .burgers = Set.Icc 0 1 := rfl
@[simp, grind =] lemma canonicalTimeDomain_kdv :
    canonicalTimeDomain .kdv = Set.Icc 0 50 := rfl
@[simp, grind =] lemma canonicalTimeDomain_ks :
    canonicalTimeDomain .ks = Set.Icc 0 100 := rfl
@[simp, grind =] lemma canonicalTimeDomain_qho :
    canonicalTimeDomain .qho = Set.Icc 0 4 := rfl
@[simp, grind =] lemma canonicalTimeDomain_nls :
    canonicalTimeDomain .nls = Set.Icc 0 (Real.pi / 2) := rfl

/-- Every canonical spatial domain is nonempty (`0 ∈ canonicalSpatialDomain p`). -/
theorem canonicalSpatialDomain_nonempty (p : CanonicalPDE) :
    (canonicalSpatialDomain p).Nonempty :=
  ⟨0, by cases p <;> exact ⟨by norm_num, by norm_num⟩⟩

/-- Every canonical temporal domain is nonempty (`0 ∈ canonicalTimeDomain p`). -/
theorem canonicalTimeDomain_nonempty (p : CanonicalPDE) :
    (canonicalTimeDomain p).Nonempty :=
  ⟨0, by cases p <;> exact ⟨le_rfl, by positivity⟩⟩

/-- Spatial training sub-domain `[0, 100]` for KS initial discovery (`result.tex` line 133). -/
@[expose] def ksStableTrainSpace : Set ℝ := Set.Icc 0 100
lemma ksStableTrainSpace_def : ksStableTrainSpace = Set.Icc 0 100 := rfl

/-- Temporal stability sub-domain `[0, 8]` for noiseless KS training (`result.tex` line 133). -/
@[expose] def ksStableTrainTime : Set ℝ := Set.Icc 0 8
lemma ksStableTrainTime_def : ksStableTrainTime = Set.Icc 0 8 := rfl

/-- Temporal sub-domain `[0, 11.6]` for noisy KS training (`result.tex` line 133). -/
@[expose] def ksNoisyTrainTime : Set ℝ := Set.Icc 0 11.6
lemma ksNoisyTrainTime_def : ksNoisyTrainTime = Set.Icc 0 11.6 := rfl

/-- Temporal metadata sub-domain `[0, 1.25)` for NLS initial discovery (`result.tex` line 170). -/
@[expose] def nlsMetaTime : Set ℝ := Set.Ico 0 1.25
lemma nlsMetaTime_def : nlsMetaTime = Set.Ico 0 1.25 := rfl

/-- `ksStableTrainSpace = canonicalSpatialDomain .ks`. -/
theorem ksStableTrainSpace_eq : ksStableTrainSpace = canonicalSpatialDomain .ks := rfl

/-- `ksStableTrainTime ⊆ ksNoisyTrainTime`. -/
theorem ksStableTrainTime_subset_ksNoisyTrainTime :
    ksStableTrainTime ⊆ ksNoisyTrainTime := Set.Icc_subset_Icc_right (by norm_num)

/-- `ksNoisyTrainTime ⊆ canonicalTimeDomain .ks`. -/
theorem ksNoisyTrainTime_subset_canonicalTimeDomain :
    ksNoisyTrainTime ⊆ canonicalTimeDomain .ks := Set.Icc_subset_Icc_right (by norm_num)

/-- `ksStableTrainTime ⊆ canonicalTimeDomain .ks`. -/
theorem ksStableTrainTime_subset_canonicalTimeDomain :
    ksStableTrainTime ⊆ canonicalTimeDomain .ks :=
  ksStableTrainTime_subset_ksNoisyTrainTime.trans ksNoisyTrainTime_subset_canonicalTimeDomain

/-- `nlsMetaTime ⊆ canonicalTimeDomain .nls`, using `1.25 < π / 2`. -/
theorem nlsMetaTime_subset_canonicalTimeDomain :
    nlsMetaTime ⊆ canonicalTimeDomain .nls := by
  intro t ht
  rw [nlsMetaTime_def] at ht
  rw [canonicalTimeDomain_nls]
  exact ⟨ht.1, le_trans ht.2.le (by linarith [Real.pi_gt_three])⟩

end CanonicalDomains

/-! ### 3. Burgers' PDE and Exact Dirichlet Witness -/

section BurgersPDE

/-- Canonical viscosity `ν = 0.01 / π` for Burgers' equation (`result.tex` line 10). -/
@[expose] noncomputable def burgersNu : ℝ := 0.01 / Real.pi
lemma burgersNu_def : burgersNu = 0.01 / Real.pi := rfl

/-- Strict positivity of `burgersNu`. -/
theorem burgersNu_pos : 0 < burgersNu := div_pos (by norm_num) Real.pi_pos

/-- Classical solution predicate for the canonical Burgers PDE `u_t + u u_x - ν u_{xx} = 0` on
`[-1, 1] × [0, 1]` with `ν = 0.01 / π`. -/
@[expose] def IsCanonicalBurgersSolution (u : ℝ → ℝ → ℝ) : Prop :=
  TauCeti.PDE.IsClassicalViscousBurgersOn burgersNu u (Set.Icc (-1) 1) (Set.Icc 0 1)

lemma isCanonicalBurgersSolution_def (u : ℝ → ℝ → ℝ) :
    IsCanonicalBurgersSolution u =
      TauCeti.PDE.IsClassicalViscousBurgersOn burgersNu u (Set.Icc (-1) 1) (Set.Icc 0 1) := rfl

@[grind =] lemma isCanonicalBurgersSolution_iff {u : ℝ → ℝ → ℝ} :
    IsCanonicalBurgersSolution u ↔
      TauCeti.PDE.IsClassicalViscousBurgersOn burgersNu u (Set.Icc (-1) 1) (Set.Icc 0 1) := Iff.rfl

/-- Homogeneous Dirichlet boundary conditions `u(-1, t) = u(1, t) = 0` for `t ∈ [0, 1]`. -/
@[expose] def HasBurgersDirichletBC (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, u (-1) t = 0 ∧ u 1 t = 0

lemma hasBurgersDirichletBC_def (u : ℝ → ℝ → ℝ) :
    HasBurgersDirichletBC u = ∀ t ∈ Set.Icc (0 : ℝ) 1, u (-1) t = 0 ∧ u 1 t = 0 := rfl

@[grind =] lemma hasBurgersDirichletBC_iff {u : ℝ → ℝ → ℝ} :
    HasBurgersDirichletBC u ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, u (-1) t = 0 ∧ u 1 t = 0 := Iff.rfl

/-- Wood's Cole–Hopf analytical solution `TauCeti.PDE.woodBurgersSol 2 burgersNu` satisfies
`IsCanonicalBurgersSolution`. -/
theorem isCanonicalBurgersSolution_woodBurgersSol :
    IsCanonicalBurgersSolution (TauCeti.PDE.woodBurgersSol 2 burgersNu) :=
  (TauCeti.PDE.isClassicalViscousBurgersOn_woodBurgersSol (by norm_num) burgersNu_pos
    (I := Set.Icc 0 1) Set.Icc_subset_Ici_self).mono (Set.subset_univ _) Subset.rfl

/-- Wood's Cole–Hopf analytical solution satisfies the canonical Burgers homogeneous Dirichlet
boundary conditions on `{-1, 1} × [0, 1]`. -/
theorem hasBurgersDirichletBC_woodBurgersSol :
    HasBurgersDirichletBC (TauCeti.PDE.woodBurgersSol 2 burgersNu) := by
  intro t _
  refine ⟨?_, TauCeti.PDE.woodBurgersSol_one_left 2 burgersNu t⟩
  rw [TauCeti.PDE.woodBurgersSol_eq, show Real.pi * (-1 : ℝ) = -Real.pi by ring,
    Real.sin_neg, Real.sin_pi]
  simp

/-- Non-vacuity witness for the canonical Burgers benchmark: `woodBurgersSol 2 burgersNu` solves
the PDE and Dirichlet boundary conditions and is nonconstant on `[-1, 1] × [0, 1]`. -/
theorem exists_nontrivial_canonicalBurgersSolution :
    ∃ u : ℝ → ℝ → ℝ, IsCanonicalBurgersSolution u ∧ HasBurgersDirichletBC u ∧
      u (1 / 2) 0 ≠ 0 ∧ u (1 / 2) 0 ≠ u 1 0 := by
  refine ⟨TauCeti.PDE.woodBurgersSol 2 burgersNu, isCanonicalBurgersSolution_woodBurgersSol,
    hasBurgersDirichletBC_woodBurgersSol,
    TauCeti.PDE.woodBurgersSol_half_zero_ne_zero (by norm_num) burgersNu_pos, ?_⟩
  rw [TauCeti.PDE.woodBurgersSol_one_left]
  exact TauCeti.PDE.woodBurgersSol_half_zero_ne_zero (by norm_num) burgersNu_pos

/-- Negative non-solution witness for Burgers: `u(x, t) = x` fails `IsCanonicalBurgersSolution`. -/
theorem not_isCanonicalBurgersSolution_id_space :
    ¬ IsCanonicalBurgersSolution (fun x _ ↦ x) :=
  TauCeti.PDE.not_isClassicalViscousBurgersOn_id_space
    (x₀ := 1 / 2) (t₀ := 0) (by norm_num) (by norm_num) (by norm_num)

end BurgersPDE

/-! ### 4. Korteweg–de Vries (KdV) PDE and Soliton Witness -/

section KdVPDE

/-- Pointwise residual `u_t + 6 u u_x + u_{xxx}` of the canonical KdV PDE (`result.tex`
line 19). -/
@[expose] noncomputable def kdvResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + 6 * u x t * deriv (fun y ↦ u y t) x +
    iteratedDeriv 3 (fun y ↦ u y t) x

lemma kdvResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvResidual u x t = deriv (fun s ↦ u x s) t + 6 * u x t * deriv (fun y ↦ u y t) x +
      iteratedDeriv 3 (fun y ↦ u y t) x := rfl

@[simp, grind =] lemma kdvResidual_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvResidual u x t = deriv (fun s ↦ u x s) t + 6 * u x t * deriv (fun y ↦ u y t) x +
      iteratedDeriv 3 (fun y ↦ u y t) x := rfl

/-- Classical KdV solution predicate on `Ω × I`, guarded by local spatial `C^3` regularity and
pointwise temporal differentiability. -/
@[expose] def IsCanonicalKdVSolutionOn (u : ℝ → ℝ → ℝ) (Ω I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 3 (fun y ↦ u y t) x) ∧
    ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ kdvResidual u x t = 0

lemma isCanonicalKdVSolutionOn_def (u : ℝ → ℝ → ℝ) (Ω I : Set ℝ) :
    IsCanonicalKdVSolutionOn u Ω I =
      ((∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 3 (fun y ↦ u y t) x) ∧
        ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ kdvResidual u x t = 0) := rfl

@[grind =] lemma isCanonicalKdVSolutionOn_iff {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ} :
    IsCanonicalKdVSolutionOn u Ω I ↔
      (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 3 (fun y ↦ u y t) x) ∧
        ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ kdvResidual u x t = 0 := Iff.rfl

/-- Domain restriction of `IsCanonicalKdVSolutionOn`. -/
theorem IsCanonicalKdVSolutionOn.mono {u : ℝ → ℝ → ℝ} {Ω₁ Ω₂ I₁ I₂ : Set ℝ}
    (hu : IsCanonicalKdVSolutionOn u Ω₂ I₂) (hΩ : Ω₁ ⊆ Ω₂) (hI : I₁ ⊆ I₂) :
    IsCanonicalKdVSolutionOn u Ω₁ I₁ :=
  ⟨fun t ht x hx ↦ hu.1 t (hI ht) x (hΩ hx), fun x hx t ht ↦ hu.2 x (hΩ hx) t (hI ht)⟩

/-- Locality of `IsCanonicalKdVSolutionOn` on open neighborhoods of `Ω × I`. -/
theorem IsCanonicalKdVSolutionOn.congr_open {u v : ℝ → ℝ → ℝ} {Ω I U V : Set ℝ}
    (hv : IsCanonicalKdVSolutionOn v Ω I) (hU : IsOpen U) (hV : IsOpen V)
    (hΩ : Ω ⊆ U) (hI : I ⊆ V) (huv : ∀ x ∈ U, ∀ t ∈ V, u x t = v x t) :
    IsCanonicalKdVSolutionOn u Ω I :=
  isLocalSolutionOn_congr hU hV hΩ hI huv hv.1 hv.2 fun _ _ _ _ heqx heqt hxy ↦ by
    rw [kdvResidual_apply, kdvResidual_apply, heqt.deriv_eq, hxy, heqx.deriv_eq,
      heqx.iteratedDeriv_eq 3]

/-- Global-in-space `TauCeti.IsKdVSolutionOn 1 6 (fun t x ↦ u x t) I` restricts to local
`IsCanonicalKdVSolutionOn u Ω I`. -/
theorem isCanonicalKdVSolutionOn_of_tauCeti {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (h : PaperLib.PDE.IsKdVSolutionOn 1 6 (fun t x ↦ u x t) I) :
    IsCanonicalKdVSolutionOn u Ω I := by
  rw [PaperLib.PDE.isKdVSolutionOn_def] at h
  obtain ⟨hdiff, hcont, hpde⟩ := h
  refine ⟨fun t ht _ _ ↦ (hcont t ht).contDiffAt, fun x _ t ht ↦ ⟨hdiff t ht x, ?_⟩⟩
  have hxy := hpde t ht x
  rw [kdvResidual_apply]
  linarith

/-- Classical solution predicate for the canonical KdV PDE `u_t + 6 u u_x + u_{xxx} = 0` on
`[0, 50] × [0, 50]` (`result.tex` line 19). -/
@[expose] def IsCanonicalKdVSolution (u : ℝ → ℝ → ℝ) : Prop :=
  IsCanonicalKdVSolutionOn u (Set.Icc 0 50) (Set.Icc 0 50)

lemma isCanonicalKdVSolution_def (u : ℝ → ℝ → ℝ) :
    IsCanonicalKdVSolution u = IsCanonicalKdVSolutionOn u (Set.Icc 0 50) (Set.Icc 0 50) := rfl

@[grind =] lemma isCanonicalKdVSolution_iff {u : ℝ → ℝ → ℝ} :
    IsCanonicalKdVSolution u ↔ IsCanonicalKdVSolutionOn u (Set.Icc 0 50) (Set.Icc 0 50) := Iff.rfl

/-- Canonical 1-soliton witness `PaperLib.PDE.kdvSoliton 1 6 1 25 t x` centered at `x₀ = 25`. -/
@[expose] noncomputable def canonicalKdVSoliton (x t : ℝ) : ℝ :=
  PaperLib.PDE.kdvSoliton 1 6 1 25 t x

lemma canonicalKdVSoliton_def (x t : ℝ) :
    canonicalKdVSoliton x t = PaperLib.PDE.kdvSoliton 1 6 1 25 t x := rfl

@[simp, grind =] lemma canonicalKdVSoliton_apply (x t : ℝ) :
    canonicalKdVSoliton x t = PaperLib.PDE.kdvSoliton 1 6 1 25 t x := rfl

/-- `canonicalKdVSoliton` solves `IsCanonicalKdVSolution`. -/
theorem isCanonicalKdVSolution_canonicalKdVSoliton :
    IsCanonicalKdVSolution canonicalKdVSoliton :=
  isCanonicalKdVSolutionOn_of_tauCeti
    ((PaperLib.PDE.isKdVSolution_kdvSoliton (β := 1) (α := 6) (κ := 1) (x₀ := 25)
      (by norm_num)).isKdVSolutionOn (Set.Icc 0 50))

/-- `canonicalKdVSoliton` is strictly nonconstant on `[0, 50] × [0, 50]`. -/
theorem canonicalKdVSoliton_nonconstant :
    canonicalKdVSoliton 25 0 ≠ canonicalKdVSoliton 26 0 := by
  rw [canonicalKdVSoliton_apply, canonicalKdVSoliton_apply, PaperLib.PDE.kdvSoliton_def]
  dsimp only
  have h0 : 1 * (25 - 4 * 1 * 1 ^ 2 * 0 - 25 : ℝ) = 0 := by ring
  have h1 : 1 * (26 - 4 * 1 * 1 ^ 2 * 0 - 25 : ℝ) = 1 := by ring
  rw [h0, h1, Real.cosh_zero, inv_one, one_pow, mul_one]
  have hinv_lt : (Real.cosh 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr one_ne_zero)
  have hinv_nonneg : 0 ≤ (Real.cosh 1)⁻¹ := inv_nonneg.mpr (Real.cosh_pos 1).le
  have hsq_lt : (Real.cosh 1)⁻¹ ^ 2 < 1 := by nlinarith
  have hval' : (12 * 1 * 1 / 6 : ℝ) = 2 := by norm_num
  rw [hval']
  nlinarith

/-- Locality witness: truncating `canonicalKdVSoliton` to `x < 55` (discontinuous outside
`[0, 50]`) still solves `IsCanonicalKdVSolution`. -/
theorem isCanonicalKdVSolution_cutoff_soliton :
    IsCanonicalKdVSolution (fun x t ↦ if x < 55 then canonicalKdVSoliton x t else 0) :=
  isCanonicalKdVSolution_canonicalKdVSoliton.congr_open (U := Set.Iio 55) (V := Set.univ)
    isOpen_Iio isOpen_univ (fun _ hx ↦ lt_of_le_of_lt hx.2 (by norm_num)) (Set.subset_univ _)
    fun _ hx _ _ ↦ ite_eq_left hx

/-- Negative non-solution witness for KdV: `u(x, t) = x + t` fails `IsCanonicalKdVSolution` at
`(1, 0) ∈ [0, 50] × [0, 50]`. -/
theorem not_isCanonicalKdVSolution_add : ¬ IsCanonicalKdVSolution (fun x t ↦ x + t) := by
  intro h
  have hres := ((isCanonicalKdVSolution_iff.mp h).2 1 (by norm_num) 0 (by norm_num)).2
  have hdt : deriv (fun s : ℝ ↦ (1 : ℝ) + s) 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).deriv
  have hdx : deriv (fun y : ℝ ↦ y + (0 : ℝ)) 1 = 1 :=
    ((hasDerivAt_id (1 : ℝ)).add_const (0 : ℝ)).deriv
  have hd1 : deriv (fun y : ℝ ↦ y + (0 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext y; exact ((hasDerivAt_id y).add_const (0 : ℝ)).deriv
  have hd3 : iteratedDeriv 3 (fun y : ℝ ↦ y + (0 : ℝ)) 1 = 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1]; simp
  rw [kdvResidual_apply, hdt, hdx, hd3] at hres
  norm_num at hres

end KdVPDE

/-! ### 5. Kuramoto–Sivashinsky (KS) PDE, Initial Condition, and Traveling Wave -/

section KSPDE

/-- Pointwise residual `u_t + u u_x + u_{xx} + u_{xxxx}` of the Kuramoto–Sivashinsky PDE. -/
@[expose] noncomputable def ksResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x +
    iteratedDeriv 2 (fun y ↦ u y t) x + iteratedDeriv 4 (fun y ↦ u y t) x

lemma ksResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    ksResidual u x t = deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x +
      iteratedDeriv 2 (fun y ↦ u y t) x + iteratedDeriv 4 (fun y ↦ u y t) x := rfl

@[simp, grind =] lemma ksResidual_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    ksResidual u x t = deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x +
      iteratedDeriv 2 (fun y ↦ u y t) x + iteratedDeriv 4 (fun y ↦ u y t) x := rfl

/-- Classical KS solution predicate on `Ω × I`, guarded by local spatial `C^4` regularity and
pointwise temporal differentiability. -/
@[expose] def IsCanonicalKSSolutionOn (u : ℝ → ℝ → ℝ) (Ω I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 4 (fun y ↦ u y t) x) ∧
    ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ ksResidual u x t = 0

lemma isCanonicalKSSolutionOn_def (u : ℝ → ℝ → ℝ) (Ω I : Set ℝ) :
    IsCanonicalKSSolutionOn u Ω I =
      ((∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 4 (fun y ↦ u y t) x) ∧
        ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ ksResidual u x t = 0) := rfl

@[grind =] lemma isCanonicalKSSolutionOn_iff {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ} :
    IsCanonicalKSSolutionOn u Ω I ↔
      (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 4 (fun y ↦ u y t) x) ∧
        ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ ksResidual u x t = 0 := Iff.rfl

/-- Domain restriction of `IsCanonicalKSSolutionOn`. -/
theorem IsCanonicalKSSolutionOn.mono {u : ℝ → ℝ → ℝ} {Ω₁ Ω₂ I₁ I₂ : Set ℝ}
    (hu : IsCanonicalKSSolutionOn u Ω₂ I₂) (hΩ : Ω₁ ⊆ Ω₂) (hI : I₁ ⊆ I₂) :
    IsCanonicalKSSolutionOn u Ω₁ I₁ :=
  ⟨fun t ht x hx ↦ hu.1 t (hI ht) x (hΩ hx), fun x hx t ht ↦ hu.2 x (hΩ hx) t (hI ht)⟩

/-- Locality of `IsCanonicalKSSolutionOn` on open neighborhoods of `Ω × I`. -/
theorem IsCanonicalKSSolutionOn.congr_open {u v : ℝ → ℝ → ℝ} {Ω I U V : Set ℝ}
    (hv : IsCanonicalKSSolutionOn v Ω I) (hU : IsOpen U) (hV : IsOpen V)
    (hΩ : Ω ⊆ U) (hI : I ⊆ V) (huv : ∀ x ∈ U, ∀ t ∈ V, u x t = v x t) :
    IsCanonicalKSSolutionOn u Ω I :=
  isLocalSolutionOn_congr hU hV hΩ hI huv hv.1 hv.2 fun _ _ _ _ heqx heqt hxy ↦ by
    rw [ksResidual_apply, ksResidual_apply, heqt.deriv_eq, hxy, heqx.deriv_eq,
      heqx.iteratedDeriv_eq 2, heqx.iteratedDeriv_eq 4]

/-- Canonical Kuramoto–Sivashinsky solution predicate on `[0, 100] × [0, 100]`. -/
@[expose] def IsCanonicalKSSolution (u : ℝ → ℝ → ℝ) : Prop :=
  IsCanonicalKSSolutionOn u (Set.Icc 0 100) (Set.Icc 0 100)

lemma isCanonicalKSSolution_def (u : ℝ → ℝ → ℝ) :
    IsCanonicalKSSolution u = IsCanonicalKSSolutionOn u (Set.Icc 0 100) (Set.Icc 0 100) := rfl

@[grind =] lemma isCanonicalKSSolution_iff {u : ℝ → ℝ → ℝ} :
    IsCanonicalKSSolution u ↔ IsCanonicalKSSolutionOn u (Set.Icc 0 100) (Set.Icc 0 100) := Iff.rfl

/-- Canonical KS initial condition `u(x, 0) = cos(x / 16) * (1 + sin(x / 16))` (`result.tex`
line 31). -/
@[expose] noncomputable def ksInitialCondition (x : ℝ) : ℝ :=
  Real.cos (x / 16) * (1 + Real.sin (x / 16))

lemma ksInitialCondition_def (x : ℝ) :
    ksInitialCondition x = Real.cos (x / 16) * (1 + Real.sin (x / 16)) := rfl

@[grind =] lemma ksInitialCondition_apply (x : ℝ) :
    ksInitialCondition x = Real.cos (x / 16) * (1 + Real.sin (x / 16)) := rfl

/-- Evaluation of the KS initial condition at `x = 0`. -/
@[simp, grind =]
theorem ksInitialCondition_zero : ksInitialCondition 0 = 1 := by rw [ksInitialCondition_apply]; simp

/-- Periodicity of `ksInitialCondition` with period `32 * π`. -/
theorem ksInitialCondition_periodic : Function.Periodic ksInitialCondition (32 * Real.pi) := by
  intro x
  rw [ksInitialCondition_apply, ksInitialCondition_apply,
    show (x + 32 * Real.pi) / 16 = x / 16 + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Nonconstancy of `ksInitialCondition` on `[0, 100]` (`8 * π ∈ [0, 100]`). -/
theorem ksInitialCondition_nonconstant :
    ksInitialCondition (8 * Real.pi) ≠ ksInitialCondition 0 := by
  rw [ksInitialCondition_zero, ksInitialCondition_apply,
    show 8 * Real.pi / 16 = Real.pi / 2 by ring, Real.cos_pi_div_two, zero_mul]
  exact zero_ne_one

/-- Smoothness (`ContDiff ℝ k`) of `ksInitialCondition`. -/
theorem contDiff_ksInitialCondition {k : WithTop ℕ∞} : ContDiff ℝ k ksInitialCondition := by
  have hfun : ksInitialCondition = fun x ↦ Real.cos (x / 16) * (1 + Real.sin (x / 16)) :=
    funext ksInitialCondition_def
  rw [hfun]
  exact (Real.contDiff_cos.comp (contDiff_id.div_const 16)).mul
    (contDiff_const.add (Real.contDiff_sin.comp (contDiff_id.div_const 16)))

/-- Wavenumber `k = √(11 / 19) / 2` of the Kuramoto–Tsuzuki traveling wave solution of KS. -/
@[expose] noncomputable def ksWaveK : ℝ := Real.sqrt (11 / 19) / 2
lemma ksWaveK_def : ksWaveK = Real.sqrt (11 / 19) / 2 := rfl

/-- `ksWaveK` is strictly positive. -/
theorem ksWaveK_pos : 0 < ksWaveK := by rw [ksWaveK_def]; positivity

/-- Exact square `ksWaveK ^ 2 = 11 / 76`. -/
theorem ksWaveK_sq : ksWaveK ^ 2 = 11 / 76 := by
  rw [ksWaveK_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Kuramoto–Tsuzuki exact solitary traveling-wave profile for the Kuramoto–Sivashinsky PDE. -/
@[expose] noncomputable def ksTravelingWave (c x₀ x t : ℝ) : ℝ :=
  c + (15 / 19 : ℝ) * Real.sqrt (11 / 19) *
    (-9 * Real.tanh (ksWaveK * (x - c * t - x₀)) +
      11 * (Real.tanh (ksWaveK * (x - c * t - x₀))) ^ 3)

lemma ksTravelingWave_def (c x₀ x t : ℝ) :
    ksTravelingWave c x₀ x t = c + (15 / 19 : ℝ) * Real.sqrt (11 / 19) *
      (-9 * Real.tanh (ksWaveK * (x - c * t - x₀)) +
        11 * (Real.tanh (ksWaveK * (x - c * t - x₀))) ^ 3) := rfl

@[grind =] lemma ksTravelingWave_apply (c x₀ x t : ℝ) :
    ksTravelingWave c x₀ x t = c + (15 / 19 : ℝ) * Real.sqrt (11 / 19) *
      (-9 * Real.tanh (ksWaveK * (x - c * t - x₀)) +
        11 * (Real.tanh (ksWaveK * (x - c * t - x₀))) ^ 3) := rfl

private lemma hasDerivAt_tanh_affine (k a x : ℝ) :
    HasDerivAt (fun y ↦ Real.tanh (k * y + a)) (k * (1 - Real.tanh (k * x + a) ^ 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ k * y + a) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const a
  refine ((Real.hasDerivAt_tanh (k * x + a)).comp x hlin).congr_deriv ?_
  rw [← Real.one_sub_tanh_sq (k * x + a)]; ring

private lemma ksPoly_deriv1 (k a x : ℝ) :
    HasDerivAt (fun y ↦ -9 * Real.tanh (k * y + a) + 11 * Real.tanh (k * y + a) ^ 3)
      (k * (-9 + 42 * Real.tanh (k * x + a) ^ 2 - 33 * Real.tanh (k * x + a) ^ 4)) x :=
  (((hasDerivAt_tanh_affine k a x).const_mul (-9)).add
    (((hasDerivAt_tanh_affine k a x).pow 3).const_mul 11)).congr_deriv (by norm_num; ring)

private lemma ksPoly_deriv2 (k a x : ℝ) :
    HasDerivAt
      (fun y ↦ k * (-9 + 42 * Real.tanh (k * y + a) ^ 2 - 33 * Real.tanh (k * y + a) ^ 4))
      (k ^ 2 * (84 * Real.tanh (k * x + a) - 216 * Real.tanh (k * x + a) ^ 3 +
        132 * Real.tanh (k * x + a) ^ 5)) x := by
  have hT := hasDerivAt_tanh_affine k a x
  exact (((((hT.pow 2).const_mul 42).const_add (-9)).sub
    ((hT.pow 4).const_mul 33)).const_mul k).congr_deriv (by norm_num; ring)

private lemma ksPoly_deriv3 (k a x : ℝ) :
    HasDerivAt
      (fun y ↦ k ^ 2 * (84 * Real.tanh (k * y + a) - 216 * Real.tanh (k * y + a) ^ 3 +
        132 * Real.tanh (k * y + a) ^ 5))
      (k ^ 3 * (84 - 732 * Real.tanh (k * x + a) ^ 2 + 1308 * Real.tanh (k * x + a) ^ 4 -
        660 * Real.tanh (k * x + a) ^ 6)) x := by
  have hT := hasDerivAt_tanh_affine k a x
  exact ((((hT.const_mul 84).sub ((hT.pow 3).const_mul 216)).add
    ((hT.pow 5).const_mul 132)).const_mul (k ^ 2)).congr_deriv (by norm_num; ring)

private lemma ksPoly_deriv4 (k a x : ℝ) :
    HasDerivAt
      (fun y ↦ k ^ 3 * (84 - 732 * Real.tanh (k * y + a) ^ 2 +
        1308 * Real.tanh (k * y + a) ^ 4 - 660 * Real.tanh (k * y + a) ^ 6))
      (k ^ 4 * (-1464 * Real.tanh (k * x + a) + 6696 * Real.tanh (k * x + a) ^ 3 -
        9192 * Real.tanh (k * x + a) ^ 5 + 3960 * Real.tanh (k * x + a) ^ 7)) x := by
  have hT := hasDerivAt_tanh_affine k a x
  exact ((((((hT.pow 2).const_mul 732).const_sub 84).add ((hT.pow 4).const_mul 1308)).sub
    ((hT.pow 6).const_mul 660)).const_mul (k ^ 3)).congr_deriv (by norm_num; ring)

/-- Exact vanishing of the Kuramoto–Sivashinsky residual for `ksTravelingWave c x₀`. -/
theorem ksResidual_ksTravelingWave (c x₀ x t : ℝ) :
    ksResidual (ksTravelingWave c x₀) x t = 0 := by
  set k : ℝ := ksWaveK
  set A : ℝ := (15 / 19 : ℝ) * Real.sqrt (11 / 19)
  set a : ℝ := -(k * (c * t + x₀))
  have harg (y : ℝ) : ksWaveK * (y - c * t - x₀) = k * y + a := by dsimp only [k, a]; ring
  have hspace_eq : (fun y ↦ ksTravelingWave c x₀ y t) = fun y ↦
      c + A * (-9 * Real.tanh (k * y + a) + 11 * Real.tanh (k * y + a) ^ 3) := by
    ext y; rw [ksTravelingWave_apply, harg y]
  have hd1_fn : deriv (fun y ↦ ksTravelingWave c x₀ y t) = fun y ↦
      A * (k * (-9 + 42 * Real.tanh (k * y + a) ^ 2 - 33 * Real.tanh (k * y + a) ^ 4)) := by
    ext y; rw [hspace_eq]; exact (((ksPoly_deriv1 k a y).const_mul A).const_add c).deriv
  have hd2_fn : iteratedDeriv 2 (fun y ↦ ksTravelingWave c x₀ y t) = fun y ↦
      A * (k ^ 2 * (84 * Real.tanh (k * y + a) - 216 * Real.tanh (k * y + a) ^ 3 +
        132 * Real.tanh (k * y + a) ^ 5)) := by
    ext y; rw [congr_fun (iteratedDeriv_succ (n := 1)) y, iteratedDeriv_one, hd1_fn]
    exact ((ksPoly_deriv2 k a y).const_mul A).deriv
  have hd3_fn : iteratedDeriv 3 (fun y ↦ ksTravelingWave c x₀ y t) = fun y ↦
      A * (k ^ 3 * (84 - 732 * Real.tanh (k * y + a) ^ 2 +
        1308 * Real.tanh (k * y + a) ^ 4 - 660 * Real.tanh (k * y + a) ^ 6)) := by
    ext y; rw [congr_fun (iteratedDeriv_succ (n := 2)) y, hd2_fn]
    exact ((ksPoly_deriv3 k a y).const_mul A).deriv
  have hd4_at : iteratedDeriv 4 (fun y ↦ ksTravelingWave c x₀ y t) x =
      A * (k ^ 4 * (-1464 * Real.tanh (k * x + a) + 6696 * Real.tanh (k * x + a) ^ 3 -
        9192 * Real.tanh (k * x + a) ^ 5 + 3960 * Real.tanh (k * x + a) ^ 7)) := by
    rw [congr_fun (iteratedDeriv_succ (n := 3)) x, hd3_fn]
    exact ((ksPoly_deriv4 k a x).const_mul A).deriv
  have hdt_at : deriv (fun s ↦ ksTravelingWave c x₀ x s) t =
      -c * (A * (k * (-9 + 42 * Real.tanh (k * x + a) ^ 2 -
        33 * Real.tanh (k * x + a) ^ 4))) := by
    have htime_arg (s : ℝ) : ksWaveK * (x - c * s - x₀) = (-c * k) * s + k * (x - x₀) := by
      dsimp only [k]; ring
    have htime_eq : (fun s ↦ ksTravelingWave c x₀ x s) = fun s ↦ c + A *
        (-9 * Real.tanh ((-c * k) * s + k * (x - x₀)) +
          11 * Real.tanh ((-c * k) * s + k * (x - x₀)) ^ 3) := by
      ext s; rw [ksTravelingWave_apply, htime_arg s]
    rw [htime_eq, (((ksPoly_deriv1 (-c * k) (k * (x - x₀)) t).const_mul A).const_add c).deriv,
      show (-c * k) * t + k * (x - x₀) = k * x + a by rw [← harg x, htime_arg t]]
    ring
  rw [ksResidual_apply, hdt_at, congr_fun hd1_fn x, congr_fun hd2_fn x, hd4_at,
    congr_fun hspace_eq x]
  have hk2 : k ^ 2 = 11 / 76 := ksWaveK_sq
  have hA_eq : A = (30 / 19 : ℝ) * k := by dsimp only [A, k, ksWaveK]; ring
  rw [hA_eq]
  set z : ℝ := Real.tanh (k * x + a)
  linear_combination ((30 / 19 : ℝ) * k ^ 3) *
    (-1464 * z + 6696 * z ^ 3 - 9192 * z ^ 5 + 3960 * z ^ 7) * hk2

/-- For every `c, x₀ : ℝ` and domain `Ω × I`, `ksTravelingWave c x₀` satisfies
`IsCanonicalKSSolutionOn`. -/
theorem isCanonicalKSSolutionOn_ksTravelingWave (c x₀ : ℝ) (Ω I : Set ℝ) :
    IsCanonicalKSSolutionOn (ksTravelingWave c x₀) Ω I := by
  refine ⟨fun t _ x _ ↦ ?_, fun x _ t _ ↦ ⟨?_, ksResidual_ksTravelingWave c x₀ x t⟩⟩
  · simp_rw [ksTravelingWave_apply]
    have hT : ContDiff ℝ 4 (fun y ↦ Real.tanh (ksWaveK * (y - c * t - x₀))) :=
      Real.contDiff_tanh.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).sub
        contDiff_const))
    exact (contDiff_const.add (contDiff_const.mul ((contDiff_const.mul hT).add
      (contDiff_const.mul (hT.pow 3))))).contDiffAt
  · simp_rw [ksTravelingWave_apply]
    have hT : DifferentiableAt ℝ (fun s ↦ Real.tanh (ksWaveK * (x - c * s - x₀))) t :=
      ((Real.contDiff_tanh (n := 1)).differentiable (by simp)).differentiableAt.comp t
        (by fun_prop)
    exact (differentiableAt_const c).add (((hT.const_mul (-9)).add
      ((hT.pow 3).const_mul 11)).const_mul _)

/-- The Kuramoto–Tsuzuki traveling wave `ksTravelingWave c x₀` solves `IsCanonicalKSSolution`. -/
theorem isCanonicalKSSolution_ksTravelingWave (c x₀ : ℝ) :
    IsCanonicalKSSolution (ksTravelingWave c x₀) :=
  isCanonicalKSSolutionOn_ksTravelingWave c x₀ (Set.Icc 0 100) (Set.Icc 0 100)

/-- Locality witness: truncating `ksTravelingWave 1 50` to `x < 105` (discontinuous outside
`[0, 100]`) still solves `IsCanonicalKSSolution`. -/
theorem isCanonicalKSSolution_cutoff_travelingWave :
    IsCanonicalKSSolution (fun x t ↦ if x < 105 then ksTravelingWave 1 50 x t else 0) :=
  (isCanonicalKSSolution_ksTravelingWave 1 50).congr_open (U := Set.Iio 105) (V := Set.univ)
    isOpen_Iio isOpen_univ (fun _ hx ↦ lt_of_le_of_lt hx.2 (by norm_num)) (Set.subset_univ _)
    fun _ hx _ _ ↦ ite_eq_left hx

/-- Nonconstancy witness for `ksTravelingWave 1 50` inside `[0, 100] × [0, 100]`. -/
theorem ksTravelingWave_nonconstant :
    ksTravelingWave 1 50 50 0 ≠ ksTravelingWave 1 50 51 0 := by
  rw [ksTravelingWave_apply, ksTravelingWave_apply,
    show ksWaveK * (50 - 1 * 0 - 50 : ℝ) = 0 by ring,
    show ksWaveK * (51 - 1 * 0 - 50 : ℝ) = ksWaveK by ring, Real.tanh_zero]
  have hk_lt : ksWaveK < 1 / 2 := by
    rw [ksWaveK_def]; have : Real.sqrt (11 / 19) < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
    linarith
  have hexp_lt : Real.exp ksWaveK < 2 := by
    have hadd := Real.add_one_le_exp (-ksWaveK)
    rw [Real.exp_neg] at hadd
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos ksWaveK)).mp (by linarith)
  have htanh_pos : 0 < Real.tanh ksWaveK := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono ksWaveK_pos
  have htanh_lt : Real.tanh ksWaveK < 3 / 5 := by
    have hpos := Real.exp_pos ksWaveK
    have hsq : Real.exp ksWaveK ^ 2 < 4 := by nlinarith
    rw [Real.tanh_eq, Real.exp_neg, div_lt_iff₀ (by positivity)]
    field_simp [hpos.ne']; nlinarith
  have hpoly_neg : -9 * Real.tanh ksWaveK + 11 * Real.tanh ksWaveK ^ 3 < 0 := by
    have hsq : Real.tanh ksWaveK ^ 2 < 9 / 25 := by nlinarith
    nlinarith
  have hdiff_neg : (15 / 19 : ℝ) * Real.sqrt (11 / 19) *
      (-9 * Real.tanh ksWaveK + 11 * Real.tanh ksWaveK ^ 3) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hpoly_neg
  intro heq; linarith

/-- Negative non-solution witness for KS: `u(x, t) = sin x` fails `IsCanonicalKSSolution`. -/
theorem not_isCanonicalKSSolution_sin : ¬ IsCanonicalKSSolution (fun x _ ↦ Real.sin x) := by
  intro h
  have hpi4 : Real.pi / 4 ∈ Set.Icc (0 : ℝ) 100 := ⟨by positivity, by linarith [Real.pi_lt_four]⟩
  have hres := ((isCanonicalKSSolution_iff.mp h).2 (Real.pi / 4) hpi4 0 (by norm_num)).2
  have hd1 : deriv Real.sin = Real.cos := funext fun x ↦ (Real.hasDerivAt_sin x).deriv
  have hd2 : deriv Real.cos = fun x ↦ -Real.sin x := funext fun x ↦ (Real.hasDerivAt_cos x).deriv
  have hid2 : iteratedDeriv 2 Real.sin = fun x ↦ -Real.sin x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
  have hid3 : iteratedDeriv 3 Real.sin = fun x ↦ -Real.cos x := by
    rw [iteratedDeriv_succ, hid2]; ext x; exact (Real.hasDerivAt_sin x).neg.deriv
  have hid4 : iteratedDeriv 4 Real.sin = Real.sin := by
    rw [iteratedDeriv_succ, hid3]; ext x; simp
  rw [ksResidual_apply, deriv_const, zero_add, hd1, hid2, hid4] at hres
  simp only [Real.sin_pi_div_four, Real.cos_pi_div_four] at hres
  have hsq : √2 / 2 * (√2 / 2) = 1 / 2 := by
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num); linarith
  linarith

end KSPDE

/-! ### 6. Quantum Harmonic Oscillator (QHO) PDE and Exact Eigenstates -/

section QHOPDE

/-- Pointwise residual `i u_t + (1 / 2) u_{xx} - (x^2 / 2) u` of the QHO PDE (`result.tex`
line 37). -/
@[expose] noncomputable def qhoResidual (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * deriv (fun s ↦ u x s) t + (1 / 2 : ℂ) * iteratedDeriv 2 (fun y ↦ u y t) x -
    ((x ^ 2 / 2 : ℝ) : ℂ) * u x t

lemma qhoResidual_def (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    qhoResidual u x t =
      Complex.I * deriv (fun s ↦ u x s) t + (1 / 2 : ℂ) * iteratedDeriv 2 (fun y ↦ u y t) x -
        ((x ^ 2 / 2 : ℝ) : ℂ) * u x t := rfl

@[simp, grind =] lemma qhoResidual_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    qhoResidual u x t =
      Complex.I * deriv (fun s ↦ u x s) t + (1 / 2 : ℂ) * iteratedDeriv 2 (fun y ↦ u y t) x -
        ((x ^ 2 / 2 : ℝ) : ℂ) * u x t := rfl

/-- Classical QHO solution predicate on `Ω × I`, guarded by local spatial `C^2` regularity and
pointwise temporal differentiability. -/
@[expose] def IsCanonicalQHOSolutionOn (u : ℝ → ℝ → ℂ) (Ω I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
    ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ qhoResidual u x t = 0

lemma isCanonicalQHOSolutionOn_def (u : ℝ → ℝ → ℂ) (Ω I : Set ℝ) :
    IsCanonicalQHOSolutionOn u Ω I =
      ((∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
        ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ qhoResidual u x t = 0) := rfl

@[grind =] lemma isCanonicalQHOSolutionOn_iff {u : ℝ → ℝ → ℂ} {Ω I : Set ℝ} :
    IsCanonicalQHOSolutionOn u Ω I ↔
      (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
        ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ qhoResidual u x t = 0 := Iff.rfl

/-- Domain restriction of `IsCanonicalQHOSolutionOn`. -/
theorem IsCanonicalQHOSolutionOn.mono {u : ℝ → ℝ → ℂ} {Ω₁ Ω₂ I₁ I₂ : Set ℝ}
    (hu : IsCanonicalQHOSolutionOn u Ω₂ I₂) (hΩ : Ω₁ ⊆ Ω₂) (hI : I₁ ⊆ I₂) :
    IsCanonicalQHOSolutionOn u Ω₁ I₁ :=
  ⟨fun t ht x hx ↦ hu.1 t (hI ht) x (hΩ hx), fun x hx t ht ↦ hu.2 x (hΩ hx) t (hI ht)⟩

/-- Locality of `IsCanonicalQHOSolutionOn` on open neighborhoods of `Ω × I`. -/
theorem IsCanonicalQHOSolutionOn.congr_open {u v : ℝ → ℝ → ℂ} {Ω I U V : Set ℝ}
    (hv : IsCanonicalQHOSolutionOn v Ω I) (hU : IsOpen U) (hV : IsOpen V)
    (hΩ : Ω ⊆ U) (hI : I ⊆ V) (huv : ∀ x ∈ U, ∀ t ∈ V, u x t = v x t) :
    IsCanonicalQHOSolutionOn u Ω I :=
  isLocalSolutionOn_congr hU hV hΩ hI huv hv.1 hv.2 fun _ _ _ _ heqx heqt hxy ↦ by
    rw [qhoResidual_apply, qhoResidual_apply, heqt.deriv_eq, heqx.iteratedDeriv_eq 2, hxy]

/-- Canonical QHO solution predicate on `[-7.5, 7.5] × [0, 4]`. -/
@[expose] def IsCanonicalQHOSolution (u : ℝ → ℝ → ℂ) : Prop :=
  IsCanonicalQHOSolutionOn u (Set.Icc (-7.5) 7.5) (Set.Icc 0 4)

lemma isCanonicalQHOSolution_def (u : ℝ → ℝ → ℂ) :
    IsCanonicalQHOSolution u =
      IsCanonicalQHOSolutionOn u (Set.Icc (-7.5) 7.5) (Set.Icc 0 4) := rfl

@[grind =] lemma isCanonicalQHOSolution_iff {u : ℝ → ℝ → ℂ} :
    IsCanonicalQHOSolution u ↔
      IsCanonicalQHOSolutionOn u (Set.Icc (-7.5) 7.5) (Set.Icc 0 4) := Iff.rfl

/-- Exact `n`-th stationary eigenstate of the canonical QHO equation:
`ψ_n(x) * exp(-i (n + 1/2) t)`. -/
@[expose] noncomputable def qhoEigenstate (n : ℕ) (x t : ℝ) : ℂ :=
  (Real.harmonicOscillatorEigenfun 1 n x : ℂ) *
    Complex.exp (-Complex.I * ((n : ℂ) + 1 / 2) * (t : ℂ))

lemma qhoEigenstate_def (n : ℕ) (x t : ℝ) :
    qhoEigenstate n x t = (Real.harmonicOscillatorEigenfun 1 n x : ℂ) *
      Complex.exp (-Complex.I * ((n : ℂ) + 1 / 2) * (t : ℂ)) := rfl

@[grind =] lemma qhoEigenstate_apply (n : ℕ) (x t : ℝ) :
    qhoEigenstate n x t = (Real.harmonicOscillatorEigenfun 1 n x : ℂ) *
      Complex.exp (-Complex.I * ((n : ℂ) + 1 / 2) * (t : ℂ)) := rfl

/-- Every QHO eigenstate `qhoEigenstate n` solves `IsCanonicalQHOSolutionOn` on any `Ω × I`. -/
theorem isCanonicalQHOSolutionOn_qhoEigenstate (n : ℕ) (Ω I : Set ℝ) :
    IsCanonicalQHOSolutionOn (qhoEigenstate n) Ω I := by
  let ψ : ℝ → ℝ := Real.harmonicOscillatorEigenfun 1 n
  let ω : ℂ := -Complex.I * ((n : ℂ) + 1 / 2)
  have hψ_diff : Differentiable ℝ ψ := Real.differentiable_harmonicOscillatorEigenfun 1 n
  have hψ2_diff : Differentiable ℝ (deriv ψ) := by
    have hd := (Real.contDiff_harmonicOscillatorEigenfun 1 n).differentiable_iteratedDeriv 1
      (by simp)
    simpa only [iteratedDeriv_one] using hd
  refine ⟨fun t _ x _ ↦ ?_, fun x _ t _ ↦ ?_⟩
  · simp_rw [qhoEigenstate_apply]
    exact ((Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_harmonicOscillatorEigenfun 1 n).of_le (by simp))).mul
        contDiff_const).contDiffAt
  · have ht_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (ω * (s : ℂ)))
        (ω * Complex.exp (ω * (t : ℂ))) t :=
      (by simpa using (hasDerivAt_ofReal (hasDerivAt_id t)).const_mul ω :
        HasDerivAt (fun s : ℝ ↦ ω * (s : ℂ)) ω t).cexp.congr_deriv (mul_comm _ _)
    have hdt : HasDerivAt (fun s ↦ qhoEigenstate n x s)
        ((ψ x : ℂ) * (ω * Complex.exp (ω * (t : ℂ)))) t := by
      simp_rw [qhoEigenstate_apply]; exact ht_exp.const_mul (ψ x : ℂ)
    have hd1_fn : deriv (fun z ↦ qhoEigenstate n z t) =
        fun y ↦ ((deriv ψ y : ℝ) : ℂ) * Complex.exp (ω * (t : ℂ)) := by
      ext y; simp_rw [qhoEigenstate_apply]
      exact ((hasDerivAt_ofReal (hψ_diff y).hasDerivAt).mul_const _).deriv
    have hid2 : iteratedDeriv 2 (fun z ↦ qhoEigenstate n z t) x =
        ((deriv (deriv ψ) x : ℝ) : ℂ) * Complex.exp (ω * (t : ℂ)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_fn]
      exact ((hasDerivAt_ofReal (hψ2_diff x).hasDerivAt).mul_const _).deriv
    have hode : deriv (deriv ψ) x = x ^ 2 * ψ x - (2 * (n : ℝ) + 1) * ψ x := by
      have h := Real.harmonicOscillatorEigenfun_ode (by norm_num : (0 : ℝ) < 1) n x
      rw [Real.harmonicOscillatorEigenvalue_one_left, one_mul] at h
      linarith
    have hodeC : ((deriv (deriv ψ) x : ℝ) : ℂ) =
        ((x ^ 2 : ℝ) : ℂ) * (ψ x : ℂ) - (2 * (n : ℂ) + 1) * (ψ x : ℂ) := by exact_mod_cast hode
    refine ⟨hdt.differentiableAt, ?_⟩
    rw [qhoResidual_apply, hdt.deriv, hid2, hodeC, qhoEigenstate_apply]
    dsimp only [ω, ψ]
    push_cast
    linear_combination (-(ψ x : ℂ) * ((n : ℂ) + 1 / 2) *
      Complex.exp (-Complex.I * ((n : ℂ) + 1 / 2) * (t : ℂ))) * Complex.I_sq

/-- Every QHO eigenstate `qhoEigenstate n` solves `IsCanonicalQHOSolution`. -/
theorem isCanonicalQHOSolution_qhoEigenstate (n : ℕ) :
    IsCanonicalQHOSolution (qhoEigenstate n) :=
  isCanonicalQHOSolutionOn_qhoEigenstate n (Set.Icc (-7.5) 7.5) (Set.Icc 0 4)

/-- Locality witness: truncating `qhoEigenstate 0` to `x < 10` (discontinuous outside
`[-7.5, 7.5]`) still solves `IsCanonicalQHOSolution`. -/
theorem isCanonicalQHOSolution_cutoff_eigenstate :
    IsCanonicalQHOSolution (fun x t ↦ if x < 10 then qhoEigenstate 0 x t else 0) :=
  (isCanonicalQHOSolution_qhoEigenstate 0).congr_open (U := Set.Iio 10) (V := Set.univ)
    isOpen_Iio isOpen_univ (fun _ hx ↦ lt_of_le_of_lt hx.2 (by norm_num)) (Set.subset_univ _)
    fun _ hx _ _ ↦ ite_eq_left hx

/-- Non-vacuity witness for the QHO ground state `n = 0`: nonzero at `(0, 0)` and takes distinct
values at `(0, 0)` and `(0, π)` inside `[-7.5, 7.5] × [0, 4]`. -/
theorem qhoEigenstate_zero_nontrivial :
    qhoEigenstate 0 0 0 ≠ 0 ∧ qhoEigenstate 0 0 0 ≠ qhoEigenstate 0 0 Real.pi := by
  have hψ_pos : 0 < Real.harmonicOscillatorEigenfun 1 0 0 :=
    Real.harmonicOscillatorEigenfun_one_zero_zero_pos
  have h0 : qhoEigenstate 0 0 0 = (Real.harmonicOscillatorEigenfun 1 0 0 : ℂ) := by
    rw [qhoEigenstate_apply]; simp
  have hpi : qhoEigenstate 0 0 Real.pi =
      (Real.harmonicOscillatorEigenfun 1 0 0 : ℂ) * (-Complex.I) := by
    rw [qhoEigenstate_apply]
    have harg : -Complex.I * (((0 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ) =
        -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  refine ⟨by rw [h0]; exact_mod_cast hψ_pos.ne', fun heq ↦ ?_⟩
  have him := congrArg Complex.im heq
  rw [h0, hpi, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at him
  linarith

/-- First excited QHO eigenstate vanishes at `(0, 0)`. -/
theorem qhoEigenstate_one_zero_zero : qhoEigenstate 1 0 0 = 0 := by
  rw [qhoEigenstate_apply, Real.harmonicOscillatorEigenfun_one_one_zero]; simp

/-- Non-degeneracy of the first excited QHO eigenstate at `x = 0`. -/
theorem deriv_qhoEigenstate_one_zero_ne_zero :
    deriv (fun y ↦ qhoEigenstate 1 y 0) 0 ≠ 0 := by
  have hfun : (fun y ↦ qhoEigenstate 1 y 0) =
      fun y ↦ (Real.harmonicOscillatorEigenfun 1 1 y : ℂ) := by
    ext y; rw [qhoEigenstate_apply]; simp
  rw [hfun, (hasDerivAt_ofReal
    (Real.differentiable_harmonicOscillatorEigenfun 1 1 0).hasDerivAt).deriv]
  exact_mod_cast Real.deriv_harmonicOscillatorEigenfun_one_one_zero_ne_zero

/-- Negative non-solution witness for QHO: `u(x, t) = (t : ℂ)` fails `IsCanonicalQHOSolution`. -/
theorem not_isCanonicalQHOSolution_ofReal_time :
    ¬ IsCanonicalQHOSolution (fun _ t ↦ (t : ℂ)) := by
  intro h
  have hres := ((isCanonicalQHOSolution_iff.mp h).2 0 (by norm_num) 0 (by norm_num)).2
  have hdt : deriv (fun s : ℝ ↦ (s : ℂ)) 0 = 1 :=
    (hasDerivAt_ofReal (hasDerivAt_id 0)).deriv
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ ((0 : ℝ) : ℂ)) 0 = 0 := by
    rw [iteratedDeriv_succ']; simp
  rw [qhoResidual_apply, hdt, hd2] at hres
  simp at hres

end QHOPDE

/-! ### 7. Nonlinear Schrödinger (NLS) PDE and Bright Soliton Witness -/

section NLSPDE

/-- Pointwise residual `i u_t + (1 / 2) u_{xx} + u ‖u‖^2` of the cubic focusing NLS PDE
(`result.tex` line 46). -/
@[expose] noncomputable def nlsResidual (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * deriv (fun s ↦ u x s) t + (1 / 2 : ℂ) * iteratedDeriv 2 (fun y ↦ u y t) x +
    u x t * ((‖u x t‖ ^ 2 : ℝ) : ℂ)

lemma nlsResidual_def (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    nlsResidual u x t =
      Complex.I * deriv (fun s ↦ u x s) t + (1 / 2 : ℂ) * iteratedDeriv 2 (fun y ↦ u y t) x +
        u x t * ((‖u x t‖ ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =] lemma nlsResidual_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    nlsResidual u x t =
      Complex.I * deriv (fun s ↦ u x s) t + (1 / 2 : ℂ) * iteratedDeriv 2 (fun y ↦ u y t) x +
        u x t * ((‖u x t‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Classical NLS solution predicate on `Ω × I`, guarded by local spatial `C^2` regularity and
pointwise temporal differentiability. -/
@[expose] def IsCanonicalNLSSolutionOn (u : ℝ → ℝ → ℂ) (Ω I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
    ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ nlsResidual u x t = 0

lemma isCanonicalNLSSolutionOn_def (u : ℝ → ℝ → ℂ) (Ω I : Set ℝ) :
    IsCanonicalNLSSolutionOn u Ω I =
      ((∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
        ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ nlsResidual u x t = 0) := rfl

@[grind =] lemma isCanonicalNLSSolutionOn_iff {u : ℝ → ℝ → ℂ} {Ω I : Set ℝ} :
    IsCanonicalNLSSolutionOn u Ω I ↔
      (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
        ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧ nlsResidual u x t = 0 := Iff.rfl

/-- Domain restriction of `IsCanonicalNLSSolutionOn`. -/
theorem IsCanonicalNLSSolutionOn.mono {u : ℝ → ℝ → ℂ} {Ω₁ Ω₂ I₁ I₂ : Set ℝ}
    (hu : IsCanonicalNLSSolutionOn u Ω₂ I₂) (hΩ : Ω₁ ⊆ Ω₂) (hI : I₁ ⊆ I₂) :
    IsCanonicalNLSSolutionOn u Ω₁ I₁ :=
  ⟨fun t ht x hx ↦ hu.1 t (hI ht) x (hΩ hx), fun x hx t ht ↦ hu.2 x (hΩ hx) t (hI ht)⟩

/-- Locality of `IsCanonicalNLSSolutionOn` on open neighborhoods of `Ω × I`. -/
theorem IsCanonicalNLSSolutionOn.congr_open {u v : ℝ → ℝ → ℂ} {Ω I U V : Set ℝ}
    (hv : IsCanonicalNLSSolutionOn v Ω I) (hU : IsOpen U) (hV : IsOpen V)
    (hΩ : Ω ⊆ U) (hI : I ⊆ V) (huv : ∀ x ∈ U, ∀ t ∈ V, u x t = v x t) :
    IsCanonicalNLSSolutionOn u Ω I :=
  isLocalSolutionOn_congr hU hV hΩ hI huv hv.1 hv.2 fun _ _ _ _ heqx heqt hxy ↦ by
    rw [nlsResidual_apply, nlsResidual_apply, heqt.deriv_eq, heqx.iteratedDeriv_eq 2, hxy]

/-- Canonical NLS solution predicate on `[-5, 5] × [0, π / 2]`. -/
@[expose] def IsCanonicalNLSSolution (u : ℝ → ℝ → ℂ) : Prop :=
  IsCanonicalNLSSolutionOn u (Set.Icc (-5) 5) (Set.Icc 0 (Real.pi / 2))

lemma isCanonicalNLSSolution_def (u : ℝ → ℝ → ℂ) :
    IsCanonicalNLSSolution u =
      IsCanonicalNLSSolutionOn u (Set.Icc (-5) 5) (Set.Icc 0 (Real.pi / 2)) := rfl

@[grind =] lemma isCanonicalNLSSolution_iff {u : ℝ → ℝ → ℂ} :
    IsCanonicalNLSSolution u ↔
      IsCanonicalNLSSolutionOn u (Set.Icc (-5) 5) (Set.Icc 0 (Real.pi / 2)) := Iff.rfl

/-- Two-parameter bright soliton solution of the focusing NLS equation. -/
@[expose] noncomputable def nlsBrightSoliton (a v x t : ℝ) : ℂ :=
  ((a / Real.cosh (a * (x - v * t)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((v * x + (a ^ 2 - v ^ 2) / 2 * t : ℝ) : ℂ))

lemma nlsBrightSoliton_def (a v x t : ℝ) :
    nlsBrightSoliton a v x t = ((a / Real.cosh (a * (x - v * t)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((v * x + (a ^ 2 - v ^ 2) / 2 * t : ℝ) : ℂ)) := rfl

@[grind =] lemma nlsBrightSoliton_apply (a v x t : ℝ) :
    nlsBrightSoliton a v x t = ((a / Real.cosh (a * (x - v * t)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((v * x + (a ^ 2 - v ^ 2) / 2 * t : ℝ) : ℂ)) := rfl

private lemma hasDerivAt_sech_affine (a c x : ℝ) :
    HasDerivAt (fun y ↦ (Real.cosh (a * y + c))⁻¹)
      (-a * Real.tanh (a * x + c) * (Real.cosh (a * x + c))⁻¹) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y + c) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const c
  have hd := (Real.hasDerivAt_inv_cosh (a * x + c)).comp x hlin
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_exp_i_affine (α β x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * ((α * y + β : ℝ) : ℂ)))
      (Complex.I * (α : ℂ) * Complex.exp (Complex.I * ((α * x + β : ℝ) : ℂ))) x := by
  have hreal : HasDerivAt (fun y : ℝ ↦ α * y + β) α x := by
    simpa using ((hasDerivAt_id x).const_mul α).add_const β
  exact ((hasDerivAt_ofReal hreal).const_mul Complex.I).cexp.congr_deriv (by ring)

private lemma nls_residual_alg (a v S T : ℝ) (E : ℂ) (hT2 : T ^ 2 = 1 - S ^ 2) :
    Complex.I * (((a ^ 2 * v * T * S : ℝ) : ℂ) * E +
        ((a * S : ℝ) : ℂ) * (Complex.I * (((a ^ 2 - v ^ 2) / 2 : ℝ) : ℂ) * E)) +
      (1 / 2 : ℂ) * ((((-a ^ 2 * (a * S ^ 3 - a * T ^ 2 * S) : ℝ) : ℂ) +
        Complex.I * (v : ℂ) * ((a * (-a * T * S) : ℝ) : ℂ)) * E +
        (((-a ^ 2 * (T * S) : ℝ) : ℂ) + Complex.I * (v : ℂ) * ((a * S : ℝ) : ℂ)) *
          (Complex.I * (v : ℂ) * E)) +
      ((a * S : ℝ) : ℂ) * E * ((a ^ 2 * S ^ 2 : ℝ) : ℂ) = 0 := by
  have hT2C : (T : ℂ) ^ 2 = 1 - (S : ℂ) ^ 2 := by exact_mod_cast hT2
  push_cast
  linear_combination
    (1 / 2 : ℂ) * (a : ℂ) ^ 3 * (S : ℂ) * E * hT2C +
    ((a : ℂ) * (S : ℂ) * (((a : ℂ) ^ 2 - (v : ℂ) ^ 2) / 2) * E +
      (1 / 2 : ℂ) * (v : ℂ) ^ 2 * (a : ℂ) * (S : ℂ) * E) * Complex.I_sq

/-- For all `a, v : ℝ` and any `Ω × I`, `nlsBrightSoliton a v` solves `IsCanonicalNLSSolutionOn`. -/
theorem isCanonicalNLSSolutionOn_nlsBrightSoliton (a v : ℝ) (Ω I : Set ℝ) :
    IsCanonicalNLSSolutionOn (nlsBrightSoliton a v) Ω I := by
  refine ⟨fun t _ x _ ↦ ?_, fun x _ t _ ↦ ?_⟩
  · simp_rw [nlsBrightSoliton_apply]
    have hcosh : ContDiff ℝ 2 (fun y ↦ a / Real.cosh (a * (y - v * t))) :=
      contDiff_const.div (Real.contDiff_cosh.comp (contDiff_const.mul
        (contDiff_id.sub contDiff_const))) fun y ↦ (Real.cosh_pos _).ne'
    have hexp : ContDiff ℝ 2
        (fun y : ℝ ↦ Complex.exp (Complex.I * ((v * y + (a ^ 2 - v ^ 2) / 2 * t : ℝ) : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul contDiff_id).add contDiff_const)))
    exact ((Complex.ofRealCLM.contDiff.comp hcosh).mul hexp).contDiffAt
  · set θ : ℝ := a * (x - v * t)
    set S : ℝ := (Real.cosh θ)⁻¹
    set T : ℝ := Real.tanh θ
    set E : ℂ := Complex.exp (Complex.I * ((v * x + (a ^ 2 - v ^ 2) / 2 * t : ℝ) : ℂ))
    have h1 : ∀ s, a * (x - v * s) = -(a * v) * s + a * x := fun _ ↦ by ring
    have h2 : ∀ z, a * (z - v * t) = a * z + -(a * v * t) := fun _ ↦ by ring
    have hθ : a * x + -(a * v * t) = θ := by dsimp only [θ]; ring
    have hS_t : HasDerivAt (fun s ↦ a * (Real.cosh (-(a * v) * s + a * x))⁻¹)
        (a ^ 2 * v * T * S) t := by
      have hd := (hasDerivAt_sech_affine (-(a * v)) (a * x) t).const_mul a
      rw [← h1 t] at hd
      exact hd.congr_deriv (by dsimp only [T, S, θ]; ring)
    have hdt : HasDerivAt (fun s ↦ nlsBrightSoliton a v x s)
        (((a ^ 2 * v * T * S : ℝ) : ℂ) * E +
          ((a * S : ℝ) : ℂ) * (Complex.I * (((a ^ 2 - v ^ 2) / 2 : ℝ) : ℂ) * E)) t := by
      have hfun : (fun s ↦ nlsBrightSoliton a v x s) = fun s ↦
          ((a * (Real.cosh (-(a * v) * s + a * x))⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((a ^ 2 - v ^ 2) / 2 * s + v * x : ℝ) : ℂ)) :=
        funext fun s ↦ by rw [nlsBrightSoliton_apply, div_eq_mul_inv, h1 s, add_comm (v * x)]
      rw [hfun]
      exact ((hasDerivAt_ofReal hS_t).mul
        (hasDerivAt_exp_i_affine ((a ^ 2 - v ^ 2) / 2) (v * x) t)).congr_deriv
        (by rw [← h1 t, add_comm ((a ^ 2 - v ^ 2) / 2 * t) (v * x)])
    have hd1_fn : deriv (fun z ↦ nlsBrightSoliton a v z t) = fun y ↦
        (((-a ^ 2 * (Real.tanh (a * y + -(a * v * t)) *
            (Real.cosh (a * y + -(a * v * t)))⁻¹) : ℝ) : ℂ) +
          Complex.I * (v : ℂ) * ((a * (Real.cosh (a * y + -(a * v * t)))⁻¹ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((v * y + (a ^ 2 - v ^ 2) / 2 * t : ℝ) : ℂ)) := by
      ext y
      have hfun : (fun z ↦ nlsBrightSoliton a v z t) = fun z ↦
          ((a * (Real.cosh (a * z + -(a * v * t)))⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((v * z + (a ^ 2 - v ^ 2) / 2 * t : ℝ) : ℂ)) :=
        funext fun z ↦ by rw [nlsBrightSoliton_apply, div_eq_mul_inv, h2 z]
      rw [hfun]
      exact (((hasDerivAt_ofReal ((hasDerivAt_sech_affine a (-(a * v * t)) y).const_mul a)).mul
        (hasDerivAt_exp_i_affine v ((a ^ 2 - v ^ 2) / 2 * t) y)).congr_deriv
          (by push_cast; ring)).deriv
    have hT_x : HasDerivAt (fun y ↦ Real.tanh (a * y + -(a * v * t))) (a * S ^ 2) x := by
      have hd := hasDerivAt_tanh_affine a (-(a * v * t)) x; rw [hθ] at hd
      have hsq := Real.one_sub_tanh_sq θ; rw [one_div, ← inv_pow] at hsq
      exact hd.congr_deriv (by dsimp only [S]; rw [hsq])
    have hS_x : HasDerivAt (fun y ↦ (Real.cosh (a * y + -(a * v * t)))⁻¹) (-a * T * S) x := by
      have hd := hasDerivAt_sech_affine a (-(a * v * t)) x; rwa [hθ] at hd
    have hTS_x : HasDerivAt
        (fun y ↦ Real.tanh (a * y + -(a * v * t)) * (Real.cosh (a * y + -(a * v * t)))⁻¹)
        (a * S ^ 3 - a * T ^ 2 * S) x := by
      refine (hT_x.mul hS_x).congr_deriv ?_; rw [hθ]; dsimp only [T, S]; ring
    have hcoeff_x : HasDerivAt
        (fun y ↦ ((-a ^ 2 * (Real.tanh (a * y + -(a * v * t)) *
            (Real.cosh (a * y + -(a * v * t)))⁻¹) : ℝ) : ℂ) +
          Complex.I * (v : ℂ) * ((a * (Real.cosh (a * y + -(a * v * t)))⁻¹ : ℝ) : ℂ))
        (((-a ^ 2 * (a * S ^ 3 - a * T ^ 2 * S) : ℝ) : ℂ) +
          Complex.I * (v : ℂ) * ((a * (-a * T * S) : ℝ) : ℂ)) x :=
      (hasDerivAt_ofReal (hTS_x.const_mul (-a ^ 2))).add
        ((hasDerivAt_ofReal (hS_x.const_mul a)).const_mul (Complex.I * (v : ℂ)))
    have hid2 : iteratedDeriv 2 (fun z ↦ nlsBrightSoliton a v z t) x =
        ((((-a ^ 2 * (a * S ^ 3 - a * T ^ 2 * S) : ℝ) : ℂ) +
            Complex.I * (v : ℂ) * ((a * (-a * T * S) : ℝ) : ℂ)) * E +
          (((-a ^ 2 * (T * S) : ℝ) : ℂ) + Complex.I * (v : ℂ) * ((a * S : ℝ) : ℂ)) *
            (Complex.I * (v : ℂ) * E)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_fn]
      exact ((hcoeff_x.mul (hasDerivAt_exp_i_affine v ((a ^ 2 - v ^ 2) / 2 * t) x)).congr_deriv
        (by rw [hθ])).deriv
    have hnormE : ‖E‖ = 1 := by
      dsimp only [E]; rw [mul_comm Complex.I _]; exact Complex.norm_exp_ofReal_mul_I _
    have hnorm_u : ‖nlsBrightSoliton a v x t‖ ^ 2 = a ^ 2 * S ^ 2 := by
      rw [nlsBrightSoliton_apply, div_eq_mul_inv]
      change ‖((a * S : ℝ) : ℂ) * E‖ ^ 2 = a ^ 2 * S ^ 2
      rw [norm_mul, hnormE, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hT2 : T ^ 2 = 1 - S ^ 2 := by
      have hsq := Real.one_sub_tanh_sq θ; rw [one_div, ← inv_pow] at hsq
      dsimp only [T, S]; linarith
    refine ⟨hdt.differentiableAt, ?_⟩
    rw [nlsResidual_apply, hdt.deriv, hid2, hnorm_u, nlsBrightSoliton_apply, div_eq_mul_inv]
    exact nls_residual_alg a v S T E hT2

/-- Every bright soliton `nlsBrightSoliton a v` solves `IsCanonicalNLSSolution`. -/
theorem isCanonicalNLSSolution_nlsBrightSoliton (a v : ℝ) :
    IsCanonicalNLSSolution (nlsBrightSoliton a v) :=
  isCanonicalNLSSolutionOn_nlsBrightSoliton a v (Set.Icc (-5) 5) (Set.Icc 0 (Real.pi / 2))

/-- Locality witness: truncating `nlsBrightSoliton 1 1` to `x < 10` (discontinuous outside
`[-5, 5]`) still solves `IsCanonicalNLSSolution`. -/
theorem isCanonicalNLSSolution_cutoff_brightSoliton :
    IsCanonicalNLSSolution (fun x t ↦ if x < 10 then nlsBrightSoliton 1 1 x t else 0) :=
  (isCanonicalNLSSolution_nlsBrightSoliton 1 1).congr_open (U := Set.Iio 10) (V := Set.univ)
    isOpen_Iio isOpen_univ (fun _ hx ↦ lt_of_le_of_lt hx.2 (by norm_num)) (Set.subset_univ _)
    fun _ hx _ _ ↦ ite_eq_left hx

/-- Nontriviality witness for `nlsBrightSoliton 1 1` on `[-5, 5] × [0, π / 2]`. -/
theorem nlsBrightSoliton_nontrivial :
    nlsBrightSoliton 1 1 0 0 ≠ 0 ∧ nlsBrightSoliton 1 1 0 0 ≠ nlsBrightSoliton 1 1 1 0 := by
  have h0 : nlsBrightSoliton 1 1 0 0 = 1 := by rw [nlsBrightSoliton_apply]; simp
  refine ⟨by rw [h0]; exact one_ne_zero, fun heq ↦ ?_⟩
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) heq
  rw [h0, nlsBrightSoliton_apply, norm_one, norm_mul, mul_comm Complex.I _,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hnorm
  simp only [mul_zero, sub_zero, mul_one, one_div, abs_inv] at hnorm
  rw [abs_of_pos (Real.cosh_pos 1)] at hnorm
  have hinv : (Real.cosh 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr one_ne_zero)
  linarith

/-- Negative non-solution witness for NLS: the constant function `1` fails
`IsCanonicalNLSSolution`. -/
theorem not_isCanonicalNLSSolution_const_one : ¬ IsCanonicalNLSSolution (fun _ _ ↦ 1) := by
  intro h
  have hres := ((isCanonicalNLSSolution_iff.mp h).2 0 (by norm_num) 0 ⟨le_rfl, by positivity⟩).2
  have hdt : deriv (fun _ : ℝ ↦ (1 : ℂ)) 0 = 0 := deriv_const 0 1
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℂ)) 0 = 0 := by
    rw [iteratedDeriv_succ']; simp
  rw [nlsResidual_apply, hdt, hd2] at hres
  norm_num at hres

end NLSPDE

/-! ### 8. Dynamical-System Form Instantiations (`method.tex` eq. `eq:dynamical_system`) -/

section DynamicalSystemBridges

/-- Classical solutions of the canonical Burgers PDE satisfy `SatisfiesDynamicalForm` on
`canonicalSpatialDomain .burgers × canonicalTimeDomain .burgers` with candidate features
`[u, u_x, u_{xx}]` and coefficients `[0, -1, burgersNu]`. -/
theorem isCanonicalBurgersSolution_satisfiesDynamicalForm {u : ℝ → ℝ → ℝ}
    (hu : IsCanonicalBurgersSolution u) :
    SatisfiesDynamicalForm u
      (fun v : Fin 3 → ℝ ↦ burgersNu * v 2 - v 0 * v 1)
      (fun f x t ↦ ![f x t, deriv (fun y ↦ f y t) x, iteratedDeriv 2 (fun y ↦ f y t) x])
      (canonicalSpatialDomain .burgers) (canonicalTimeDomain .burgers) := by
  intro x hx t ht
  rw [canonicalSpatialDomain_burgers] at hx
  rw [canonicalTimeDomain_burgers] at ht
  have hu' : TauCeti.PDE.IsClassicalViscousBurgersOn burgersNu u (Set.Icc (-1) 1) (Set.Icc 0 1) :=
    isCanonicalBurgersSolution_iff.mp hu
  obtain ⟨_, _, hdt, _⟩ := hu'.2 x hx t ht
  refine ⟨hdt, ?_⟩
  rw [hu'.deriv_time_eq_spatialOp hx ht, TauCeti.PDE.viscousBurgersSpatialOp_apply]
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Classical solutions of the canonical KdV PDE satisfy `SatisfiesDynamicalForm` on
`canonicalSpatialDomain .kdv × canonicalTimeDomain .kdv` with candidate features
`[u, u_x, u_{xxx}]` and coefficients `[-6, -1]`. -/
theorem isCanonicalKdVSolution_satisfiesDynamicalForm {u : ℝ → ℝ → ℝ}
    (hu : IsCanonicalKdVSolution u) :
    SatisfiesDynamicalForm u
      (fun v : Fin 3 → ℝ ↦ -6 * v 0 * v 1 - v 2)
      (fun f x t ↦ ![f x t, deriv (fun y ↦ f y t) x, iteratedDeriv 3 (fun y ↦ f y t) x])
      (canonicalSpatialDomain .kdv) (canonicalTimeDomain .kdv) := by
  intro x hx t ht
  rw [canonicalSpatialDomain_kdv] at hx
  rw [canonicalTimeDomain_kdv] at ht
  obtain ⟨hdt, hres⟩ := (isCanonicalKdVSolution_iff.mp hu).2 x hx t ht
  rw [kdvResidual_apply] at hres
  refine ⟨hdt, ?_⟩
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-- Classical solutions of the canonical Kuramoto–Sivashinsky PDE satisfy `SatisfiesDynamicalForm`
on `canonicalSpatialDomain .ks × canonicalTimeDomain .ks` with candidate features
`[u, u_x, u_{xx}, u_{xxxx}]` and coefficients `[-1, -1, -1]`. -/
theorem isCanonicalKSSolution_satisfiesDynamicalForm {u : ℝ → ℝ → ℝ}
    (hu : IsCanonicalKSSolution u) :
    SatisfiesDynamicalForm u
      (fun v : Fin 4 → ℝ ↦ -v 0 * v 1 - v 2 - v 3)
      (fun f x t ↦ ![f x t, deriv (fun y ↦ f y t) x, iteratedDeriv 2 (fun y ↦ f y t) x,
        iteratedDeriv 4 (fun y ↦ f y t) x])
      (canonicalSpatialDomain .ks) (canonicalTimeDomain .ks) := by
  intro x hx t ht
  rw [canonicalSpatialDomain_ks] at hx
  rw [canonicalTimeDomain_ks] at ht
  obtain ⟨hdt, hres⟩ := (isCanonicalKSSolution_iff.mp hu).2 x hx t ht
  rw [ksResidual_apply] at hres
  refine ⟨hdt, ?_⟩
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-- Classical solutions of the canonical QHO PDE satisfy `SatisfiesComplexDynamicalForm` on
`canonicalSpatialDomain .qho × canonicalTimeDomain .qho` with candidate features
`[u, u_{xx}, x^2 u]` and coefficients `[i / 2, -i / 2]`. -/
theorem isCanonicalQHOSolution_satisfiesComplexDynamicalForm {u : ℝ → ℝ → ℂ}
    (hu : IsCanonicalQHOSolution u) :
    SatisfiesComplexDynamicalForm u
      (fun v : Fin 3 → ℂ ↦ (Complex.I / 2) * v 1 - (Complex.I / 2) * v 2)
      (fun f x t ↦ ![f x t, iteratedDeriv 2 (fun y ↦ f y t) x, ((x ^ 2 : ℝ) : ℂ) * f x t])
      (canonicalSpatialDomain .qho) (canonicalTimeDomain .qho) := by
  intro x hx t ht
  rw [canonicalSpatialDomain_qho] at hx
  rw [canonicalTimeDomain_qho] at ht
  obtain ⟨hdt, hres⟩ := (isCanonicalQHOSolution_iff.mp hu).2 x hx t ht
  rw [qhoResidual_apply] at hres
  refine ⟨hdt, ?_⟩
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast at hres ⊢
  linear_combination -Complex.I * hres + (deriv (fun s ↦ u x s) t) * Complex.I_mul_I

/-- Classical solutions of the canonical cubic focusing NLS PDE satisfy
`SatisfiesComplexDynamicalForm` on `canonicalSpatialDomain .nls × canonicalTimeDomain .nls` with
candidate features `[u, u_{xx}, ‖u‖^2]` and coefficients `[i / 2, i]`. -/
theorem isCanonicalNLSSolution_satisfiesComplexDynamicalForm {u : ℝ → ℝ → ℂ}
    (hu : IsCanonicalNLSSolution u) :
    SatisfiesComplexDynamicalForm u
      (fun v : Fin 3 → ℂ ↦ (Complex.I / 2) * v 1 + Complex.I * (v 0 * v 2))
      (fun f x t ↦ ![f x t, iteratedDeriv 2 (fun y ↦ f y t) x, ((‖f x t‖ ^ 2 : ℝ) : ℂ)])
      (canonicalSpatialDomain .nls) (canonicalTimeDomain .nls) := by
  intro x hx t ht
  rw [canonicalSpatialDomain_nls] at hx
  rw [canonicalTimeDomain_nls] at ht
  obtain ⟨hdt, hres⟩ := (isCanonicalNLSSolution_iff.mp hu).2 x hx t ht
  rw [nlsResidual_apply] at hres
  refine ⟨hdt, ?_⟩
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination -Complex.I * hres + (deriv (fun s ↦ u x s) t) * Complex.I_mul_I

end DynamicalSystemBridges

end Papers.arxiv_2206_12901

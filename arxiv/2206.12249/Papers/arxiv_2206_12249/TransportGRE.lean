module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bernard, "Loskot-Rudnicki's
   inequality and General Relative Entropy inequality for Cauchy problems preserving
   positivity", arXiv:2206.12249 (v1), https://arxiv.org/abs/2206.12249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12249.CsiszarEntropy
public import Papers.arxiv_2206_12249.TransportEvolution

/-!
# General Relative Entropy for Absorbing-Boundary Neutron Transport (Section 3.2, Proposition 3.1)

This module formalizes Section 3.2 Proposition 3.1 (`GREArXiv.tex:254-269`) in Lean with standard
axioms for Étienne Bernard, *"Loskot-Rudnicki's inequality and General Relative Entropy inequality
for Cauchy problems preserving positivity"*, `arXiv:2206.12249v1`:

- `transport_perspectivePhi_integrable_and_shifted_le` &
  `transport_perspectivePhi_integrable_and_shifted_le_lp_initial`: proves that for any convex
  function $H : [0, \infty) \to \overline{\mathbb{R}}$ bounded below by $-C$ and initial
  densities $f_0, g_0 \ge 0$ (in $L^1(\Omega \times V)$ or $L^p(\Omega \times V)$ on finite-measure
  phase spaces) with $g_0 H(f_0/g_0) \in L^1(\Omega \times V)$, the evolved perspective
  $(T_t g_0)\,H(T_t f_0 / T_t g_0)$ is finite almost everywhere, belongs to $L^1(\Omega \times V)$
  for every $t \ge 0$, and satisfies the shifted relative entropy bound
  $\iint_{\Omega \times V} (C\,T_t g_0 + (T_t g_0)\,H(T_t f_0 / T_t g_0)) \le
  \iint_{\Omega \times V} (C\,g_0 + g_0\,H(f_0 / g_0))$ (`GREArXiv.tex:254-265`).
- `transport_relativeEntropy_antitoneOn`, `transport_relativeEntropyReal_antitoneOn`, &
  `transport_relativeEntropy_lp_initial`: proves the repaired Proposition 3.1
  (`GREArXiv.tex:267-269`), namely that when $0 \le H$ on $[0, \infty)$, the unshifted relative
  entropy $t \mapsto \mathcal{H}_H(T_t f_0 \mid T_t g_0)$ is antitone on $[0, \infty)$, including
  for real convex $H : \mathbb{R} \to \mathbb{R}$ and $L^p(\Omega \times V)$ initial densities.
- `transport_mul_entropy_integrable_and_shifted_le`, `transport_mul_entropy_antitoneOn`,
  `transport_mul_entropy_integrable_and_shifted_le_of_isMildSolution`, &
  `transport_mul_entropy_antitoneOn_of_isMildSolution`: proves the literal quotient form
  $t \mapsto \iint_{\Omega \times V} g(t)\,H(f(t) / g(t))$ for both semigroup orbits
  $(T_t f_0, T_t g_0)$ and mild solutions $(f, g)$ of the neutron transport Cauchy problem under
  strict positivity $g(t) > 0$ a.e. (`GREArXiv.tex:254-269`).

Concrete 3D bounded-domain witnesses and the counterexample to unshifted monotonicity for
negative-valued convex functions (documented in `Papers/arxiv_2206_12249/README.md` under
`## Formalization Notes`) are provided in
`Papers/arxiv_2206_12249/TransportCounterexample.lean`.
-/

public section

namespace Papers.arxiv_2206_12249

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

section TransportProposition31

/-- **Proposition 3.1 (Integrability and shifted relative entropy inequality,
`GREArXiv.tex:254-265`)**:
for an extended-real convex function `η : ℝ → EReal` bounded below by `-C` on `[0, ∞)`
(`∀ s ≥ 0, 0 ≤ η s + C`), if initial densities `f₀, g₀ : TransportL1 Ω V` satisfy `0 ≤ f₀`,
`0 ≤ g₀`, and `perspectivePhiEReal η f₀ g₀` coincides a.e. with an integrable
`h₀ : TransportL1 Ω V`, then for every `t ≥ 0` the evolved perspective `(T_t g₀) η(T_t f₀ / T_t g₀)`
is finite a.e. (`≠ ⊥` and `≠ ⊤`) and Bochner integrable on `Ω × V` with
$$\iint_{\Omega \times V} \bigl(C (T_t g_0) + \phi(T_t f_0, T_t g_0)\bigr)
  \le \iint_{\Omega \times V} \bigl(C g_0 + \phi(f_0, g_0)\bigr).$$ -/
theorem transport_perspectivePhi_integrable_and_shifted_le {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    (hK_mass : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
      ∫ v, K g v ∂volume.restrict V ≤ ∫ v, g v ∂volume.restrict V)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η) {C : ℝ}
    (hC : ∀ s : ℝ, 0 ≤ s → (0 : EReal) ≤ η s + (C : EReal))
    {f₀ g₀ h₀ : TransportL1 Ω V} (hf₀ : 0 ≤ f₀) (hg₀ : 0 ≤ g₀)
    (hh₀ : aePerspectivePhiEReal (phaseMeasure Ω V) η hη
        (KoetheFunctionSpace.toAEEqFun (μ := phaseMeasure Ω V) f₀)
        (KoetheFunctionSpace.toAEEqFun (μ := phaseMeasure Ω V) g₀) ≤
      toERealAEEqFun (phaseMeasure Ω V) h₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let T := neutronTransportSemigroup Ω V hΩ K σ
    let μ := phaseMeasure Ω V
    Integrable (fun p ↦ (perspectivePhiEReal η (T.realOperator t f₀ p)
      (T.realOperator t g₀ p)).toReal) μ ∧
      ∫ p, (C * T.realOperator t g₀ p +
        (perspectivePhiEReal η (T.realOperator t f₀ p)
          (T.realOperator t g₀ p)).toReal) ∂μ ≤
      ∫ p, (C * g₀ p + h₀ p) ∂μ ∧
      ∀ᵐ p ∂μ, perspectivePhiEReal η (T.realOperator t f₀ p) (T.realOperator t g₀ p) ≠ ⊥ ∧
        perspectivePhiEReal η (T.realOperator t f₀ p) (T.realOperator t g₀ p) ≠ ⊤ := by
  intro T μ
  have hsf_Ω : SigmaFinite (volume.restrict Ω) := inferInstance
  have hsf_V : SigmaFinite (volume.restrict V) := inferInstance
  have _ : SigmaFinite μ := by
    change SigmaFinite (phaseMeasure Ω V)
    rw [phaseMeasure_def]
    exact Measure.prod.instSigmaFinite
  have hT_pos : ∀ x : TransportL1 Ω V, 0 ≤ x → 0 ≤ T.realOperator t x := fun x hx ↦
    neutronTransportSemigroup_nonneg Ω V hΩ K hK_pos hσ ht hx
  have hT_mass : ∀ x : TransportL1 Ω V, 0 ≤ x →
      ∫ p, T.realOperator t x p ∂μ ≤ ∫ p, x p ∂μ := fun x hx ↦
    integral_neutronTransportSemigroup_le Ω V hΩ K hK_pos hK_mass hσ ht hx
  obtain ⟨hint_phi, hle_h₀, hfin⟩ :=
    integrable_perspectivePhi_of_bddBelow_of_le_lp μ μ hT_pos hη hC hf₀ hg₀ hh₀
  have hint_Tg : Integrable (fun p ↦ T.realOperator t g₀ p) μ :=
    memLp_one_iff_integrable.mp (Lp.memLp (T.realOperator t g₀))
  have hCg_nn : 0 ≤ C • g₀ + h₀ := by
    rw [← toERealAEEqFun_nonneg (μ := μ)]
    have h0_le : (0 : PhaseSpace d →ₘ[μ] EReal) ≤ toERealAEEqFun μ (C • g₀ + h₀) := by
      rw [← AEEqFun.coeFn_le]
      have hab : ∀ s : ℝ, 0 ≤ s → ((0 * s + (-C) : ℝ) : EReal) ≤ η s := fun s hs ↦ by
        cases hηs : η s with
        | bot => exact absurd hηs (hη.ne_bot hs)
        | top => exact le_top
        | coe r =>
          have h1 := hC s hs
          rw [hηs, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
          rw [zero_mul, zero_add, EReal.coe_le_coe_iff]
          linarith
      filter_upwards [AEEqFun.coeFn_le.mpr hh₀, coeFn_toERealAEEqFun μ (C • g₀ + h₀),
        coeFn_toERealAEEqFun μ h₀,
        coeFn_aePerspectivePhiEReal_of_nonneg μ η hη
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hf₀)
          ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hg₀),
        ae_nonneg_toAEEqFun μ hf₀, ae_nonneg_toAEEqFun μ hg₀,
        (Lp.coeFn_add (C • g₀) h₀), (Lp.coeFn_smul C g₀),
        (AEEqFun.coeFn_zero : ((0 : PhaseSpace d →ₘ[μ] EReal) : PhaseSpace d → EReal) =ᵐ[μ] 0)]
        with p hle hCgh hh₀p hphi hfp hgp hadd hsmul h0e
      rw [h0e, Pi.zero_apply, hCgh]
      have hCgh_eq : (KoetheFunctionSpace.toAEEqFun (μ := μ) (C • g₀ + h₀) p : ℝ) =
          C * g₀ p + h₀ p := by
        change (C • g₀ + h₀ : TransportL1 Ω V) p = C * g₀ p + h₀ p
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      rw [hCgh_eq]
      rw [hphi, hh₀p] at hle
      have haff := affine_le_perspectivePhiEReal hη hab hfp hgp
      rw [zero_mul, zero_add, neg_mul] at haff
      have hle_sum : ((-(C * g₀ p) : ℝ) : EReal) ≤ ((h₀ p : ℝ) : EReal) := haff.trans hle
      rw [EReal.coe_le_coe_iff] at hle_sum
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith
    exact h0_le
  have hadd_le : ∫ p, (C * T.realOperator t g₀ p +
        (perspectivePhiEReal η (T.realOperator t f₀ p)
          (T.realOperator t g₀ p)).toReal) ∂μ ≤
      ∫ p, (T.realOperator t (C • g₀ + h₀)) p ∂μ := by
    rw [integral_add (hint_Tg.const_mul C) hint_phi, integral_const_mul]
    calc C * ∫ p, T.realOperator t g₀ p ∂μ +
          ∫ p, (perspectivePhiEReal η (T.realOperator t f₀ p)
            (T.realOperator t g₀ p)).toReal ∂μ
        ≤ C * ∫ p, T.realOperator t g₀ p ∂μ + ∫ p, T.realOperator t h₀ p ∂μ := by
          gcongr
      _ = ∫ p, (C • T.realOperator t g₀ + T.realOperator t h₀) p ∂μ := by
          rw [← integral_const_mul C, ← integral_add (hint_Tg.const_mul C)
            (memLp_one_iff_integrable.mp (Lp.memLp (T.realOperator t h₀)))]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (C • T.realOperator t g₀) (T.realOperator t h₀),
            Lp.coeFn_smul C (T.realOperator t g₀)] with p hadd hsmul
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      _ = ∫ p, (T.realOperator t (C • g₀ + h₀)) p ∂μ := by
          rw [map_add, map_smul]
  have hmass_total := hT_mass (C • g₀ + h₀) hCg_nn
  have hrhs : ∫ p, (C • g₀ + h₀) p ∂μ = ∫ p, (C * g₀ p + h₀ p) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (C • g₀) h₀, Lp.coeFn_smul C g₀] with p hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  exact ⟨hint_phi, hadd_le.trans (hmass_total.trans_eq hrhs), hfin⟩

/-- **Repaired Proposition 3.1 (`GREArXiv.tex:267-269`)**: for any nonnegative convex function
`η : ℝ → EReal` on `[0, ∞)` (`∀ s ≥ 0, 0 ≤ η s`) and nonnegative initial densities
`f₀, g₀ : TransportL1 Ω V`, the relative entropy
`t ↦ relativeEntropy (phaseMeasure Ω V) η hη (T.realOperator t f₀) (T.realOperator t g₀)`
is antitone on `Set.Ici (0 : ℝ)`. -/
theorem transport_relativeEntropy_antitoneOn {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    (hK_mass : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
      ∫ v, K g v ∂volume.restrict V ≤ ∫ v, g v ∂volume.restrict V)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    (hη_nonneg : ∀ s : ℝ, 0 ≤ s → (0 : EReal) ≤ η s)
    {f₀ g₀ : TransportL1 Ω V} (hf₀ : 0 ≤ f₀) (hg₀ : 0 ≤ g₀) :
    let T := neutronTransportSemigroup Ω V hΩ K σ
    let μ := phaseMeasure Ω V
    AntitoneOn
      (fun t : ℝ ↦ relativeEntropy μ η hη (T.realOperator t f₀) (T.realOperator t g₀))
      (Set.Ici 0) := by
  intro T μ s hs t ht hst
  have hs0 : (0 : ℝ) ≤ s := hs
  have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst
  have _ : SigmaFinite μ := by
    change SigmaFinite (phaseMeasure Ω V)
    rw [phaseMeasure_def]
    exact Measure.prod.instSigmaFinite
  have hT_sub_pos : ∀ x : TransportL1 Ω V, 0 ≤ x → 0 ≤ T.realOperator (t - s) x := fun x hx ↦
    neutronTransportSemigroup_nonneg Ω V hΩ K hK_pos hσ hts0 hx
  have hT_sub_mass : ∀ x : TransportL1 Ω V, 0 ≤ x →
      ∫ p, T.realOperator (t - s) x p ∂μ ≤ ∫ p, x p ∂μ := fun x hx ↦
    integral_neutronTransportSemigroup_le Ω V hΩ K hK_pos hK_mass hσ hts0 hx
  have hfs_nn : 0 ≤ T.realOperator s f₀ :=
    neutronTransportSemigroup_nonneg Ω V hΩ K hK_pos hσ hs0 hf₀
  have hgs_nn : 0 ≤ T.realOperator s g₀ :=
    neutronTransportSemigroup_nonneg Ω V hΩ K hK_pos hσ hs0 hg₀
  have hstep := antitone_relativeEntropy_iterate_of_subStochastic μ
    (U := T.realOperator (t - s)) hT_sub_pos hT_sub_mass hη hη_nonneg hfs_nn hgs_nn (Nat.zero_le 1)
  have hcomp_f : T.realOperator (t - s) (T.realOperator s f₀) = T.realOperator t f₀ := by
    have hadd := T.realOperator_add (t - s) s hts0 hs0
    have heq : (t - s) + s = t := sub_add_cancel t s
    rw [heq] at hadd
    simpa [ContinuousLinearMap.mul_def] using congrFun (congrArg DFunLike.coe hadd.symm) f₀
  have hcomp_g : T.realOperator (t - s) (T.realOperator s g₀) = T.realOperator t g₀ := by
    have hadd := T.realOperator_add (t - s) s hts0 hs0
    have heq : (t - s) + s = t := sub_add_cancel t s
    rw [heq] at hadd
    simpa [ContinuousLinearMap.mul_def] using congrFun (congrArg DFunLike.coe hadd.symm) g₀
  simpa [pow_zero, pow_one, hcomp_f, hcomp_g] using hstep

/-- **$L^p$ initial-data specialization (`GREArXiv.tex:254-269`)**: when the phase space has finite
Lebesgue measure (`[IsFiniteMeasure (phaseMeasure Ω V)]`, e.g. bounded `Ω` and `V`), initial data
`f₀, g₀ ∈ L^p(Ω × V)` (`1 ≤ p`) embed canonically into `TransportL1 Ω V`, so the relative entropy
is antitone on `[0, ∞)` for nonnegative `η`. -/
theorem transport_relativeEntropy_lp_initial {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    [IsFiniteMeasure (phaseMeasure Ω V)]
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    (hK_mass : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
      ∫ v, K g v ∂volume.restrict V ≤ ∫ v, g v ∂volume.restrict V)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f₀ g₀ : Lp ℝ p (phaseMeasure Ω V)} (hf₀ : 0 ≤ f₀) (hg₀ : 0 ≤ g₀)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    (hη_nonneg : ∀ s : ℝ, 0 ≤ s → (0 : EReal) ≤ η s) :
    let μ := phaseMeasure Ω V
    let f₀L1 : TransportL1 Ω V := ((Lp.memLp f₀).mono_exponent hp).toLp (f₀ : PhaseSpace d → ℝ)
    let g₀L1 : TransportL1 Ω V := ((Lp.memLp g₀).mono_exponent hp).toLp (g₀ : PhaseSpace d → ℝ)
    let T := neutronTransportSemigroup Ω V hΩ K σ
    AntitoneOn
      (fun t : ℝ ↦ relativeEntropy μ η hη (T.realOperator t f₀L1) (T.realOperator t g₀L1))
      (Set.Ici 0) := by
  intro μ f₀L1 g₀L1 T
  have hf_nn : 0 ≤ f₀L1 := by
    rw [← Lp.coeFn_le]
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f₀).mono_exponent hp),
      (Lp.coeFn_le 0 f₀).mpr hf₀, Lp.coeFn_zero ℝ 1 μ, Lp.coeFn_zero ℝ p μ] with
      q hq hf0p h01 h0p
    rw [h01, Pi.zero_apply, hq]
    rwa [h0p, Pi.zero_apply] at hf0p
  have hg_nn : 0 ≤ g₀L1 := by
    rw [← Lp.coeFn_le]
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp g₀).mono_exponent hp),
      (Lp.coeFn_le 0 g₀).mpr hg₀, Lp.coeFn_zero ℝ 1 μ, Lp.coeFn_zero ℝ p μ] with
      q hq hg0p h01 h0p
    rw [h01, Pi.zero_apply, hq]
    rwa [h0p, Pi.zero_apply] at hg0p
  exact transport_relativeEntropy_antitoneOn Ω V hΩ K hK_pos hK_mass hσ hη hη_nonneg hf_nn hg_nn

/-- **Real-valued convex Proposition 3.1 (`GREArXiv.tex:267-269`)**: for any real-valued convex
function `H : ℝ → ℝ` on `Set.Ici 0` with `∀ s ≥ 0, 0 ≤ H s` and nonnegative initial densities
`f₀, g₀ : TransportL1 Ω V`, `t ↦ relativeEntropyReal (phaseMeasure Ω V) H hH (T.realOperator t f₀)
(T.realOperator t g₀)` is antitone on `Set.Ici (0 : ℝ)`. -/
theorem transport_relativeEntropyReal_antitoneOn {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    (hK_mass : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
      ∫ v, K g v ∂volume.restrict V ≤ ∫ v, g v ∂volume.restrict V)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H)
    (hH_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ H s)
    {f₀ g₀ : TransportL1 Ω V} (hf₀ : 0 ≤ f₀) (hg₀ : 0 ≤ g₀) :
    let T := neutronTransportSemigroup Ω V hΩ K σ
    let μ := phaseMeasure Ω V
    AntitoneOn
      (fun t : ℝ ↦ relativeEntropyReal μ H hH (T.realOperator t f₀) (T.realOperator t g₀))
      (Set.Ici 0) := by
  intro T μ
  exact transport_relativeEntropy_antitoneOn Ω V hΩ K hK_pos hK_mass hσ
    (ConvexOn.isConvexERealOnIciZero hH)
    (fun s hs ↦ EReal.coe_nonneg.mpr (hH_nonneg s hs)) hf₀ hg₀

/-- **$L^p$ initial-data shifted GRE inequality (`GREArXiv.tex:254-265`)**: on a finite-measure
phase space (`[IsFiniteMeasure (phaseMeasure Ω V)]`), initial densities `f₀, g₀ ∈ L^p(Ω × V)`
(`1 ≤ p`) embed canonically into `TransportL1 Ω V`, and if `aePerspectivePhiEReal` of their `L^1`
embeddings is dominated by `h₀ : TransportL1 Ω V`, then the evolved perspective is finite a.e.
(`≠ ⊥` and `≠ ⊤`), Bochner integrable, and satisfies the shifted relative entropy inequality for
every `t ≥ 0`. -/
theorem transport_perspectivePhi_integrable_and_shifted_le_lp_initial {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    [IsFiniteMeasure (phaseMeasure Ω V)]
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    (hK_mass : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
      ∫ v, K g v ∂volume.restrict V ≤ ∫ v, g v ∂volume.restrict V)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η) {C : ℝ}
    (hC : ∀ s : ℝ, 0 ≤ s → (0 : EReal) ≤ η s + (C : EReal))
    {f₀ g₀ : Lp ℝ p (phaseMeasure Ω V)} (hf₀ : 0 ≤ f₀) (hg₀ : 0 ≤ g₀)
    {h₀ : TransportL1 Ω V}
    (hh₀ : aePerspectivePhiEReal (phaseMeasure Ω V) η hη
        (KoetheFunctionSpace.toAEEqFun (μ := phaseMeasure Ω V)
          (((Lp.memLp f₀).mono_exponent hp).toLp (f₀ : PhaseSpace d → ℝ)))
        (KoetheFunctionSpace.toAEEqFun (μ := phaseMeasure Ω V)
          (((Lp.memLp g₀).mono_exponent hp).toLp (g₀ : PhaseSpace d → ℝ))) ≤
      toERealAEEqFun (phaseMeasure Ω V) h₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := phaseMeasure Ω V
    let f₀L1 : TransportL1 Ω V := ((Lp.memLp f₀).mono_exponent hp).toLp (f₀ : PhaseSpace d → ℝ)
    let g₀L1 : TransportL1 Ω V := ((Lp.memLp g₀).mono_exponent hp).toLp (g₀ : PhaseSpace d → ℝ)
    let T := neutronTransportSemigroup Ω V hΩ K σ
    Integrable (fun q ↦ (perspectivePhiEReal η (T.realOperator t f₀L1 q)
      (T.realOperator t g₀L1 q)).toReal) μ ∧
      ∫ q, (C * T.realOperator t g₀L1 q +
        (perspectivePhiEReal η (T.realOperator t f₀L1 q)
          (T.realOperator t g₀L1 q)).toReal) ∂μ ≤
      ∫ q, (C * g₀L1 q + h₀ q) ∂μ ∧
      ∀ᵐ q ∂μ, perspectivePhiEReal η (T.realOperator t f₀L1 q) (T.realOperator t g₀L1 q) ≠ ⊥ ∧
        perspectivePhiEReal η (T.realOperator t f₀L1 q) (T.realOperator t g₀L1 q) ≠ ⊤ := by
  intro μ f₀L1 g₀L1 T
  have hf_nn : 0 ≤ f₀L1 := by
    rw [← Lp.coeFn_le]
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f₀).mono_exponent hp),
      (Lp.coeFn_le 0 f₀).mpr hf₀, Lp.coeFn_zero ℝ 1 μ, Lp.coeFn_zero ℝ p μ] with
      q hq hf0p h01 h0p
    rw [h01, Pi.zero_apply, hq]
    rwa [h0p, Pi.zero_apply] at hf0p
  have hg_nn : 0 ≤ g₀L1 := by
    rw [← Lp.coeFn_le]
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp g₀).mono_exponent hp),
      (Lp.coeFn_le 0 g₀).mpr hg₀, Lp.coeFn_zero ℝ 1 μ, Lp.coeFn_zero ℝ p μ] with
      q hq hg0p h01 h0p
    rw [h01, Pi.zero_apply, hq]
    rwa [h0p, Pi.zero_apply] at hg0p
  exact transport_perspectivePhi_integrable_and_shifted_le Ω V hΩ K hK_pos hK_mass hσ hη hC
    hf_nn hg_nn hh₀ ht

/-- **Literal quotient integrability and shifted GRE inequality (`GREArXiv.tex:254-265`)**:
for a real convex function `H : ℝ → ℝ` on `Set.Ici 0` bounded below by `-C`
(`∀ s ≥ 0, 0 ≤ H s + C`), if `0 ≤ f₀`, `g₀ > 0` a.e., `T_t g₀ > 0` a.e. for all `t ≥ 0`, and
`p ↦ g₀ p * H (f₀ p / g₀ p)` is Bochner integrable, then for every `t ≥ 0` the evolved integrand
`p ↦ T_t g₀ p * H (T_t f₀ p / T_t g₀ p)` is Bochner integrable and satisfies the shifted bound
`∫ p, (C * T_t g₀ p + T_t g₀ p * H (T_t f₀ p / T_t g₀ p)) ∂μ ≤
  ∫ p, (C * g₀ p + g₀ p * H (f₀ p / g₀ p)) ∂μ`. -/
theorem transport_mul_entropy_integrable_and_shifted_le {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    (hK_mass : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
      ∫ v, K g v ∂volume.restrict V ≤ ∫ v, g v ∂volume.restrict V)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H) {C : ℝ}
    (hC : ∀ s : ℝ, 0 ≤ s → 0 ≤ H s + C)
    {f₀ g₀ : TransportL1 Ω V} (hf₀ : 0 ≤ f₀)
    (hg₀_pos : ∀ᵐ p ∂phaseMeasure Ω V, 0 < g₀ p)
    (hTg_pos : ∀ t : ℝ, 0 ≤ t →
      ∀ᵐ p ∂phaseMeasure Ω V, 0 < (neutronTransportSemigroup Ω V hΩ K σ).realOperator t g₀ p)
    (hint₀ : Integrable (fun p ↦ g₀ p * H (f₀ p / g₀ p)) (phaseMeasure Ω V))
    {t : ℝ} (ht : 0 ≤ t) :
    let T := neutronTransportSemigroup Ω V hΩ K σ
    let μ := phaseMeasure Ω V
    Integrable
      (fun p ↦ T.realOperator t g₀ p * H (T.realOperator t f₀ p / T.realOperator t g₀ p)) μ ∧
      ∫ p, (C * T.realOperator t g₀ p +
        T.realOperator t g₀ p * H (T.realOperator t f₀ p / T.realOperator t g₀ p)) ∂μ ≤
      ∫ p, (C * g₀ p + g₀ p * H (f₀ p / g₀ p)) ∂μ := by
  intro T μ
  let η : ℝ → EReal := fun s ↦ (H s : EReal)
  have hη : IsConvexERealOnIciZero η := ConvexOn.isConvexERealOnIciZero hH
  have hC_ereal : ∀ s : ℝ, 0 ≤ s → (0 : EReal) ≤ η s + (C : EReal) := fun s hs ↦ by
    dsimp only [η]
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact hC s hs
  have hg₀ : 0 ≤ g₀ := by
    rw [← Lp.coeFn_le]
    filter_upwards [hg₀_pos, Lp.coeFn_zero ℝ 1 μ] with p hp h0
    rw [h0, Pi.zero_apply]
    exact hp.le
  let h₀ : TransportL1 Ω V :=
    (memLp_one_iff_integrable.mpr hint₀).toLp (fun p ↦ g₀ p * H (f₀ p / g₀ p))
  have hh₀_ae : (h₀ : PhaseSpace d → ℝ) =ᵐ[μ] fun p ↦ g₀ p * H (f₀ p / g₀ p) :=
    (memLp_one_iff_integrable.mpr hint₀).coeFn_toLp
  have hh₀ : aePerspectivePhiEReal μ η hη
      (KoetheFunctionSpace.toAEEqFun (μ := μ) f₀)
      (KoetheFunctionSpace.toAEEqFun (μ := μ) g₀) ≤
      toERealAEEqFun μ h₀ := by
    rw [← AEEqFun.coeFn_le]
    have hphi_eq : (aePerspectivePhiEReal μ η hη
        (KoetheFunctionSpace.toAEEqFun (μ := μ) f₀)
        (KoetheFunctionSpace.toAEEqFun (μ := μ) g₀) : PhaseSpace d → EReal) =ᵐ[μ]
        fun p ↦ ((g₀ p * H (f₀ p / g₀ p) : ℝ) : EReal) :=
      coeFn_aePerspectivePhi_eq_mul_div μ H hH
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hf₀) hg₀_pos
    filter_upwards [hphi_eq, coeFn_toERealAEEqFun μ h₀, hh₀_ae] with p hp hh₀p h0val
    rw [hp, hh₀p]
    change ((g₀ p * H (f₀ p / g₀ p) : ℝ) : EReal) ≤ (((h₀ : PhaseSpace d → ℝ) p : ℝ) : EReal)
    rw [h0val]
  obtain ⟨hint_phi, hle_phi, _⟩ :=
    transport_perspectivePhi_integrable_and_shifted_le Ω V hΩ K hK_pos hK_mass hσ hη hC_ereal
      hf₀ hg₀ hh₀ ht
  have hf_t_nn : 0 ≤ T.realOperator t f₀ :=
    neutronTransportSemigroup_nonneg Ω V hΩ K hK_pos hσ ht hf₀
  have hg_t_nn : 0 ≤ T.realOperator t g₀ :=
    neutronTransportSemigroup_nonneg Ω V hΩ K hK_pos hσ ht hg₀
  have hae_t :
      (fun p ↦ (perspectivePhiEReal η (T.realOperator t f₀ p) (T.realOperator t g₀ p)).toReal) =ᵐ[μ]
      fun p ↦ T.realOperator t g₀ p * H (T.realOperator t f₀ p / T.realOperator t g₀ p) := by
    filter_upwards [coeFn_aePerspectivePhi_of_nonneg μ H hH
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hf_t_nn)
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hg_t_nn),
      toReal_coeFn_aePerspectivePhi_eq_mul_div μ H hH
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hf_t_nn) (hTg_pos t ht)] with
      p hphi1 hphi2
    have h1 : ((aePerspectivePhi μ H hH
        (KoetheFunctionSpace.toAEEqFun (μ := μ) (T.realOperator t f₀))
        (KoetheFunctionSpace.toAEEqFun (μ := μ) (T.realOperator t g₀)) :
        PhaseSpace d → EReal) p).toReal =
        (perspectivePhiEReal η (T.realOperator t f₀ p) (T.realOperator t g₀ p)).toReal :=
      congrArg EReal.toReal hphi1
    exact h1.symm.trans hphi2
  refine ⟨hint_phi.congr hae_t, ?_⟩
  have hlhs_eq :
      ∫ p, (C * T.realOperator t g₀ p +
        T.realOperator t g₀ p * H (T.realOperator t f₀ p / T.realOperator t g₀ p)) ∂μ =
      ∫ p, (C * T.realOperator t g₀ p +
        (perspectivePhiEReal η (T.realOperator t f₀ p) (T.realOperator t g₀ p)).toReal) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_t] with p hp
    rw [hp]
  have hrhs_eq : ∫ p, (C * g₀ p + h₀ p) ∂μ = ∫ p, (C * g₀ p + g₀ p * H (f₀ p / g₀ p)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hh₀_ae] with p hp
    rw [hp]
  rw [hlhs_eq, ← hrhs_eq]
  exact hle_phi

/-- **Literal quotient Proposition 3.1 (`GREArXiv.tex:267-269`)**: for a real convex function
`H : ℝ → ℝ` on `Set.Ici 0` with `∀ s ≥ 0, 0 ≤ H s`, if `0 ≤ f₀`, `g₀ > 0` a.e., `T_t g₀ > 0` a.e.
for all `t ≥ 0`, and `p ↦ g₀ p * H (f₀ p / g₀ p)` is Bochner integrable, then
`t ↦ ∫ p, T.realOperator t g₀ p * H (T.realOperator t f₀ p / T.realOperator t g₀ p) ∂μ` is
antitone on `Set.Ici (0 : ℝ)`. -/
theorem transport_mul_entropy_antitoneOn {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    (hK_mass : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
      ∫ v, K g v ∂volume.restrict V ≤ ∫ v, g v ∂volume.restrict V)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H)
    (hH_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ H s)
    {f₀ g₀ : TransportL1 Ω V} (hf₀ : 0 ≤ f₀)
    (hg₀_pos : ∀ᵐ p ∂phaseMeasure Ω V, 0 < g₀ p)
    (hTg_pos : ∀ t : ℝ, 0 ≤ t →
      ∀ᵐ p ∂phaseMeasure Ω V, 0 < (neutronTransportSemigroup Ω V hΩ K σ).realOperator t g₀ p)
    (hint₀ : Integrable (fun p ↦ g₀ p * H (f₀ p / g₀ p)) (phaseMeasure Ω V)) :
    let T := neutronTransportSemigroup Ω V hΩ K σ
    let μ := phaseMeasure Ω V
    AntitoneOn
      (fun t : ℝ ↦ ∫ p,
        T.realOperator t g₀ p * H (T.realOperator t f₀ p / T.realOperator t g₀ p) ∂μ)
      (Set.Ici 0) := by
  intro T μ s hs t ht hst
  have hs0 : (0 : ℝ) ≤ s := hs
  have hτ : 0 ≤ t - s := sub_nonneg.mpr hst
  have hC0 : ∀ u : ℝ, 0 ≤ u → 0 ≤ H u + 0 := fun u hu ↦ by simpa using hH_nonneg u hu
  have hint_s :
      Integrable
        (fun p ↦ T.realOperator s g₀ p * H (T.realOperator s f₀ p / T.realOperator s g₀ p)) μ :=
    (transport_mul_entropy_integrable_and_shifted_le Ω V hΩ K hK_pos hK_mass hσ hH (C := 0) hC0
      hf₀ hg₀_pos hTg_pos hint₀ hs0).1
  have hfs_nn : 0 ≤ T.realOperator s f₀ :=
    neutronTransportSemigroup_nonneg Ω V hΩ K hK_pos hσ hs0 hf₀
  have hTr_gs_pos : ∀ r : ℝ, 0 ≤ r → ∀ᵐ p ∂μ, 0 < T.realOperator r (T.realOperator s g₀) p :=
    fun r hr ↦ by
      have hadd := T.realOperator_add r s hr hs0
      have hcomp : T.realOperator r (T.realOperator s g₀) = T.realOperator (r + s) g₀ := by
        simpa [ContinuousLinearMap.mul_def] using congrFun (congrArg DFunLike.coe hadd.symm) g₀
      rw [hcomp]
      exact hTg_pos (r + s) (add_nonneg hr hs0)
  have hstep :=
    (transport_mul_entropy_integrable_and_shifted_le Ω V hΩ K hK_pos hK_mass hσ hH (C := 0) hC0
      hfs_nn (hTg_pos s hs0) hTr_gs_pos hint_s hτ).2
  have hcomp_f : T.realOperator (t - s) (T.realOperator s f₀) = T.realOperator t f₀ := by
    have hadd := T.realOperator_add (t - s) s hτ hs0
    have heq : (t - s) + s = t := sub_add_cancel t s
    rw [heq] at hadd
    simpa [ContinuousLinearMap.mul_def] using congrFun (congrArg DFunLike.coe hadd.symm) f₀
  have hcomp_g : T.realOperator (t - s) (T.realOperator s g₀) = T.realOperator t g₀ := by
    have hadd := T.realOperator_add (t - s) s hτ hs0
    have heq : (t - s) + s = t := sub_add_cancel t s
    rw [heq] at hadd
    simpa [ContinuousLinearMap.mul_def] using congrFun (congrArg DFunLike.coe hadd.symm) g₀
  rw [hcomp_f, hcomp_g] at hstep
  simpa only [zero_mul, zero_add] using hstep

/-- **Mild-solution quotient integrability and shifted GRE inequality (`GREArXiv.tex:254-269`)**:
if `f, g : ℝ → TransportL1 Ω V` are mild solutions of the neutron transport Cauchy problem
$\partial_t u + v \cdot \nabla_x u + \sigma(u - K u) = 0$ with initial conditions `f₀, g₀`,
`0 ≤ f₀`, `g t > 0` a.e. for all `t ≥ 0`, `H : ℝ → ℝ` is convex on `Set.Ici 0` with
`∀ s ≥ 0, 0 ≤ H s + C`, and `p ↦ g₀ p * H (f₀ p / g₀ p)` is Bochner integrable, then for every
`t ≥ 0` the integrand `p ↦ g t p * H (f t p / g t p)` is Bochner integrable and satisfies
`∫ p, (C * g t p + g t p * H (f t p / g t p)) ∂μ ≤ ∫ p, (C * g₀ p + g₀ p * H (f₀ p / g₀ p)) ∂μ`. -/
theorem transport_mul_entropy_integrable_and_shifted_le_of_isMildSolution {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    (hK_mass : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
      ∫ v, K g v ∂volume.restrict V ≤ ∫ v, g v ∂volume.restrict V)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H) {C : ℝ}
    (hC : ∀ s : ℝ, 0 ≤ s → 0 ≤ H s + C)
    {f₀ g₀ : TransportL1 Ω V} {f g : ℝ → TransportL1 Ω V}
    (hf : TauCeti.Semigroups.IsMildSolution
      ((transportPerturbation Ω V K σ : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) +ᵥ
        (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator)
      f₀ f)
    (hg : TauCeti.Semigroups.IsMildSolution
      ((transportPerturbation Ω V K σ : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) +ᵥ
        (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator)
      g₀ g)
    (hf₀ : 0 ≤ f₀)
    (hg_pos : ∀ t : ℝ, 0 ≤ t → ∀ᵐ p ∂phaseMeasure Ω V, 0 < g t p)
    (hint₀ : Integrable (fun p ↦ g₀ p * H (f₀ p / g₀ p)) (phaseMeasure Ω V))
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := phaseMeasure Ω V
    Integrable (fun p ↦ g t p * H (f t p / g t p)) μ ∧
      ∫ p, (C * g t p + g t p * H (f t p / g t p)) ∂μ ≤
      ∫ p, (C * g₀ p + g₀ p * H (f₀ p / g₀ p)) ∂μ := by
  intro μ
  have hf_eq : ∀ {s : ℝ}, 0 ≤ s →
      f s = (neutronTransportSemigroup Ω V hΩ K σ).realOperator s f₀ :=
    fun hs ↦ eq_neutronTransportSemigroup_of_isMildSolution Ω V hΩ K hσ hf hs
  have hg_eq : ∀ {s : ℝ}, 0 ≤ s →
      g s = (neutronTransportSemigroup Ω V hΩ K σ).realOperator s g₀ :=
    fun hs ↦ eq_neutronTransportSemigroup_of_isMildSolution Ω V hΩ K hσ hg hs
  have hg₀_pos : ∀ᵐ p ∂μ, 0 < g₀ p := by
    have h0 := hg_pos 0 le_rfl
    rwa [hg.apply_zero] at h0
  have hTg_pos : ∀ s : ℝ, 0 ≤ s →
      ∀ᵐ p ∂μ, 0 < (neutronTransportSemigroup Ω V hΩ K σ).realOperator s g₀ p :=
    fun s hs ↦ hg_eq hs ▸ hg_pos s hs
  rw [hf_eq ht, hg_eq ht]
  exact transport_mul_entropy_integrable_and_shifted_le Ω V hΩ K hK_pos hK_mass hσ hH hC
    hf₀ hg₀_pos hTg_pos hint₀ ht

/-- **Mild-solution literal quotient Proposition 3.1 (`GREArXiv.tex:267-269`)**: if
`f, g : ℝ → TransportL1 Ω V` are mild solutions of the neutron transport Cauchy problem with
initial conditions `f₀, g₀`, `0 ≤ f₀`, `g t > 0` a.e. for all `t ≥ 0`, `H : ℝ → ℝ` is convex and
nonnegative on `Set.Ici 0` (`∀ s ≥ 0, 0 ≤ H s`), and `p ↦ g₀ p * H (f₀ p / g₀ p)` is Bochner
integrable, then `t ↦ ∫ p, g t p * H (f t p / g t p) ∂phaseMeasure Ω V` is antitone on
`Set.Ici (0 : ℝ)`. -/
theorem transport_mul_entropy_antitoneOn_of_isMildSolution {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    (hK_mass : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
      ∫ v, K g v ∂volume.restrict V ≤ ∫ v, g v ∂volume.restrict V)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H)
    (hH_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ H s)
    {f₀ g₀ : TransportL1 Ω V} {f g : ℝ → TransportL1 Ω V}
    (hf : TauCeti.Semigroups.IsMildSolution
      ((transportPerturbation Ω V K σ : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) +ᵥ
        (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator)
      f₀ f)
    (hg : TauCeti.Semigroups.IsMildSolution
      ((transportPerturbation Ω V K σ : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) +ᵥ
        (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator)
      g₀ g)
    (hf₀ : 0 ≤ f₀)
    (hg_pos : ∀ t : ℝ, 0 ≤ t → ∀ᵐ p ∂phaseMeasure Ω V, 0 < g t p)
    (hint₀ : Integrable (fun p ↦ g₀ p * H (f₀ p / g₀ p)) (phaseMeasure Ω V)) :
    AntitoneOn
      (fun t : ℝ ↦ ∫ p, g t p * H (f t p / g t p) ∂phaseMeasure Ω V)
      (Set.Ici 0) := by
  have hf_eq : ∀ {s : ℝ}, 0 ≤ s →
      f s = (neutronTransportSemigroup Ω V hΩ K σ).realOperator s f₀ :=
    fun hs ↦ eq_neutronTransportSemigroup_of_isMildSolution Ω V hΩ K hσ hf hs
  have hg_eq : ∀ {s : ℝ}, 0 ≤ s →
      g s = (neutronTransportSemigroup Ω V hΩ K σ).realOperator s g₀ :=
    fun hs ↦ eq_neutronTransportSemigroup_of_isMildSolution Ω V hΩ K hσ hg hs
  have hg₀_pos : ∀ᵐ p ∂phaseMeasure Ω V, 0 < g₀ p := by
    have h0 := hg_pos 0 le_rfl
    rwa [hg.apply_zero] at h0
  have hTg_pos : ∀ s : ℝ, 0 ≤ s →
      ∀ᵐ p ∂phaseMeasure Ω V, 0 < (neutronTransportSemigroup Ω V hΩ K σ).realOperator s g₀ p :=
    fun s hs ↦ hg_eq hs ▸ hg_pos s hs
  intro s hs t ht hst
  have h := transport_mul_entropy_antitoneOn Ω V hΩ K hK_pos hK_mass hσ hH hH_nonneg
    hf₀ hg₀_pos hTg_pos hint₀ hs ht hst
  dsimp only at h
  rw [← hf_eq hs, ← hg_eq hs, ← hf_eq ht, ← hg_eq ht] at h
  exact h

end TransportProposition31

end Papers.arxiv_2206_12249
end

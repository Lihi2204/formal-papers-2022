module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04664.Examples
public import PaperLib.MeasureTheory.OptimalTransport.MomentCompactness
public import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence

/-!
# Backward Martingale Transport Plans, Weak Duality, and $\mathcal{W}_2$-Compactness (Section 2)

This module formalizes the foundational transport-plan identities and Lemmas 1–2 from
Section 2 (`\label{sec:3}`) of Kramkov and Sîrbu (`arXiv:2209.04664v3`):

- **Quadratic-growth integrability**: Every Borel probability measure with finite second moment
  integrates continuous functions of quadratic growth, including $S(x, y)$, $S(x, x)$, and
  $S(y, y)$.
- **Identity `\eqref{eq:10}`**: For every $\gamma \in \Gamma(\nu)$,
  $$\frac{1}{2} \int S(x, y)\,d\gamma = \frac{1}{2} \int S(x, x)\,d\gamma
  = \frac{1}{2} \int S(y, y)\,d\nu - \frac{1}{2} \int S(x - y, x - y)\,d\gamma.$$
- **Lemma 1 (`\label{lem:1}`)**: Weak duality
  $$\sup_{\gamma \in \Gamma(\nu)} \frac{1}{2} \int S(x, y)\,d\gamma \le
  \inf_{G \in \mathfrak{M}(S)} \int \psi_G(y)\,d\nu,$$
  together with the characterization of equality via $\mathrm{supp}(\gamma) \subseteq
  \mathrm{graph}(P_G)$.
- **Lemma 2 (`\label{lem:2}`)**: If $C \subseteq \mathcal{P}_2(\mathbb{R}^d)$ is compact under
  $\mathcal{W}_2$, then $\bigcup_{\nu \in C} \Gamma(\nu)$ is compact in
  $(\mathcal{P}_2(\mathbb{R}^{2d}), \mathcal{W}_2)$.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2209_04664

/-! ### 1. Quadratic-growth integrability under finite second moment -/

section SecondMomentIntegrability

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]

/-- Any continuous function $f : X \to \mathbb{R}$ satisfying $|f(x)| \le C (1 + \|x\|^2)$ is
integrable with respect to any probability measure with finite second moment. -/
theorem integrable_of_hasFiniteMoment_two {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {f : X → ℝ} (hf : Continuous f) {C : ℝ}
    (hbound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable f μ := by
  have hint_sq : Integrable (fun x : X ↦ ‖x‖ ^ 2) μ := by
    have h := MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (E := X) (p := 2) (q := 2)
      hμ (by norm_num) (by norm_num)
    simpa [Real.rpow_two] using h
  have hint_dom : Integrable (fun x : X ↦ max C 0 * (1 + ‖x‖ ^ 2)) μ :=
    ((integrable_const (1 : ℝ)).add hint_sq).const_mul (max C 0)
  refine hint_dom.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))

end SecondMomentIntegrability

section PlanMomentHelpers

variable {d : ℕ}

theorem integrable_pseudoInner_of_hasFiniteMoment (S : Matrix (Fin d) (Fin d) ℝ)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure γ] (hγ : TauCeti.HasFiniteMoment 2 γ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pseudoInner S p.1 p.2) γ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S.toEuclideanLin.toContinuousLinearMap
  refine integrable_of_hasFiniteMoment_two hγ
    ((continuous_pseudoInner S).comp (continuous_fst.prodMk continuous_snd))
    (C := ‖L‖) fun p ↦ ?_
  rw [← Real.norm_eq_abs, pseudoInner_eq_inner_toEuclideanLin]
  have hle : |⟪p.1, S.toEuclideanLin p.2⟫_ℝ| ≤ ‖p.1‖ * ‖L p.2‖ := abs_real_inner_le_norm _ _
  have hL_le : ‖L p.2‖ ≤ ‖L‖ * ‖p.2‖ := L.le_opNorm p.2
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have hprod : ‖p.1‖ * ‖p.2‖ ≤ 1 + ‖p‖ ^ 2 := by
    nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]
  have hstep : ‖p.1‖ * ‖L p.2‖ ≤ ‖L‖ * (‖p.1‖ * ‖p.2‖) := by
    calc ‖p.1‖ * ‖L p.2‖ ≤ ‖p.1‖ * (‖L‖ * ‖p.2‖) :=
          mul_le_mul_of_nonneg_left hL_le (norm_nonneg _)
      _ = ‖L‖ * (‖p.1‖ * ‖p.2‖) := by ring
  calc ‖⟪p.1, S.toEuclideanLin p.2⟫_ℝ‖ = |⟪p.1, S.toEuclideanLin p.2⟫_ℝ| := Real.norm_eq_abs _
    _ ≤ ‖p.1‖ * ‖L p.2‖ := hle
    _ ≤ ‖L‖ * (‖p.1‖ * ‖p.2‖) := hstep
    _ ≤ ‖L‖ * (1 + ‖p‖ ^ 2) := mul_le_mul_of_nonneg_left hprod (norm_nonneg L)

theorem integrable_pseudoSq_fst_of_hasFiniteMoment (S : Matrix (Fin d) (Fin d) ℝ)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure γ] (hγ : TauCeti.HasFiniteMoment 2 γ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pseudoSq S p.1) γ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S.toEuclideanLin.toContinuousLinearMap
  refine integrable_of_hasFiniteMoment_two hγ ((continuous_pseudoSq S).comp continuous_fst)
    (C := ‖L‖) fun p ↦ ?_
  have h1 : ‖p.1‖ ^ 2 ≤ 1 + ‖p‖ ^ 2 := by
    nlinarith [norm_nonneg p.1, norm_nonneg p, norm_fst_le p]
  have hsq : |pseudoSq S p.1| ≤ ‖L‖ * ‖p.1‖ ^ 2 := by
    rw [pseudoSq_def, pseudoInner_eq_inner_toEuclideanLin]
    have hle : |⟪p.1, S.toEuclideanLin p.1⟫_ℝ| ≤ ‖p.1‖ * ‖L p.1‖ := abs_real_inner_le_norm _ _
    have hL_le : ‖L p.1‖ ≤ ‖L‖ * ‖p.1‖ := L.le_opNorm p.1
    nlinarith [norm_nonneg p.1]
  exact hsq.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg L))

theorem integrable_pseudoSq_snd_of_hasFiniteMoment (S : Matrix (Fin d) (Fin d) ℝ)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure γ] (hγ : TauCeti.HasFiniteMoment 2 γ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pseudoSq S p.2) γ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S.toEuclideanLin.toContinuousLinearMap
  refine integrable_of_hasFiniteMoment_two hγ ((continuous_pseudoSq S).comp continuous_snd)
    (C := ‖L‖) fun p ↦ ?_
  have h1 : ‖p.2‖ ^ 2 ≤ 1 + ‖p‖ ^ 2 := by
    nlinarith [norm_nonneg p.2, norm_nonneg p, norm_snd_le p]
  have hsq : |pseudoSq S p.2| ≤ ‖L‖ * ‖p.2‖ ^ 2 := by
    rw [pseudoSq_def, pseudoInner_eq_inner_toEuclideanLin]
    have hle : |⟪p.2, S.toEuclideanLin p.2⟫_ℝ| ≤ ‖p.2‖ * ‖L p.2‖ := abs_real_inner_le_norm _ _
    have hL_le : ‖L p.2‖ ≤ ‖L‖ * ‖p.2‖ := L.le_opNorm p.2
    nlinarith [norm_nonneg p.2]
  exact hsq.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg L))

theorem integrable_pseudoSq_of_hasFiniteMoment (S : Matrix (Fin d) (Fin d) ℝ)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ pseudoSq S y) ν := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S.toEuclideanLin.toContinuousLinearMap
  refine integrable_of_hasFiniteMoment_two hν (continuous_pseudoSq S)
    (C := ‖L‖) fun y ↦ ?_
  have hsq : |pseudoSq S y| ≤ ‖L‖ * ‖y‖ ^ 2 := by
    rw [pseudoSq_def, pseudoInner_eq_inner_toEuclideanLin]
    have hle : |⟪y, S.toEuclideanLin y⟫_ℝ| ≤ ‖y‖ * ‖L y‖ := abs_real_inner_le_norm _ _
    have hL_le : ‖L y‖ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
    nlinarith [norm_nonneg y]
  exact hsq.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg L))

end PlanMomentHelpers

/-! ### 2. Martingale orthogonality and identity `\eqref{eq:10}` -/

section MartingaleIdentities

variable {d : ℕ}

private lemma comap_fst_le_prod (d : ℕ) :
    MeasurableSpace.comap (Prod.fst :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) ≤
      (inferInstance : MeasurableSpace
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  (measurable_fst : Measurable (Prod.fst :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))).comap_le

/-- Under a backward martingale plan $\gamma \in \Gamma(\nu)$, $\int S(x, y)\,d\gamma =
\int S(x, x)\,d\gamma$. -/
theorem integral_pseudoInner_eq_integral_pseudoSq_fst {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ) :
    ∫ p, pseudoInner S p.1 p.2 ∂γ = ∫ p, pseudoSq S p.1 ∂γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hmc := hγ.isMartingaleCoupling
  have hm_le := comap_fst_le_prod d
  have h_sum_int : ∀ (s : Finset (Fin d))
      (f : Fin d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i ∈ s, Integrable (f i) γ) →
      Integrable (fun p ↦ ∑ i ∈ s, f i p) γ ∧
        ∫ p, ∑ i ∈ s, f i p ∂γ = ∑ i ∈ s, ∫ p, f i p ∂γ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact ⟨integrable_zero _ _ γ, integral_zero _ ℝ⟩
    | @insert a s ha ih =>
        obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        have ha_int := hf a (Finset.mem_insert_self a s)
        simp only [Finset.sum_insert ha]
        exact ⟨ha_int.add hint_s, (integral_add ha_int hint_s).trans (by rw [heq_s])⟩
  have hint_prod : ∀ i : Fin d,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (S.toEuclideanLin p.1) i * p.2 i) γ := by
    intro i
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
        S.toEuclideanLin.toContinuousLinearMap
    refine integrable_of_hasFiniteMoment_two hγ.hasFiniteMoment
      ((L.continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
          continuous_snd))
      (C := ‖L‖ + 1) fun p ↦ ?_
    have hL_eq : (S.toEuclideanLin p.1) i = L p.1 := rfl
    rw [hL_eq, abs_mul]
    have ha : |L p.1| ≤ ‖L‖ * ‖p‖ :=
      (L.le_opNorm p.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg L))
    have hb : |p.2 i| ≤ ‖p‖ := (PiLp.norm_apply_le p.2 i).trans (norm_snd_le p)
    nlinarith [abs_nonneg (L p.1), abs_nonneg (p.2 i), norm_nonneg L, norm_nonneg p]
  have hint_sq : ∀ i : Fin d,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (S.toEuclideanLin p.1) i * p.1 i) γ := by
    intro i
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
        S.toEuclideanLin.toContinuousLinearMap
    refine integrable_of_hasFiniteMoment_two hγ.hasFiniteMoment
      ((L.continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
          continuous_fst))
      (C := ‖L‖ + 1) fun p ↦ ?_
    have hL_eq : (S.toEuclideanLin p.1) i = L p.1 := rfl
    rw [hL_eq, abs_mul]
    have ha : |L p.1| ≤ ‖L‖ * ‖p‖ :=
      (L.le_opNorm p.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg L))
    have hb : |p.1 i| ≤ ‖p‖ := (PiLp.norm_apply_le p.1 i).trans (norm_fst_le p)
    nlinarith [abs_nonneg (L p.1), abs_nonneg (p.1 i), norm_nonneg L, norm_nonneg p]
  have hcoord : ∀ i : Fin d,
      ∫ p, (S.toEuclideanLin p.1) i * p.2 i ∂γ =
        ∫ p, (S.toEuclideanLin p.1) i * p.1 i ∂γ := by
    intro i
    let projI : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      projI.comp S.toEuclideanLin.toContinuousLinearMap
    have hy_i_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.2 i) γ := projI.integrable_comp hmc.integrable_right
    have hL_aesm : AEStronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (S.toEuclideanLin p.1) i) γ :=
      (L.measurable.comp (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
    have hce_i : γ[fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 i |
        MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[γ] fun p ↦ p.1 i := by
      have hce_proj := projI.comp_condExp_comm
        (m := MeasurableSpace.comap Prod.fst inferInstance) hmc.integrable_right
      exact hce_proj.symm.trans (hmc.condExp_ae_eq.mono fun p hp ↦ congr_arg projI hp)
    calc ∫ p, (S.toEuclideanLin p.1) i * p.2 i ∂γ
        = ∫ p, γ[fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (S.toEuclideanLin q.1) i * q.2 i |
              MeasurableSpace.comap Prod.fst inferInstance] p ∂γ :=
            (integral_condExp hm_le).symm
      _ = ∫ p, (S.toEuclideanLin p.1) i *
            γ[fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.2 i |
              MeasurableSpace.comap Prod.fst inferInstance] p ∂γ := by
            refine integral_congr_ae (condExp_smul_of_aestronglyMeasurable_left
              hL_aesm (hint_prod i) hy_i_int)
      _ = ∫ p, (S.toEuclideanLin p.1) i * p.1 i ∂γ := by
            refine integral_congr_ae (hce_i.mono fun p hp ↦ by dsimp only; rw [hp])
  have h1 : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      pseudoInner S p.1 p.2 = ∑ i : Fin d, (S.toEuclideanLin p.1) i * p.2 i := by
    intro p
    rw [pseudoInner_symm hS, pseudoInner_eq_inner_toEuclideanLin]
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have h2 : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      pseudoSq S p.1 = ∑ i : Fin d, (S.toEuclideanLin p.1) i * p.1 i := by
    intro p
    rw [pseudoSq_def, pseudoInner_eq_inner_toEuclideanLin]
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [h1, h2]
  rw [(h_sum_int Finset.univ _ (fun i _ ↦ hint_prod i)).2,
    (h_sum_int Finset.univ _ (fun i _ ↦ hint_sq i)).2]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

/-- **Equation `\eqref{eq:10}`**: For every $\gamma \in \Gamma(\nu)$,
$\frac{1}{2} \int S(x, y)\,d\gamma = \frac{1}{2} \int S(x, x)\,d\gamma =
\frac{1}{2} \int S(y, y)\,d\nu - \frac{1}{2} \int S(x - y, x - y)\,d\gamma$. -/
theorem primalValue_eq_half_integral_pseudoSq_fst {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ) :
    primalValue S γ = (1 / 2 : ℝ) * ∫ p, pseudoSq S p.1 ∂γ ∧
      primalValue S γ =
        (1 / 2 : ℝ) * ∫ y, pseudoSq S y ∂ν -
          (1 / 2 : ℝ) * ∫ p, pseudoSq S (p.1 - p.2) ∂γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h1 : primalValue S γ = (1 / 2 : ℝ) * ∫ p, pseudoSq S p.1 ∂γ := by
    rw [primalValue_def, integral_pseudoInner_eq_integral_pseudoSq_fst hS hγ]
  have hint_xy := integrable_pseudoInner_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_xx := integrable_pseudoSq_fst_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hint_yy := integrable_pseudoSq_snd_of_hasFiniteMoment S hγ.hasFiniteMoment
  have hsub_eq : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1 =
        (1 / 2 : ℝ) * pseudoSq S p.2 - (1 / 2 : ℝ) * pseudoSq S (p.1 - p.2) :=
    fun p ↦ pseudoInner_sub_half_sq_eq hS p.1 p.2
  have hint_diff : ∫ p, (pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1) ∂γ =
      ∫ p, ((1 / 2 : ℝ) * pseudoSq S p.2 - (1 / 2 : ℝ) * pseudoSq S (p.1 - p.2)) ∂γ :=
    integral_congr_ae (Filter.Eventually.of_forall hsub_eq)
  rw [integral_sub hint_xy (hint_xx.const_mul _)] at hint_diff
  have hint_sub_sq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pseudoSq S (p.1 - p.2)) γ := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pseudoSq S (p.1 - p.2)) =
        (fun p ↦ pseudoSq S p.1 + pseudoSq S p.2 - 2 * pseudoInner S p.1 p.2) := by
      ext p
      have := pseudoInner_sub_half_sq_eq hS p.1 p.2
      linarith
    rw [hfun]
    exact (hint_xx.add hint_yy).sub (hint_xy.const_mul 2)
  rw [integral_sub (hint_yy.const_mul _) (hint_sub_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_diff
  have hy_marg : ∫ p, pseudoSq S p.2 ∂γ = ∫ y, pseudoSq S y ∂ν := by
    rw [← hγ.map_snd_eq, integral_map measurable_snd.aemeasurable
      (continuous_pseudoSq S).aestronglyMeasurable]
  rw [hy_marg, integral_pseudoInner_eq_integral_pseudoSq_fst hS hγ] at hint_diff
  have h2 : primalValue S γ =
      (1 / 2 : ℝ) * ∫ y, pseudoSq S y ∂ν -
        (1 / 2 : ℝ) * ∫ p, pseudoSq S (p.1 - p.2) ∂γ := by
    rw [h1]
    linarith
  exact ⟨h1, h2⟩

end MartingaleIdentities

/-! ### 3. Weak Duality (Lemma 1, `\label{lem:1}`) -/

section WeakDuality

variable {d : ℕ}

/-- **Lemma 1 (`\label{lem:1}`)**: For every $S \in \mathcal{S}^d_m$,
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$, $\gamma \in \Gamma(\nu)$, and $G \in \mathfrak{M}(S)$ with
$\psi_G(y) < +\infty$ $\nu$-a.e.,
$$\frac{1}{2} \int S(x, y)\,d\gamma \le \int \psi_G(y)\,d\nu.$$ -/
theorem primalValue_le_dualValue {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G)
    (hfin : ∀ᵐ y ∂ν, fitzpatrickS S G y ≠ ⊤) :
    (primalValue S γ : EReal) ≤ dualValue S ν G := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  obtain ⟨⟨_, _, hbot, hhalf_le⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
  have h1 := (primalValue_eq_half_integral_pseudoSq_fst hS.isSymm hγ).1
  rw [dualValue_def, h1]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toReal
  have hae_ofEReal : (fun y ↦
      (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal) =ᵐ[ν]
      fun y ↦ ENNReal.ofReal (g y) := by
    refine hfin.mono fun y hy ↦ ?_
    have hreal : fitzpatrickS S G y = ((fitzpatrickS S G y).toReal : EReal) :=
      (EReal.coe_toReal hy (hbot y)).symm
    dsimp [g]
    rw [hreal, ← EReal.coe_mul, ← EReal.coe_sub]
    rfl
  rw [lintegral_congr_ae hae_ofEReal]
  rcases eq_or_ne (∫⁻ y, ENNReal.ofReal (g y) ∂ν) ⊤ with htop | hne_top
  · rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe]
    exact le_top
  -- When ∫⁻ ofReal g dν < ⊤, g ∈ L¹(ν) and φ(y) := g(y) + 1/2 S(y,y) ∈ L¹(ν)
  have hg_nonneg : ∀ y, 0 ≤ g y := by
    intro y
    dsimp [g]
    have hle := hhalf_le y
    rcases eq_or_ne (fitzpatrickS S G y) ⊤ with hyt | hyt
    · rw [hyt, ← EReal.coe_mul, EReal.top_sub_coe, EReal.toReal_top]
    · have hreal : fitzpatrickS S G y = ((fitzpatrickS S G y).toReal : EReal) :=
        (EReal.coe_toReal hyt (hbot y)).symm
      rw [hreal]
      simp only [← EReal.coe_mul, ← EReal.coe_sub, EReal.toReal_coe]
      rw [hreal, EReal.coe_le_coe_iff] at hle
      linarith
  have hg_meas : Measurable g := by
    have hmeas1 : Measurable (fitzpatrickS S G) := (lowerSemicontinuous_fitzpatrickS S G).measurable
    have hmeas2 : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)) :=
      measurable_coe_real_ereal.comp ((continuous_const.mul (continuous_pseudoSq S)).measurable)
    exact (hmeas1.sub hmeas2).ereal_toReal
  have hg_int_ν : Integrable g ν := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hg_nonneg _)]
    exact hne_top.lt_top
  rw [← EReal.coe_ennreal_toReal hne_top, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hg_lint_eq : (∫⁻ y, ENNReal.ofReal (g y) ∂ν).toReal = ∫ y, g y ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nonneg) hg_meas.aestronglyMeasurable]
  rw [hg_lint_eq]
  have hint_sq_ν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * pseudoSq S y) ν := by
    have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 : ℝ)) ν :=
      MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 2)
        hν (by norm_num) (by norm_num)
    refine Integrable.mono' ((h2.add (integrable_const 1)).const_mul
      ((1 / 2 : ℝ) * ‖S.toEuclideanLin.toContinuousLinearMap‖))
      ((continuous_const.mul (continuous_pseudoSq S)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    dsimp only [Pi.add_apply]
    have hsq := abs_pseudoSq_le S y
    have hnonneg : 0 ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ := norm_nonneg _
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans ?_
    rw [mul_add, mul_one, ← mul_assoc, Real.rpow_two]
    exact le_add_of_nonneg_right
      (a := 1 / 2 * ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ ^ 2)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) hnonneg)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ g y + (1 / 2 : ℝ) * pseudoSq S y
  have hφ_int_ν : Integrable φ ν := hg_int_ν.add hint_sq_ν
  have hφ_int_γ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ p.2) γ := by
    have hφ_map : Integrable φ (γ.map Prod.snd) := hγ.map_snd_eq ▸ hφ_int_ν
    exact hφ_map.comp_measurable measurable_snd
  have hφ_int_eq : ∫ y, g y ∂ν + (1 / 2 : ℝ) * ∫ y, pseudoSq S y ∂ν = ∫ p, φ p.2 ∂γ := by
    have h1_eq : ∫ y, g y ∂ν + (1 / 2 : ℝ) * ∫ y, pseudoSq S y ∂ν = ∫ y, φ y ∂ν := by
      rw [integral_add hg_int_ν hint_sq_ν, integral_const_mul]
    have hφ_map : Integrable φ (γ.map Prod.snd) := hγ.map_snd_eq ▸ hφ_int_ν
    have hmap := integral_map (μ := γ) measurable_snd.aemeasurable
      hφ_map.aestronglyMeasurable
    rw [hγ.map_snd_eq] at hmap
    rw [h1_eq, ← hmap]
  rw [hφ_int_eq]
  -- Conditional Jensen via countable dense subset D ⊆ G
  have hae_γ : ∀ᵐ p ∂γ, fitzpatrickS S G p.2 ≠ ⊤ := by
    have hmeas_set : MeasurableSet {y | fitzpatrickS S G y ≠ ⊤} :=
      ((lowerSemicontinuous_fitzpatrickS S G).measurable (measurableSet_singleton ⊤)).compl
    rw [ae_iff] at hfin ⊢
    have hpre : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        ¬ fitzpatrickS S G p.2 ≠ ⊤} =
        Prod.snd ⁻¹' {y | fitzpatrickS S G y ≠ ⊤}ᶜ := rfl
    rw [hpre, ← Measure.map_apply measurable_snd hmeas_set.compl, hγ.map_snd_eq]
    exact hfin
  have hae_φ_eq : ∀ᵐ p ∂γ, fitzpatrickS S G p.2 = ((φ p.2 : ℝ) : EReal) := by
    refine hae_γ.mono fun p hp ↦ ?_
    have hreal : fitzpatrickS S G p.2 = ((fitzpatrickS S G p.2).toReal : EReal) :=
      (EReal.coe_toReal hp (hbot p.2)).symm
    dsimp [φ, g]
    rw [hreal]
    simp only [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add, EReal.toReal_coe]
    ring_nf
  have hhmc := hγ.isMartingaleCoupling
  have hm_le := comap_fst_le_prod d
  have h_all_z : ∀ z ∈ G, ∀ᵐ p ∂γ,
      pseudoInner S p.1 z - (1 / 2 : ℝ) * pseudoSq S z ≤
        γ[fun q ↦ φ q.2 | MeasurableSpace.comap Prod.fst inferInstance] p := by
    intro z hz
    -- Affine function p ↦ S(p.2, z) - 1/2 S(z, z) has condExp S(p.1, z) - 1/2 S(z, z)
    let Lz : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (innerSL ℝ (S.toEuclideanLin z))
    have hLz_apply : ∀ w : EuclideanSpace ℝ (Fin d), Lz w = pseudoInner S w z := by
      intro w
      rw [innerSL_apply_apply, ← pseudoInner_eq_inner_symm hS.isSymm, pseudoInner_symm hS.isSymm]
    have hint_Lz2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pseudoInner S p.2 z - (1 / 2 : ℝ) * pseudoSq S z) γ := by
      have h1' : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Lz p.2) γ := Lz.integrable_comp hhmc.integrable_right
      simp_rw [← hLz_apply]
      exact h1'.sub (integrable_const ((1 / 2 : ℝ) * pseudoSq S z))
    have hae_le_φ : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pseudoInner S p.2 z - (1 / 2 : ℝ) * pseudoSq S z) ≤ᵐ[γ] fun p ↦ φ p.2 := by
      refine hae_φ_eq.mono fun p hp ↦ ?_
      have hle_fitz : (((pseudoInner S p.2 z - (1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal)) ≤
          fitzpatrickS S G p.2 := by
        rw [pseudoInner_symm hS.isSymm]
        exact le_fitzpatrickS hz p.2
      rw [hp, EReal.coe_le_coe_iff] at hle_fitz
      exact hle_fitz
    have hce_mono := condExp_mono (m := MeasurableSpace.comap Prod.fst inferInstance)
      hint_Lz2 hφ_int_γ hae_le_φ
    have hce_affine : γ[fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pseudoInner S q.2 z - (1 / 2 : ℝ) * pseudoSq S z |
          MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[γ]
        fun p ↦ pseudoInner S p.1 z - (1 / 2 : ℝ) * pseudoSq S z := by
      have h1' := Lz.comp_condExp_comm
        (m := MeasurableSpace.comap Prod.fst inferInstance) hhmc.integrable_right
      have h2' := condExp_const (m := MeasurableSpace.comap Prod.fst inferInstance) hm_le
        ((1 / 2 : ℝ) * pseudoSq S z) (μ := γ)
      have hsub' := condExp_sub (m := MeasurableSpace.comap Prod.fst inferInstance)
        (Lz.integrable_comp hhmc.integrable_right)
        (integrable_const ((1 / 2 : ℝ) * pseudoSq S z))
      simp_rw [← hLz_apply]
      refine hsub'.trans ?_
      filter_upwards [h1', hhmc.condExp_ae_eq] with p hp1 hp2
      dsimp only [Pi.sub_apply]
      rw [h2']
      change γ[⇑Lz ∘ Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] p -
        (1 / 2 : ℝ) * pseudoSq S z = Lz p.1 - (1 / 2 : ℝ) * pseudoSq S z
      rw [← hp1]
      dsimp only [Function.comp_apply]
      rw [hp2]
    filter_upwards [hce_mono, hce_affine] with p hp1 hp2
    exact hp2.symm.le.trans hp1
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense G
  have : Countable D := hD_count.to_subtype
  have hae_D : ∀ᵐ p ∂γ, ∀ z : D,
      pseudoInner S p.1 z.1.1 - (1 / 2 : ℝ) * pseudoSq S z.1.1 ≤
        γ[fun q ↦ φ q.2 | MeasurableSpace.comap Prod.fst inferInstance] p :=
    ae_all_iff.mpr fun z ↦ h_all_z z.1.1 z.1.2
  have hae_sq_le : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * pseudoSq S p.1) ≤ᵐ[γ]
      γ[fun q ↦ φ q.2 | MeasurableSpace.comap Prod.fst inferInstance] := by
    refine hae_D.mono fun p hpD ↦ ?_
    have hfitz_le : fitzpatrickS S G p.1 ≤
        ((γ[fun q ↦ φ q.2 | MeasurableSpace.comap Prod.fst inferInstance] p : ℝ) : EReal) := by
      rw [fitzpatrickS_def]
      refine iSup_le fun z ↦ iSup_le fun hzG ↦ ?_
      rw [EReal.coe_le_coe_iff, pseudoInner_symm hS.isSymm]
      have hcont_z : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
          pseudoInner S p.1 w - (1 / 2 : ℝ) * pseudoSq S w) :=
        ((continuous_pseudoInner S).comp (continuous_const.prodMk continuous_id)).sub
          (continuous_const.mul (continuous_pseudoSq S))
      have hmem_G : z ∈ closure (Subtype.val '' D) := by
        rw [Metric.mem_closure_iff]
        intro δ hδ
        obtain ⟨w, hwD, hw_dist⟩ := Metric.mem_closure_iff.mp (hD_dense ⟨z, hzG⟩) δ hδ
        exact ⟨w.1, ⟨w, hwD, rfl⟩, hw_dist⟩
      refine isClosed_le hcont_z continuous_const |>.closure_subset_iff.mpr ?_ hmem_G
      rintro _ ⟨w, hwD, rfl⟩
      exact hpD ⟨w, hwD⟩
    have hle1 := (hhalf_le p.1).trans hfitz_le
    rwa [EReal.coe_le_coe_iff] at hle1
  calc (1 / 2 : ℝ) * ∫ p, pseudoSq S p.1 ∂γ
      = ∫ p, (1 / 2 : ℝ) * pseudoSq S p.1 ∂γ := (integral_const_mul _ _).symm
    _ ≤ ∫ p, γ[fun q ↦ φ q.2 | MeasurableSpace.comap Prod.fst inferInstance] p ∂γ :=
        integral_mono_ae
          ((integrable_pseudoSq_fst_of_hasFiniteMoment S hγ.hasFiniteMoment).const_mul _)
          integrable_condExp hae_sq_le
    _ = ∫ p, φ p.2 ∂γ := integral_condExp hm_le

end WeakDuality

/-! ### 4. Compactness in $\mathcal{W}_2$ (Lemma 2, `\label{lem:2}`) -/

section PlanCompactness

variable {d : ℕ}

/-- **Lemma 2 (`\label{lem:2}`)**: If $C \subseteq \mathcal{P}_2(\mathbb{R}^d)$ is compact in
$\mathcal{W}_2$, then $\bigcup_{\nu \in C} \Gamma(\nu)$ is compact in
$(\mathcal{P}_2(\mathbb{R}^{2d}), \mathcal{W}_2)$. -/
theorem isCompact_iUnion_backwardMartingalePlans
    (C : Set (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))))
    (hC : IsCompact C) :
    IsCompact
      {γ : TauCeti.WassersteinSpace 2
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) |
        ∃ ν ∈ C, IsBackwardMartingalePlan
          ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))
          ((γ : ProbabilityMeasure
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))} := by
  let D := {γ : TauCeti.WassersteinSpace 2
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) |
    ∃ ν ∈ C, IsBackwardMartingalePlan
      ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
      ((γ : ProbabilityMeasure
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
  change IsCompact D
  -- First show D is closed in WassersteinSpace 2 (ℝ^d × ℝ^d)
  have hD_closed : IsClosed D := by
    rw [← isSeqClosed_iff_isClosed]
    intro γs γ hγs hlim
    choose νs hνsC hplan using fun n ↦ hγs n
    obtain ⟨ν, hνC, φ, hφ_mono, hν_lim⟩ := hC.isSeqCompact hνsC
    refine ⟨ν, hνC, ?_⟩
    set μγ := ((γ : ProbabilityMeasure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    set μν := ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
    refine ⟨inferInstance, γ.hasFiniteMoment, ?_, ?_⟩
    · -- y-marginal of γ equals μν
      have hweak_γ : Tendsto (fun k ↦ ((γs (φ k) : ProbabilityMeasure
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))) atTop
          (𝓝 (γ : ProbabilityMeasure
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) := by
        simpa [Function.comp] using
          (TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
            (by norm_num) (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).mp
            (hlim.comp hφ_mono.tendsto_atTop) |>.1
      have hweak_ν : Tendsto (fun k ↦ ((νs (φ k) : ProbabilityMeasure
          (EuclideanSpace ℝ (Fin d))))) atTop
          (𝓝 (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) := by
        simpa [Function.comp] using
          (TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
            (by norm_num) (0 : EuclideanSpace ℝ (Fin d))).mp hν_lim |>.1
      have hmap_cont : Continuous (fun P : ProbabilityMeasure
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          P.map Prod.snd) :=
        ProbabilityMeasure.continuous_map continuous_snd
      have hlim1 : Tendsto (fun k ↦ ((γs (φ k) : ProbabilityMeasure
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))).map Prod.snd) atTop
          (𝓝 ((γ : ProbabilityMeasure
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map Prod.snd)) :=
        (hmap_cont.tendsto _).comp hweak_γ
      have heq_seq : (fun k ↦ ((γs (φ k) : ProbabilityMeasure
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))).map Prod.snd) =
          (fun k ↦ (νs (φ k) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) := by
        ext k s
        rw [ProbabilityMeasure.toMeasure_map, (hplan (φ k)).map_snd_eq]
      rw [heq_seq] at hlim1
      have hpm_eq : (γ : ProbabilityMeasure
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map Prod.snd =
          (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :=
        tendsto_nhds_unique hlim1 hweak_ν
      exact congr_arg Subtype.val hpm_eq
    · -- Martingale property of μγ
      have hfst_id : Integrable (Prod.fst :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μγ := by
        have h := MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 2)
          γ.hasFiniteMoment (by norm_num) (by norm_num)
        refine Integrable.mono' (h.add (integrable_const 1)) continuous_fst.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ ?_)
        have h1 : ‖p.1‖ ≤ ‖p‖ ^ (2 : ℝ) + 1 := by
          rw [Real.rpow_two]
          nlinarith [norm_nonneg p.1, norm_nonneg p, norm_fst_le p]
        exact h1
      have hsnd_id : Integrable (Prod.snd :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μγ := by
        have h := MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 2)
          γ.hasFiniteMoment (by norm_num) (by norm_num)
        refine Integrable.mono' (h.add (integrable_const 1)) continuous_snd.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ ?_)
        have h1 : ‖p.2‖ ≤ ‖p‖ ^ (2 : ℝ) + 1 := by
          rw [Real.rpow_two]
          nlinarith [norm_nonneg p.2, norm_nonneg p, norm_snd_le p]
        exact h1
      refine isMartingaleCoupling_iff_forall_setIntegral_eq.mpr
        ⟨inferInstance, measurable_fst, hfst_id, hsnd_id, fun s hs ↦ ?_⟩
      -- Pass to limit in ∫ g(x) (y - x) dγ_n = 0 for bounded continuous g
      have hdiff_zero : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∃ B, ∀ x, |g x| ≤ B) →
          ∫ p, g p.1 • (p.2 - p.1) ∂μγ = 0 := by
        intro g hg ⟨B, hB⟩
        have hcont_gdiff : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            g p.1 • (p.2 - p.1)) :=
          (hg.comp continuous_fst).smul (continuous_snd.sub continuous_fst)
        have h0_seq : ∀ n, ∫ p, g p.1 • (p.2 - p.1) ∂((γs n : ProbabilityMeasure
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = 0 := by
          intro n
          set μn := ((γs n : ProbabilityMeasure
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
          have : IsProbabilityMeasure μn := inferInstance
          have hmcn := (hplan n).isMartingaleCoupling
          have hce := hmcn.condExp_ae_eq
          have h1_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              g p.1 • p.2) μn := by
            refine (hmcn.integrable_right.norm.const_mul (max B 0)).mono'
              ((hg.comp continuous_fst).smul continuous_snd).aestronglyMeasurable
              (Filter.Eventually.of_forall fun p ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((hB p.1).trans (le_max_left B 0)) (norm_nonneg _)
          have h2_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              g p.1 • p.1) μn := by
            refine (hmcn.integrable_left.norm.const_mul (max B 0)).mono'
              ((hg.comp continuous_fst).smul continuous_fst).aestronglyMeasurable
              (Filter.Eventually.of_forall fun p ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((hB p.1).trans (le_max_left B 0)) (norm_nonneg _)
          have hsub_int : ∫ p, g p.1 • (p.2 - p.1) ∂μn =
              (∫ p, g p.1 • p.2 ∂μn) - (∫ p, g p.1 • p.1 ∂μn) := by
            simpa [smul_sub] using integral_sub h1_int h2_int
          rw [hsub_int, sub_eq_zero]
          have hm_le : MeasurableSpace.comap (Prod.fst :
              EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) ≤
              (inferInstance : MeasurableSpace
                (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
            (measurable_fst : Measurable (Prod.fst :
              EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
              EuclideanSpace ℝ (Fin d))).comap_le
          have hg_aesm : AEStronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
              (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1) μn :=
            (hg.measurable.comp (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
          calc ∫ p, g p.1 • p.2 ∂μn
              = ∫ p, μn[fun q ↦ g q.1 • q.2 | MeasurableSpace.comap Prod.fst inferInstance] p ∂μn :=
                  (integral_condExp hm_le).symm
            _ = ∫ p, g p.1 • μn[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] p ∂μn := by
                  refine integral_congr_ae (condExp_smul_of_aestronglyMeasurable_left
                    hg_aesm h1_int hmcn.integrable_right)
            _ = ∫ p, g p.1 • p.1 ∂μn := by
                  refine integral_congr_ae (hce.mono fun p hp ↦ by dsimp only; rw [hp])
        have htend := MeasureTheory.tendsto_integral_of_tendsto_wassersteinSpace
          (p := 2) (by norm_num) hlim (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
          (q := 2) (C := max B 0 * 2) (by norm_num) (by norm_num) hcont_gdiff fun p ↦ ?_
        · have h0_fun : (fun n ↦ ∫ q, g q.1 • (q.2 - q.1) ∂((γs n : ProbabilityMeasure
              (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) = fun _ ↦ 0 :=
            funext h0_seq
          rw [h0_fun] at htend
          exact tendsto_nhds_unique htend tendsto_const_nhds
        · rw [norm_smul, Real.norm_eq_abs, dist_zero_right, Real.rpow_two]
          have hnorm_sub : ‖p.2 - p.1‖ ≤ 2 * (1 + ‖p‖ ^ 2) := by
            have h1 : ‖p.2 - p.1‖ ≤ ‖p.2‖ + ‖p.1‖ := norm_sub_le _ _
            have h2 : ‖p.1‖ ≤ 1 + ‖p‖ ^ 2 := by
              nlinarith [norm_nonneg p.1, norm_nonneg p, norm_fst_le p]
            have h3 : ‖p.2‖ ≤ 1 + ‖p‖ ^ 2 := by
              nlinarith [norm_nonneg p.2, norm_nonneg p, norm_snd_le p]
            linarith
          calc |g p.1| * ‖p.2 - p.1‖ ≤ max B 0 * (2 * (1 + ‖p‖ ^ 2)) :=
                mul_le_mul ((hB p.1).trans (le_max_left B 0)) hnorm_sub
                  (norm_nonneg _) (le_max_right B 0)
            _ = max B 0 * 2 * (1 + ‖p‖ ^ 2) := by ring
      -- Deduce setIntegral_eq on all measurable sets via closed-set bump approximation and π-λ
      have hset_closed : ∀ F : Set (EuclideanSpace ℝ (Fin d)), IsClosed F →
          ∫ p in Prod.fst ⁻¹' F, p.1 ∂μγ = ∫ p in Prod.fst ⁻¹' F, p.2 ∂μγ := by
        intro F hF
        rcases F.eq_empty_or_nonempty with rfl | hF_ne
        · simp
        let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
          max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F)
        have hg_cont : ∀ n, Continuous (g n) := fun n ↦
          continuous_const.max (continuous_const.sub
            (continuous_const.mul (Metric.continuous_infDist_pt F)))
        have hg_bound : ∀ n x, |g n x| ≤ 1 := by
          intro n x
          have h0 : 0 ≤ g n x := le_max_left 0 _
          have h1 : g n x ≤ 1 := max_le zero_le_one (by
            have : 0 ≤ ((n : ℝ) + 1) * Metric.infDist x F :=
              mul_nonneg (by positivity) Metric.infDist_nonneg
            linarith)
          rw [abs_of_nonneg h0]
          exact h1
        have hg_lim : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            Tendsto (fun n ↦ g n p.1 • (p.2 - p.1)) atTop
              (𝓝 ((Prod.fst ⁻¹' F).indicator (fun q ↦ q.2 - q.1) p)) := by
          intro p
          by_cases hpF : p.1 ∈ F
          · have h_ind : (Prod.fst ⁻¹' F).indicator (fun q ↦ q.2 - q.1) p = p.2 - p.1 :=
              Set.indicator_of_mem hpF _
            rw [h_ind]
            have h_eq : ∀ n, g n p.1 • (p.2 - p.1) = p.2 - p.1 := fun n ↦ by
              simp [g, Metric.infDist_zero_of_mem hpF]
            simp [h_eq]
          · have h_ind : (Prod.fst ⁻¹' F).indicator (fun q ↦ q.2 - q.1) p = 0 :=
              Set.indicator_of_notMem hpF _
            rw [h_ind]
            have hd_pos : 0 < Metric.infDist p.1 F :=
              (hF.notMem_iff_infDist_pos hF_ne).mp hpF
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist p.1 F)
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
            have hge1 : 1 ≤ ((n : ℝ) + 1) * Metric.infDist p.1 F := by
              rw [div_lt_iff₀ hd_pos] at hN
              have hleN : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
              nlinarith
            have hg0 : g n p.1 = 0 := max_eq_left (by linarith)
            simp [hg0]
        have hint_dom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ‖p.2 - p.1‖) μγ := (hsnd_id.sub hfst_id).norm
        have hcont_n : ∀ n, Continuous
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              g n p.1 • (p.2 - p.1)) := fun n ↦
          ((hg_cont n).comp continuous_fst).smul (continuous_snd.sub continuous_fst)
        have htend_int := tendsto_integral_of_dominated_convergence (fun p ↦ ‖p.2 - p.1‖)
          (fun n ↦ (hcont_n n).aestronglyMeasurable)
          hint_dom
          (fun n ↦ Filter.Eventually.of_forall fun p ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (hg_bound n p.1))
          (Filter.Eventually.of_forall hg_lim)
        have h_all_zero : (fun n ↦ ∫ p, g n p.1 • (p.2 - p.1) ∂μγ) = fun _ ↦ 0 :=
          funext fun n ↦ hdiff_zero (g n) (hg_cont n) ⟨1, hg_bound n⟩
        rw [h_all_zero] at htend_int
        have h_ind_zero : ∫ p, (Prod.fst ⁻¹' F).indicator (fun q ↦ q.2 - q.1) p ∂μγ = 0 :=
          tendsto_nhds_unique htend_int tendsto_const_nhds
        rw [integral_indicator (hF.measurableSet.preimage measurable_fst),
          integral_sub hsnd_id.integrableOn hfst_id.integrableOn, sub_eq_zero] at h_ind_zero
        exact h_ind_zero.symm
      -- Extend from closed sets to all Borel sets via induction_on_inter
      have h_eq_all : ∀ t : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet t →
          ∫ p in Prod.fst ⁻¹' t, p.1 ∂μγ = ∫ p in Prod.fst ⁻¹' t, p.2 ∂μγ := by
        intro t ht
        induction t, ht using MeasurableSpace.induction_on_inter
          (s := {U : Set (EuclideanSpace ℝ (Fin d)) | IsClosed U})
          (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
          isPiSystem_isClosed with
        | empty => simp
        | basic U hU => exact hset_closed U hU
        | compl U hU ih =>
            have h_all : ∫ p, p.1 ∂μγ = ∫ p, p.2 ∂μγ := by
              simpa using hset_closed univ isClosed_univ
            have hpre_compl :
                (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
                  EuclideanSpace ℝ (Fin d)) ⁻¹' Uᶜ = (Prod.fst ⁻¹' U)ᶜ := rfl
            rw [hpre_compl, ← add_right_cancel_iff (a := ∫ p in Prod.fst ⁻¹' U, p.1 ∂μγ),
              add_comm, integral_add_compl (hU.preimage measurable_fst) hfst_id, ih,
              add_comm, integral_add_compl (hU.preimage measurable_fst) hsnd_id, h_all]
        | iUnion f hdisj hf_meas ih =>
            let fst' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
                EuclideanSpace ℝ (Fin d) := Prod.fst
            have hpre_union : fst' ⁻¹' (⋃ i, f i) = ⋃ i, fst' ⁻¹' f i :=
              Set.preimage_iUnion
            have hpre_disj : Pairwise (Function.onFun Disjoint fun i ↦ fst' ⁻¹' f i) :=
              fun i j hij ↦ Disjoint.preimage fst' (hdisj hij)
            rw [hpre_union, integral_iUnion (fun i ↦ (hf_meas i).preimage measurable_fst)
              hpre_disj hfst_id.integrableOn,
              integral_iUnion (fun i ↦ (hf_meas i).preimage measurable_fst)
              hpre_disj hsnd_id.integrableOn]
            exact tsum_congr ih
      exact h_eq_all s hs
  -- Second, prove compactness of D via uniform 2-moment tail tightness
  rw [← hD_closed.closure_eq]
  refine (TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).2 fun ε hε ↦ ?_
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨1, fun _ _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  -- Extract uniform 2-moment bound and tail bound on C
  have hC_crit := (TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (0 : EuclideanSpace ℝ (Fin d))).1 (hC.isClosed.closure_eq ▸ hC)
  obtain ⟨R_one, hR_one⟩ := hC_crit 1 zero_lt_one
  let M : ℝ := (R_one : ℝ) ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  have hC_mom : ∀ ν ∈ C, ∫ y, ‖y‖ ^ 2 ∂((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) ≤ M := by
    intro ν hνC
    set μν := ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
    have hint_y2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) μν := by
      simpa [Real.rpow_two] using
        MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 2)
          ν.hasFiniteMoment (by norm_num) (by norm_num)
    let A := {y : EuclideanSpace ℝ (Fin d) | (R_one : ℝ≥0∞) ≤ edist 0 y}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const (measurable_edist.comp
      (measurable_const.prodMk measurable_id))
    have h_split : ∫ y, ‖y‖ ^ 2 ∂μν =
        (∫ y in Aᶜ, ‖y‖ ^ 2 ∂μν) + (∫ y in A, ‖y‖ ^ 2 ∂μν) :=
      (integral_add_compl hA_meas hint_y2).symm.trans (add_comm _ _)
    have h_in : ∫ y in Aᶜ, ‖y‖ ^ 2 ∂μν ≤ (R_one : ℝ) ^ 2 := by
      have hle_on : ∀ y ∈ Aᶜ, ‖y‖ ^ 2 ≤ (R_one : ℝ) ^ 2 := by
        intro y hy
        simp only [A, mem_compl_iff, mem_ofPred_eq, not_le, edist_zero_left] at hy
        have hy_real : ‖y‖ < (R_one : ℝ) := by exact_mod_cast hy
        exact pow_le_pow_left₀ (norm_nonneg _) hy_real.le 2
      have hprob1 : μν.real Aᶜ ≤ 1 := by
        simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μν))
      calc ∫ y in Aᶜ, ‖y‖ ^ 2 ∂μν
          ≤ ∫ _ in Aᶜ, (R_one : ℝ) ^ 2 ∂μν :=
            setIntegral_mono_on hint_y2.integrableOn (integrable_const _) hA_meas.compl hle_on
        _ = (μν.real Aᶜ) * (R_one : ℝ) ^ 2 := by simp
        _ ≤ 1 * (R_one : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hprob1 (sq_nonneg _)
        _ = (R_one : ℝ) ^ 2 := one_mul _
    have hA_nndist : {y : EuclideanSpace ℝ (Fin d) | R_one ≤ nndist 0 y} = A := by
      ext y; simp [A, edist_nndist]
    have h_out_lint : ∫⁻ y in A, edist 0 y ^ 2 ∂μν ≤ 1 := by
      rw [← hA_nndist]
      simpa using hR_one ν hνC
    have h_out : ∫ y in A, ‖y‖ ^ 2 ∂μν ≤ 1 := by
      have hconv : ∫⁻ y in A, ENNReal.ofReal (‖y‖ ^ 2) ∂μν =
          ∫⁻ y in A, edist 0 y ^ 2 ∂μν := by
        refine setLIntegral_congr_fun hA_meas fun y _ ↦ ?_
        rw [edist_zero_left, ← coe_nnNorm, ENNReal.ofReal_pow (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal]
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint_y2.restrict.aestronglyMeasurable, hconv]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top h_out_lint).trans_eq ENNReal.toReal_one
    linarith
  let δ : ℝ := ε.toReal / 8
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R_δ, hR_δ⟩ := hC_crit (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
  let K₀ : ℝ := max ((R_δ : ℝ) ^ 2 + 1) (max (M / δ + 1) 1)
  have hK₀_pos : 0 < K₀ :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  let R : ℝ≥0 := ⟨2 * K₀, by positivity⟩
  refine ⟨R, fun γ hγD ↦ ?_⟩
  obtain ⟨ν, hνC, hplan⟩ := hγD
  set μγ := ((γ : ProbabilityMeasure
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
  set μν := ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)))
  -- Convert setLIntegral of edist^2 to Bochner setIntegral of ‖p‖^2
  let E_tail := {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
    (R : ℝ≥0∞) ≤ edist 0 p}
  have hE_nndist : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      R ≤ nndist 0 p} = E_tail := by
    ext p; simp [E_tail, edist_nndist]
  rw [hE_nndist]
  have hE_meas : MeasurableSet E_tail := measurableSet_le measurable_const
    (measurable_edist.comp (measurable_const.prodMk measurable_id))
  have hint_p2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p‖ ^ 2) μγ := by
    simpa [Real.rpow_two] using
      MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 2)
        γ.hasFiniteMoment (by norm_num) (by norm_num)
  have hint_x2 := integrable_of_hasFiniteMoment_two γ.hasFiniteMoment
    (continuous_fst.norm.pow 2) (C := 1) fun p ↦ by
      dsimp only [Pi.pow_apply]
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      nlinarith [norm_nonneg p.1, norm_nonneg p, norm_fst_le p]
  have hint_y2 := integrable_of_hasFiniteMoment_two γ.hasFiniteMoment
    (continuous_snd.norm.pow 2) (C := 1) fun p ↦ by
      dsimp only [Pi.pow_apply]
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      nlinarith [norm_nonneg p.2, norm_nonneg p, norm_snd_le p]
  -- Conditional L2 bound: ∫_{x ∈ s} ‖p.1‖^2 dγ ≤ ∫_{x ∈ s} ‖p.2‖^2 dγ via coordinate condExp
  have h_x2_le_y2_set : ∀ {s : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet s →
      ∫ p in Prod.fst ⁻¹' s, ‖p.1‖ ^ 2 ∂μγ ≤ ∫ p in Prod.fst ⁻¹' s, ‖p.2‖ ^ 2 ∂μγ := by
    intro s hs
    have hmc := hplan.isMartingaleCoupling
    have hm_le : MeasurableSpace.comap (Prod.fst :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) ≤
        (inferInstance : MeasurableSpace
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
      (measurable_fst : Measurable (Prod.fst :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d))).comap_le
    let fst' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) := Prod.fst
    have hpre_m : MeasurableSet[MeasurableSpace.comap fst' inferInstance] (fst' ⁻¹' s) :=
      ⟨s, hs, rfl⟩
    have hcoord_le : ∀ i : Fin d,
        ∫ p in Prod.fst ⁻¹' s, p.1 i * p.1 i ∂μγ ≤
          ∫ p in Prod.fst ⁻¹' s, p.2 i * p.2 i ∂μγ := by
      intro i
      let projI : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
      have hint_12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.1 i * p.2 i) μγ := by
        refine integrable_of_hasFiniteMoment_two γ.hasFiniteMoment
          ((projI.continuous.comp continuous_fst).mul (projI.continuous.comp continuous_snd))
          (C := 1) fun p ↦ ?_
        rw [abs_mul, one_mul]
        have hx_i : |p.1 i| ≤ ‖p‖ := (PiLp.norm_apply_le p.1 i).trans (norm_fst_le p)
        have hy_i : |p.2 i| ≤ ‖p‖ := (PiLp.norm_apply_le p.2 i).trans (norm_snd_le p)
        nlinarith [abs_nonneg (p.1 i), abs_nonneg (p.2 i), norm_nonneg p]
      have hint_11 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.1 i * p.1 i) μγ := by
        refine integrable_of_hasFiniteMoment_two γ.hasFiniteMoment
          ((projI.continuous.comp continuous_fst).mul (projI.continuous.comp continuous_fst))
          (C := 1) fun p ↦ ?_
        rw [abs_mul, one_mul]
        have hx_i : |p.1 i| ≤ ‖p‖ := (PiLp.norm_apply_le p.1 i).trans (norm_fst_le p)
        nlinarith [abs_nonneg (p.1 i), norm_nonneg p]
      have hint_22 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.2 i * p.2 i) μγ := by
        refine integrable_of_hasFiniteMoment_two γ.hasFiniteMoment
          ((projI.continuous.comp continuous_snd).mul (projI.continuous.comp continuous_snd))
          (C := 1) fun p ↦ ?_
        rw [abs_mul, one_mul]
        have hy_i : |p.2 i| ≤ ‖p‖ := (PiLp.norm_apply_le p.2 i).trans (norm_snd_le p)
        nlinarith [abs_nonneg (p.2 i), norm_nonneg p]
      have hy_i_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.2 i) μγ := projI.integrable_comp hmc.integrable_right
      have hx_i_aesm : AEStronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 i) μγ :=
        (projI.measurable.comp (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
      have hce_i : μγ[fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 i |
          MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μγ] fun p ↦ p.1 i := by
        have hce_proj := projI.comp_condExp_comm
          (m := MeasurableSpace.comap Prod.fst inferInstance) hmc.integrable_right
        exact hce_proj.symm.trans (hmc.condExp_ae_eq.mono fun p hp ↦ congr_arg projI hp)
      have hcoord_eq : ∫ p in Prod.fst ⁻¹' s, p.1 i * p.2 i ∂μγ =
          ∫ p in Prod.fst ⁻¹' s, p.1 i * p.1 i ∂μγ := by
        calc ∫ p in Prod.fst ⁻¹' s, p.1 i * p.2 i ∂μγ
            = ∫ p in Prod.fst ⁻¹' s,
                μγ[fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 i * q.2 i |
                  MeasurableSpace.comap Prod.fst inferInstance] p ∂μγ :=
                (setIntegral_condExp hm_le hint_12 hpre_m).symm
          _ = ∫ p in Prod.fst ⁻¹' s, p.1 i *
                μγ[fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.2 i |
                  MeasurableSpace.comap Prod.fst inferInstance] p ∂μγ := by
                refine setIntegral_congr_ae (hs.preimage measurable_fst) ?_
                exact (condExp_smul_of_aestronglyMeasurable_left hx_i_aesm hint_12 hy_i_int).mono
                  fun p hp _ ↦ hp
          _ = ∫ p in Prod.fst ⁻¹' s, p.1 i * p.1 i ∂μγ := by
                refine setIntegral_congr_ae (hs.preimage measurable_fst) ?_
                exact hce_i.mono fun p hp _ ↦ by dsimp only; rw [hp]
      have hnonneg : 0 ≤ ∫ p in Prod.fst ⁻¹' s,
          (p.2 i * p.2 i - 2 * (p.1 i * p.2 i) + p.1 i * p.1 i) ∂μγ :=
        setIntegral_nonneg (hs.preimage measurable_fst) fun p _ ↦ by
          nlinarith [sq_nonneg (p.2 i - p.1 i)]
      have hint_2_12 : IntegrableOn
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ 2 * (p.1 i * p.2 i))
          (Prod.fst ⁻¹' s) μγ := hint_12.integrableOn.const_mul 2
      have hsplit : ∫ p in Prod.fst ⁻¹' s,
          (p.2 i * p.2 i - 2 * (p.1 i * p.2 i) + p.1 i * p.1 i) ∂μγ =
          (∫ p in Prod.fst ⁻¹' s, p.2 i * p.2 i ∂μγ -
            2 * ∫ p in Prod.fst ⁻¹' s, p.1 i * p.2 i ∂μγ) +
          ∫ p in Prod.fst ⁻¹' s, p.1 i * p.1 i ∂μγ := by
        refine (integral_add (hint_22.integrableOn.sub hint_2_12) hint_11.integrableOn).trans ?_
        congr 1
        exact (integral_sub hint_22.integrableOn hint_2_12).trans (by rw [integral_const_mul])
      rw [hsplit, hcoord_eq] at hnonneg
      linarith
    have h_sum_set : ∀ (t : Finset (Fin d))
        (f : Fin d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ i ∈ t, Integrable (f i) (μγ.restrict (Prod.fst ⁻¹' s))) →
        Integrable (fun p ↦ ∑ i ∈ t, f i p) (μγ.restrict (Prod.fst ⁻¹' s)) ∧
          ∫ p in Prod.fst ⁻¹' s, ∑ i ∈ t, f i p ∂μγ =
            ∑ i ∈ t, ∫ p in Prod.fst ⁻¹' s, f i p ∂μγ := by
      intro t f hf
      induction t using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          exact ⟨integrable_zero _ _ _, integral_zero _ ℝ⟩
      | @insert a t ha ih =>
          obtain ⟨hint_t, heq_t⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
          have ha_int := hf a (Finset.mem_insert_self a t)
          simp only [Finset.sum_insert ha]
          exact ⟨ha_int.add hint_t, (integral_add ha_int hint_t).trans (by rw [heq_t])⟩
    have h1_sum : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.1‖ ^ 2 = ∑ i : Fin d, p.1 i * p.1 i := fun p ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp [sq]
    have h2_sum : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.2‖ ^ 2 = ∑ i : Fin d, p.2 i * p.2 i := fun p ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp [sq]
    simp_rw [h1_sum, h2_sum]
    have hint1 : ∀ i : Fin d, IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 i * p.1 i)
        (Prod.fst ⁻¹' s) μγ := fun i ↦
      (integrable_of_hasFiniteMoment_two γ.hasFiniteMoment
        (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
          continuous_fst).mul
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
            continuous_fst))
        (C := 1) fun p ↦ by
          change |p.1 i * p.1 i| ≤ 1 * (1 + ‖p‖ ^ 2)
          rw [abs_mul, one_mul]
          have hx_i := (PiLp.norm_apply_le p.1 i).trans (norm_fst_le p)
          rw [Real.norm_eq_abs] at hx_i
          nlinarith [abs_nonneg (p.1 i), norm_nonneg p]).integrableOn
    have hint2 : ∀ i : Fin d, IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 i * p.2 i)
        (Prod.fst ⁻¹' s) μγ := fun i ↦
      (integrable_of_hasFiniteMoment_two γ.hasFiniteMoment
        (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
          continuous_snd).mul
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
            continuous_snd))
        (C := 1) fun p ↦ by
          change |p.2 i * p.2 i| ≤ 1 * (1 + ‖p‖ ^ 2)
          rw [abs_mul, one_mul]
          have hy_i := (PiLp.norm_apply_le p.2 i).trans (norm_snd_le p)
          rw [Real.norm_eq_abs] at hy_i
          nlinarith [abs_nonneg (p.2 i), norm_nonneg p]).integrableOn
    rw [(h_sum_set Finset.univ _ (fun i _ ↦ hint1 i)).2,
      (h_sum_set Finset.univ _ (fun i _ ↦ hint2 i)).2]
    exact Finset.sum_le_sum fun i _ ↦ hcoord_le i
  -- Global second moment bound ∫ ‖p.1‖^2 dγ ≤ M and tail bound on E_tail
  have hy_all : ∫ p, ‖p.2‖ ^ 2 ∂μγ = ∫ y, ‖y‖ ^ 2 ∂μν := by
    rw [← hplan.map_snd_eq]
    simpa using (integral_map measurable_snd.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable (μ := μγ)).symm
  have hx_all_le_M : ∫ p, ‖p.1‖ ^ 2 ∂μγ ≤ M := by
    have h := h_x2_le_y2_set MeasurableSet.univ
    simp only [Set.preimage_univ, Measure.restrict_univ] at h
    linarith [hC_mom ν hνC]
  -- Bound ∫_{E_tail} ‖p‖^2 dγ ≤ 2 * (∫_{‖p.1‖ ≥ K₀} ‖p.1‖^2 + ∫_{‖p.2‖ ≥ K₀} ‖p.2‖^2)
  let Sx := {x : EuclideanSpace ℝ (Fin d) | K₀ ≤ ‖x‖}
  let Sy := {y : EuclideanSpace ℝ (Fin d) | K₀ ≤ ‖y‖}
  have hSx_meas : MeasurableSet Sx := measurableSet_le measurable_const continuous_norm.measurable
  have hSy_meas : MeasurableSet Sy := measurableSet_le measurable_const continuous_norm.measurable
  have h_y_tail : ∫ y in Sy, ‖y‖ ^ 2 ∂μν ≤ δ := by
    let B_δ := {y : EuclideanSpace ℝ (Fin d) | (R_δ : ℝ≥0∞) ≤ edist 0 y}
    have hB_meas : MeasurableSet B_δ := measurableSet_le measurable_const (measurable_edist.comp
      (measurable_const.prodMk measurable_id))
    have hSy_sub : Sy ⊆ B_δ := by
      intro y hy
      simp only [Sy, mem_ofPred_eq] at hy
      simp only [B_δ, mem_ofPred_eq, edist_zero_left]
      have hK_ge : (R_δ : ℝ) ≤ K₀ := by
        have h1 : (R_δ : ℝ) ≤ (R_δ : ℝ) ^ 2 + 1 := by nlinarith [R_δ.coe_nonneg]
        exact h1.trans (le_max_left _ _)
      exact_mod_cast hK_ge.trans hy
    have hconv : ∫⁻ y in B_δ, ENNReal.ofReal (‖y‖ ^ 2) ∂μν =
        ∫⁻ y in B_δ, edist 0 y ^ 2 ∂μν := by
      refine setLIntegral_congr_fun hB_meas fun y _ ↦ ?_
      rw [edist_zero_left, ← coe_nnNorm, ENNReal.ofReal_pow (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]
    have hB_nndist : {y : EuclideanSpace ℝ (Fin d) | R_δ ≤ nndist 0 y} = B_δ := by
      ext y; simp [B_δ, edist_nndist]
    have hRδ_B : ∫⁻ y in B_δ, edist 0 y ^ 2 ∂μν ≤ ENNReal.ofReal δ := by
      rw [← hB_nndist]
      simpa using hR_δ ν hνC
    have hint_y2_ν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) μν := by
      simpa [Real.rpow_two] using
        MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 2)
          ν.hasFiniteMoment (by norm_num) (by norm_num)
    have hB_int : ∫ y in B_δ, ‖y‖ ^ 2 ∂μν ≤ δ := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint_y2_ν.restrict.aestronglyMeasurable, hconv]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRδ_B).trans_eq
        (ENNReal.toReal_ofReal hδ_pos.le)
    exact (setIntegral_mono_set hint_y2_ν.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hp ↦ hSy_sub hp)).trans hB_int
  -- Also ∫_{‖y‖^2 ≥ K₀} ‖y‖^2 dν ≤ δ because √K₀ ≥ R_δ
  let Sy_sqrt := {y : EuclideanSpace ℝ (Fin d) | K₀ ≤ ‖y‖ ^ 2}
  have hSy_sqrt_meas : MeasurableSet Sy_sqrt :=
    measurableSet_le measurable_const (continuous_norm.pow 2).measurable
  have h_y_sqrt_tail : ∫ y in Sy_sqrt, ‖y‖ ^ 2 ∂μν ≤ δ := by
    let B_δ := {y : EuclideanSpace ℝ (Fin d) | (R_δ : ℝ≥0∞) ≤ edist 0 y}
    have hB_meas : MeasurableSet B_δ := measurableSet_le measurable_const (measurable_edist.comp
      (measurable_const.prodMk measurable_id))
    have hSub : Sy_sqrt ⊆ B_δ := by
      intro y hy
      simp only [Sy_sqrt, mem_ofPred_eq] at hy
      simp only [B_δ, mem_ofPred_eq, edist_zero_left]
      have hK_ge : (R_δ : ℝ) ^ 2 + 1 ≤ K₀ := le_max_left _ _
      by_contra hlt
      push Not at hlt
      have hlt_real : ‖y‖ < (R_δ : ℝ) := by exact_mod_cast hlt
      nlinarith [norm_nonneg y, R_δ.coe_nonneg]
    have hint_y2_ν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) μν := by
      simpa [Real.rpow_two] using
        MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 2)
          ν.hasFiniteMoment (by norm_num) (by norm_num)
    have hconv : ∫⁻ y in B_δ, ENNReal.ofReal (‖y‖ ^ 2) ∂μν =
        ∫⁻ y in B_δ, edist 0 y ^ 2 ∂μν := by
      refine setLIntegral_congr_fun hB_meas fun y _ ↦ ?_
      rw [edist_zero_left, ← coe_nnNorm, ENNReal.ofReal_pow (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]
    have hB_nndist : {y : EuclideanSpace ℝ (Fin d) | R_δ ≤ nndist 0 y} = B_δ := by
      ext y; simp [B_δ, edist_nndist]
    have hRδ_B : ∫⁻ y in B_δ, edist 0 y ^ 2 ∂μν ≤ ENNReal.ofReal δ := by
      rw [← hB_nndist]
      simpa using hR_δ ν hνC
    have hB_int : ∫ y in B_δ, ‖y‖ ^ 2 ∂μν ≤ δ := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint_y2_ν.restrict.aestronglyMeasurable, hconv]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRδ_B).trans_eq
        (ENNReal.toReal_ofReal hδ_pos.le)
    exact (setIntegral_mono_set hint_y2_ν.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hp ↦ hSub hp)).trans hB_int
  -- Bound ∫_{p.1 ∈ Sx} ‖p.1‖^2 dγ ≤ ∫_{p.1 ∈ Sx} ‖p.2‖^2 dγ ≤ 2 δ
  have h_x_tail : ∫ p in Prod.fst ⁻¹' Sx, ‖p.1‖ ^ 2 ∂μγ ≤ 2 * δ := by
    have h1 := h_x2_le_y2_set hSx_meas
    let A1 := (Prod.fst ⁻¹' Sx) ∩ (Prod.snd ⁻¹' Sy_sqrtᶜ)
    let A2 : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := Prod.snd ⁻¹' Sy_sqrt
    have hA1_meas : MeasurableSet A1 :=
      (hSx_meas.preimage measurable_fst).inter (hSy_sqrt_meas.compl.preimage measurable_snd)
    have hA2_meas : MeasurableSet A2 := hSy_sqrt_meas.preimage measurable_snd
    have h_sub_union : Prod.fst ⁻¹' Sx ⊆ A1 ∪ A2 := by
      intro p hp
      by_cases hp2 : p.2 ∈ Sy_sqrt
      · exact Or.inr hp2
      · exact Or.inl ⟨hp, hp2⟩
    have h_int_A1 : ∫ p in A1, ‖p.2‖ ^ 2 ∂μγ ≤ δ := by
      have hprob_Sx : K₀ ^ 2 * μγ.real (Prod.fst ⁻¹' Sx) ≤ M := by
        have hle_on : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            p ∈ Prod.fst ⁻¹' Sx → K₀ ^ 2 ≤ ‖p.1‖ ^ 2 := by
          intro p hp
          simp only [mem_preimage, Sx, mem_ofPred_eq] at hp
          exact pow_le_pow_left₀ hK₀_pos.le hp 2
        calc K₀ ^ 2 * μγ.real (Prod.fst ⁻¹' Sx)
            = ∫ _ in Prod.fst ⁻¹' Sx, K₀ ^ 2 ∂μγ := by simp [mul_comm]
          _ ≤ ∫ p in Prod.fst ⁻¹' Sx, ‖p.1‖ ^ 2 ∂μγ :=
              setIntegral_mono_on (integrable_const _) hint_x2.integrableOn
                (hSx_meas.preimage measurable_fst) hle_on
          _ ≤ ∫ p, ‖p.1‖ ^ 2 ∂μγ :=
              setIntegral_le_integral hint_x2 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          _ ≤ M := hx_all_le_M
      have hprob_A1 : μγ.real A1 ≤ μγ.real (Prod.fst ⁻¹' Sx) :=
        measureReal_mono inter_subset_left
      have hbound_A1 : ∀ p ∈ A1, ‖p.2‖ ^ 2 ≤ K₀ := by
        intro p hp
        have hnot : ¬ K₀ ≤ ‖p.2‖ ^ 2 := hp.2
        linarith
      have hK_ge : M / δ + 1 ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
      calc ∫ p in A1, ‖p.2‖ ^ 2 ∂μγ
          ≤ ∫ _ in A1, K₀ ∂μγ :=
            setIntegral_mono_on hint_y2.integrableOn (integrable_const _) hA1_meas hbound_A1
        _ = K₀ * μγ.real A1 := by simp [mul_comm]
        _ ≤ K₀ * μγ.real (Prod.fst ⁻¹' Sx) :=
            mul_le_mul_of_nonneg_left hprob_A1 hK₀_pos.le
        _ ≤ K₀ * (M / K₀ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hK₀_pos.le
            rw [le_div_iff₀' (sq_pos_of_pos hK₀_pos)]
            exact hprob_Sx
        _ = M / K₀ := by field_simp [hK₀_pos.ne']
        _ ≤ δ := by
            rw [div_le_iff₀ hK₀_pos]
            have hK_ge1 : M / δ ≤ K₀ := (le_add_of_nonneg_right zero_le_one).trans hK_ge
            rw [div_le_iff₀ hδ_pos, mul_comm] at hK_ge1
            exact hK_ge1
    have h_int_A2 : ∫ p in A2, ‖p.2‖ ^ 2 ∂μγ ≤ δ := by
      have heq : ∫ p in A2, ‖p.2‖ ^ 2 ∂μγ = ∫ y in Sy_sqrt, ‖y‖ ^ 2 ∂μν := by
        rw [← hplan.map_snd_eq]
        exact (setIntegral_map hSy_sqrt_meas (continuous_norm.pow 2).aestronglyMeasurable
          measurable_snd.aemeasurable).symm
      rw [heq]
      exact h_y_sqrt_tail
    calc ∫ p in Prod.fst ⁻¹' Sx, ‖p.1‖ ^ 2 ∂μγ
        ≤ ∫ p in Prod.fst ⁻¹' Sx, ‖p.2‖ ^ 2 ∂μγ := h1
      _ ≤ ∫ p in A1 ∪ A2, ‖p.2‖ ^ 2 ∂μγ :=
          setIntegral_mono_set hint_y2.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall fun _ hp ↦ h_sub_union hp)
      _ ≤ (∫ p in A1, ‖p.2‖ ^ 2 ∂μγ) + (∫ p in A2, ‖p.2‖ ^ 2 ∂μγ) := by
          have hdisj_A : Disjoint A1 A2 := Set.disjoint_left.mpr fun _ hp1 hp2 ↦ hp1.2 hp2
          exact (setIntegral_union hdisj_A hA2_meas
            hint_y2.integrableOn hint_y2.integrableOn).le
      _ ≤ δ + δ := add_le_add h_int_A1 h_int_A2
      _ = 2 * δ := by ring
  -- Combine on E_tail ⊆ (Prod.fst ⁻¹' Sx) ∪ (Prod.snd ⁻¹' Sy)
  have hE_sub : E_tail ⊆ (Prod.fst ⁻¹' Sx) ∪ (Prod.snd ⁻¹' Sy) := by
    intro p hp
    simp only [E_tail, mem_ofPred_eq, edist_zero_left] at hp
    have hp_real : (R : ℝ) ≤ ‖p‖ := by exact_mod_cast hp
    by_cases hp1 : K₀ ≤ ‖p.1‖
    · exact Or.inl hp1
    · push Not at hp1
      refine Or.inr ?_
      simp only [mem_preimage, Sy, mem_ofPred_eq]
      have hnorm_p : ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ := by
        have h1 := norm_fst_le p
        have h2 := norm_snd_le p
        exact (Prod.norm_def p).le.trans (max_le (by linarith [norm_nonneg p.2])
          (by linarith [norm_nonneg p.1]))
      have hR_val : (R : ℝ) = 2 * K₀ := rfl
      linarith
  have h_p2_bound : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    intro p
    rw [Prod.norm_def]
    rcases le_total ‖p.1‖ ‖p.2‖ with h12 | h21
    · rw [max_eq_right h12]
      nlinarith [sq_nonneg ‖p.1‖]
    · rw [max_eq_left h21]
      nlinarith [sq_nonneg ‖p.2‖]
  have h_union_le : ∀ {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
      {A B : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))},
      MeasurableSet A → MeasurableSet B → Integrable f μγ → (∀ p, 0 ≤ f p) →
      ∫ p in A ∪ B, f p ∂μγ ≤ (∫ p in A, f p ∂μγ) + (∫ p in B, f p ∂μγ) := by
    intro f A B hA hB hf hnonneg
    calc ∫ p in A ∪ B, f p ∂μγ
        = ∫ p in A ∪ (B \ A), f p ∂μγ := by rw [union_sdiff_self]
      _ = (∫ p in A, f p ∂μγ) + (∫ p in B \ A, f p ∂μγ) :=
          setIntegral_union disjoint_sdiff_self_right (hB.diff hA)
            hf.integrableOn hf.integrableOn
      _ ≤ (∫ p in A, f p ∂μγ) + (∫ p in B, f p ∂μγ) :=
          add_le_add_right (setIntegral_mono_set hf.integrableOn
            (Filter.Eventually.of_forall hnonneg)
            (Filter.Eventually.of_forall fun _ hp ↦ sdiff_subset hp)) _
  have h_int_E : ∫ p in E_tail, ‖p‖ ^ 2 ∂μγ ≤ 6 * δ := by
    let U := (Prod.fst ⁻¹' Sx) ∪ (Prod.snd ⁻¹' Sy)
    have hU_meas : MeasurableSet U :=
      (hSx_meas.preimage measurable_fst).union (hSy_meas.preimage measurable_snd)
    have h_U_bound : ∫ p in U, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∂μγ ≤ 6 * δ := by
      have h_fst_U : ∫ p in U, ‖p.1‖ ^ 2 ∂μγ ≤ 3 * δ := by
        have h_diff_sub : U \ (Prod.fst ⁻¹' Sx) ⊆ Prod.snd ⁻¹' Sy := by
          rintro p ⟨hpU, hpnot⟩
          rcases hpU with hp1 | hp2
          · exact absurd hp1 hpnot
          · exact hp2
        have h_diff_x : ∫ p in U \ (Prod.fst ⁻¹' Sx), ‖p.1‖ ^ 2 ∂μγ ≤ δ := by
          have hpt : ∀ p ∈ U \ (Prod.fst ⁻¹' Sx), ‖p.1‖ ^ 2 ≤ ‖p.2‖ ^ 2 := by
            rintro p ⟨hpU, hpnot⟩
            have hp2 : K₀ ≤ ‖p.2‖ := by
              rcases hpU with hp1 | hp2
              · exact absurd hp1 hpnot
              · exact hp2
            have hp1 : ‖p.1‖ < K₀ := not_le.mp hpnot
            nlinarith [norm_nonneg p.1, norm_nonneg p.2]
          have hmap : μγ.map Prod.snd = μν := hplan.map_snd_eq
          calc ∫ p in U \ (Prod.fst ⁻¹' Sx), ‖p.1‖ ^ 2 ∂μγ
              ≤ ∫ p in U \ (Prod.fst ⁻¹' Sx), ‖p.2‖ ^ 2 ∂μγ :=
                setIntegral_mono_on hint_x2.integrableOn hint_y2.integrableOn
                  (hU_meas.diff (hSx_meas.preimage measurable_fst)) hpt
            _ ≤ ∫ p in Prod.snd ⁻¹' Sy, ‖p.2‖ ^ 2 ∂μγ :=
                setIntegral_mono_set hint_y2.integrableOn
                  (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                  (Filter.Eventually.of_forall fun _ hp ↦ h_diff_sub hp)
            _ = ∫ y in Sy, ‖y‖ ^ 2 ∂μν := by
                rw [← hmap]
                exact (setIntegral_map hSy_meas (continuous_norm.pow 2).aestronglyMeasurable
                  measurable_snd.aemeasurable).symm
            _ ≤ δ := h_y_tail
        have h_split_x : ∫ p in U, ‖p.1‖ ^ 2 ∂μγ ≤
            (∫ p in Prod.fst ⁻¹' Sx, ‖p.1‖ ^ 2 ∂μγ) +
              (∫ p in U \ (Prod.fst ⁻¹' Sx), ‖p.1‖ ^ 2 ∂μγ) := by
          have hunion : U ⊆ (Prod.fst ⁻¹' Sx) ∪ (U \ (Prod.fst ⁻¹' Sx)) := fun p hp ↦ by
            by_cases hp1 : p ∈ Prod.fst ⁻¹' Sx
            · exact Or.inl hp1
            · exact Or.inr ⟨hp, hp1⟩
          exact (setIntegral_mono_set hint_x2.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall fun _ hp ↦ hunion hp)).trans
            (h_union_le (hSx_meas.preimage measurable_fst)
              (hU_meas.diff (hSx_meas.preimage measurable_fst))
              hint_x2 fun _ ↦ sq_nonneg _)
        linarith
      have h_snd_U : ∫ p in U, ‖p.2‖ ^ 2 ∂μγ ≤ 3 * δ := by
        have hmap : μγ.map Prod.snd = μν := hplan.map_snd_eq
        have h_snd_Sy : ∫ p in Prod.snd ⁻¹' Sy, ‖p.2‖ ^ 2 ∂μγ ≤ δ := by
          have h_eq : ∫ p in Prod.snd ⁻¹' Sy, ‖p.2‖ ^ 2 ∂μγ = ∫ y in Sy, ‖y‖ ^ 2 ∂μν := by
            rw [← hmap]
            simpa using (setIntegral_map hSy_meas
              (continuous_norm.pow 2).aestronglyMeasurable measurable_snd.aemeasurable).symm
          exact h_eq.trans_le h_y_tail
        have h_snd_Sx : ∫ p in Prod.fst ⁻¹' Sx, ‖p.2‖ ^ 2 ∂μγ ≤ 2 * δ := by
          let A1 := (Prod.fst ⁻¹' Sx) ∩ (Prod.snd ⁻¹' Sy_sqrtᶜ)
          let A2 : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
            Prod.snd ⁻¹' Sy_sqrt
          have hA1_meas : MeasurableSet A1 :=
            (hSx_meas.preimage measurable_fst).inter (hSy_sqrt_meas.compl.preimage measurable_snd)
          have hA2_meas : MeasurableSet A2 := hSy_sqrt_meas.preimage measurable_snd
          have h_sub_union : Prod.fst ⁻¹' Sx ⊆ A1 ∪ A2 := fun p hp ↦
            if hp2 : p.2 ∈ Sy_sqrt then Or.inr hp2 else Or.inl ⟨hp, hp2⟩
          have h1_bound : ∫ p in A1, ‖p.2‖ ^ 2 ∂μγ ≤ δ := by
            have hprob_Sx : K₀ ^ 2 * μγ.real (Prod.fst ⁻¹' Sx) ≤ M := by
              have hle_on : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
                  p ∈ Prod.fst ⁻¹' Sx → K₀ ^ 2 ≤ ‖p.1‖ ^ 2 := by
                intro p hp
                simp only [mem_preimage, Sx, mem_ofPred_eq] at hp
                exact pow_le_pow_left₀ hK₀_pos.le hp 2
              calc K₀ ^ 2 * μγ.real (Prod.fst ⁻¹' Sx)
                  = ∫ _ in Prod.fst ⁻¹' Sx, K₀ ^ 2 ∂μγ := by simp [mul_comm]
                _ ≤ ∫ p in Prod.fst ⁻¹' Sx, ‖p.1‖ ^ 2 ∂μγ :=
                    setIntegral_mono_on (integrable_const _) hint_x2.integrableOn
                      (hSx_meas.preimage measurable_fst) hle_on
                _ ≤ ∫ p, ‖p.1‖ ^ 2 ∂μγ :=
                    setIntegral_le_integral hint_x2
                      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                _ ≤ M := hx_all_le_M
            have hK_ge : M / δ + 1 ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
            calc ∫ p in A1, ‖p.2‖ ^ 2 ∂μγ
                ≤ ∫ _ in A1, K₀ ∂μγ :=
                  setIntegral_mono_on hint_y2.integrableOn (integrable_const _) hA1_meas
                    (fun p hp ↦ by have : ¬ K₀ ≤ ‖p.2‖ ^ 2 := hp.2; linarith)
              _ = K₀ * μγ.real A1 := by simp [mul_comm]
              _ ≤ K₀ * μγ.real (Prod.fst ⁻¹' Sx) :=
                  mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) hK₀_pos.le
              _ ≤ K₀ * (M / K₀ ^ 2) := by
                  refine mul_le_mul_of_nonneg_left ?_ hK₀_pos.le
                  rw [le_div_iff₀' (sq_pos_of_pos hK₀_pos)]
                  exact hprob_Sx
              _ = M / K₀ := by field_simp [hK₀_pos.ne']
              _ ≤ δ := by
                  rw [div_le_iff₀ hK₀_pos]
                  have hK_ge1 : M / δ ≤ K₀ := (le_add_of_nonneg_right zero_le_one).trans hK_ge
                  rw [div_le_iff₀ hδ_pos, mul_comm] at hK_ge1
                  exact hK_ge1
          have h2_bound : ∫ p in A2, ‖p.2‖ ^ 2 ∂μγ ≤ δ := by
            have h_eq : ∫ p in Prod.snd ⁻¹' Sy_sqrt, ‖p.2‖ ^ 2 ∂μγ =
                ∫ y in Sy_sqrt, ‖y‖ ^ 2 ∂μν := by
              rw [← hmap]
              simpa using (setIntegral_map hSy_sqrt_meas
                (continuous_norm.pow 2).aestronglyMeasurable measurable_snd.aemeasurable).symm
            exact h_eq.trans_le h_y_sqrt_tail
          calc ∫ p in Prod.fst ⁻¹' Sx, ‖p.2‖ ^ 2 ∂μγ
              ≤ ∫ p in A1 ∪ A2, ‖p.2‖ ^ 2 ∂μγ :=
                setIntegral_mono_set hint_y2.integrableOn
                  (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                  (Filter.Eventually.of_forall fun _ hp ↦ h_sub_union hp)
            _ ≤ (∫ p in A1, ‖p.2‖ ^ 2 ∂μγ) + (∫ p in A2, ‖p.2‖ ^ 2 ∂μγ) :=
                h_union_le hA1_meas hA2_meas hint_y2 fun _ ↦ sq_nonneg _
            _ ≤ δ + δ := add_le_add h1_bound h2_bound
            _ = 2 * δ := by ring
        calc ∫ p in U, ‖p.2‖ ^ 2 ∂μγ
            ≤ (∫ p in Prod.fst ⁻¹' Sx, ‖p.2‖ ^ 2 ∂μγ) +
                (∫ p in Prod.snd ⁻¹' Sy, ‖p.2‖ ^ 2 ∂μγ) :=
              h_union_le (hSx_meas.preimage measurable_fst)
                (hSy_meas.preimage measurable_snd) hint_y2 fun _ ↦ sq_nonneg _
          _ ≤ 2 * δ + δ := add_le_add h_snd_Sx h_snd_Sy
          _ = 3 * δ := by ring
      have h_add_U : ∫ p in U, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∂μγ =
          (∫ p in U, ‖p.1‖ ^ 2 ∂μγ) + (∫ p in U, ‖p.2‖ ^ 2 ∂μγ) :=
        integral_add hint_x2.integrableOn hint_y2.integrableOn
      linarith
    calc ∫ p in E_tail, ‖p‖ ^ 2 ∂μγ
        ≤ ∫ p in U, ‖p‖ ^ 2 ∂μγ :=
          setIntegral_mono_set hint_p2.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall fun _ hp ↦ hE_sub hp)
      _ ≤ ∫ p in U, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∂μγ :=
          setIntegral_mono_on hint_p2.integrableOn (hint_x2.add hint_y2).integrableOn hU_meas
            (fun p _ ↦ h_p2_bound p)
      _ ≤ 6 * δ := h_U_bound
  have hconv_E : ∫⁻ p in E_tail, edist 0 p ^ (2 : ℝ≥0∞).toReal ∂μγ =
      ENNReal.ofReal (∫ p in E_tail, ‖p‖ ^ 2 ∂μγ) := by
    have h1 : ∫⁻ p in E_tail, ENNReal.ofReal (‖p‖ ^ 2) ∂μγ =
        ∫⁻ p in E_tail, edist 0 p ^ (2 : ℝ≥0∞).toReal ∂μγ := by
      refine setLIntegral_congr_fun hE_meas fun p _ ↦ ?_
      rw [edist_zero_left, ← coe_nnNorm, ENNReal.ofReal_pow (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]
      norm_num
    rw [← h1, ofReal_integral_eq_lintegral_ofReal hint_p2.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  rw [hconv_E]
  calc ENNReal.ofReal (∫ p in E_tail, ‖p‖ ^ 2 ∂μγ)
      ≤ ENNReal.ofReal (6 * δ) := ENNReal.ofReal_le_ofReal h_int_E
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by dsimp [δ]; linarith)
    _ = ε := ENNReal.ofReal_toReal hε_top

end PlanCompactness

end Papers.arxiv_2209_04664

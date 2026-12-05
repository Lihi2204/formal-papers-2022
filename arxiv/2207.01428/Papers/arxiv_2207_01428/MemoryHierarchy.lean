module

/- Source paper attribution (adapted work):
Filippo Dell'Oro and Vittorino Pata, "A hierarchy of heat conduction laws",
arXiv:2207.01428 (2022-07-04), https://arxiv.org/abs/2207.01428.
Copyright © 2022 Filippo Dell'Oro and Vittorino Pata.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2207_01428.OrderNHierarchy

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Heat Laws of Order $n$ with Memory and MGT Equations with Memory (Section 5)

Formalizes Section 5 of Filippo Dell'Oro and Vittorino Pata, *A hierarchy of heat conduction laws*
(`arXiv:2207.01428v1`, `main.tex`, lines 690–771): the constitutive
laws of order `n` with memory (`\eqref{ordernmem}`), the evolution equation `\eqref{aaa}` for
`κ_{n+1} = 0`, the Moore–Gibson–Thompson equations with memory of type II (`\eqref{tipoII}` and
integrated-kernel form via `G(s) = (1 - ω_2) κ_1 ∫_s^∞ g_2(y) dy`), Remark 5.1 (`ω_2 > 1`
yielding memory of type I), the evolution equation `\eqref{bbb}` for `κ_{n+1} ≠ 0`, and the
regularized MGT equation with memory of type I (`n = 1`, `α_1^1 = 0`, differentiated kernel
`μ(s) = -(1 - ω_2) κ_1 g_2'(s)`).

## Main declarations

* `Papers.arxiv_2207_01428.HeatConduction.HeatLawOrderMemOn`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderMemOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.EvolutionOrderMemZeroEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.evolutionOrderMemZeroEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderMemOn_aaa`.
* `Papers.arxiv_2207_01428.HeatConduction.MGTMemTypeIIStandardEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtMemTypeIIStandardEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.integratedMemoryKernel`,
  `Papers.arxiv_2207_01428.HeatConduction.integratedMemoryKernel_def`,
  `Papers.arxiv_2207_01428.HeatConduction.integratedMemoryKernel_apply`,
  `Papers.arxiv_2207_01428.HeatConduction.MGTMemTypeIIIntegratedEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtMemTypeIIIntegratedEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtMemTypeIIStandardEqOn_iff_integrated`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtMemTypeIIStandardEqOn_of_heatLawOrderMemOn_one`.
* `Papers.arxiv_2207_01428.HeatConduction.EvolutionOrderMemSuccEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.evolutionOrderMemSuccEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderMemOn_bbb`,
  `Papers.arxiv_2207_01428.HeatConduction.MGTMemTypeIRegularizedRawEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtMemTypeIRegularizedRawEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.MGTMemTypeIRegularizedDiffEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtMemTypeIRegularizedDiffEqOn_iff`,
  `HeatConduction.evolutionOrderMemSuccEqOn_one_iff_mgtTypeIRegularizedRaw`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtMemTypeIRegularizedRawEqOn_iff_diff`.

## Source correspondence

* Section 5 (`\eqref{ordernmem}`, `\eqref{aaa}`, `\eqref{tipoII}`, Remark 5.1, `\eqref{bbb}`):
  `HeatConduction.HeatLawOrderMemOn`, `HeatConduction.EvolutionOrderMemZeroEqOn`,
  `HeatConduction.heatLawOrderMemOn_aaa`, `HeatConduction.MGTMemTypeIIStandardEqOn`,
  `HeatConduction.integratedMemoryKernel`, `HeatConduction.MGTMemTypeIIIntegratedEqOn`,
  `HeatConduction.mgtMemTypeIIStandardEqOn_iff_integrated`,
  `HeatConduction.mgtMemTypeIIStandardEqOn_of_heatLawOrderMemOn_one`,
  `HeatConduction.EvolutionOrderMemSuccEqOn`, `HeatConduction.heatLawOrderMemOn_bbb`,
  `HeatConduction.MGTMemTypeIRegularizedRawEqOn`,
  `HeatConduction.MGTMemTypeIRegularizedDiffEqOn`,
  `HeatConduction.mgtMemTypeIRegularizedRawEqOn_iff_diff`.

## Formalization Notes

* `main.tex:765` (`arXiv:2207.01428v1`): the displayed equation
  for the differentiated regularized MGT equation with memory of type I omits the trailing `= 0`
  before `,` (`+ ∫_0^∞ μ(s) Δ u_2(t - s) ds,`). `MGTMemTypeIRegularizedDiffEqOn` restores `= 0`
  in accordance with the surrounding PDEs in Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01428

namespace HeatConduction

open Filter MeasureTheory Set
open scoped BigOperators Gradient InnerProductSpace Topology

section Section5MemoryLaws

private lemma differentiableAt_gradient_of_contDiffOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (gradient f) x := by
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.differentiableAt.comp x hfderiv

/-- The heat conduction law of order `n` with memory (`\eqref{ordernmem}`):
`q + ∑_{i=1}^n α_n^i ∂_t^i q = -ω_{n+1} κ_n ∇ u_n`
`  - (1 - ω_{n+1}) κ_n ∫_0^∞ g_{n+1}(s) ∇ u_n(t-s) ds`
`  - ∑_{i=1}^{2n} β_n^i ∇ ∂_t^i u_n - κ_{n+1} ∇ u_{n+1}`. -/
def HeatLawOrderMemOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (gSeq : ℕ → ℝ → ℝ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) (n : ℕ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    q x t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) t =
      -(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y t) x -
        ((1 - ω (n + 1)) * κ n) •
          (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun y ↦ uSeq n y (t - s)) x) -
        ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
        κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x

/-- Pointwise characterization of `HeatLawOrderMemOn`. -/
@[simp, grind =]
theorem heatLawOrderMemOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {gSeq : ℕ → ℝ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} {n : ℕ} :
    HeatLawOrderMemOn Ω I ε ω κ gSeq uSeq q n ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        q x t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) t =
          -(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y t) x -
            ((1 - ω (n + 1)) * κ n) •
              (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun y ↦ uSeq n y (t - s)) x) -
            ∑ i ∈ Finset.Icc 1 (2 * n),
              betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
            κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x :=
  Iff.rfl

/-- The memory-relaxed evolution equation `\eqref{aaa}` in `u_n` when `κ_{n+1} = 0`:
`∑_{i=1}^n α_n^i ∂_t^{i+n+1} u_n + ∂_t^{n+1} u_n - ∑_{i=1}^{2n} β_n^i Δ ∂_t^i u_n`
`  - ω_{n+1} κ_n Δ u_n - (1 - ω_{n+1}) κ_n ∫_0^∞ g_{n+1}(s) Δ u_n(t-s) ds = 0`. -/
def EvolutionOrderMemZeroEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (gSeq : ℕ → ℝ → ℝ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + n + 1) (uSeq n x) t +
      iteratedDeriv (n + 1) (uSeq n x) t -
      ∑ i ∈ Finset.Icc 1 (2 * n),
        betaCoeff ε ω κ n i * Laplacian.laplacian (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
      ω (n + 1) * κ n * Laplacian.laplacian (fun y ↦ uSeq n y t) x -
      (1 - ω (n + 1)) * κ n *
        (∫ s in Set.Ioi 0,
          gSeq (n + 1) s * Laplacian.laplacian (fun y ↦ uSeq n y (t - s)) x) = 0

/-- Pointwise characterization of `EvolutionOrderMemZeroEqOn`. -/
@[simp, grind =]
theorem evolutionOrderMemZeroEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {gSeq : ℕ → ℝ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {n : ℕ} :
    EvolutionOrderMemZeroEqOn Ω I ε ω κ gSeq uSeq n ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + n + 1) (uSeq n x) t +
          iteratedDeriv (n + 1) (uSeq n x) t -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i * Laplacian.laplacian (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
          ω (n + 1) * κ n * Laplacian.laplacian (fun y ↦ uSeq n y t) x -
          (1 - ω (n + 1)) * κ n *
            (∫ s in Set.Ioi 0,
              gSeq (n + 1) s * Laplacian.laplacian (fun y ↦ uSeq n y (t - s)) x) = 0 :=
  Iff.rfl

/-- Combining `\eqref{BASE} + ∑_{i=1}^n α_n^i ∂_t^i \eqref{BASE}` with `\eqref{ordernmem}` when
`κ_{n+1} = 0` yields the integro-differential equation `\eqref{aaa}` in `u_n`. -/
theorem heatLawOrderMemOn_aaa {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J)
    {ε ω κ : ℕ → ℝ} {n : ℕ} (hκn1 : κ (n + 1) = 0)
    {gSeq : ℕ → ℝ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry (uSeq 0)) (Ω ×ˢ I))
    (hun : ContDiffOn ℝ (2 * n + 2 : ℕ) (Function.uncurry (uSeq n)) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I))
    (hu_mem : ∀ t ∈ I ∩ J, ∀ s ∈ Set.Ioi (0 : ℝ),
      ContDiffOn ℝ 2 (fun z ↦ uSeq n z (t - s)) Ω)
    (hmeas_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)
      (volume.restrict (Set.Ioi 0)))
    (hint_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, IntegrableOn
      (fun s ↦ gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) x) (Set.Ioi 0))
    (hmeas'_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, AEStronglyMeasurable
      (fun s ↦ gSeq (n + 1) s • fderiv ℝ (gradient (fun z ↦ uSeq n z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    (hbound_mem : ∀ t ∈ I ∩ J, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
        ‖gSeq (n + 1) s • fderiv ℝ (gradient (fun z ↦ uSeq n z (t - s))) y‖ ≤ bound s)
    (hbal : EnergyBalanceOn Ω I (uSeq 0) q)
    (hchain : IsThermalChainOn Ω J uSeq)
    (hlaw : HeatLawOrderMemOn Ω I ε ω κ gSeq uSeq q n) :
    EvolutionOrderMemZeroEqOn Ω (I ∩ J) ε ω κ gSeq uSeq n := by
  intro x hx t ht
  rcases ht with ⟨htI, htJ⟩
  obtain ⟨bound, hbound_int, hbound⟩ := hbound_mem t ⟨htI, htJ⟩
  have hcomb := energyBalance_order_linear_comb hΩ hI (ε := ε) hu0 hq hbal hx htI
  have hrew :
      (fun y ↦ q y t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q y) t) =ᶠ[𝓝 x]
        fun y ↦ -(ω (n + 1) * κ n) • gradient (fun z ↦ uSeq n z t) y -
          ((1 - ω (n + 1)) * κ n) •
            (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y) -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hl := hlaw y hy t htI
    simp only [hκn1, zero_smul, sub_zero] at hl
    exact hl
  have hdiff1 : DifferentiableAt ℝ
      (fun y ↦ (ω (n + 1) * κ n) • gradient (fun z ↦ uSeq n z t) y) x := by
    have hcd : ContDiffOn ℝ 2 (fun y ↦ uSeq n y t) Ω :=
      (contDiffOn_space_slice hun htI).of_le (by norm_cast; omega)
    exact (differentiableAt_gradient_of_contDiffOn hΩ hcd hx).fun_const_smul _
  have hdiff2 : DifferentiableAt ℝ
      (fun y ↦ ((1 - ω (n + 1)) * κ n) •
        (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)) x := by
    have hFDeriv : HasFDerivAt
        (fun y ↦ ∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)
        (∫ s in Set.Ioi 0,
          gSeq (n + 1) s • fderiv ℝ (gradient (fun z ↦ uSeq n z (t - s))) x) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (hΩ.mem_nhds hx)
        (hmeas_mem x hx t ⟨htI, htJ⟩) (hint_mem x hx t ⟨htI, htJ⟩)
        (hmeas'_mem x hx t ⟨htI, htJ⟩) hbound hbound_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs y hy
      have hgrad : DifferentiableAt ℝ (gradient (fun z ↦ uSeq n z (t - s))) y :=
        differentiableAt_gradient_of_contDiffOn hΩ (hu_mem t ⟨htI, htJ⟩ s hs) hy
      exact hgrad.hasFDerivAt.const_smul (gSeq (n + 1) s)
    exact hFDeriv.differentiableAt.fun_const_smul _
  have hdiff3 : DifferentiableAt ℝ
      (fun y ↦ ∑ i ∈ Finset.Icc 1 (2 * n),
        betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y) x :=
    DifferentiableAt.fun_sum fun i hi ↦
      differentiableAt_beta_gradient_iteratedDeriv hΩ hI (betaCoeff ε ω κ n i) hun hi hx htI
  have hrhs_eq :
      (fun y ↦ -(ω (n + 1) * κ n) • gradient (fun z ↦ uSeq n z t) y -
        ((1 - ω (n + 1)) * κ n) •
          (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y) -
        ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y) =
      fun y ↦ -(((ω (n + 1) * κ n) • gradient (fun z ↦ uSeq n z t) y +
        ((1 - ω (n + 1)) * κ n) •
          (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)) +
        ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y) := by
    ext y
    rw [neg_add, neg_add, sub_eq_add_neg, sub_eq_add_neg, neg_smul]
  have hdiff12 : DifferentiableAt ℝ
      (fun y ↦ (ω (n + 1) * κ n) • gradient (fun z ↦ uSeq n z t) y +
        ((1 - ω (n + 1)) * κ n) •
          (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)) x :=
    hdiff1.add hdiff2
  rw [spatialDiv_congr_nhds hrew, hrhs_eq, spatialDiv_fun_neg,
    spatialDiv_fun_add hdiff12 hdiff3, spatialDiv_fun_add hdiff1 hdiff2,
    spatialDiv_fun_const_smul, spatialDiv_gradient, spatialDiv_fun_const_smul,
    spatialDiv_integral_Ioi_gradient hΩ hx (hu_mem t ⟨htI, htJ⟩)
      (hmeas_mem x hx t ⟨htI, htJ⟩) (hint_mem x hx t ⟨htI, htJ⟩)
      (hmeas'_mem x hx t ⟨htI, htJ⟩) hbound_int hbound,
    spatialDiv_fun_sum] at hcomb
  · have hu0_d1 : deriv (uSeq 0 x) t = iteratedDeriv (n + 1) (uSeq n x) t := by
      rw [← iteratedDeriv_one]
      simpa [Nat.add_comm] using (iteratedDeriv_thermalChain_add hJ hchain 1 0 n hx htJ).symm
    have hu0_di : ∀ i ∈ Finset.Icc 1 n,
        iteratedDeriv (i + 1) (uSeq 0 x) t = iteratedDeriv (i + n + 1) (uSeq n x) t := by
      intro i _
      have hshift := iteratedDeriv_thermalChain_add hJ hchain (i + 1) 0 n hx htJ
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hshift.symm
    have hsum_u :
        ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + 1) (uSeq 0 x) t =
          ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + n + 1) (uSeq n x) t := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hu0_di i hi]
    have hdiv_sum :
        ∑ i ∈ Finset.Icc 1 (2 * n),
            spatialDiv
              (fun y ↦ betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y) x =
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i * Laplacian.laplacian (fun z ↦ iteratedDeriv i (uSeq n z) t) x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [spatialDiv_fun_const_smul, spatialDiv_gradient]
    rw [hu0_d1, hsum_u, hdiv_sum] at hcomb
    linarith
  · intro i hi
    exact differentiableAt_beta_gradient_iteratedDeriv hΩ hI (betaCoeff ε ω κ n i) hun hi hx htI

/-- The MGT equation with memory of type II in standard kernel form (`\eqref{tipoII}`, `n = 1`,
`β_1^2 = 0`):
`α_1^1 ∂_t^3 u_1 + ∂_t^2 u_1 - β_1^1 Δ ∂_t u_1 - ω_2 κ_1 Δ u_1`
`  - (1 - ω_2) κ_1 ∫_0^∞ g_2(s) Δ u_1(t-s) ds = 0`. -/
def MGTMemTypeIIStandardEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (gSeq : ℕ → ℝ → ℝ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    alphaCoeff ε 1 1 * iteratedDeriv 3 (uSeq 1 x) t +
      iteratedDeriv 2 (uSeq 1 x) t -
      betaCoeff ε ω κ 1 1 * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
      ω 2 * κ 1 * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x -
      (1 - ω 2) * κ 1 *
        (∫ s in Set.Ioi 0, gSeq 2 s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) = 0

/-- Pointwise characterization of `MGTMemTypeIIStandardEqOn`. -/
@[simp, grind =]
theorem mgtMemTypeIIStandardEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {gSeq : ℕ → ℝ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    MGTMemTypeIIStandardEqOn Ω I ε ω κ gSeq uSeq ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        alphaCoeff ε 1 1 * iteratedDeriv 3 (uSeq 1 x) t +
          iteratedDeriv 2 (uSeq 1 x) t -
          betaCoeff ε ω κ 1 1 * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
          ω 2 * κ 1 * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x -
          (1 - ω 2) * κ 1 *
            (∫ s in Set.Ioi 0, gSeq 2 s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) = 0 :=
  Iff.rfl

/-- The integrated memory kernel `G(s) = (1 - ω_2) κ_1 ∫_s^∞ g_2(y) dy`. -/
@[expose] def integratedMemoryKernel (ω₂ κ₁ : ℝ) (g₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 - ω₂) * κ₁ * ∫ y in Set.Ioi s, g₂ y

/-- Function-level unfolding of `integratedMemoryKernel`. -/
theorem integratedMemoryKernel_def (ω₂ κ₁ : ℝ) (g₂ : ℝ → ℝ) :
    integratedMemoryKernel ω₂ κ₁ g₂ = fun s ↦ (1 - ω₂) * κ₁ * ∫ y in Set.Ioi s, g₂ y :=
  rfl

/-- Pointwise evaluation formula for `integratedMemoryKernel`. -/
@[simp]
theorem integratedMemoryKernel_apply (ω₂ κ₁ : ℝ) (g₂ : ℝ → ℝ) (s : ℝ) :
    integratedMemoryKernel ω₂ κ₁ g₂ s = (1 - ω₂) * κ₁ * ∫ y in Set.Ioi s, g₂ y :=
  rfl

/-- The MGT equation with memory of type II in integrated-kernel form:
`α_1^1 ∂_t^3 u_1 + ∂_t^2 u_1 - β_1^1 Δ ∂_t u_1 - κ_1 Δ u_1`
`  + ∫_0^∞ G(s) Δ ∂_t u_1(t-s) ds = 0`. -/
def MGTMemTypeIIIntegratedEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (gSeq : ℕ → ℝ → ℝ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    alphaCoeff ε 1 1 * iteratedDeriv 3 (uSeq 1 x) t +
      iteratedDeriv 2 (uSeq 1 x) t -
      betaCoeff ε ω κ 1 1 * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
      κ 1 * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x +
      (∫ s in Set.Ioi 0, integratedMemoryKernel (ω 2) (κ 1) (gSeq 2) s *
        Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x) = 0

/-- Pointwise characterization of `MGTMemTypeIIIntegratedEqOn`. -/
@[simp, grind =]
theorem mgtMemTypeIIIntegratedEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {gSeq : ℕ → ℝ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    MGTMemTypeIIIntegratedEqOn Ω I ε ω κ gSeq uSeq ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        alphaCoeff ε 1 1 * iteratedDeriv 3 (uSeq 1 x) t +
          iteratedDeriv 2 (uSeq 1 x) t -
          betaCoeff ε ω κ 1 1 * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
          κ 1 * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x +
          (∫ s in Set.Ioi 0, integratedMemoryKernel (ω 2) (κ 1) (gSeq 2) s *
            Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x) = 0 :=
  Iff.rfl

private lemma hasDerivAt_integral_Ioi_of_integrableOn {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ioi 0)) {s : ℝ} (hs : 0 < s) (hcont : ContinuousAt g s) :
    HasDerivAt (fun r ↦ ∫ y in Set.Ioi r, g y) (-g s) s := by
  have hint_s : IntegrableOn g (Set.Ioc 0 s) := hg_int.mono_set Set.Ioc_subset_Ioi_self
  have hmeas : StronglyMeasurableAtFilter g (𝓝 s) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hg_int.aestronglyMeasurable
      (Ioi_mem_nhds hs)
  have hprim : HasDerivAt (fun r ↦ (∫ y in Set.Ioc 0 s, g y) + ∫ y in s..r, g y) (g s) s := by
    simpa using (intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hmeas
      hcont).const_add (∫ y in Set.Ioc 0 s, g y)
  have hev : (fun r ↦ ∫ y in Set.Ioi r, g y) =ᶠ[𝓝 s]
      fun r ↦ (∫ y in Set.Ioi 0, g y) -
        ((∫ y in Set.Ioc 0 s, g y) + ∫ y in s..r, g y) := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    have hr0 : 0 ≤ r := hr.le
    have hunion : Set.Ioc 0 r ∪ Set.Ioi r = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hr0
    have hint_r : IntegrableOn g (Set.Ioc 0 r) := hg_int.mono_set Set.Ioc_subset_Ioi_self
    have hsplit : (∫ y in Set.Ioc 0 r, g y) + ∫ y in Set.Ioi r, g y = ∫ y in Set.Ioi 0, g y := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_r
        (hg_int.mono_set (Set.Ioi_subset_Ioi hr0)), hunion]
    have hsub : (∫ y in Set.Ioc 0 s, g y) + ∫ y in s..r, g y = ∫ y in Set.Ioc 0 r, g y := by
      have hi_s : IntervalIntegrable g volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr hint_s
      have hi_r : IntervalIntegrable g volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hr0).mpr hint_r
      rw [← intervalIntegral.integral_of_le hs.le, ← intervalIntegral.integral_of_le hr0]
      exact intervalIntegral.integral_add_adjacent_intervals hi_s (hi_s.symm.trans hi_r)
    linarith
  refine ((hprim.const_sub (∫ y in Set.Ioi 0, g y)).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

private lemma continuousWithinAt_integral_Ioi_zero {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ioi 0)) :
    ContinuousWithinAt (fun r ↦ ∫ y in Set.Ioi r, g y) (Set.Ici 0) 0 := by
  have hint_01 : IntegrableOn g (Set.Icc 0 1) :=
    (hg_int.mono_set Set.Ioc_subset_Ioi_self).congr_set_ae Ioc_ae_eq_Icc.symm
  have hcont_prim : ContinuousWithinAt (fun r ↦ ∫ y in Set.Ioc 0 r, g y) (Set.Ici 0) 0 :=
    (continuousWithinAt_Icc_iff_Ici zero_lt_one).mp
      ((intervalIntegral.continuousOn_primitive hint_01).continuousWithinAt ⟨le_rfl, zero_le_one⟩)
  have hev : (fun r ↦ ∫ y in Set.Ioi r, g y) =ᶠ[𝓝[Set.Ici 0] 0]
      fun r ↦ (∫ y in Set.Ioi 0, g y) - ∫ y in Set.Ioc 0 r, g y := by
    filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 ≤ r)
    have hunion : Set.Ioc 0 r ∪ Set.Ioi r = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hr0
    have hint_r : IntegrableOn g (Set.Ioc 0 r) := hg_int.mono_set Set.Ioc_subset_Ioi_self
    have hsplit : (∫ y in Set.Ioc 0 r, g y) + ∫ y in Set.Ioi r, g y = ∫ y in Set.Ioi 0, g y := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_r
        (hg_int.mono_set (Set.Ioi_subset_Ioi hr0)), hunion]
    linarith
  have h0_eq : (∫ y in Set.Ioi 0, g y) - ∫ y in Set.Ioc 0 (0 : ℝ), g y = ∫ y in Set.Ioi 0, g y := by
    simp
  exact (continuousWithinAt_const.sub hcont_prim).congr_of_eventuallyEq hev h0_eq.symm

/-- Integration-by-parts equivalence between the standard and integrated-kernel forms of the
Moore–Gibson–Thompson equation with memory of type II. -/
theorem mgtMemTypeIIStandardEqOn_iff_integrated {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ} {ε ω κ : ℕ → ℝ}
    {gSeq : ℕ → ℝ → ℝ} (hg2 : IsMemoryKernel (gSeq 2))
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hderiv : ∀ x ∈ Ω, ∀ t ∈ I, ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun r ↦ Laplacian.laplacian (fun y ↦ uSeq 1 y (t - r)) x)
        (-Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x) s)
    (hcont0 : ∀ x ∈ Ω, ∀ t ∈ I,
      ContinuousWithinAt (fun r ↦ Laplacian.laplacian (fun y ↦ uSeq 1 y (t - r)) x)
        (Set.Ici 0) 0)
    (hint1 : ∀ x ∈ Ω, ∀ t ∈ I,
      IntegrableOn (fun s ↦ gSeq 2 s * Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x)
        (Set.Ioi 0))
    (hint2 : ∀ x ∈ Ω, ∀ t ∈ I,
      IntegrableOn (fun s ↦ (∫ y in Set.Ioi s, gSeq 2 y) *
        Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x) (Set.Ioi 0))
    (htend : ∀ x ∈ Ω, ∀ t ∈ I,
      Tendsto (fun s ↦ (∫ y in Set.Ioi s, gSeq 2 y) *
        Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x) atTop (𝓝 0)) :
    MGTMemTypeIIStandardEqOn Ω I ε ω κ gSeq uSeq ↔
      MGTMemTypeIIIntegratedEqOn Ω I ε ω κ gSeq uSeq := by
  have hg2_unnorm := (isMemoryKernel_iff.mp hg2).1
  have hg2_mass := (isMemoryKernel_iff.mp hg2).2
  have hg2_int := hg2_unnorm.integrableOn
  have hg2_cont : ContinuousOn (gSeq 2) (Set.Ioi 0) := by
    have hconv := hg2_unnorm.convexOn.continuousOn_interior
    rwa [interior_Ici] at hconv
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  let G₀ : ℝ → ℝ := fun s ↦ ∫ y in Set.Ioi s, gSeq 2 y
  let φ : ℝ → ℝ := fun s ↦ Laplacian.laplacian (fun y ↦ uSeq 1 y (t - s)) x
  let ψ : ℝ → ℝ := fun s ↦ Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) (t - s)) x
  have hG₀_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt G₀ (-gSeq 2 s) s :=
    fun s hs ↦ hasDerivAt_integral_Ioi_of_integrableOn hg2_int hs
      (hg2_cont.continuousAt (Ioi_mem_nhds hs))
  have hprod_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun r ↦ G₀ r * φ r) (-(gSeq 2 s * φ s + G₀ s * ψ s)) s := by
    intro s hs
    refine ((hG₀_deriv s hs).mul (hderiv x hx t ht s hs)).congr_deriv ?_
    ring
  have hprod_int : IntegrableOn (fun s ↦ -(gSeq 2 s * φ s + G₀ s * ψ s)) (Set.Ioi 0) :=
    ((hint1 x hx t ht).add (hint2 x hx t ht)).neg
  have hprod_cont0 : ContinuousWithinAt (fun r ↦ G₀ r * φ r) (Set.Ici 0) 0 :=
    (continuousWithinAt_integral_Ioi_zero hg2_int).mul (hcont0 x hx t ht)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hprod_cont0 hprod_deriv hprod_int
    (htend x hx t ht)
  rw [integral_neg, integral_add (hint1 x hx t ht) (hint2 x hx t ht)] at hftc
  have hG₀_zero : G₀ 0 = 1 := hg2_mass
  have hφ_zero : φ 0 = Laplacian.laplacian (fun y ↦ uSeq 1 y t) x := by
    simp [φ]
  have hibp : φ 0 - ∫ s in Set.Ioi 0, gSeq 2 s * φ s = ∫ s in Set.Ioi 0, G₀ s * ψ s := by
    rw [hG₀_zero, one_mul] at hftc
    linarith
  have hker_int :
      ∫ s in Set.Ioi 0, integratedMemoryKernel (ω 2) (κ 1) (gSeq 2) s * ψ s =
        (1 - ω 2) * κ 1 * ∫ s in Set.Ioi 0, G₀ s * ψ s := by
    have hfun :
        (fun s ↦ integratedMemoryKernel (ω 2) (κ 1) (gSeq 2) s * ψ s) =
          fun s ↦ ((1 - ω 2) * κ 1) * (G₀ s * ψ s) := by
      ext s
      simp only [integratedMemoryKernel_apply, G₀]
      ring
    rw [hfun, integral_const_mul]
  rw [hker_int, ← hibp, hφ_zero]
  constructor <;> intro h <;> linarith

/-- Remark 5.1: for `n = 1`, `β_1^2 = 0`, and `κ_2 = 0`, `HeatLawOrderMemOn` together with
energy balance implies `MGTMemTypeIIStandardEqOn` for any `ω_2 : ℝ` (including `ω_2 > 1`, where
`\eqref{tipoII}` is the MGT equation with memory of type I). -/
theorem mgtMemTypeIIStandardEqOn_of_heatLawOrderMemOn_one {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J)
    {ε ω κ : ℕ → ℝ} (hb2 : betaCoeff ε ω κ 1 2 = 0) (hκ2 : κ 2 = 0)
    {gSeq : ℕ → ℝ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ContDiffOn ℝ 2 (Function.uncurry (uSeq 0)) (Ω ×ˢ I))
    (hu1 : ContDiffOn ℝ 4 (Function.uncurry (uSeq 1)) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 2 (Function.uncurry q) (Ω ×ˢ I))
    (hu_mem : ∀ t ∈ I ∩ J, ∀ s ∈ Set.Ioi (0 : ℝ),
      ContDiffOn ℝ 2 (fun z ↦ uSeq 1 z (t - s)) Ω)
    (hmeas_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ gSeq 2 s • gradient (fun z ↦ uSeq 1 z (t - s)) y)
      (volume.restrict (Set.Ioi 0)))
    (hint_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, IntegrableOn
      (fun s ↦ gSeq 2 s • gradient (fun z ↦ uSeq 1 z (t - s)) x) (Set.Ioi 0))
    (hmeas'_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, AEStronglyMeasurable
      (fun s ↦ gSeq 2 s • fderiv ℝ (gradient (fun z ↦ uSeq 1 z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    (hbound_mem : ∀ t ∈ I ∩ J, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
        ‖gSeq 2 s • fderiv ℝ (gradient (fun z ↦ uSeq 1 z (t - s))) y‖ ≤ bound s)
    (hbal : EnergyBalanceOn Ω I (uSeq 0) q)
    (hchain : IsThermalChainOn Ω J uSeq)
    (hlaw : HeatLawOrderMemOn Ω I ε ω κ gSeq uSeq q 1) :
    MGTMemTypeIIStandardEqOn Ω (I ∩ J) ε ω κ gSeq uSeq := by
  have haaa := heatLawOrderMemOn_aaa hΩ hI hJ (n := 1) hκ2 hu0 hu1 hq hu_mem hmeas_mem hint_mem
    hmeas'_mem hbound_mem hbal hchain hlaw
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
  intro x hx t ht
  have h1 := haaa x hx t ht
  simp only [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    hb2, zero_mul, add_zero, iteratedDeriv_one, Nat.reduceAdd] at h1
  exact h1

/-- The memory-relaxed evolution equation `\eqref{bbb}` in `u_{n+1}` when `κ_{n+1} ≠ 0`:
`∑_{i=1}^n α_n^i ∂_t^{i+n+2} u_{n+1} + ∂_t^{n+2} u_{n+1} - ∑_{i=1}^{2n} β_n^i Δ ∂_t^{i+1} u_{n+1}`
`  - ω_{n+1} κ_n Δ ∂_t u_{n+1} - (1 - ω_{n+1}) κ_n ∫_0^∞ g_{n+1}(s) Δ ∂_t u_{n+1}(t-s) ds`
`  - κ_{n+1} Δ u_{n+1} = 0`. -/
def EvolutionOrderMemSuccEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (gSeq : ℕ → ℝ → ℝ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + n + 2) (uSeq (n + 1) x) t +
      iteratedDeriv (n + 2) (uSeq (n + 1) x) t -
      ∑ i ∈ Finset.Icc 1 (2 * n),
        betaCoeff ε ω κ n i *
          Laplacian.laplacian (fun y ↦ iteratedDeriv (i + 1) (uSeq (n + 1) y) t) x -
      ω (n + 1) * κ n * Laplacian.laplacian (fun y ↦ deriv (uSeq (n + 1) y) t) x -
      (1 - ω (n + 1)) * κ n *
        (∫ s in Set.Ioi 0, gSeq (n + 1) s *
          Laplacian.laplacian (fun y ↦ deriv (uSeq (n + 1) y) (t - s)) x) -
      κ (n + 1) * Laplacian.laplacian (fun y ↦ uSeq (n + 1) y t) x = 0

/-- Pointwise characterization of `EvolutionOrderMemSuccEqOn`. -/
@[simp, grind =]
theorem evolutionOrderMemSuccEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {gSeq : ℕ → ℝ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {n : ℕ} :
    EvolutionOrderMemSuccEqOn Ω I ε ω κ gSeq uSeq n ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + n + 2) (uSeq (n + 1) x) t +
          iteratedDeriv (n + 2) (uSeq (n + 1) x) t -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i *
              Laplacian.laplacian (fun y ↦ iteratedDeriv (i + 1) (uSeq (n + 1) y) t) x -
          ω (n + 1) * κ n * Laplacian.laplacian (fun y ↦ deriv (uSeq (n + 1) y) t) x -
          (1 - ω (n + 1)) * κ n *
            (∫ s in Set.Ioi 0, gSeq (n + 1) s *
              Laplacian.laplacian (fun y ↦ deriv (uSeq (n + 1) y) (t - s)) x) -
          κ (n + 1) * Laplacian.laplacian (fun y ↦ uSeq (n + 1) y t) x = 0 :=
  Iff.rfl

/-- Combining `\eqref{BASE} + ∑_{i=1}^n α_n^i ∂_t^i \eqref{BASE}` with `\eqref{ordernmem}` and
re-expressing in `u_{n+1}` yields the evolution equation `\eqref{bbb}`. -/
theorem heatLawOrderMemOn_bbb {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J)
    (hJ_past : ∀ t ∈ I ∩ J, ∀ s ∈ Set.Ioi (0 : ℝ), t - s ∈ J)
    {ε ω κ : ℕ → ℝ} {n : ℕ} {gSeq : ℕ → ℝ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry (uSeq 0)) (Ω ×ˢ I))
    (hun : ContDiffOn ℝ (2 * n + 2 : ℕ) (Function.uncurry (uSeq n)) (Ω ×ˢ I))
    (hun1 : ContDiffOn ℝ 2 (Function.uncurry (uSeq (n + 1))) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I))
    (hu_mem : ∀ t ∈ I ∩ J, ∀ s ∈ Set.Ioi (0 : ℝ),
      ContDiffOn ℝ 2 (fun z ↦ uSeq n z (t - s)) Ω)
    (hmeas_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)
      (volume.restrict (Set.Ioi 0)))
    (hint_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, IntegrableOn
      (fun s ↦ gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) x) (Set.Ioi 0))
    (hmeas'_mem : ∀ x ∈ Ω, ∀ t ∈ I ∩ J, AEStronglyMeasurable
      (fun s ↦ gSeq (n + 1) s • fderiv ℝ (gradient (fun z ↦ uSeq n z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    (hbound_mem : ∀ t ∈ I ∩ J, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
        ‖gSeq (n + 1) s • fderiv ℝ (gradient (fun z ↦ uSeq n z (t - s))) y‖ ≤ bound s)
    (hbal : EnergyBalanceOn Ω I (uSeq 0) q)
    (hchain : IsThermalChainOn Ω J uSeq)
    (hlaw : HeatLawOrderMemOn Ω I ε ω κ gSeq uSeq q n) :
    EvolutionOrderMemSuccEqOn Ω (I ∩ J) ε ω κ gSeq uSeq n := by
  intro x hx t ht
  rcases ht with ⟨htI, htJ⟩
  obtain ⟨bound, hbound_int, hbound⟩ := hbound_mem t ⟨htI, htJ⟩
  have hcomb := energyBalance_order_linear_comb hΩ hI (ε := ε) hu0 hq hbal hx htI
  have hrew :
      (fun y ↦ q y t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q y) t) =ᶠ[𝓝 x]
        fun y ↦ -((((ω (n + 1) * κ n) • gradient (fun z ↦ uSeq n z t) y +
          ((1 - ω (n + 1)) * κ n) •
            (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)) +
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y) +
          κ (n + 1) • gradient (fun z ↦ uSeq (n + 1) z t) y) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [hlaw y hy t htI, neg_add, neg_add, neg_add, sub_eq_add_neg, sub_eq_add_neg,
      sub_eq_add_neg, neg_smul]
  have hdiff1 : DifferentiableAt ℝ
      (fun y ↦ (ω (n + 1) * κ n) • gradient (fun z ↦ uSeq n z t) y) x := by
    have hcd : ContDiffOn ℝ 2 (fun y ↦ uSeq n y t) Ω :=
      (contDiffOn_space_slice hun htI).of_le (by norm_cast; omega)
    exact (differentiableAt_gradient_of_contDiffOn hΩ hcd hx).fun_const_smul _
  have hdiff2 : DifferentiableAt ℝ
      (fun y ↦ ((1 - ω (n + 1)) * κ n) •
        (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)) x := by
    have hFDeriv : HasFDerivAt
        (fun y ↦ ∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)
        (∫ s in Set.Ioi 0,
          gSeq (n + 1) s • fderiv ℝ (gradient (fun z ↦ uSeq n z (t - s))) x) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (hΩ.mem_nhds hx)
        (hmeas_mem x hx t ⟨htI, htJ⟩) (hint_mem x hx t ⟨htI, htJ⟩)
        (hmeas'_mem x hx t ⟨htI, htJ⟩) hbound hbound_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs y hy
      have hgrad : DifferentiableAt ℝ (gradient (fun z ↦ uSeq n z (t - s))) y :=
        differentiableAt_gradient_of_contDiffOn hΩ (hu_mem t ⟨htI, htJ⟩ s hs) hy
      exact hgrad.hasFDerivAt.const_smul (gSeq (n + 1) s)
    exact hFDeriv.differentiableAt.fun_const_smul _
  have hdiff3 : DifferentiableAt ℝ
      (fun y ↦ ∑ i ∈ Finset.Icc 1 (2 * n),
        betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y) x :=
    DifferentiableAt.fun_sum fun i hi ↦
      differentiableAt_beta_gradient_iteratedDeriv hΩ hI (betaCoeff ε ω κ n i) hun hi hx htI
  have hdiff4 : DifferentiableAt ℝ
      (fun y ↦ κ (n + 1) • gradient (fun z ↦ uSeq (n + 1) z t) y) x := by
    have hcd : ContDiffOn ℝ 2 (fun y ↦ uSeq (n + 1) y t) Ω :=
      contDiffOn_space_slice hun1 htI
    exact (differentiableAt_gradient_of_contDiffOn hΩ hcd hx).fun_const_smul _
  have hdiff12 : DifferentiableAt ℝ
      (fun y ↦ (ω (n + 1) * κ n) • gradient (fun z ↦ uSeq n z t) y +
        ((1 - ω (n + 1)) * κ n) •
          (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)) x :=
    hdiff1.add hdiff2
  have hdiff123 : DifferentiableAt ℝ
      (fun y ↦ ((ω (n + 1) * κ n) • gradient (fun z ↦ uSeq n z t) y +
        ((1 - ω (n + 1)) * κ n) •
          (∫ s in Set.Ioi 0, gSeq (n + 1) s • gradient (fun z ↦ uSeq n z (t - s)) y)) +
        ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y) x :=
    hdiff12.add hdiff3
  rw [spatialDiv_congr_nhds hrew, spatialDiv_fun_neg,
    spatialDiv_fun_add hdiff123 hdiff4,
    spatialDiv_fun_add hdiff12 hdiff3, spatialDiv_fun_add hdiff1 hdiff2,
    spatialDiv_fun_const_smul, spatialDiv_gradient, spatialDiv_fun_const_smul,
    spatialDiv_integral_Ioi_gradient hΩ hx (hu_mem t ⟨htI, htJ⟩)
      (hmeas_mem x hx t ⟨htI, htJ⟩) (hint_mem x hx t ⟨htI, htJ⟩)
      (hmeas'_mem x hx t ⟨htI, htJ⟩) hbound_int hbound,
    spatialDiv_fun_const_smul, spatialDiv_gradient] at hcomb
  have hdiv_sum :
      spatialDiv (fun y ↦ ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y) x =
        ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i *
            Laplacian.laplacian (fun z ↦ iteratedDeriv (i + 1) (uSeq (n + 1) z) t) x := by
    rw [spatialDiv_fun_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [spatialDiv_fun_const_smul, spatialDiv_gradient]
      congr 1
      have hslice' : fderiv ℝ (fun z ↦ iteratedDeriv i (uSeq n z) t) =ᶠ[𝓝 x]
          fderiv ℝ (fun z ↦ iteratedDeriv (i + 1) (uSeq (n + 1) z) t) := by
        filter_upwards [hΩ.mem_nhds hx] with z hz
        have hslice_z : (fun w ↦ iteratedDeriv i (uSeq n w) t) =ᶠ[𝓝 z]
            (fun w ↦ iteratedDeriv (i + 1) (uSeq (n + 1) w) t) := by
          filter_upwards [hΩ.mem_nhds hz] with w hw
          exact (iteratedDeriv_thermalChain_step hJ hchain i n hw htJ).symm
        exact hslice_z.fderiv_eq
      simp only [TauCeti.laplacian_eq_traceL, hslice'.fderiv_eq]
    · intro i hi
      exact differentiableAt_beta_gradient_iteratedDeriv hΩ hI (betaCoeff ε ω κ n i) hun hi hx htI
  have hlap_n :
      Laplacian.laplacian (fun z ↦ uSeq n z t) x =
        Laplacian.laplacian (fun z ↦ deriv (uSeq (n + 1) z) t) x := by
    have hslice' : fderiv ℝ (fun z ↦ uSeq n z t) =ᶠ[𝓝 x]
        fderiv ℝ (fun z ↦ deriv (uSeq (n + 1) z) t) := by
      filter_upwards [hΩ.mem_nhds hx] with z hz
      have hsz : (fun w ↦ uSeq n w t) =ᶠ[𝓝 z] (fun w ↦ deriv (uSeq (n + 1) w) t) := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        exact ((isThermalChainOn_iff.mp hchain) n w hw t htJ).symm
      exact hsz.fderiv_eq
    simp only [TauCeti.laplacian_eq_traceL, hslice'.fderiv_eq]
  have hmem_int :
      ∫ s in Set.Ioi 0, gSeq (n + 1) s * Laplacian.laplacian (fun z ↦ uSeq n z (t - s)) x =
        ∫ s in Set.Ioi 0, gSeq (n + 1) s *
          Laplacian.laplacian (fun z ↦ deriv (uSeq (n + 1) z) (t - s)) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    congr 1
    have hts : t - s ∈ J := hJ_past t ⟨htI, htJ⟩ s hs
    have hslice' : fderiv ℝ (fun z ↦ uSeq n z (t - s)) =ᶠ[𝓝 x]
        fderiv ℝ (fun z ↦ deriv (uSeq (n + 1) z) (t - s)) := by
      filter_upwards [hΩ.mem_nhds hx] with z hz
      have hsz : (fun w ↦ uSeq n w (t - s)) =ᶠ[𝓝 z]
          (fun w ↦ deriv (uSeq (n + 1) w) (t - s)) := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        exact ((isThermalChainOn_iff.mp hchain) n w hw (t - s) hts).symm
      exact hsz.fderiv_eq
    simp only [TauCeti.laplacian_eq_traceL, hslice'.fderiv_eq]
  have hu0_d1 : deriv (uSeq 0 x) t = iteratedDeriv (n + 2) (uSeq (n + 1) x) t := by
    rw [← iteratedDeriv_one]
    have hshift := iteratedDeriv_thermalChain_add hJ hchain 1 0 (n + 1) hx htJ
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hshift.symm
  have hu0_di : ∀ i ∈ Finset.Icc 1 n,
      iteratedDeriv (i + 1) (uSeq 0 x) t = iteratedDeriv (i + n + 2) (uSeq (n + 1) x) t := by
    intro i _
    have hshift := iteratedDeriv_thermalChain_add hJ hchain (i + 1) 0 (n + 1) hx htJ
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hshift.symm
  have hsum_u :
      ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + 1) (uSeq 0 x) t =
        ∑ i ∈ Finset.Icc 1 n,
          alphaCoeff ε n i * iteratedDeriv (i + n + 2) (uSeq (n + 1) x) t := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hu0_di i hi]
  rw [hdiv_sum, hlap_n, hmem_int, hu0_d1, hsum_u] at hcomb
  linarith

/-- The regularized MGT equation with memory of type I in raw kernel form (`n = 1`, `α_1^1 = 0`):
`∂_t^3 u_2 - β_1^1 Δ ∂_t^2 u_2 - ω_2 κ_1 Δ ∂_t u_2`
`  - (1 - ω_2) κ_1 ∫_0^∞ g_2(s) Δ ∂_t u_2(t-s) ds - κ_2 Δ u_2 = 0`. -/
def MGTMemTypeIRegularizedRawEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (gSeq : ℕ → ℝ → ℝ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    iteratedDeriv 3 (uSeq 2 x) t -
      betaCoeff ε ω κ 1 1 * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (uSeq 2 y) t) x -
      ω 2 * κ 1 * Laplacian.laplacian (fun y ↦ deriv (uSeq 2 y) t) x -
      (1 - ω 2) * κ 1 *
        (∫ s in Set.Ioi 0, gSeq 2 s *
          Laplacian.laplacian (fun y ↦ deriv (uSeq 2 y) (t - s)) x) -
      κ 2 * Laplacian.laplacian (fun y ↦ uSeq 2 y t) x = 0

/-- Pointwise characterization of `MGTMemTypeIRegularizedRawEqOn`. -/
@[simp, grind =]
theorem mgtMemTypeIRegularizedRawEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {gSeq : ℕ → ℝ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    MGTMemTypeIRegularizedRawEqOn Ω I ε ω κ gSeq uSeq ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 3 (uSeq 2 x) t -
          betaCoeff ε ω κ 1 1 * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (uSeq 2 y) t) x -
          ω 2 * κ 1 * Laplacian.laplacian (fun y ↦ deriv (uSeq 2 y) t) x -
          (1 - ω 2) * κ 1 *
            (∫ s in Set.Ioi 0, gSeq 2 s *
              Laplacian.laplacian (fun y ↦ deriv (uSeq 2 y) (t - s)) x) -
          κ 2 * Laplacian.laplacian (fun y ↦ uSeq 2 y t) x = 0 :=
  Iff.rfl

/-- The regularized MGT equation with memory of type I in differentiated-kernel form
(`μ(s) = -(1 - ω_2) κ_1 g_2'(s)` and `ϱ = κ_2 + (1 - ω_2) κ_1 g_2(0)`):
`∂_t^3 u_2 - β_1^1 Δ ∂_t^2 u_2 - ω_2 κ_1 Δ ∂_t u_2 - ϱ Δ u_2 + ∫_0^∞ μ(s) Δ u_2(t-s) ds = 0`. -/
def MGTMemTypeIRegularizedDiffEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (gSeq : ℕ → ℝ → ℝ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    iteratedDeriv 3 (uSeq 2 x) t -
      betaCoeff ε ω κ 1 1 * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (uSeq 2 y) t) x -
      ω 2 * κ 1 * Laplacian.laplacian (fun y ↦ deriv (uSeq 2 y) t) x -
      (κ 2 + (1 - ω 2) * κ 1 * gSeq 2 0) * Laplacian.laplacian (fun y ↦ uSeq 2 y t) x +
      ∫ s in Set.Ioi 0, (-(1 - ω 2) * κ 1 * deriv (gSeq 2) s) *
        Laplacian.laplacian (fun y ↦ uSeq 2 y (t - s)) x = 0

/-- Pointwise characterization of `MGTMemTypeIRegularizedDiffEqOn`. -/
@[simp, grind =]
theorem mgtMemTypeIRegularizedDiffEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {gSeq : ℕ → ℝ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    MGTMemTypeIRegularizedDiffEqOn Ω I ε ω κ gSeq uSeq ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 3 (uSeq 2 x) t -
          betaCoeff ε ω κ 1 1 * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (uSeq 2 y) t) x -
          ω 2 * κ 1 * Laplacian.laplacian (fun y ↦ deriv (uSeq 2 y) t) x -
          (κ 2 + (1 - ω 2) * κ 1 * gSeq 2 0) * Laplacian.laplacian (fun y ↦ uSeq 2 y t) x +
          ∫ s in Set.Ioi 0, (-(1 - ω 2) * κ 1 * deriv (gSeq 2) s) *
            Laplacian.laplacian (fun y ↦ uSeq 2 y (t - s)) x = 0 :=
  Iff.rfl

/-- For `n = 1` and `α_1^1 = 0` (hence `ε_1 = 0` and `β_1^2 = 0`), `EvolutionOrderMemSuccEqOn`
reduces to `MGTMemTypeIRegularizedRawEqOn`. -/
theorem evolutionOrderMemSuccEqOn_one_iff_mgtTypeIRegularizedRaw {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ} {ε ω κ : ℕ → ℝ}
    {gSeq : ℕ → ℝ → ℝ} {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (ha1 : alphaCoeff ε 1 1 = 0) :
    EvolutionOrderMemSuccEqOn Ω I ε ω κ gSeq uSeq 1 ↔
      MGTMemTypeIRegularizedRawEqOn Ω I ε ω κ gSeq uSeq := by
  have hε1 : ε 1 = 0 := by simpa [alphaCoeff_one_one] using ha1
  have hb2 : betaCoeff ε ω κ 1 2 = 0 := by simp [betaCoeff_one_two, hε1]
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
  refine forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_
  simp only [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    ha1, hb2, zero_mul, zero_add, add_zero, Nat.reduceAdd]

/-- Integration-by-parts equivalence between the raw and differentiated-kernel forms of the
regularized Moore–Gibson–Thompson equation with memory of type I (`n = 1`, `α_1^1 = 0`). -/
theorem mgtMemTypeIRegularizedRawEqOn_iff_diff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ} {ε ω κ : ℕ → ℝ}
    {gSeq : ℕ → ℝ → ℝ}
    (hg_cont0 : ContinuousWithinAt (gSeq 2) (Set.Ici 0) 0)
    (hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (gSeq 2) (deriv (gSeq 2) s) s)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hderiv : ∀ x ∈ Ω, ∀ t ∈ I, ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun r ↦ Laplacian.laplacian (fun y ↦ uSeq 2 y (t - r)) x)
        (-Laplacian.laplacian (fun y ↦ deriv (uSeq 2 y) (t - s)) x) s)
    (hcont0 : ∀ x ∈ Ω, ∀ t ∈ I,
      ContinuousWithinAt (fun r ↦ Laplacian.laplacian (fun y ↦ uSeq 2 y (t - r)) x)
        (Set.Ici 0) 0)
    (hint1 : ∀ x ∈ Ω, ∀ t ∈ I,
      IntegrableOn (fun s ↦ deriv (gSeq 2) s * Laplacian.laplacian (fun y ↦ uSeq 2 y (t - s)) x)
        (Set.Ioi 0))
    (hint2 : ∀ x ∈ Ω, ∀ t ∈ I,
      IntegrableOn (fun s ↦ gSeq 2 s *
        Laplacian.laplacian (fun y ↦ deriv (uSeq 2 y) (t - s)) x) (Set.Ioi 0))
    (htend : ∀ x ∈ Ω, ∀ t ∈ I,
      Tendsto (fun s ↦ gSeq 2 s * Laplacian.laplacian (fun y ↦ uSeq 2 y (t - s)) x)
        atTop (𝓝 0)) :
    MGTMemTypeIRegularizedRawEqOn Ω I ε ω κ gSeq uSeq ↔
      MGTMemTypeIRegularizedDiffEqOn Ω I ε ω κ gSeq uSeq := by
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  let φ : ℝ → ℝ := fun s ↦ Laplacian.laplacian (fun y ↦ uSeq 2 y (t - s)) x
  let ψ : ℝ → ℝ := fun s ↦ Laplacian.laplacian (fun y ↦ deriv (uSeq 2 y) (t - s)) x
  have hprod_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun r ↦ gSeq 2 r * φ r) (deriv (gSeq 2) s * φ s - gSeq 2 s * ψ s) s := by
    intro s hs
    refine ((hg_deriv s hs).mul (hderiv x hx t ht s hs)).congr_deriv ?_
    ring
  have hprod_int : IntegrableOn (fun s ↦ deriv (gSeq 2) s * φ s - gSeq 2 s * ψ s) (Set.Ioi 0) :=
    (hint1 x hx t ht).sub (hint2 x hx t ht)
  have hprod_cont0 : ContinuousWithinAt (fun r ↦ gSeq 2 r * φ r) (Set.Ici 0) 0 :=
    hg_cont0.mul (hcont0 x hx t ht)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hprod_cont0 hprod_deriv hprod_int
    (htend x hx t ht)
  rw [integral_sub (hint1 x hx t ht) (hint2 x hx t ht)] at hftc
  have hφ_zero : φ 0 = Laplacian.laplacian (fun y ↦ uSeq 2 y t) x := by
    simp [φ]
  have hibp : ∫ s in Set.Ioi 0, gSeq 2 s * ψ s =
      gSeq 2 0 * φ 0 + ∫ s in Set.Ioi 0, deriv (gSeq 2) s * φ s := by
    linarith
  have hμ_int :
      ∫ s in Set.Ioi 0, (-(1 - ω 2) * κ 1 * deriv (gSeq 2) s) * φ s =
        -((1 - ω 2) * κ 1) * ∫ s in Set.Ioi 0, deriv (gSeq 2) s * φ s := by
    have hfun :
        (fun s ↦ (-(1 - ω 2) * κ 1 * deriv (gSeq 2) s) * φ s) =
          fun s ↦ (-((1 - ω 2) * κ 1)) * (deriv (gSeq 2) s * φ s) := by
      ext s
      ring
    rw [hfun, integral_const_mul]
  rw [hμ_int, hibp, hφ_zero]
  constructor <;> intro h <;> linarith

end Section5MemoryLaws

end HeatConduction

end Papers.arxiv_2207_01428

end

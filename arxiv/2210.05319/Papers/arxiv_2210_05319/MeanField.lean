module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr B Mucha, Jan Peszek, "A fuzzy
   q-closest alignment model", arXiv:2210.05319, https://arxiv.org/abs/2210.05319, DOI:
   https://doi.org/10.1088/1361-6544/ad5781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Papers.arxiv_2210_05319.ParticleSystem
public import Papers.arxiv_2210_05319.Stability

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Independence.InfinitePi

/-!
# Kinetic Well-Posedness, Mean-Field Limit, and Wasserstein Topology Equivalence

This module completes the formalization of the kinetic fuzzy $q$-closest alignment system
(`arXiv:2210.05319v1`): empirical initialization and its distinct-position erratum, equivalence of
$p$-Wasserstein, narrow, and $C_c$ weak-$*$ convergence on uniformly bounded supports, Kantorovich–
Rubinstein pairing and $W_1 \le W_2$ comparison, global existence, uniqueness, and quantitative
mean-field recovery of measure-valued weak solutions from the microscopic fuzzy particle ODEs, and a
joint non-Dirac two-cluster non-vacuity witness instantiating well-posedness, mean-field
convergence, and $2$-Wasserstein stability simultaneously.

## Main declarations

- `isBounded_support_iff_phasePos_and_phaseVel`, `empirical_distinct_pos_in_support_erratum`,
  `particleEmpiricalMeasure_prefix_eq_empiricalMeasure`,
  `exists_empirical_seq_tendsto_wassersteinTwo`,
  `exists_pairwise_ne_pos_empirical_tendsto_wassersteinTwo`:
  bounded-support equivalence with spatial/velocity projections, atomic counterexample to
  simultaneous support membership and distinct positions, support-preserving empirical $W_2$
  initialization, and distinct-position perturbed empirical $W_2$ initialization.
- `wassersteinOne_le_wassersteinTwo`, `wassersteinOne_toReal_le_wassersteinTwo_toReal`,
  `abs_integral_sub_le_lip_mul_wassersteinOne`,
  `tendsto_probabilityMeasure_iff_forall_compactlySupported_of_support_subset`,
  `tendsto_wassersteinEDist_iff_tendsto_probabilityMeasure_of_support_subset`,
  `tendsto_wasserstein_iff_narrow_and_compactlySupported`:
  $W_1 \le W_2$ comparison, Kantorovich–Rubinstein Lipschitz pairing bound, and equivalence of
  $W_p$ ($1 \le p < \infty$), narrow ($C_b$), and weak-$*$ ($C_c$) convergence on uniformly
  bounded supports.
- `sSup_wassersteinTwo_of_isDiscreteFuzzySolution_le`,
  `tendsto_sSup_wassersteinTwo_of_empirical_init`, `exists_isWeakFuzzySolution`,
  `exists_isWeakFuzzySolution_of_isBounded_phasePos_phaseVel`,
  `exists_unique_isWeakFuzzySolution_and_meanFieldLimit`:
  non-asymptotic and asymptotic mean-field convergence in $\sup_{t \in [0, T]} W_2$, global
  existence, uniqueness, and mean-field recovery of measure-valued weak solutions.
- `twoClusterInitMeasure`, `isProbabilityMeasure_twoClusterInitMeasure`,
  `isBounded_support_twoClusterInitMeasure`, `diamX_twoClusterInitMeasure_pos`,
  `diamV_twoClusterInitMeasure_pos`, `twoCluster_wellPosedness_and_stability_witness`:
  concrete non-Dirac two-cluster initial law on `PhaseSpace 1` with strictly positive spatial and
  velocity diameters witnessing well-posedness, mean-field limit, and $W_2$-stability.

## Source correspondence

- `main.tex` (`arXiv:2210.05319v1`):
  - Theorem 1 (`\label{main}`, lines 281–290, 958–1043):
    `isBounded_support_iff_phasePos_and_phaseVel`, `exists_isWeakFuzzySolution`,
    `exists_isWeakFuzzySolution_of_isBounded_phasePos_phaseVel`,
    `exists_unique_isWeakFuzzySolution_and_meanFieldLimit`,
    `sSup_wassersteinTwo_of_isDiscreteFuzzySolution_le`,
    `tendsto_sSup_wassersteinTwo_of_empirical_init`.
  - Remark 1 (`\label{remarkpromo}`, lines 313–315 & lines 331–333):
    `tendsto_probabilityMeasure_iff_forall_compactlySupported_of_support_subset`,
    `tendsto_wassersteinEDist_iff_tendsto_probabilityMeasure_of_support_subset`,
    `tendsto_wasserstein_iff_narrow_and_compactlySupported`.
  - Notation (`\eqref{k-r}`, `\eqref{w12}`, lines 344–354):
    `abs_integral_sub_le_lip_mul_wassersteinOne`, `wassersteinOne_le_wassersteinTwo`,
    `wassersteinOne_toReal_le_wassersteinTwo_toReal`.
  - Empirical initialization (`\eqref{atomicinit}`, `\eqref{atomic}`, lines 929–950):
    `empirical_distinct_pos_in_support_erratum`,
    `exists_empirical_seq_tendsto_wassersteinTwo`,
    `exists_pairwise_ne_pos_empirical_tendsto_wassersteinTwo`.

## Formalization Notes

1. Line 933 (`\eqref{atomicinit}`) asserts that every compactly supported $f_0 \in \mathcal{P}_2$
   admits $N$-particle empirical approximations satisfying both
   $(x_{i0}^N, v_{i0}^N) \in \mathrm{supp}(f_0)$ and $x_{i0}^N \ne x_{j0}^N$ for $i \ne j$.
   For $f_0 = \delta_0$ and any $N \ge 2$, $\mathrm{supp}(f_0) \subseteq \{0\}$ forces all positions
   in $\mathrm{supp}(f_0)$ to coincide (`empirical_distinct_pos_in_support_erratum`). Because the
   smoothed fuzzy ODE system (`IsDiscreteFuzzySolution`) requires no position separation, the
   unperturbed law-of-large-numbers initialization inside $\mathrm{supp}(f_0)$ suffices for the
   entire mean-field proof (`exists_empirical_seq_tendsto_wassersteinTwo`), while an $O((n+1)^{-1})$
   spatial perturbation achieves injective positions when `d ≥ 1` at the cost of stepping outside
   $\mathrm{supp}(f_0)$ (`exists_pairwise_ne_pos_empirical_tendsto_wassersteinTwo`).
2. Lines 979–993 write $\mathrm{supp}\,f_t^N \subset B_{(D_x + t D_v)/2} \times B_{D_v/2}$, which
   implicitly centers the support and undercounts radii, and does not directly yield the uncentered
   diameter bounds $\mathrm{diam}_x(\mathrm{supp}\,f_t) \le D_x + t D_v$ and
   $\mathrm{diam}_v(\mathrm{supp}\,f_t) \le D_v$. Here uniform support boundedness is proved via
   closed-ball Portmanteau on an uncentered enclosing ball, and the exact diameter bounds are proved
   via open-ball Portmanteau (`ProbabilityMeasure.le_liminf_measure_open_of_tendsto`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2210_05319

/-! ### Part 1: Empirical Initialization and Distinct-Position Erratum -/

section EmpiricalInitialization

/-- The support of a phase-space measure `μ` is bounded if and only if both its spatial projection
`phasePos '' μ.support` and its velocity projection `phaseVel '' μ.support` are bounded. -/
theorem isBounded_support_iff_phasePos_and_phaseVel {d : ℕ} {μ : Measure (PhaseSpace d)} :
    Bornology.IsBounded μ.support ↔
      Bornology.IsBounded (phasePos '' μ.support) ∧
        Bornology.IsBounded (phaseVel '' μ.support) := by
  refine ⟨fun hμ ↦ ⟨isBounded_phasePos_image hμ, isBounded_phaseVel_image hμ⟩, fun ⟨hx, hv⟩ ↦ ?_⟩
  obtain ⟨Rx, hRx⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hx
  obtain ⟨Rv, hRv⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hv
  refine (Metric.isBounded_closedBall (x := (0 : PhaseSpace d)) (r := Rx + Rv)).subset fun z hz ↦ ?_
  rw [Metric.mem_closedBall, ← phaseMk_phasePos_phaseVel z, ← phaseMk_zero]
  exact (dist_phaseMk_le_add (phasePos z) (phaseVel z) 0 0).trans
    (add_le_add (Metric.mem_closedBall.mp (hRx (mem_image_of_mem _ hz)))
      (Metric.mem_closedBall.mp (hRv (mem_image_of_mem _ hz))))

/-- Atomic counterexample showing that for `f₀ = Measure.dirac 0` (which is a bounded-support
probability measure with finite second moment) and any `N > 1`, no `N`-point configuration can lie
in `f₀.support` while having pairwise distinct spatial positions. -/
theorem empirical_distinct_pos_in_support_erratum (d : ℕ) {N : ℕ} (hN : 1 < N) :
    IsProbabilityMeasure (Measure.dirac (0 : PhaseSpace d)) ∧
      TauCeti.HasFiniteMoment 2 (Measure.dirac (0 : PhaseSpace d)) ∧
      Bornology.IsBounded (Measure.dirac (0 : PhaseSpace d)).support ∧
      ¬ ∃ z : Fin N → PhaseSpace d,
        (∀ i : Fin N, z i ∈ (Measure.dirac (0 : PhaseSpace d)).support) ∧
          Pairwise (fun i j : Fin N ↦ phasePos (z i) ≠ phasePos (z j)) := by
  have hsub : (Measure.dirac (0 : PhaseSpace d)).support ⊆ {0} :=
    Measure.support_subset_of_isClosed isClosed_singleton (by simp)
  refine ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 2 0,
    (Bornology.isBounded_singleton (x := (0 : PhaseSpace d))).subset hsub, ?_⟩
  rintro ⟨z, hz, hpair⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, hN⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  exact hpair hne (by rw [mem_singleton_iff.mp (hsub (hz i₀)), mem_singleton_iff.mp (hsub (hz i₁))])

/-- For any sequence `z₀ : ℕ → PhaseSpace d`, the `(n + 1)`-particle empirical measure formed from
the prefix `(phasePos (z₀ i), phaseVel (z₀ i))` agrees with `TauCeti.Probability.empiricalMeasure`.
-/
theorem particleEmpiricalMeasure_prefix_eq_empiricalMeasure {d : ℕ}
    (z₀ : ℕ → PhaseSpace d) (n : ℕ) :
    particleEmpiricalMeasure (fun i : Fin (n + 1) ↦ phasePos (z₀ i))
      (fun i : Fin (n + 1) ↦ phaseVel (z₀ i)) =
      (TauCeti.Probability.empiricalMeasure z₀ n : Measure (PhaseSpace d)) := by
  rw [particleEmpiricalMeasure_eq_sum_dirac, TauCeti.Probability.empiricalMeasure_toMeasure]
  simp_rw [phaseMk_phasePos_phaseVel]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (z₀ k)) (n + 1)

/-- Support-preserving empirical $2$-Wasserstein initialization: for every bounded-support
probability measure `f₀` on `PhaseSpace d`, there exists a deterministic sequence
`z₀ : ℕ → PhaseSpace d` in `f₀.support` whose prefix empirical measures keep their supports inside
`f₀.support`, do not increase `diamX` or `diamV`, and converge to `f₀` in `W_2`. -/
theorem exists_empirical_seq_tendsto_wassersteinTwo {d : ℕ}
    {f₀ : Measure (PhaseSpace d)} [IsProbabilityMeasure f₀]
    (hf₀ : Bornology.IsBounded f₀.support) :
    ∃ z₀ : ℕ → PhaseSpace d,
      (∀ i : ℕ, z₀ i ∈ f₀.support) ∧
      (∀ n : ℕ,
        (particleEmpiricalMeasure (fun i : Fin (n + 1) ↦ phasePos (z₀ i))
          (fun i : Fin (n + 1) ↦ phaseVel (z₀ i))).support ⊆ f₀.support ∧
        diamX (particleEmpiricalMeasure (fun i : Fin (n + 1) ↦ phasePos (z₀ i))
          (fun i : Fin (n + 1) ↦ phaseVel (z₀ i))) ≤ diamX f₀ ∧
        diamV (particleEmpiricalMeasure (fun i : Fin (n + 1) ↦ phasePos (z₀ i))
          (fun i : Fin (n + 1) ↦ phaseVel (z₀ i))) ≤ diamV f₀) ∧
      Tendsto (fun n ↦ TauCeti.wassersteinEDist 2
        (particleEmpiricalMeasure (fun i : Fin (n + 1) ↦ phasePos (z₀ i))
          (fun i : Fin (n + 1) ↦ phaseVel (z₀ i))) f₀) atTop (𝓝 0) := by
  let P : Measure (ℕ → PhaseSpace d) := Measure.infinitePi (fun _ : ℕ ↦ f₀)
  let μ₀ : ProbabilityMeasure (PhaseSpace d) := ⟨f₀, inferInstance⟩
  have hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (fun ω : ℕ → PhaseSpace d ↦ ω i)
      (μ₀ : Measure (PhaseSpace d)) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ f₀) i⟩
  have hindep := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ f₀)
  have hW_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ TauCeti.wassersteinEDist 2
      (TauCeti.Probability.empiricalMeasure ω n : Measure (PhaseSpace d)) f₀) atTop (𝓝 0) :=
    TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (μ := μ₀) two_ne_zero
      ENNReal.ofNat_ne_top (hasFiniteMoment_of_isBounded_support hf₀) hindep hlaw
  have hsupp_ae : ∀ᵐ ω ∂P, ∀ i : ℕ, ω i ∈ f₀.support := ae_all_iff.mpr fun i ↦
    ((hlaw i).measurePreserving (measurable_pi_apply i)).quasiMeasurePreserving.ae f₀.support_mem_ae
  have : NeBot (ae P) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨z₀, hz_W, hz_supp⟩ := (hW_ae.and hsupp_ae).exists
  refine ⟨z₀, hz_supp, fun n ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [support_particleEmpiricalMeasure]
    rintro _ ⟨i, rfl⟩; simpa only [phaseMk_phasePos_phaseVel] using hz_supp i
  · exact diamX_particleEmpiricalMeasure_le _ _ (diamX_nonneg f₀) fun i j ↦
      dist_phasePos_le_diamX hf₀ (hz_supp i) (hz_supp j)
  · exact diamV_particleEmpiricalMeasure_le _ _ (diamV_nonneg f₀) fun i j ↦
      dist_phaseVel_le_diamV hf₀ (hz_supp i) (hz_supp j)
  · simpa only [particleEmpiricalMeasure_prefix_eq_empiricalMeasure] using hz_W

/-- Perturbed empirical $2$-Wasserstein initialization with injective spatial positions: when
`d ≥ 1`, an `O((n + 1)⁻¹)` coordinate perturbation yields `(n + 1)`-particle configurations with
pairwise distinct spatial positions, non-expanded velocity diameter, uniformly bounded supports, and
`W_2` convergence to `f₀`. -/
theorem exists_pairwise_ne_pos_empirical_tendsto_wassersteinTwo {d : ℕ} [NeZero d]
    {f₀ : Measure (PhaseSpace d)} [IsProbabilityMeasure f₀]
    (hf₀ : Bornology.IsBounded f₀.support) :
    ∃ (x₀ v₀ : ∀ n : ℕ, Fin (n + 1) → EuclideanSpace ℝ (Fin d)),
      (∀ n : ℕ, Function.Injective (x₀ n)) ∧
      (∀ n : ℕ, Pairwise (fun i j : Fin (n + 1) ↦ x₀ n i ≠ x₀ n j)) ∧
      (∀ n : ℕ, diamV (particleEmpiricalMeasure (x₀ n) (v₀ n)) ≤ diamV f₀) ∧
      Bornology.IsBounded (⋃ n : ℕ, (particleEmpiricalMeasure (x₀ n) (v₀ n)).support) ∧
      Tendsto (fun n ↦ TauCeti.wassersteinEDist 2
        (particleEmpiricalMeasure (x₀ n) (v₀ n)) f₀) atTop (𝓝 0) := by
  classical
  obtain ⟨z₀, hz_supp, hprops, hz_W⟩ := exists_empirical_seq_tendsto_wassersteinTwo hf₀
  let k₀ : Fin d := ⟨0, NeZero.pos d⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k₀ 1
  have he₀ : e₀ k₀ = 1 := by simp [e₀, k₀]
  let xb : ∀ n : ℕ, Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun n i ↦ phasePos (z₀ i)
  let vb : ∀ n : ℕ, Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun n i ↦ phaseVel (z₀ i)
  let S : ∀ n : ℕ, Finset ℝ := fun n ↦
    insert (1 / ((n : ℝ) + 1))
      (((Finset.univ ×ˢ Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
        fun p ↦ xb n p.1 k₀ ≠ xb n p.2 k₀).image fun p ↦ |xb n p.1 k₀ - xb n p.2 k₀| / 2)
  let ε : ℕ → ℝ := fun n ↦ (S n).min' (Finset.insert_nonempty _ _)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hmem
    · positivity
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2))
  have hε_le_inv : ∀ n : ℕ, ε n ≤ 1 / ((n : ℝ) + 1) := fun n ↦
    Finset.min'_le (S n) _ (Finset.mem_insert_self _ _)
  let x₀ : ∀ n : ℕ, Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
    fun n i ↦ xb n i + (ε n / ((n : ℝ) + 1) * (i : ℝ)) • e₀
  have hinj : ∀ n : ℕ, Function.Injective (x₀ n) := by
    intro n i j hij; by_contra hne
    have hcoord : xb n i k₀ + ε n / ((n : ℝ) + 1) * (i : ℝ) =
        xb n j k₀ + ε n / ((n : ℝ) + 1) * (j : ℝ) := by
      simpa [x₀, he₀] using congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u k₀) hij
    have hstep_pos : 0 < ε n / ((n : ℝ) + 1) := div_pos (hε_pos n) (by positivity)
    have hij_real : ((i : ℕ) : ℝ) ≠ ((j : ℕ) : ℝ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hne)
    by_cases hbase : xb n i k₀ = xb n j k₀
    · rw [hbase, add_right_inj, mul_eq_mul_left_iff] at hcoord
      exact hij_real (hcoord.resolve_right hstep_pos.ne')
    · have hmem : |xb n i k₀ - xb n j k₀| / 2 ∈ S n := Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbase⟩, rfl⟩)
      have hε_le_gap : ε n ≤ |xb n i k₀ - xb n j k₀| / 2 := Finset.min'_le (S n) _ hmem
      have hi_lt : ((i : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
      have hj_lt : ((j : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      have hdiff_lt : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| < (n : ℝ) + 1 :=
        abs_lt.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],
          by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
      have hpert_lt : |ε n / ((n : ℝ) + 1) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))| < ε n := by
        rw [abs_mul, abs_of_pos hstep_pos, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        exact mul_lt_mul_of_pos_left hdiff_lt (hε_pos n)
      have heq_sub : xb n i k₀ - xb n j k₀ =
          -(ε n / ((n : ℝ) + 1) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))) := by linarith
      have habs_eq : |xb n i k₀ - xb n j k₀| =
          |ε n / ((n : ℝ) + 1) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))| := by rw [heq_sub, abs_neg]
      rw [habs_eq] at hε_le_gap
      linarith [hε_pos n]
  have hshift_norm : ∀ n : ℕ, ∀ i : Fin (n + 1), dist (x₀ n i) (xb n i) ≤ 1 / ((n : ℝ) + 1) := by
    intro n i
    have hi_le : ((i : ℕ) : ℝ) ≤ (n : ℝ) + 1 := mod_cast le_of_lt i.isLt
    have hcoef_nn : 0 ≤ ε n / ((n : ℝ) + 1) * (i : ℝ) :=
      mul_nonneg (div_nonneg (hε_pos n).le (by positivity)) (Nat.cast_nonneg _)
    have hcoef_le : ε n / ((n : ℝ) + 1) * (i : ℝ) ≤ ε n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hi_le (hε_pos n).le
    rw [dist_eq_norm, show x₀ n i - xb n i = (ε n / ((n : ℝ) + 1) * (i : ℝ)) • e₀ by simp [x₀],
      norm_smul, Real.norm_of_nonneg hcoef_nn, show ‖e₀‖ = 1 by simp [e₀], mul_one]
    exact hcoef_le.trans (hε_le_inv n)
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseSpace d)).mp hf₀
  have hbdd_unif : Bornology.IsBounded
      (⋃ n : ℕ, (particleEmpiricalMeasure (x₀ n) (vb n)).support) := by
    refine (Metric.isBounded_closedBall (x := (0 : PhaseSpace d))
      (r := max R₀ 0 + 1 + max R₀ 0)).subset fun w hw ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp hw
    rw [support_particleEmpiricalMeasure] at hn; obtain ⟨i, rfl⟩ := hn
    have hz_ball : ‖z₀ i‖ ≤ max R₀ 0 := by
      have hd := Metric.mem_closedBall.mp (hR₀ (hz_supp i))
      rw [dist_zero_right] at hd
      exact hd.trans (le_max_left R₀ 0)
    have hxb_le : dist (xb n i) 0 ≤ max R₀ 0 := by
      rw [dist_zero_right]; exact (norm_phasePos_le (z₀ i)).trans hz_ball
    have hx_le : dist (x₀ n i) 0 ≤ max R₀ 0 + 1 :=
      (dist_triangle _ (xb n i) 0).trans ((add_le_add (hshift_norm n i) hxb_le).trans
        ((add_le_add (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by positivity)) le_rfl).trans_eq (add_comm _ _)))
    have hv_le : dist (vb n i) 0 ≤ max R₀ 0 := by
      rw [dist_zero_right]; exact (norm_phaseVel_le (z₀ i)).trans hz_ball
    rw [Metric.mem_closedBall, ← phaseMk_zero]
    exact (dist_phaseMk_le_add _ _ 0 0).trans (add_le_add hx_le hv_le)
  have hW_pert : Tendsto (fun n ↦ TauCeti.wassersteinEDist 2
      (particleEmpiricalMeasure (x₀ n) (vb n)) f₀) atTop (𝓝 0) := by
    have hshift_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hshift_tend.add hz_W) (fun _ ↦ bot_le) fun n ↦ ?_
    refine (TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num)
      (particleEmpiricalMeasure (x₀ n) (vb n)) (particleEmpiricalMeasure (xb n) (vb n)) f₀).trans
      (add_le_add ?_ le_rfl)
    refine (wassersteinEDist_particleEmpiricalMeasure_le (x₀ n) (vb n) (xb n) (vb n)).trans ?_
    rw [dist_self, add_zero]
    exact ENNReal.ofReal_le_ofReal ((dist_pi_le_iff (by positivity)).mpr fun i ↦ by
      simpa only [one_div] using hshift_norm n i)
  exact ⟨x₀, vb, hinj, fun n _ _ hne ↦ (hinj n).ne hne,
    fun n ↦ by simpa only [diamV_particleEmpiricalMeasure] using (hprops n).2.2, hbdd_unif, hW_pert⟩

end EmpiricalInitialization

/-! ### Part 2: Wasserstein, Narrow, and $C_c$ Equivalence on Uniformly Bounded Supports -/

section TopologyEquivalence

/-- Monotonicity between the $1$-Wasserstein and $2$-Wasserstein extended distances for any
probability measure `μ` on `PhaseSpace d`. -/
theorem wassersteinOne_le_wassersteinTwo {d : ℕ}
    (μ ν : Measure (PhaseSpace d)) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 1 μ ν ≤ TauCeti.wassersteinEDist 2 μ ν :=
  TauCeti.wassersteinEDist_mono_exponent (by norm_num) μ ν

/-- Real-valued $W_1 \le W_2$ comparison for probability measures on `PhaseSpace d` with finite
second moments. -/
theorem wassersteinOne_toReal_le_wassersteinTwo_toReal {d : ℕ}
    {μ ν : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ (TauCeti.wassersteinEDist 2 μ ν).toReal :=
  ENNReal.toReal_mono
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ).mp hν)
    (wassersteinOne_le_wassersteinTwo μ ν)

/-- Kantorovich–Rubinstein Lipschitz pairing bound: for probability measures `μ, ν` on
`PhaseSpace d` with finite first moments and any `K`-Lipschitz function `g : PhaseSpace d → ℝ`,
`|∫ z, g z ∂μ - ∫ z, g z ∂ν| ≤ K * (W_1(μ, ν)).toReal`. -/
theorem abs_integral_sub_le_lip_mul_wassersteinOne {d : ℕ}
    {μ ν : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {K : ℝ≥0} {g : PhaseSpace d → ℝ} (hg : LipschitzWith K g) :
    |∫ z, g z ∂μ - ∫ z, g z ∂ν| ≤ (K : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ).mp hν
  rcases eq_or_ne K 0 with rfl | hK0
  · have hconst : ∀ z : PhaseSpace d, g z = g 0 := fun z ↦
      dist_le_zero.mp (by simpa using hg.dist_le_mul z 0)
    simp_rw [hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero,
      NNReal.coe_zero, zero_mul]
    exact le_rfl
  · have hK_pos : 0 < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    let g₁ : PhaseSpace d → ℝ := fun z ↦ (K : ℝ)⁻¹ * g z
    have hg₁ : LipschitzWith 1 g₁ := LipschitzWith.of_dist_le_mul fun x y ↦ by
      dsimp only [g₁]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK_pos), ← Real.dist_eq,
        NNReal.coe_one, one_mul]
      exact (mul_le_mul_of_nonneg_left (hg.dist_le_mul x y)
        (inv_nonneg.mpr hK_pos.le)).trans_eq (inv_mul_cancel_left₀ hK_pos.ne' _)
    have hg₁_neg : LipschitzWith 1 (fun z ↦ -g₁ z) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [dist_neg_neg] using hg₁.dist_le_mul x y
    have hi_μ : Integrable g₁ μ := hμ.integrable_of_lipschitzWith hg₁
    have hi_ν : Integrable g₁ ν := hν.integrable_of_lipschitzWith hg₁
    have hpos_le : ∫ z, g₁ z ∂μ - ∫ z, g₁ z ∂ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hne_top).mp
        (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg₁ hi_μ hi_ν)
    have hneg_le : -(∫ z, g₁ z ∂μ - ∫ z, g₁ z ∂ν) ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
      simpa only [integral_neg, neg_sub_neg, neg_sub] using
        (ENNReal.ofReal_le_iff_le_toReal hne_top).mp
          (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg₁_neg hi_μ.neg hi_ν.neg)
    have habs_g₁ : |∫ z, g₁ z ∂μ - ∫ z, g₁ z ∂ν| ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal :=
      abs_le.mpr ⟨by linarith, hpos_le⟩
    have hscale : ∀ z, g z = (K : ℝ) * g₁ z := fun z ↦ by
      dsimp only [g₁]; rw [mul_inv_cancel_left₀ hK_pos.ne']
    simp_rw [hscale, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hK_pos]
    exact mul_le_mul_of_nonneg_left habs_g₁ hK_pos.le

private def mkCompactCutoff {d : ℕ} (R : ℝ) (g : PhaseSpace d → ℝ) (hg : Continuous g) :
    CompactlySupportedContinuousMap (PhaseSpace d) ℝ := by
  let χ : ContDiffBump (0 : PhaseSpace d) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  refine ⟨⟨fun z ↦ χ z * g z, (χ.contDiff (n := (1 : ℕ∞))).continuous.mul hg⟩, ?_⟩
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : PhaseSpace d) (max R 0 + 2))
    isClosed_closure (closure_minimal (fun z hz ↦ ?_) isClosed_closedBall)
  have hz_supp : z ∈ Function.support χ :=
    Function.mem_support.mpr (left_ne_zero_of_mul (Function.mem_support.mp hz))
  rw [χ.support_eq] at hz_supp
  exact Metric.ball_subset_closedBall hz_supp

private lemma mkCompactCutoff_eq_on_closedBall {d : ℕ} (R : ℝ) (g : PhaseSpace d → ℝ)
    (hg : Continuous g) {z : PhaseSpace d} (hz : z ∈ Metric.closedBall (0 : PhaseSpace d) R) :
    mkCompactCutoff R g hg z = g z := by
  let χ : ContDiffBump (0 : PhaseSpace d) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  change χ z * g z = g z
  have hz' : z ∈ Metric.closedBall (0 : PhaseSpace d) (max R 0 + 1) :=
    Metric.closedBall_subset_closedBall
      ((le_max_left R 0).trans (le_add_of_nonneg_right zero_le_one)) hz
  rw [χ.one_of_mem_closedBall hz', one_mul]

private lemma mkCompactCutoff_nonneg {d : ℕ} (R : ℝ) {g : PhaseSpace d → ℝ}
    (hg_nn : ∀ z, 0 ≤ g z) (hg : Continuous g) (z : PhaseSpace d) :
    0 ≤ mkCompactCutoff R g hg z := by
  let χ : ContDiffBump (0 : PhaseSpace d) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  change 0 ≤ χ z * g z
  exact mul_nonneg χ.nonneg (hg_nn z)

/-- On probability measures supported inside a common closed ball `Metric.closedBall 0 R`, narrow
convergence in `ProbabilityMeasure (PhaseSpace d)` is equivalent to weak-$*$ convergence against all
compactly supported continuous functions `CompactlySupportedContinuousMap (PhaseSpace d) ℝ`. -/
theorem tendsto_probabilityMeasure_iff_forall_compactlySupported_of_support_subset
    {d : ℕ} {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (PhaseSpace d)} {μ : ProbabilityMeasure (PhaseSpace d)}
    {R : ℝ} (hμs : ∀ i, (μs i : Measure (PhaseSpace d)).support ⊆ Metric.closedBall 0 R)
    (hμ : (μ : Measure (PhaseSpace d)).support ⊆ Metric.closedBall 0 R) :
    Tendsto μs L (𝓝 μ) ↔
      ∀ ψ : CompactlySupportedContinuousMap (PhaseSpace d) ℝ,
        Tendsto (fun i ↦ ∫ z, ψ z ∂(μs i : Measure (PhaseSpace d))) L
          (𝓝 (∫ z, ψ z ∂(μ : Measure (PhaseSpace d)))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine ⟨fun h ψ ↦ h ψ.toBoundedContinuousFunction, fun h g ↦ ?_⟩
  let ψ := mkCompactCutoff R g g.continuous
  have hcongr : ∀ {ν : Measure (PhaseSpace d)}, ν.support ⊆ Metric.closedBall 0 R →
      ∫ z, ψ z ∂ν = ∫ z, g z ∂ν := fun {ν} hν ↦ integral_congr_ae (by
    filter_upwards [ν.support_mem_ae] with z hz
    exact mkCompactCutoff_eq_on_closedBall R g g.continuous (hν hz))
  simpa only [fun i ↦ hcongr (hμs i), hcongr hμ] using h ψ

/-- On probability measures supported inside a common closed ball `Metric.closedBall 0 R`,
convergence in the `p`-Wasserstein distance (`1 ≤ p < ∞`) is equivalent to narrow convergence in
`ProbabilityMeasure (PhaseSpace d)`. -/
theorem tendsto_wassersteinEDist_iff_tendsto_probabilityMeasure_of_support_subset
    {d : ℕ} {ι : Type*} {L : Filter ι} {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp_top : p ≠ ⊤)
    {μs : ι → ProbabilityMeasure (PhaseSpace d)} {μ : ProbabilityMeasure (PhaseSpace d)}
    {R : ℝ} (hμs : ∀ i, (μs i : Measure (PhaseSpace d)).support ⊆ Metric.closedBall 0 R)
    (hμ : (μ : Measure (PhaseSpace d)).support ⊆ Metric.closedBall 0 R) :
    Tendsto (fun i ↦ TauCeti.wassersteinEDist p
        (μs i : Measure (PhaseSpace d)) (μ : Measure (PhaseSpace d))) L (𝓝 0) ↔
      Tendsto μs L (𝓝 μ) := by
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  refine ⟨fun hW ↦ ?_, fun hP ↦ ?_⟩
  · let Ws : ι → TauCeti.WassersteinSpace p (PhaseSpace d) := fun i ↦
      TauCeti.WassersteinSpace.mk (μs i)
        (hasFiniteMoment_of_isBounded_support (Metric.isBounded_closedBall.subset (hμs i)))
    let W : TauCeti.WassersteinSpace p (PhaseSpace d) :=
      TauCeti.WassersteinSpace.mk μ
        (hasFiniteMoment_of_isBounded_support (Metric.isBounded_closedBall.subset hμ))
    have hWs_lim : Tendsto Ws L (𝓝 W) := EMetric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [hW.eventually (gt_mem_nhds hε)] with i hi
      simpa only [Ws, W, TauCeti.WassersteinSpace.edist_def,
        TauCeti.WassersteinSpace.coe_mk] using hi
    simpa only [Function.comp_def, Ws, W, TauCeti.WassersteinSpace.coe_mk] using
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto W).comp hWs_lim
  · have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    let gm : PhaseSpace d → ℝ := fun y ↦ dist (0 : PhaseSpace d) y ^ p.toReal
    have hgm_cont : Continuous gm :=
      (continuous_const.dist continuous_id).rpow_const fun _ ↦ Or.inr hq.le
    let ψ := mkCompactCutoff R gm hgm_cont
    have hlint_eq : ∀ (ν : ProbabilityMeasure (PhaseSpace d)),
        (ν : Measure (PhaseSpace d)).support ⊆ Metric.closedBall 0 R →
        ∫⁻ y, edist (0 : PhaseSpace d) y ^ p.toReal ∂(ν : Measure (PhaseSpace d)) =
          ENNReal.ofReal (∫ y, ψ y ∂(ν : Measure (PhaseSpace d))) := by
      intro ν hν
      have hi : Integrable ψ (ν : Measure (PhaseSpace d)) :=
        ψ.toBoundedContinuousFunction.integrable (ν : Measure (PhaseSpace d))
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ (mkCompactCutoff_nonneg R (fun _ ↦ by positivity) hgm_cont))]
      refine lintegral_congr_ae ?_
      filter_upwards [(ν : Measure (PhaseSpace d)).support_mem_ae] with y hy
      rw [mkCompactCutoff_eq_on_closedBall R gm hgm_cont (hν hy)]
      dsimp only [gm]
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq.le]
    have hμ_fin : ∫⁻ y, edist (0 : PhaseSpace d) y ^ p.toReal
        ∂(μ : Measure (PhaseSpace d)) ≠ ⊤ := by
      rw [hlint_eq μ hμ]; exact ENNReal.ofReal_ne_top
    have hP_ψ := (tendsto_probabilityMeasure_iff_forall_compactlySupported_of_support_subset
      hμs hμ).mp hP ψ
    have hlim_mom : Tendsto (fun i ↦ ∫⁻ y, edist (0 : PhaseSpace d) y ^ p.toReal
        ∂(μs i : Measure (PhaseSpace d))) L
        (𝓝 (∫⁻ y, edist (0 : PhaseSpace d) y ^ p.toReal ∂(μ : Measure (PhaseSpace d)))) := by
      simpa only [Function.comp_def, fun i ↦ hlint_eq (μs i) (hμs i), hlint_eq μ hμ] using
        (ENNReal.continuous_ofReal.tendsto _).comp hP_ψ
    exact TauCeti.tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral
      hp0 hp_top hP 0 hμ_fin hlim_mom

/-- Equivalence of `W_p` convergence (`1 ≤ p < ∞`), narrow convergence in `ProbabilityMeasure`,
testing against bounded continuous functions, and weak-$*$ convergence against compactly supported
continuous functions for sequences supported inside a common closed ball `Metric.closedBall 0 R`.
-/
theorem tendsto_wasserstein_iff_narrow_and_compactlySupported {d : ℕ} {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp_top : p ≠ ⊤)
    {μ_n : ℕ → ProbabilityMeasure (PhaseSpace d)} {μ : ProbabilityMeasure (PhaseSpace d)}
    {R : ℝ} (hμ_n : ∀ n, (μ_n n : Measure (PhaseSpace d)).support ⊆ Metric.closedBall 0 R)
    (hμ : (μ : Measure (PhaseSpace d)).support ⊆ Metric.closedBall 0 R) :
    List.TFAE
      [Tendsto (fun n ↦ TauCeti.wassersteinEDist p
          (μ_n n : Measure (PhaseSpace d)) (μ : Measure (PhaseSpace d))) atTop (𝓝 0),
        Tendsto μ_n atTop (𝓝 μ),
        ∀ g : PhaseSpace d →ᵇ ℝ,
          Tendsto (fun n ↦ ∫ z, g z ∂(μ_n n : Measure (PhaseSpace d))) atTop
            (𝓝 (∫ z, g z ∂(μ : Measure (PhaseSpace d)))),
        ∀ ψ : CompactlySupportedContinuousMap (PhaseSpace d) ℝ,
          Tendsto (fun n ↦ ∫ z, ψ z ∂(μ_n n : Measure (PhaseSpace d))) atTop
            (𝓝 (∫ z, ψ z ∂(μ : Measure (PhaseSpace d))))] := by
  tfae_have 1 ↔ 2 :=
    tendsto_wassersteinEDist_iff_tendsto_probabilityMeasure_of_support_subset hp₁ hp_top hμ_n hμ
  tfae_have 2 ↔ 3 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto
  tfae_have 2 ↔ 4 :=
    tendsto_probabilityMeasure_iff_forall_compactlySupported_of_support_subset hμ_n hμ
  tfae_finish

end TopologyEquivalence

/-! ### Part 3: Kinetic Well-Posedness and Quantitative Mean-Field Limit -/

section WellPosednessAndMeanField

private lemma stabRate_mono {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) {T : ℝ} (hT : 0 ≤ T)
    {D₁ D₂ D : ℝ} (hD₁ : D₁ ≤ D) (hD₂ : D₂ ≤ D) :
    Real.exp ((2 * characteristicStabConst hφ η D₁ D₂ +
      fuzzyForceWassersteinConst hφ η D₁ D₂ ^ 2 *
        Real.exp (2 * characteristicStabConst hφ η D₁ D₂ * T)) * T) ≤
    Real.exp ((2 * characteristicStabConst hφ η D D +
      fuzzyForceWassersteinConst hφ η D D ^ 2 *
        Real.exp (2 * characteristicStabConst hφ η D D * T)) * T) := by
  have hmax : max D₁ D₂ ≤ max D D := max_le (hD₁.trans (le_max_left D D))
    (hD₂.trans (le_max_right D D))
  have hc₂ : characteristicStabConst hφ η D₁ D₂ ≤ characteristicStabConst hφ η D D := by
    rw [characteristicStabConst_def, characteristicStabConst_def]
    linarith [fuzzyForceLipConst_mono hφ hη₀ hmax]
  have hc₁ : fuzzyForceWassersteinConst hφ η D₁ D₂ ≤ fuzzyForceWassersteinConst hφ η D D := by
    rw [fuzzyForceWassersteinConst_def, fuzzyForceWassersteinConst_def]
    have hsup := hφ.supBound_nonneg; have hcap := MeasureTheory.shellCapConst_nonneg d σ; gcongr
  have hsq := pow_le_pow_left₀ (fuzzyForceWassersteinConst_pos hφ η D₁ D₂).le hc₁ 2
  have hexp : Real.exp (2 * characteristicStabConst hφ η D₁ D₂ * T) ≤
      Real.exp (2 * characteristicStabConst hφ η D D * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hT)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add (by linarith) (mul_le_mul hsq hexp (Real.exp_pos _).le (sq_nonneg _))) hT)

private lemma bddAbove_wassersteinTwo_image {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η T : ℝ} {f₀ f₀' : Measure (PhaseSpace d)} {f f' : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (hsol' : IsWeakFuzzySolution φ η T f₀' f') :
    BddAbove ((fun t ↦ (TauCeti.wassersteinEDist 2 (f t) (f' t)).toReal) '' Set.Icc 0 T) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine isCompact_Icc.bddAbove_image ((continuous_dist.comp_continuousOn
    (hsol.continuousOn_wassersteinCurve.prodMk hsol'.continuousOn_wassersteinCurve)).congr
    fun s hs ↦ ?_)
  dsimp only [Function.comp_def]
  rw [TauCeti.WassersteinSpace.dist_def, hsol.coe_wassersteinCurve_of_mem hs,
    hsol'.coe_wassersteinCurve_of_mem hs]

private lemma support_subset_closedBall_of_tendsto {d : ℕ}
    {P_n : ℕ → ProbabilityMeasure (PhaseSpace d)} {P : ProbabilityMeasure (PhaseSpace d)}
    (hlim : Tendsto P_n atTop (𝓝 P)) {R : ℝ}
    (hsupp : ∀ n, (P_n n : Measure (PhaseSpace d)).support ⊆ Metric.closedBall 0 R) :
    (P : Measure (PhaseSpace d)).support ⊆ Metric.closedBall 0 R := by
  set K : Set (PhaseSpace d) := Metric.closedBall 0 R
  have hPn_one : ∀ n, (P_n n : Measure (PhaseSpace d)) K = 1 := fun n ↦
    (prob_compl_eq_zero_iff isClosed_closedBall.measurableSet).mp
      (measure_mono_null (Set.compl_subset_compl.mpr (hsupp n))
        (mem_ae_iff.mp (P_n n : Measure (PhaseSpace d)).support_mem_ae))
  have hge_one : (1 : ℝ≥0∞) ≤ (P : Measure (PhaseSpace d)) K := by
    simpa only [hPn_one, limsup_const] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (F := K) isClosed_closedBall
  have hae : ∀ᵐ z ∂(P : Measure (PhaseSpace d)), z ∈ K :=
    mem_ae_iff.mpr ((prob_compl_eq_zero_iff isClosed_closedBall.measurableSet).mpr
      (le_antisymm prob_le_one hge_one))
  exact Measure.support_subset_of_isClosed isClosed_closedBall hae

private lemma diam_image_support_le_of_tendsto {d : ℕ}
    {π : PhaseSpace d → EuclideanSpace ℝ (Fin d)} (hπ : Continuous π)
    {P_n : ℕ → ProbabilityMeasure (PhaseSpace d)} {P : ProbabilityMeasure (PhaseSpace d)}
    (hlim : Tendsto P_n atTop (𝓝 P)) {D : ℝ} (hD : 0 ≤ D)
    (hPn : ∀ n, ∀ z₁ ∈ (P_n n : Measure (PhaseSpace d)).support,
      ∀ z₂ ∈ (P_n n : Measure (PhaseSpace d)).support, dist (π z₁) (π z₂) ≤ D) :
    Metric.diam (π '' (P : Measure (PhaseSpace d)).support) ≤ D := by
  refine Metric.diam_le_of_forall_dist_le hD ?_
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
  by_contra hgt; push Not at hgt
  set δ : ℝ := (dist (π z₁) (π z₂) - D) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let U₁ : Set (PhaseSpace d) := π ⁻¹' Metric.ball (π z₁) δ
  let U₂ : Set (PhaseSpace d) := π ⁻¹' Metric.ball (π z₂) δ
  have hU₁_open : IsOpen U₁ := Metric.isOpen_ball.preimage hπ
  have hU₂_open : IsOpen U₂ := Metric.isOpen_ball.preimage hπ
  have hU₁_pos : 0 < (P : Measure (PhaseSpace d)) U₁ :=
    (Measure.mem_support_iff_forall z₁).mp hz₁ U₁ (hU₁_open.mem_nhds (Metric.mem_ball_self hδ_pos))
  have hU₂_pos : 0 < (P : Measure (PhaseSpace d)) U₂ :=
    (Measure.mem_support_iff_forall z₂).mp hz₂ U₂ (hU₂_open.mem_nhds (Metric.mem_ball_self hδ_pos))
  have hlim₁ :=
    hU₁_pos.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU₁_open)
  have hlim₂ :=
    hU₂_pos.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU₂_open)
  obtain ⟨n, hn₁, hn₂⟩ :=
    ((eventually_lt_of_lt_liminf hlim₁).and (eventually_lt_of_lt_liminf hlim₂)).exists
  have hex_mem : ∀ {U : Set (PhaseSpace d)}, 0 < (P_n n : Measure (PhaseSpace d)) U →
      ∃ w ∈ U, w ∈ (P_n n : Measure (PhaseSpace d)).support := fun {U} hpos ↦ by
    by_contra hno; push Not at hno
    have hsub : U ⊆ ((P_n n : Measure (PhaseSpace d)).support)ᶜ := fun w hw hws ↦ hno w hw hws
    exact hpos.ne' (measure_mono_null hsub
      (mem_ae_iff.mp (P_n n : Measure (PhaseSpace d)).support_mem_ae))
  obtain ⟨w₁, hw₁_U, hw₁_s⟩ := hex_mem hn₁
  obtain ⟨w₂, hw₂_U, hw₂_s⟩ := hex_mem hn₂
  have hd₁ : dist (π z₁) (π w₁) < δ := by rw [dist_comm]; exact Metric.mem_ball.mp hw₁_U
  have hd₂ : dist (π w₂) (π z₂) < δ := Metric.mem_ball.mp hw₂_U
  have htri : dist (π z₁) (π z₂) ≤ dist (π z₁) (π w₁) + (dist (π w₁) (π w₂) + dist (π w₂) (π z₂)) :=
    (dist_triangle (π z₁) (π w₁) (π z₂)).trans
      (add_le_add le_rfl (dist_triangle (π w₁) (π w₂) (π z₂)))
  dsimp only [δ] at htri hd₁ hd₂
  linarith [hPn n w₁ hw₁_s w₂ hw₂_s]

private lemma integrable_of_continuous_of_support_subset_closedBall {d : ℕ}
    {μ : Measure (PhaseSpace d)} [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ.support ⊆ Metric.closedBall 0 R) {g : PhaseSpace d → ℝ} (hg : Continuous g) :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : PhaseSpace d) R).bddAbove_image hg.norm.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [μ.support_mem_ae] with z hz
  exact hC ⟨z, hsupp hz, rfl⟩

private lemma norm_weakIntegrand_le_on_closedBall {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ.support ⊆ Metric.closedBall 0 R)
    {ψ : ℝ × PhaseSpace d → ℝ} {M_dψ : ℝ} (hM_nn : 0 ≤ M_dψ)
    (hdψ : ∀ q, ‖fderiv ℝ ψ q‖ ≤ M_dψ) (t : ℝ) {z : PhaseSpace d}
    (hz : z ∈ Metric.closedBall (0 : PhaseSpace d) R) :
    ‖fderiv ℝ ψ (t, z) (1, phaseVelocity φ η μ z)‖ ≤ M_dψ * (1 + 3 * R) := by
  have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hF_le : ‖fuzzyForce φ η μ z‖ ≤ R + R :=
    norm_fuzzyForce_le_of_norm_vel_le hφ hη₀ hη₁ (Metric.isBounded_closedBall.subset hsupp)
      (fun w hw ↦ (norm_phaseVel_le w).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hsupp hw))
      ((norm_phaseVel_le z).trans hz_norm)
  have hV_le : ‖phaseVelocity φ η μ z‖ ≤ 3 * R := by
    rw [phaseVelocity_def, ← dist_zero_right, ← phaseMk_zero]
    have h1 := dist_phaseMk_le_add (phaseVel z) (fuzzyForce φ η μ z) 0 0
    rw [dist_zero_right, dist_zero_right] at h1
    linarith [(norm_phaseVel_le z).trans hz_norm]
  have hpair_le : ‖((1 : ℝ), phaseVelocity φ η μ z)‖ ≤ 1 + 3 * R := by
    rw [Prod.norm_def, norm_one]; exact max_le (by linarith) (by linarith)
  exact ((fderiv ℝ ψ (t, z)).le_opNorm _).trans
    (mul_le_mul (hdψ (t, z)) hpair_le (norm_nonneg _) hM_nn)

private lemma tendsto_weak_lhs_of_meanField {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 < T)
    {x v : ∀ n : ℕ, ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hdisc : ∀ n, IsDiscreteFuzzySolution φ (η * (n + 1 : ℕ)) T (x n 0) (v n 0) (x n) (v n))
    (hweak : ∀ n, IsWeakFuzzySolution φ η T (particleEmpiricalMeasure (x n 0) (v n 0))
      (fun t ↦ particleEmpiricalMeasure (x n t) (v n t)))
    {f : ℝ → Measure (PhaseSpace d)} (hf_prob : ∀ t ∈ Set.Icc 0 T, IsProbabilityMeasure (f t))
    {R : ℝ} (hR : 0 ≤ R)
    (hsupp_n : ∀ n, ∀ t ∈ Set.Icc 0 T,
      (particleEmpiricalMeasure (x n t) (v n t)).support ⊆ Metric.closedBall 0 R)
    (hsupp_f : ∀ t ∈ Set.Icc 0 T, (f t).support ⊆ Metric.closedBall 0 R)
    {D_v : ℝ} (hdv_n : ∀ n, ∀ t ∈ Set.Icc 0 T,
      diamV (particleEmpiricalMeasure (x n t) (v n t)) ≤ D_v)
    (hdv_f : ∀ t ∈ Set.Icc 0 T, diamV (f t) ≤ D_v)
    (hW_pt : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ TauCeti.wassersteinEDist 2
      (particleEmpiricalMeasure (x n t) (v n t)) (f t)) atTop (𝓝 0))
    {ψ : ℝ × PhaseSpace d → ℝ} (hψ : IsWeakTestFunction T ψ) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T,
      (∫ z, fderiv ℝ ψ (t, z)
        (1, phaseVelocity φ η (particleEmpiricalMeasure (x n t) (v n t)) z)
        ∂(particleEmpiricalMeasure (x n t) (v n t)))) atTop
      (𝓝 (∫ t in (0 : ℝ)..T,
        (∫ z, fderiv ℝ ψ (t, z) (1, phaseVelocity φ η (f t) z) ∂(f t)))) := by
  let f_N : ℕ → ℝ → Measure (PhaseSpace d) := fun n t ↦ particleEmpiricalMeasure (x n t) (v n t)
  let I_n : ℕ → ℝ → ℝ := fun n t ↦
    ∫ z, fderiv ℝ ψ (t, z) (1, phaseVelocity φ η (f_N n t) z) ∂(f_N n t)
  let I_lim : ℝ → ℝ := fun t ↦ ∫ z, fderiv ℝ ψ (t, z) (1, phaseVelocity φ η (f t) z) ∂(f t)
  obtain ⟨M_dψ₀, hM_dψ₀⟩ := hψ.norm_fderiv_le
  set M_dψ : ℝ := max M_dψ₀ 0
  have hM_nn : 0 ≤ M_dψ := le_max_right M_dψ₀ 0
  have hdψ : ∀ q, ‖fderiv ℝ ψ q‖ ≤ M_dψ := fun q ↦ (hM_dψ₀ q).trans (le_max_left M_dψ₀ 0)
  have hIn_cont : ∀ n : ℕ, ContinuousOn (I_n n) (Set.Icc 0 T) := by
    intro n
    have hV_cont := continuousOn_phaseVelocity_spacetime hφ hη₀ hη₁ (hweak n)
    have hterm : ∀ i : Fin (n + 1), ContinuousOn
        (fun t ↦ fderiv ℝ ψ (t, phaseMk (x n t i) (v n t i))
          (1, phaseVelocity φ η (f_N n t) (phaseMk (x n t i) (v n t i)))) (Set.Icc 0 T) := by
      intro i
      have hzi : ContinuousOn (fun t ↦ phaseMk (x n t i) (v n t i)) (Set.Icc 0 T) :=
        continuous_phaseMk.comp_continuousOn
          (((continuous_apply i).comp_continuousOn (hdisc n).contDiffOn_pos.continuousOn).prodMk
            ((continuous_apply i).comp_continuousOn (hdisc n).contDiffOn_vel.continuousOn))
      have htz : ContinuousOn (fun t ↦ (t, phaseMk (x n t i) (v n t i))) (Set.Icc 0 T) :=
        continuousOn_id.prodMk hzi
      exact ((hψ.contDiff.continuous_fderiv one_ne_zero).comp_continuousOn htz).clm_apply
        (continuousOn_const.prodMk (hV_cont.comp htz fun t ht ↦ ⟨ht, mem_univ _⟩))
    have hsum_cont : ContinuousOn (fun t ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1), fderiv ℝ ψ (t, phaseMk (x n t i) (v n t i))
          (1, phaseVelocity φ η (f_N n t) (phaseMk (x n t i) (v n t i)))) (Set.Icc 0 T) :=
      continuousOn_const.mul fun t ht ↦ tendsto_finsetSum _ fun i _ ↦ hterm i t ht
    exact hsum_cont.congr fun t _ ↦ by
      simp only [I_n, f_N, integral_particleEmpiricalMeasure, smul_eq_mul]
  have hpt : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ I_n n t) atTop (𝓝 (I_lim t)) := by
    intro t ht
    have : IsProbabilityMeasure (f t) := hf_prob t ht
    let P_n : ℕ → ProbabilityMeasure (PhaseSpace d) := fun n ↦ (f_N n t).toProbabilityMeasure
    let P_t : ProbabilityMeasure (PhaseSpace d) := (f t).toProbabilityMeasure
    have hPn_lim : Tendsto P_n atTop (𝓝 P_t) :=
      (tendsto_wassersteinEDist_iff_tendsto_probabilityMeasure_of_support_subset (μs := P_n)
        (μ := P_t) (by norm_num : (1 : ℝ≥0∞) ≤ 2) ENNReal.ofNat_ne_top
        (fun n ↦ hsupp_n n t ht) (hsupp_f t ht)).mp (hW_pt t ht)
    let g_t : PhaseSpace d → ℝ := fun z ↦ fderiv ℝ ψ (t, z) (1, phaseVelocity φ η (f t) z)
    have hg_t_cont : Continuous g_t :=
      ((hψ.contDiff.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_apply
        (continuous_const.prodMk (lipschitzWith_phaseVelocity hφ hη₀ hη₁
          (Metric.isBounded_closedBall.subset (hsupp_f t ht)) (hdv_f t ht)).continuous)
    have hweak_term : Tendsto (fun n ↦ ∫ z, g_t z ∂(f_N n t)) atTop (𝓝 (I_lim t)) := by
      let ψ_cut := mkCompactCutoff R g_t hg_t_cont
      have hcut_lim := (tendsto_probabilityMeasure_iff_forall_compactlySupported_of_support_subset
        (μs := P_n) (μ := P_t) (fun n ↦ hsupp_n n t ht) (hsupp_f t ht)).mp hPn_lim ψ_cut
      have hcongr_n : ∀ n, ∫ z, ψ_cut z ∂(f_N n t) = ∫ z, g_t z ∂(f_N n t) := fun n ↦
        integral_congr_ae (by
          filter_upwards [(f_N n t).support_mem_ae] with z hz
          exact mkCompactCutoff_eq_on_closedBall R g_t hg_t_cont (hsupp_n n t ht hz))
      have hcongr_f : ∫ z, ψ_cut z ∂(f t) = I_lim t := integral_congr_ae (by
        filter_upwards [(f t).support_mem_ae] with z hz
        exact mkCompactCutoff_eq_on_closedBall R g_t hg_t_cont (hsupp_f t ht hz))
      simpa only [P_n, P_t, Measure.coe_toProbabilityMeasure, hcongr_n, hcongr_f] using hcut_lim
    set c₁ : ℝ := fuzzyForceWassersteinConst hφ η D_v D_v
    have hstrong_diff : Tendsto (fun n ↦ I_n n t - ∫ z, g_t z ∂(f_N n t)) atTop (𝓝 0) := by
      have hW_real : Tendsto (fun n ↦ (TauCeti.wassersteinEDist 2 (f_N n t) (f t)).toReal)
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (hW_pt t ht)
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hW_real.const_mul (M_dψ * c₁))
      have hg_n_cont : Continuous (fun z ↦ fderiv ℝ ψ (t, z) (1, phaseVelocity φ η (f_N n t) z)) :=
        ((hψ.contDiff.continuous_fderiv one_ne_zero).comp
          (continuous_const.prodMk continuous_id)).clm_apply
          (continuous_const.prodMk (lipschitzWith_phaseVelocity hφ hη₀ hη₁
            (Metric.isBounded_closedBall.subset (hsupp_n n t ht)) (hdv_n n t ht)).continuous)
      rw [← integral_sub
        (integrable_of_continuous_of_support_subset_closedBall (hsupp_n n t ht) hg_n_cont)
        (integrable_of_continuous_of_support_subset_closedBall (hsupp_n n t ht) hg_t_cont)]
      refine (norm_integral_le_of_norm_le_const (C := M_dψ * c₁ *
        (TauCeti.wassersteinEDist 2 (f_N n t) (f t)).toReal) (ae_of_all _ fun z ↦ ?_)).trans_eq
        (by simp [probReal_univ])
      have hlin : fderiv ℝ ψ (t, z) (1, phaseVelocity φ η (f_N n t) z) - g_t z =
          fderiv ℝ ψ (t, z)
            ((0 : ℝ), phaseMk 0 (fuzzyForce φ η (f_N n t) z - fuzzyForce φ η (f t) z)) := by
        dsimp only [g_t]; rw [← ContinuousLinearMap.map_sub]; congr 1; ext1
        · exact sub_self 1
        · dsimp only [Prod.snd_sub]
          rw [phaseVelocity_def, phaseVelocity_def, ← phaseMk_sub, sub_self]
      have hnorm_v : ‖((0 : ℝ), phaseMk (0 : EuclideanSpace ℝ (Fin d))
          (fuzzyForce φ η (f_N n t) z - fuzzyForce φ η (f t) z))‖ =
          ‖fuzzyForce φ η (f_N n t) z - fuzzyForce φ η (f t) z‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        have hsq := norm_phaseMk_sq (0 : EuclideanSpace ℝ (Fin d))
          (fuzzyForce φ η (f_N n t) z - fuzzyForce φ η (f t) z)
        rw [norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hlin]
      exact ((fderiv ℝ ψ (t, z)).le_opNorm _).trans
        ((mul_le_mul (hdψ (t, z)) (hnorm_v.trans_le (norm_fuzzyForce_sub_le_wassersteinTwo
          hφ hη₀ hη₁ (Metric.isBounded_closedBall.subset (hsupp_n n t ht))
          (Metric.isBounded_closedBall.subset (hsupp_f t ht)) (hdv_n n t ht) (hdv_f t ht) z))
          (norm_nonneg _) hM_nn).trans_eq (by ring))
    simpa only [sub_add_cancel, zero_add] using hstrong_diff.add hweak_term
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M_dψ * (1 + 3 * R)) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun n ↦
      ((hIn_cont n).mono (Set.uIoc_of_le hT.le ▸ Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
  · refine Eventually.of_forall fun n ↦ ae_of_all _ fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT.le ▸ ht)
    refine (norm_integral_le_of_norm_le_const (C := M_dψ * (1 + 3 * R)) ?_).trans_eq
      (by simp [probReal_univ])
    filter_upwards [(f_N n t).support_mem_ae] with z hz
    exact norm_weakIntegrand_le_on_closedBall hφ hη₀ hη₁ hR (hsupp_n n t ht') hM_nn hdψ t
      (hsupp_n n t ht' hz)
  · exact ae_of_all _ fun t ht ↦ hpt t (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT.le ▸ ht))

/-- Quantitative non-asymptotic propagation-of-chaos bound: for any `N`-particle discrete ODE
solution `(x, v)` (`N ≥ 1`) at threshold `q = η * N` and any weak fuzzy solution `f` on `[0, T]`,
the uniform-in-time `W_2` discrepancy between `particleEmpiricalMeasure (x t) (v t)` and `f t` is
Lipschitz-controlled by their initial `W_2` distance. -/
theorem sSup_wassersteinTwo_of_isDiscreteFuzzySolution_le {d N : ℕ} [NeZero N] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 < T)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hdisc : IsDiscreteFuzzySolution φ (η * N) T x₀ v₀ x v)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hf : IsWeakFuzzySolution φ η T f₀ f) :
    sSup ((fun t ↦ (TauCeti.wassersteinEDist 2
        (particleEmpiricalMeasure (x t) (v t)) (f t)).toReal) '' Set.Icc 0 T) ≤
      Real.exp ((2 * characteristicStabConst hφ η
          (diamV (particleEmpiricalMeasure x₀ v₀)) (diamV f₀) +
        fuzzyForceWassersteinConst hφ η
          (diamV (particleEmpiricalMeasure x₀ v₀)) (diamV f₀) ^ 2 *
          Real.exp (2 * characteristicStabConst hφ η
            (diamV (particleEmpiricalMeasure x₀ v₀)) (diamV f₀) * T)) * T) *
        (TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x₀ v₀) f₀).toReal :=
  sSup_wasserstein_stability hφ hη₀ hη₁ hT.le
    (isWeakFuzzySolution_particleEmpiricalMeasure hφ hη₀ hT hdisc) hf

/-- Asymptotic mean-field convergence along any sequence of microscopic fuzzy ODE solutions whose
initial velocity diameters are uniformly bounded and whose initial empirical measures converge to
`f₀` in `W_2`. -/
theorem tendsto_sSup_wassersteinTwo_of_empirical_init {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 < T)
    {N : ℕ → ℕ} [∀ k, NeZero (N k)]
    {x₀ v₀ : ∀ k : ℕ, Fin (N k) → EuclideanSpace ℝ (Fin d)}
    {x v : ∀ k : ℕ, ℝ → Fin (N k) → EuclideanSpace ℝ (Fin d)}
    (hdisc : ∀ k, IsDiscreteFuzzySolution φ (η * (N k : ℝ)) T (x₀ k) (v₀ k) (x k) (v k))
    (hdiamV : ∃ D : ℝ, ∀ k, diamV (particleEmpiricalMeasure (x₀ k) (v₀ k)) ≤ D)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hf : IsWeakFuzzySolution φ η T f₀ f)
    (hW0 : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2
      (particleEmpiricalMeasure (x₀ k) (v₀ k)) f₀) atTop (𝓝 0)) :
    Tendsto (fun k ↦ sSup ((fun t ↦ (TauCeti.wassersteinEDist 2
        (particleEmpiricalMeasure (x k t) (v k t)) (f t)).toReal) '' Set.Icc 0 T))
      atTop (𝓝 0) ∧
    ∀ t ∈ Set.Icc 0 T, Tendsto (fun k ↦ TauCeti.wassersteinEDist 2
      (particleEmpiricalMeasure (x k t) (v k t)) (f t)) atTop (𝓝 0) := by
  obtain ⟨D₀, hD₀⟩ := hdiamV
  set D : ℝ := max D₀ (diamV f₀)
  set K : ℝ := Real.exp ((2 * characteristicStabConst hφ η D D +
    fuzzyForceWassersteinConst hφ η D D ^ 2 *
      Real.exp (2 * characteristicStabConst hφ η D D * T)) * T)
  have hW0_real : Tendsto (fun k ↦
      (TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (x₀ k) (v₀ k)) f₀).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hW0
  have hsup_le : ∀ k,
      sSup ((fun t ↦ (TauCeti.wassersteinEDist 2
          (particleEmpiricalMeasure (x k t) (v k t)) (f t)).toReal) '' Set.Icc 0 T) ≤
        K * (TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (x₀ k) (v₀ k)) f₀).toReal :=
    fun k ↦ (sSup_wassersteinTwo_of_isDiscreteFuzzySolution_le hφ hη₀ hη₁ hT (hdisc k) hf).trans
      (mul_le_mul_of_nonneg_right
        (stabRate_mono hφ hη₀ hT.le ((hD₀ k).trans (le_max_left D₀ _)) (le_max_right D₀ _))
        ENNReal.toReal_nonneg)
  have hsup_nn : ∀ k, 0 ≤ sSup ((fun t ↦ (TauCeti.wassersteinEDist 2
      (particleEmpiricalMeasure (x k t) (v k t)) (f t)).toReal) '' Set.Icc 0 T) := fun k ↦
    ENNReal.toReal_nonneg.trans (le_csSup
      (bddAbove_wassersteinTwo_image
        (isWeakFuzzySolution_particleEmpiricalMeasure hφ hη₀ hT (hdisc k)) hf)
      ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  have hsup_tend : Tendsto (fun k ↦ sSup ((fun t ↦ (TauCeti.wassersteinEDist 2
      (particleEmpiricalMeasure (x k t) (v k t)) (f t)).toReal) '' Set.Icc 0 T)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hW0_real.const_mul K) hsup_nn hsup_le
  refine ⟨hsup_tend, fun t ht ↦ ?_⟩
  have hpt_real : Tendsto (fun k ↦ (TauCeti.wassersteinEDist 2
      (particleEmpiricalMeasure (x k t) (v k t)) (f t)).toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup_tend
      (fun _ ↦ ENNReal.toReal_nonneg) fun k ↦ le_csSup
        (bddAbove_wassersteinTwo_image
          (isWeakFuzzySolution_particleEmpiricalMeasure hφ hη₀ hT (hdisc k)) hf)
        ⟨t, ht, rfl⟩
  rw [← ENNReal.ofReal_zero]
  refine ((ENNReal.continuous_ofReal.tendsto 0).comp hpt_real).congr fun k ↦ ?_
  have : IsProbabilityMeasure (f t) := hf.isProbabilityMeasure t ht
  exact ENNReal.ofReal_toReal
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_particleEmpiricalMeasure 2 (x k t) (v k t))).mp
      (hf.hasFiniteMoment_two t ht))

private lemma exists_limit_measure_curve {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 < T)
    {f₀ : Measure (PhaseSpace d)} [IsProbabilityMeasure f₀]
    (hf₀ : Bornology.IsBounded f₀.support)
    {x₀ v₀ : ∀ n : ℕ, Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    {x v : ∀ n : ℕ, ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hdv₀ : ∀ n, diamV (particleEmpiricalMeasure (x₀ n) (v₀ n)) ≤ diamV f₀)
    (hz_W : Tendsto (fun n ↦ TauCeti.wassersteinEDist 2
      (particleEmpiricalMeasure (x₀ n) (v₀ n)) f₀) atTop (𝓝 0))
    (hweak : ∀ n, IsWeakFuzzySolution φ η T (particleEmpiricalMeasure (x₀ n) (v₀ n))
      (fun t ↦ particleEmpiricalMeasure (x n t) (v n t))) :
    ∃ f : ℝ → Measure (PhaseSpace d),
      f 0 = f₀ ∧
      (∀ t ∈ Set.Icc 0 T, IsProbabilityMeasure (f t)) ∧
      (∀ t ∈ Set.Icc 0 T, TauCeti.HasFiniteMoment 2 (f t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        Tendsto (fun s ↦ TauCeti.wassersteinEDist 2 (f s) (f t)) (𝓝[Set.Icc 0 T] t) (𝓝 0)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ [IsProbabilityMeasure (f t)],
        Tendsto (fun n ↦ (particleEmpiricalMeasure (x n t) (v n t)).toProbabilityMeasure) atTop
          (𝓝 (f t).toProbabilityMeasure)) ∧
      (∀ t ∈ Set.Icc 0 T,
        Tendsto (fun n ↦ TauCeti.wassersteinEDist 2
          (particleEmpiricalMeasure (x n t) (v n t)) (f t)) atTop (𝓝 0)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  let P₀ : ProbabilityMeasure (PhaseSpace d) := f₀.toProbabilityMeasure
  let W₀_pt : TauCeti.WassersteinSpace 2 (PhaseSpace d) :=
    TauCeti.WassersteinSpace.mk P₀
      (by rw [Measure.coe_toProbabilityMeasure]; exact hasFiniteMoment_of_isBounded_support hf₀)
  let P₀_n : ℕ → ProbabilityMeasure (PhaseSpace d) := fun n ↦
    (particleEmpiricalMeasure (x₀ n) (v₀ n)).toProbabilityMeasure
  let W₀_n : ℕ → TauCeti.WassersteinSpace 2 (PhaseSpace d) := fun n ↦
    TauCeti.WassersteinSpace.mk (P₀_n n)
      (by rw [Measure.coe_toProbabilityMeasure]
          exact hasFiniteMoment_particleEmpiricalMeasure 2 (x₀ n) (v₀ n))
  have hW₀_edist : ∀ n, edist (W₀_n n) W₀_pt =
      TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (x₀ n) (v₀ n)) f₀ := fun n ↦ by
    rw [TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.coe_mk,
      TauCeti.WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure,
      Measure.coe_toProbabilityMeasure]
  have hW₀_tend : Tendsto W₀_n atTop (𝓝 W₀_pt) :=
    tendsto_iff_edist_tendsto_0.mpr (hz_W.congr fun n ↦ (hW₀_edist n).symm)
  let G : ℕ → (Set.Icc 0 T) →ᵇ TauCeti.WassersteinSpace 2 (PhaseSpace d) := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨(Set.Icc 0 T).domRestrict (hweak n).wassersteinCurve,
        (hweak n).continuousOn_wassersteinCurve.domRestrict⟩
  have hG_apply : ∀ n (τ : Set.Icc 0 T), G n τ = (hweak n).wassersteinCurve τ.1 := fun _ _ ↦ rfl
  set K_stab : ℝ := Real.exp ((2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀) +
    fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀) ^ 2 *
      Real.exp (2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀) * T)) * T)
  have hG_dist : ∀ n m : ℕ, dist (G n) (G m) ≤ K_stab * dist (W₀_n n) (W₀_n m) := fun n m ↦ by
    refine (BoundedContinuousFunction.dist_le (mul_nonneg (Real.exp_pos _).le dist_nonneg)).mpr
      fun τ ↦ ?_
    rw [hG_apply, hG_apply, TauCeti.WassersteinSpace.dist_def,
      (hweak n).coe_wassersteinCurve_of_mem τ.2, (hweak m).coe_wassersteinCurve_of_mem τ.2]
    have hdist_W₀ : dist (W₀_n n) (W₀_n m) =
        (TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure (x₀ n) (v₀ n))
          (particleEmpiricalMeasure (x₀ m) (v₀ m))).toReal := by
      rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.coe_mk,
        TauCeti.WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure,
        Measure.coe_toProbabilityMeasure]
    rw [hdist_W₀]
    exact (le_csSup (bddAbove_wassersteinTwo_image (hweak n) (hweak m)) ⟨τ.1, τ.2, rfl⟩).trans
      ((sSup_wasserstein_stability hφ hη₀ hη₁ hT.le (hweak n) (hweak m)).trans
        (mul_le_mul_of_nonneg_right (stabRate_mono hφ hη₀ hT.le (hdv₀ n) (hdv₀ m))
          ENNReal.toReal_nonneg))
  have hG_cauchy : CauchySeq G := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hW₀_tend.cauchySeq
      (ε / K_stab) (div_pos hε (Real.exp_pos _))
    refine ⟨N₀, fun n hn m hm ↦ (hG_dist n m).trans_lt ?_⟩
    exact (mul_lt_mul_of_pos_left (hN₀ n hn m hm) (Real.exp_pos _)).trans_eq
      (mul_div_cancel₀ ε (Real.exp_pos _).ne')
  obtain ⟨G_lim, hG_lim⟩ := cauchySeq_tendsto_of_complete hG_cauchy
  have hG_eval : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      Tendsto (fun n ↦ G n ⟨t, ht⟩) atTop (𝓝 (G_lim ⟨t, ht⟩)) := fun t ht ↦ by
    simpa only [Function.comp_def] using
      ((BoundedContinuousFunction.lipschitz_eval_const ⟨t, ht⟩).continuous.tendsto G_lim).comp
        hG_lim
  let F : ℝ → TauCeti.WassersteinSpace 2 (PhaseSpace d) := fun t ↦
    if ht : t ∈ Set.Icc 0 T then G_lim ⟨t, ht⟩ else W₀_pt
  let f : ℝ → Measure (PhaseSpace d) := fun t ↦
    if ht : t ∈ Set.Icc 0 T then
      ((G_lim ⟨t, ht⟩ : ProbabilityMeasure (PhaseSpace d)) : Measure (PhaseSpace d))
    else f₀
  have hG0_eq : ∀ n, G n ⟨0, h0_mem⟩ = W₀_n n := fun n ↦ by
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [hG_apply, TauCeti.WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure]
    exact ((hweak n).coe_wassersteinCurve_of_mem h0_mem).trans (hweak n).init_eq
  have heq0 : G_lim ⟨0, h0_mem⟩ = W₀_pt :=
    tendsto_nhds_unique (by simpa only [hG0_eq] using hG_eval 0 h0_mem) hW₀_tend
  refine ⟨f, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, fun t ht _ ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [f]
    rw [dite_eq_left h0_mem, heq0, TauCeti.WassersteinSpace.coe_mk,
      Measure.coe_toProbabilityMeasure]
  · dsimp only [f]; rw [dite_eq_left ht]; infer_instance
  · dsimp only [f]; rw [dite_eq_left ht]
    exact TauCeti.WassersteinSpace.hasFiniteMoment (G_lim ⟨t, ht⟩)
  · have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (G_lim.continuous.congr fun τ ↦ by dsimp only [Set.domRestrict, F]; rw [dite_eq_left τ.2])
    exact (continuousOn_wassersteinSpace_iff F fun t ht ↦ by
      dsimp only [F, f]; rw [dite_eq_left ht, dite_eq_left ht]).mp hF_cont
  · have hft_prob : (f t).toProbabilityMeasure =
        (G_lim ⟨t, ht⟩ : ProbabilityMeasure (PhaseSpace d)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [Measure.coe_toProbabilityMeasure]; dsimp only [f]; rw [dite_eq_left ht]
    rw [hft_prob]
    refine ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto _).comp
      (hG_eval t ht)).congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [Function.comp_apply, hG_apply, Measure.coe_toProbabilityMeasure]
    exact (hweak n).coe_wassersteinCurve_of_mem ht
  · dsimp only [f]; rw [dite_eq_left ht]
    refine (tendsto_iff_edist_tendsto_0.mp (hG_eval t ht)).congr fun n ↦ ?_
    rw [hG_apply, TauCeti.WassersteinSpace.edist_def, (hweak n).coe_wassersteinCurve_of_mem ht]

/-- Kinetic well-posedness and mean-field recovery: for every dimension `d : ℕ`, fuzzy perception
kernel `φ`, mass proportion `0 < η ≤ 1`, horizon `0 < T`, and bounded-support probability measure
`f₀` on `PhaseSpace d`, there exists a unique measure-valued weak solution `f` on `[0, T]` issued at
`f₀`, recovered uniformly on `[0, T]` in `W_2` as the mean-field limit of atomic empirical solutions
generated by the microscopic fuzzy ODE system. -/
theorem exists_unique_isWeakFuzzySolution_and_meanFieldLimit {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 < T)
    {f₀ : Measure (PhaseSpace d)} [IsProbabilityMeasure f₀]
    (hf₀ : Bornology.IsBounded f₀.support) :
    ∃ f : ℝ → Measure (PhaseSpace d),
      IsWeakFuzzySolution φ η T f₀ f ∧
      (∀ g : ℝ → Measure (PhaseSpace d),
        IsWeakFuzzySolution φ η T f₀ g → ∀ t ∈ Set.Icc 0 T, g t = f t) ∧
      ∃ (x₀ v₀ : ∀ n : ℕ, Fin (n + 1) → EuclideanSpace ℝ (Fin d))
        (x v : ∀ n : ℕ, ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin d)),
        (∀ n : ℕ, ∀ i : Fin (n + 1), phaseMk (x₀ n i) (v₀ n i) ∈ f₀.support) ∧
        (∀ n : ℕ, IsDiscreteFuzzySolution φ (η * (n + 1 : ℕ)) T (x₀ n) (v₀ n) (x n) (v n)) ∧
        (∀ n : ℕ, IsWeakFuzzySolution φ η T (particleEmpiricalMeasure (x₀ n) (v₀ n))
          (fun t ↦ particleEmpiricalMeasure (x n t) (v n t))) ∧
        Tendsto (fun n ↦ sSup ((fun t ↦ (TauCeti.wassersteinEDist 2
          (particleEmpiricalMeasure (x n t) (v n t)) (f t)).toReal) '' Set.Icc 0 T))
          atTop (𝓝 0) ∧
        (∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ TauCeti.wassersteinEDist 2
          (particleEmpiricalMeasure (x n t) (v n t)) (f t)) atTop (𝓝 0)) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨z₀, hz_supp, hinit_props, hz_W⟩ := exists_empirical_seq_tendsto_wassersteinTwo hf₀
  let x₀ : ∀ n : ℕ, Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun n i ↦ phasePos (z₀ i)
  let v₀ : ∀ n : ℕ, Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun n i ↦ phaseVel (z₀ i)
  choose x v hdisc hweak using fun n : ℕ ↦
    exists_isWeakFuzzySolution_particleEmpiricalMeasure hφ hη₀ hη₁ hT (x₀ n) (v₀ n)
  obtain ⟨f, hf_init, hf_prob, hf_mom, hf_cont, hP_eval, hW_pt⟩ :=
    exists_limit_measure_curve hφ hη₀ hη₁ hT hf₀ (fun n ↦ (hinit_props n).2.2) hz_W hweak
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseSpace d)).mp hf₀
  set M₀ : ℝ := max R₀ 0
  set R_unif : ℝ := M₀ + T * M₀ + M₀
  have hR_unif_nn : 0 ≤ R_unif := by dsimp only [R_unif, M₀]; positivity
  have hsupp_n : ∀ n, ∀ t ∈ Set.Icc 0 T,
      (particleEmpiricalMeasure (x n t) (v n t)).support ⊆ Metric.closedBall 0 R_unif := by
    intro n t ht z hz
    rw [support_particleEmpiricalMeasure] at hz; obtain ⟨i, rfl⟩ := hz
    have hq_pos : 0 < η * (n + 1 : ℕ) := mul_pos hη₀ (Nat.cast_pos.mpr (Nat.succ_pos n))
    have hnorm_z₀ : ∀ j, ‖z₀ j‖ ≤ M₀ := fun j ↦ by
      have hd := Metric.mem_closedBall.mp (hR₀ (hz_supp j))
      rw [dist_zero_right] at hd; exact hd.trans (le_max_left R₀ 0)
    have hx₀_le : ‖x₀ n‖ ≤ M₀ := (pi_norm_le_iff_of_nonneg (le_max_right R₀ 0)).mpr fun j ↦
      (norm_phasePos_le (z₀ j)).trans (hnorm_z₀ j)
    have hv₀_le : ‖v₀ n‖ ≤ M₀ := (pi_norm_le_iff_of_nonneg (le_max_right R₀ 0)).mpr fun j ↦
      (norm_phaseVel_le (z₀ j)).trans (hnorm_z₀ j)
    have hx_t : dist (x n t i) 0 ≤ M₀ + T * M₀ := by
      rw [dist_zero_right]
      exact ((norm_le_pi_norm (x n t) i).trans
        (norm_pos_le_of_isDiscreteFuzzySolution hφ.nonneg hq_pos (hdisc n) ht)).trans
        (add_le_add hx₀_le (mul_le_mul_of_nonneg_left hv₀_le hT.le))
    have hv_t : dist (v n t i) 0 ≤ M₀ := by
      rw [dist_zero_right]
      exact ((norm_le_pi_norm (v n t) i).trans
        (norm_vel_le_of_isDiscreteFuzzySolution hφ.nonneg hq_pos (hdisc n) ht)).trans hv₀_le
    rw [Metric.mem_closedBall, ← phaseMk_zero]
    exact (dist_phaseMk_le_add _ _ 0 0).trans (add_le_add hx_t hv_t)
  have hsupp_f : ∀ t ∈ Set.Icc 0 T, (f t).support ⊆ Metric.closedBall 0 R_unif := fun t ht ↦ by
    have : IsProbabilityMeasure (f t) := hf_prob t ht
    exact support_subset_closedBall_of_tendsto (hP_eval t ht) (fun n ↦ hsupp_n n t ht)
  have hdv_n : ∀ n, ∀ t ∈ Set.Icc 0 T,
      diamV (particleEmpiricalMeasure (x n t) (v n t)) ≤ diamV f₀ := fun n t ht ↦
    ((hweak n).diamV_le t ht).trans (hinit_props n).2.2
  have hdx_f : ∀ t ∈ Set.Icc 0 T, diamX (f t) ≤ diamX f₀ + t * diamV f₀ := fun t ht ↦ by
    have : IsProbabilityMeasure (f t) := hf_prob t ht
    rw [diamX_def]
    refine diam_image_support_le_of_tendsto continuous_phasePos (hP_eval t ht)
      (add_nonneg (diamX_nonneg f₀) (mul_nonneg ht.1 (diamV_nonneg f₀))) fun n z₁ hz₁ z₂ hz₂ ↦ ?_
    exact (dist_phasePos_le_diamX (isBounded_support_particleEmpiricalMeasure _ _) hz₁ hz₂).trans
      (((hweak n).diamX_le t ht).trans (add_le_add (hinit_props n).2.1
        (mul_le_mul_of_nonneg_left (hinit_props n).2.2 ht.1)))
  have hdv_f : ∀ t ∈ Set.Icc 0 T, diamV (f t) ≤ diamV f₀ := fun t ht ↦ by
    have : IsProbabilityMeasure (f t) := hf_prob t ht
    rw [diamV_def]
    refine diam_image_support_le_of_tendsto continuous_phaseVel (hP_eval t ht)
      (diamV_nonneg f₀) fun n z₁ hz₁ z₂ hz₂ ↦ ?_
    exact (dist_phaseVel_le_diamV (isBounded_support_particleEmpiricalMeasure _ _) hz₁ hz₂).trans
      (hdv_n n t ht)
  have hf_sol : IsWeakFuzzySolution φ η T f₀ f := by
    refine ⟨hf_init, hf_prob, hf_mom, hf_cont,
      Metric.isBounded_closedBall.subset (Set.iUnion₂_subset hsupp_f), hdx_f, hdv_f, ?_⟩
    intro ψ hψ
    have hdisc' : ∀ n, IsDiscreteFuzzySolution φ (η * (n + 1 : ℕ)) T
        (x n 0) (v n 0) (x n) (v n) := fun n ↦ by
      rw [(hdisc n).init_pos, (hdisc n).init_vel]; exact hdisc n
    have hweak' : ∀ n, IsWeakFuzzySolution φ η T
        (particleEmpiricalMeasure (x n 0) (v n 0))
        (fun t ↦ particleEmpiricalMeasure (x n t) (v n t)) := fun n ↦ by
      rw [(hdisc n).init_pos, (hdisc n).init_vel]; exact hweak n
    have hlhs := tendsto_weak_lhs_of_meanField hφ hη₀ hη₁ hT hdisc' hweak' hf_prob
      hR_unif_nn hsupp_n hsupp_f hdv_n hdv_f hW_pt hψ
    obtain ⟨M_ψ, hM_ψ⟩ := hψ.norm_le
    let ψ0_bdd : PhaseSpace d →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ ψ (0, z))
        (hψ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)) M_ψ
        fun z ↦ hM_ψ (0, z)
    have : IsProbabilityMeasure (f 0) := hf_prob 0 h0_mem
    have hP0_eq : (f 0).toProbabilityMeasure = f₀.toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective hf_init
    have hP0_lim : Tendsto
        (fun n ↦ (particleEmpiricalMeasure (x₀ n) (v₀ n)).toProbabilityMeasure) atTop
        (𝓝 f₀.toProbabilityMeasure) := by
      refine (hP0_eq ▸ hP_eval 0 h0_mem).congr fun n ↦ ?_
      apply ProbabilityMeasure.toMeasure_injective
      rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
        (hdisc n).init_pos, (hdisc n).init_vel]
    have hrhs : Tendsto (fun n ↦ -∫ z, ψ (0, z) ∂(particleEmpiricalMeasure (x₀ n) (v₀ n)))
        atTop (𝓝 (-∫ z, ψ (0, z) ∂f₀)) := by
      simpa only [Measure.coe_toProbabilityMeasure, ψ0_bdd,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP0_lim ψ0_bdd).neg
    exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ ((hweak n).weak_eq ψ hψ).symm)
  obtain ⟨hsup_tend, _⟩ := tendsto_sSup_wassersteinTwo_of_empirical_init hφ hη₀ hη₁ hT hdisc
    ⟨diamV f₀, fun n ↦ (hinit_props n).2.2⟩ hf_sol hz_W
  refine ⟨f, hf_sol, fun g hg t ht ↦ hg.eq_of_init_eq hφ hη₀ hη₁ hT.le hf_sol ht,
    x₀, v₀, x, v, fun n i ↦ ?_, hdisc, hweak, hsup_tend, hW_pt⟩
  simpa only [x₀, v₀, phaseMk_phasePos_phaseVel] using hz_supp i

/-- Global existence of a measure-valued weak solution `IsWeakFuzzySolution φ η T f₀ f` for any
bounded-support initial probability measure `f₀`. -/
theorem exists_isWeakFuzzySolution {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 < T)
    {f₀ : Measure (PhaseSpace d)} [IsProbabilityMeasure f₀]
    (hf₀ : Bornology.IsBounded f₀.support) :
    ∃ f : ℝ → Measure (PhaseSpace d), IsWeakFuzzySolution φ η T f₀ f := by
  obtain ⟨f, hf, -, -⟩ := exists_unique_isWeakFuzzySolution_and_meanFieldLimit hφ hη₀ hη₁ hT hf₀
  exact ⟨f, hf⟩

/-- Global existence of a measure-valued weak solution formulated directly under separate spatial
and velocity support boundedness (`Bornology.IsBounded (phasePos '' f₀.support)` and
`Bornology.IsBounded (phaseVel '' f₀.support)`). -/
theorem exists_isWeakFuzzySolution_of_isBounded_phasePos_phaseVel {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 < T)
    {f₀ : Measure (PhaseSpace d)} [IsProbabilityMeasure f₀]
    (hx : Bornology.IsBounded (phasePos '' f₀.support))
    (hv : Bornology.IsBounded (phaseVel '' f₀.support)) :
    ∃ f : ℝ → Measure (PhaseSpace d), IsWeakFuzzySolution φ η T f₀ f :=
  exists_isWeakFuzzySolution hφ hη₀ hη₁ hT
    (isBounded_support_iff_phasePos_and_phaseVel.mpr ⟨hx, hv⟩)

end WellPosednessAndMeanField

/-! ### Part 4: Joint Two-Cluster Intended-Domain Non-Vacuity Witness -/

section TwoClusterWitness

/-- Concrete symmetric two-cluster initial probability measure on `PhaseSpace 1` placing equal
mass `2⁻¹` at `(-e₀, e₀)` and `(e₀, -e₀)`, where `e₀ = EuclideanSpace.single 0 1`. -/
def twoClusterInitMeasure : Measure (PhaseSpace 1) :=
  (2⁻¹ : ℝ≥0∞) •
      Measure.dirac (phaseMk (-EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) +
    (2⁻¹ : ℝ≥0∞) •
      Measure.dirac (phaseMk (EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1))

theorem twoClusterInitMeasure_def :
    twoClusterInitMeasure =
      (2⁻¹ : ℝ≥0∞) •
          Measure.dirac (phaseMk (-EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) +
        (2⁻¹ : ℝ≥0∞) •
          Measure.dirac (phaseMk (EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1)) := rfl

@[simp, grind =]
theorem twoClusterInitMeasure_apply {s : Set (PhaseSpace 1)} (hs : MeasurableSet s) :
    twoClusterInitMeasure s =
      (2⁻¹ : ℝ≥0∞) *
          s.indicator 1 (phaseMk (-EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) +
        (2⁻¹ : ℝ≥0∞) *
          s.indicator 1 (phaseMk (EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1)) := by
  rw [twoClusterInitMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]

private lemma twoClusterInitMeasure_eq_particleEmpiricalMeasure :
    twoClusterInitMeasure =
      particleEmpiricalMeasure
        (![-EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] :
          Fin 2 → EuclideanSpace ℝ (Fin 1))
        (![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1] :
          Fin 2 → EuclideanSpace ℝ (Fin 1)) := by
  rw [particleEmpiricalMeasure_eq_sum_dirac, Fin.sum_univ_two, twoClusterInitMeasure_def]
  simp

/-- `twoClusterInitMeasure` is a probability measure on `PhaseSpace 1`. -/
instance isProbabilityMeasure_twoClusterInitMeasure :
    IsProbabilityMeasure twoClusterInitMeasure := by
  rw [twoClusterInitMeasure_eq_particleEmpiricalMeasure]; infer_instance

/-- Topological support of `twoClusterInitMeasure` consists of its two opposite phase-space atoms.
-/
@[simp, grind =]
theorem support_twoClusterInitMeasure :
    twoClusterInitMeasure.support =
      {phaseMk (-EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1),
        phaseMk (EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1)} := by
  rw [twoClusterInitMeasure_eq_particleEmpiricalMeasure, support_particleEmpiricalMeasure]
  ext z; simp [Fin.exists_fin_two, or_comm, eq_comm]

/-- `twoClusterInitMeasure` has bounded support in `PhaseSpace 1`. -/
theorem isBounded_support_twoClusterInitMeasure :
    Bornology.IsBounded twoClusterInitMeasure.support := by
  rw [twoClusterInitMeasure_eq_particleEmpiricalMeasure]
  exact isBounded_support_particleEmpiricalMeasure _ _

/-- `twoClusterInitMeasure` has strictly positive spatial support diameter (`diamX > 0`). -/
theorem diamX_twoClusterInitMeasure_pos : 0 < diamX twoClusterInitMeasure := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hz₁ : phaseMk (-e₀) e₀ ∈ twoClusterInitMeasure.support := by
    rw [support_twoClusterInitMeasure]; exact mem_insert _ _
  have hz₂ : phaseMk e₀ (-e₀) ∈ twoClusterInitMeasure.support := by
    rw [support_twoClusterInitMeasure]; exact mem_insert_of_mem _ (mem_singleton _)
  have hd_pos : 0 < dist (-e₀) e₀ := dist_pos.mpr fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h
    simp [e₀] at h0; norm_num at h0
  exact hd_pos.trans_le (by
    simpa using dist_phasePos_le_diamX isBounded_support_twoClusterInitMeasure hz₁ hz₂)

/-- `twoClusterInitMeasure` has strictly positive velocity support diameter (`diamV > 0`). -/
theorem diamV_twoClusterInitMeasure_pos : 0 < diamV twoClusterInitMeasure := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hz₁ : phaseMk (-e₀) e₀ ∈ twoClusterInitMeasure.support := by
    rw [support_twoClusterInitMeasure]; exact mem_insert _ _
  have hz₂ : phaseMk e₀ (-e₀) ∈ twoClusterInitMeasure.support := by
    rw [support_twoClusterInitMeasure]; exact mem_insert_of_mem _ (mem_singleton _)
  have hd_pos : 0 < dist e₀ (-e₀) := dist_pos.mpr fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h
    simp [e₀] at h0; norm_num at h0
  exact hd_pos.trans_le (by
    simpa using dist_phaseVel_le_diamV isBounded_support_twoClusterInitMeasure hz₁ hz₂)

/-- Joint non-vacuity witness on `PhaseSpace 1`: with `φ = canonicalFuzzyKernel 1 (1 / 2)`,
`η = 1 / 2`, `T = 1`, and the non-Dirac initial law `twoClusterInitMeasure` (`0 < diamX`,
`0 < diamV`, and strictly positive initial `W_2` distance from `Measure.dirac 0`), there exists a
unique kinetic weak solution `f` recovered uniformly in `W_2` by microscopic fuzzy particle
trajectories and satisfying the quantitative `W_2` stability bound against `Measure.dirac 0`. -/
theorem twoCluster_wellPosedness_and_stability_witness :
    let φ := canonicalFuzzyKernel 1 (1 / 2)
    0 < diamX twoClusterInitMeasure ∧
      0 < diamV twoClusterInitMeasure ∧
      0 < (TauCeti.wassersteinEDist 2 twoClusterInitMeasure
        (Measure.dirac (0 : PhaseSpace 1))).toReal ∧
      ∃ f : ℝ → Measure (PhaseSpace 1),
        IsWeakFuzzySolution φ (1 / 2) 1 twoClusterInitMeasure f ∧
        (∀ g : ℝ → Measure (PhaseSpace 1),
          IsWeakFuzzySolution φ (1 / 2) 1 twoClusterInitMeasure g →
            ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = f t) ∧
        (∃ (x₀ v₀ : ∀ n : ℕ, Fin (n + 1) → EuclideanSpace ℝ (Fin 1))
          (x v : ∀ n : ℕ, ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)),
          (∀ n : ℕ, IsDiscreteFuzzySolution φ ((1 / 2 : ℝ) * (n + 1 : ℕ)) 1
            (x₀ n) (v₀ n) (x n) (v n)) ∧
          Tendsto (fun n ↦ sSup ((fun t ↦ (TauCeti.wassersteinEDist 2
            (particleEmpiricalMeasure (x n t) (v n t)) (f t)).toReal) '' Set.Icc (0 : ℝ) 1))
            atTop (𝓝 0)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (TauCeti.wassersteinEDist 2 (f t) (Measure.dirac (0 : PhaseSpace 1))).toReal ≤
            Real.exp ((2 * characteristicStabConst
                (isFuzzyKernel_canonicalFuzzyKernel (d := 1) (σ := 1 / 2) (by norm_num))
                (1 / 2) (diamV twoClusterInitMeasure)
                (diamV (Measure.dirac (0 : PhaseSpace 1))) +
              fuzzyForceWassersteinConst
                (isFuzzyKernel_canonicalFuzzyKernel (d := 1) (σ := 1 / 2) (by norm_num))
                (1 / 2) (diamV twoClusterInitMeasure)
                (diamV (Measure.dirac (0 : PhaseSpace 1))) ^ 2 *
                Real.exp (2 * characteristicStabConst
                  (isFuzzyKernel_canonicalFuzzyKernel (d := 1) (σ := 1 / 2) (by norm_num))
                  (1 / 2) (diamV twoClusterInitMeasure)
                  (diamV (Measure.dirac (0 : PhaseSpace 1))) * 1)) * t) *
              (TauCeti.wassersteinEDist 2 twoClusterInitMeasure
                (Measure.dirac (0 : PhaseSpace 1))).toReal := by
  have hφ := isFuzzyKernel_canonicalFuzzyKernel (d := 1) (σ := 1 / 2) (by norm_num)
  have hne_dirac : twoClusterInitMeasure ≠ Measure.dirac 0 := fun h ↦ by
    have hdx0 : diamX (Measure.dirac (0 : PhaseSpace 1)) = 0 := le_antisymm
      ((Metric.diam_mono (s := phasePos '' (Measure.dirac (0 : PhaseSpace 1)).support) (t := {0})
        (by
          have hsub : (Measure.dirac (0 : PhaseSpace 1)).support ⊆ {0} :=
            Measure.support_subset_of_isClosed isClosed_singleton (by simp)
          rintro _ ⟨z, hz, rfl⟩
          rw [mem_singleton_iff.mp (hsub hz)]; exact mem_singleton 0)
        Bornology.isBounded_singleton).trans_eq Metric.diam_singleton)
      (diamX_nonneg _)
    linarith [h ▸ diamX_twoClusterInitMeasure_pos]
  have hW0_ne_zero : TauCeti.wassersteinEDist 2 twoClusterInitMeasure (Measure.dirac 0) ≠ 0 :=
    fun h0 ↦ hne_dirac (TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero _ _ h0)
  have hW0_ne_top : TauCeti.wassersteinEDist 2 twoClusterInitMeasure (Measure.dirac 0) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_of_isBounded_support isBounded_support_twoClusterInitMeasure)).mp
      (TauCeti.hasFiniteMoment_dirac 2 0)
  obtain ⟨f, hf, huniq, x₀, v₀, x, v, -, hdisc, -, hsup, -⟩ :=
    exists_unique_isWeakFuzzySolution_and_meanFieldLimit hφ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_lt_one
      isBounded_support_twoClusterInitMeasure
  refine ⟨diamX_twoClusterInitMeasure_pos, diamV_twoClusterInitMeasure_pos,
    ENNReal.toReal_pos hW0_ne_zero hW0_ne_top, f, hf, huniq,
    ⟨x₀, v₀, x, v, hdisc, hsup⟩, fun t ht ↦ ?_⟩
  exact wasserstein_stability hφ (by norm_num) (by norm_num) zero_le_one
    hf (isWeakFuzzySolution_dirac_zero _ (1 / 2) 1) ht

end TwoClusterWitness

end Papers.arxiv_2210_05319

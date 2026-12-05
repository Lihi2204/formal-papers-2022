module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Carrizo Vergara, "Necessary and
   sufficient conditions for a family of continuous functions to form a Karhunen-Lo\`eve basis",
   arXiv:2208.14779, https://arxiv.org/abs/2208.14779. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_14779.NecessityAndDini

import Mathlib.Topology.UniformSpace.Dini

/-!
# Necessary and Sufficient Conditions for a Karhunen–Loève Basis

Building on the quantitative increment inequalities, unconditional necessity, and Cauchy–Dini
equivalence in `Papers.«arxiv-2208.14779».NecessityAndDini`, this module formalizes the dense
equicontinuous extension, $L^1(D)$ almost-everywhere convergence, and repaired necessary-and-
sufficient characterization of continuous Karhunen–Loève expansions on compact subsets of Euclidean
space (`arXiv:2208.14779v1`, Ricardo Carrizo Vergara, *Necessary and sufficient conditions for a
family of continuous functions to form a Karhunen-Loève basis*, August 2022), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Reed–Simon Dense Extension & `L¹(D)` Almost-Everywhere Convergence**:
   Extension of pointwise convergence of an equicontinuous sequence from a dense subset to a
   continuous limit on the ambient space
   (`Papers.«arxiv-2208.14779».exists_continuousMap_tendsto_of_equicontinuous_of_dense`), $L^1(D)$
   convergence of diagonal variance partial sums for an $L^2(D)$-orthonormal family with
   nonnegative summable weights
   (`Papers.«arxiv-2208.14779».exists_lp_one_tendsto_klDiagPartialSum`), and induced
   almost-everywhere pointwise convergence
   (`Papers.«arxiv-2208.14779».ae_exists_tendsto_klDiagPartialSum`).
2. **Repaired Characterization & Sharp Clopen / Connected Generalizations**:
   Clopenness of the pointwise-convergence locus under equicontinuity and nonnegative weights
   (`Papers.«arxiv-2208.14779».isClopen_setOf_exists_tendsto_klDiagPartialSum`), sharp
   clopen-positivity characterization
   (`klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_clopen_measure_ne_zero`),
   open-positivity subtype measure characterization
   (`Papers.«arxiv-2208.14779».klKernelPartialSum_tendstoUniformly_iff_equicontinuous`),
   $\ell^1(\mathbb{N})$ and regular-closed variants
   (`Papers.«arxiv-2208.14779».klKernelPartialSum_tendstoUniformly_iff_equicontinuous_memℓp`,
   `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_subset_closure_interior`,
   `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_subset_closure_interior_memℓp`),
   the preconnected-domain characterizations requiring no measure-positivity assumption
   (`klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_isPreconnected`,
   `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_isPreconnected_memℓp`), and the
   six-way `L²(D × D)` and uniform convergence equivalence under open-positive measure
   (`Papers.«arxiv-2208.14779».klKernelPartialSum_convergence_tfae_of_isOpenPosMeasure`,
   `Papers.«arxiv-2208.14779».klKernelPartialSum_tendstoUniformly_iff_tendsto_toCompactProdL2`).

## Main declarations

* `Papers.«arxiv-2208.14779».exists_continuousMap_tendsto_of_equicontinuous_of_dense`,
  `Papers.«arxiv-2208.14779».exists_lp_one_tendsto_klDiagPartialSum`,
  `Papers.«arxiv-2208.14779».ae_exists_tendsto_klDiagPartialSum`.
* `Papers.«arxiv-2208.14779».isClopen_setOf_exists_tendsto_klDiagPartialSum`,
  `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_clopen_measure_ne_zero`,
  `Papers.«arxiv-2208.14779».klKernelPartialSum_tendstoUniformly_iff_equicontinuous`,
  `Papers.«arxiv-2208.14779».klKernelPartialSum_tendstoUniformly_iff_equicontinuous_memℓp`,
  `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_subset_closure_interior`,
  `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_subset_closure_interior_memℓp`,
  `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_isPreconnected`,
  `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_isPreconnected_memℓp`,
  `Papers.«arxiv-2208.14779».klKernelPartialSum_convergence_tfae_of_isOpenPosMeasure`,
  `Papers.«arxiv-2208.14779».klKernelPartialSum_tendstoUniformly_iff_tendsto_toCompactProdL2`.

## Source correspondence

* `CarrizoV_-_Necessary_and_sufficient_conditions_for_KL_basis.tex`
  (`arXiv:2208.14779v1`):
  * Lines 206–207 (`\label{Eq:LimitExpansion}`):
    `Papers.«arxiv-2208.14779».klKernelPartialSum_convergence_tfae_of_isOpenPosMeasure`,
    `Papers.«arxiv-2208.14779».klKernelPartialSum_tendstoUniformly_iff_tendsto_toCompactProdL2`.
  * Lines 247–251:
    `Papers.«arxiv-2208.14779».exists_continuousMap_tendsto_of_equicontinuous_of_dense`,
    `Papers.«arxiv-2208.14779».exists_lp_one_tendsto_klDiagPartialSum`,
    `Papers.«arxiv-2208.14779».ae_exists_tendsto_klDiagPartialSum`.
  * `\label{Theo:KLbasisNecSuf}` (lines 212–262):
    `Papers.«arxiv-2208.14779».isClopen_setOf_exists_tendsto_klDiagPartialSum`,
    `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_clopen_measure_ne_zero`,
    `Papers.«arxiv-2208.14779».klKernelPartialSum_tendstoUniformly_iff_equicontinuous`,
    `Papers.«arxiv-2208.14779».klKernelPartialSum_tendstoUniformly_iff_equicontinuous_memℓp`,
    `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_subset_closure_interior`,
    `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_subset_closure_interior_memℓp`,
    `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_isPreconnected`,
    `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_isPreconnected_memℓp`.

## Formalization Notes

* In `arXiv:2208.14779v1` (`\label{Theo:KLbasisNecSuf}`, lines 212–262), the unamended sufficiency
  direction asserts that equicontinuity of the diagonal partial sums implies uniform convergence of
  the kernel expansion for every compact set `D ⊆ ℝ^d`. When `D` contains a nonempty clopen subset
  of induced Lebesgue measure zero (such as `[0, 1] ∪ {2}`), almost-everywhere convergence on `D`
  need not be dense; see `Papers/arxiv-2208.14779/Counterexample.lean`
  (`Papers.«arxiv-2208.14779».refutation_unamended_klBasis_sufficiency`,
  `Papers.«arxiv-2208.14779».not_unamended_klBasis_theorem`, and
  `Papers.«arxiv-2208.14779».not_unamended_complete_klBasis_theorem`). Adding the sharp hypothesis
  that every nonempty clopen subset of `D` has nonzero subtype Lebesgue measure (or assuming
  `IsOpenPosMeasure`, `D ⊆ closure (interior D)`, or `IsPreconnected D`) restores the full
  equivalence.
-/

public section
noncomputable section

namespace Papers.arxiv_2208_14779

open Filter Finset MeasureTheory Topology

/-! ### 1. Reed–Simon dense extension and `L¹(D)` almost-everywhere convergence -/

section DenseExtensionAndL1

/-- If an equicontinuous sequence of real-valued functions `F : ℕ → X → ℝ` converges pointwise on
a dense subset `S ⊆ X`, then it converges pointwise everywhere on `X` to a continuous limit
`v : C(X, ℝ)`. -/
theorem exists_continuousMap_tendsto_of_equicontinuous_of_dense
    {X : Type*} [TopologicalSpace X] {F : ℕ → X → ℝ} (hF : Equicontinuous F)
    {S : Set X} (hS : Dense S)
    (hconv : ∀ x ∈ S, ∃ y : ℝ, Tendsto (fun n ↦ F n x) atTop (𝓝 y)) :
    ∃ v : C(X, ℝ), ∀ x : X, Tendsto (fun n ↦ F n x) atTop (𝓝 (v x)) := by
  have hpt : ∀ x : X, ∃ y : ℝ, Tendsto (fun n ↦ F n x) atTop (𝓝 y) := by
    intro x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hU : ∀ᶠ y in 𝓝 x, ∀ n, dist (F n x) (F n y) < ε / 3 :=
      Metric.equicontinuousAt_iff_right.mp (hF x) (ε / 3) (by positivity)
    obtain ⟨U, hU_mem, hU_sub⟩ := eventually_iff_exists_mem.mp hU
    obtain ⟨s, hsS, hsU⟩ := hS.inter_nhds_nonempty hU_mem
    obtain ⟨y, hy⟩ := hconv s hsS
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm1 : dist (F m x) (F m s) < ε / 3 := hU_sub s hsU m
    have hn1 : dist (F n s) (F n x) < ε / 3 := by
      rw [dist_comm]
      exact hU_sub s hsU n
    have hmn : dist (F m s) (F n s) < ε / 3 := hN m hm n hn
    calc dist (F m x) (F n x)
        ≤ dist (F m x) (F m s) + dist (F m s) (F n x) := dist_triangle _ _ _
      _ ≤ dist (F m x) (F m s) + (dist (F m s) (F n s) + dist (F n s) (F n x)) := by
          gcongr
          exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  choose v hv using hpt
  have hv_cont : Continuous v :=
    Filter.Tendsto.continuous_of_equicontinuous (tendsto_pi_nhds.mpr hv) hF
  exact ⟨⟨v, hv_cont⟩, hv⟩

/-- For an `L²(D)`-orthonormal sequence `f : ℕ → C(D, ℝ)` on a compact Euclidean domain `D ⊆ ℝ^d`
and nonnegative summable weights `lam : ℕ → ℝ`, the diagonal partial sums
`klDiagPartialSum f lam n` converge in `L¹(D)`. -/
theorem exists_lp_one_tendsto_klDiagPartialSum
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) :
    ∃ v_L1 : Lp ℝ 1 (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume),
      Tendsto (fun n ↦ toCompactDomainL1 hD (klDiagPartialSum f lam n)) atTop (𝓝 v_L1) := by
  have hcauchy_sum : CauchySeq (fun n ↦ ∑ j ∈ Finset.range (n + 1), lam j) :=
    (hlam_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).cauchySeq
  have hcauchy_L1 : CauchySeq (fun n ↦ toCompactDomainL1 hD (klDiagPartialSum f lam n)) := by
    rw [Metric.cauchySeq_iff] at hcauchy_sum ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_sum ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_klDiagPartialSum_toCompactDomainL1 hD hf_ortho hlam m n]
    have hdist_eq : ∑ j ∈ Finset.Ioc (min m n) (max m n), lam j =
        dist (∑ j ∈ Finset.range (m + 1), lam j) (∑ j ∈ Finset.range (n + 1), lam j) := by
      have hsdiff_sub {a b : ℕ} (hab : a ≤ b) :
          ∑ j ∈ Finset.Ioc a b, lam j =
            ∑ j ∈ Finset.range (b + 1), lam j - ∑ j ∈ Finset.range (a + 1), lam j := by
        have hset : Finset.range (b + 1) \ Finset.range (a + 1) = Finset.Ioc a b := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]
          omega
        rw [← hset, Finset.sum_sdiff_eq_sub
          (Finset.range_mono (Nat.succ_le_succ hab))]
      rcases le_total m n with hmn | hnm
      · rw [min_eq_left hmn, max_eq_right hmn, hsdiff_sub hmn, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ hmn)) fun j _ _ ↦ hlam j))]
      · rw [min_eq_right hnm, max_eq_left hnm, hsdiff_sub hnm, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ hnm)) fun j _ _ ↦ hlam j))]
    rw [hdist_eq]
    exact hN m hm n hn
  exact cauchySeq_tendsto_of_complete hcauchy_L1

/-- Under the hypotheses of `exists_lp_one_tendsto_klDiagPartialSum`, the monotone diagonal
partial sums `klDiagPartialSum f lam n x` converge pointwise almost everywhere on `D`. -/
theorem ae_exists_tendsto_klDiagPartialSum
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) :
    ∀ᵐ x ∂(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume),
      ∃ y : ℝ, Tendsto (fun n ↦ klDiagPartialSum f lam n x) atTop (𝓝 y) := by
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  obtain ⟨v_L1, hv_L1⟩ := exists_lp_one_tendsto_klDiagPartialSum hD hf_ortho hlam hlam_sum
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hv_L1).exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ x ∂μ, ∀ n : ℕ,
      (toCompactDomainL1 hD (klDiagPartialSum f lam n) : D → ℝ) x =
        klDiagPartialSum f lam n x :=
    ae_all_iff.mpr fun n ↦ coeFn_toCompactDomainL1 hD (klDiagPartialSum f lam n)
  filter_upwards [hφ_ae, hcoe_all] with x hx_sub hx_coe
  have hsub : Tendsto (fun k ↦ klDiagPartialSum f lam (φ k) x) atTop (𝓝 ((v_L1 : D → ℝ) x)) := by
    refine hx_sub.congr fun k ↦ ?_
    exact hx_coe (φ k)
  refine ⟨(v_L1 : D → ℝ) x, ?_⟩
  have hmono := klDiagPartialSum_mono f hlam x
  have hle_L : ∀ n, klDiagPartialSum f lam n x ≤ (v_L1 : D → ℝ) x := by
    intro n
    have h1 : klDiagPartialSum f lam n x ≤ klDiagPartialSum f lam (φ n) x :=
      hmono (hφ_mono.id_le n)
    have h2 : klDiagPartialSum f lam (φ n) x ≤ (v_L1 : D → ℝ) x :=
      ge_of_tendsto hsub (eventually_atTop.mpr ⟨n, fun k hk ↦ hmono (hφ_mono.monotone hk)⟩)
    exact h1.trans h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsub ε hε
  refine ⟨φ K, fun n hn ↦ ?_⟩
  have hlow : (v_L1 : D → ℝ) x - ε < klDiagPartialSum f lam (φ K) x := by
    have := (abs_lt.mp (by simpa only [Real.dist_eq] using hK K le_rfl)).1
    linarith
  have hmid : klDiagPartialSum f lam (φ K) x ≤ klDiagPartialSum f lam n x := hmono hn
  have hup : klDiagPartialSum f lam n x ≤ (v_L1 : D → ℝ) x := hle_L n
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end DenseExtensionAndL1

/-! ### 2. Repaired characterization and sharp clopen / connected generalizations -/

section RepairedCharacterization

/-- Under equicontinuity of `klDiagPartialSum f lam` and nonnegative weights `0 ≤ lam j`, the
pointwise convergence locus of `n ↦ klDiagPartialSum f lam n x` is clopen in `X`. -/
theorem isClopen_setOf_exists_tendsto_klDiagPartialSum
    {X : Type*} [TopologicalSpace X] {f : ℕ → C(X, ℝ)} {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j)
    (heq : Equicontinuous (fun n (x : X) ↦ klDiagPartialSum f lam n x)) :
    IsClopen {x : X | ∃ y : ℝ, Tendsto (fun n ↦ klDiagPartialSum f lam n x) atTop (𝓝 y)} := by
  let B : Set X := {x : X | ∃ y : ℝ, Tendsto (fun n ↦ klDiagPartialSum f lam n x) atTop (𝓝 y)}
  have hB_bdd : ∀ x : X, x ∈ B ↔ BddAbove (Set.range (fun n ↦ klDiagPartialSum f lam n x)) := by
    intro x
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hbdd ↦ ?_⟩
    · refine ⟨y, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact ge_of_tendsto hy
        (eventually_atTop.mpr ⟨n, fun m hm ↦ klDiagPartialSum_mono f hlam x hm⟩)
    · exact ⟨⨆ n, klDiagPartialSum f lam n x,
        tendsto_atTop_ciSup (klDiagPartialSum_mono f hlam x) hbdd⟩
  have hopen_B : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    obtain ⟨M, hM⟩ := (hB_bdd x₀).mp hx₀
    have hU : ∀ᶠ x in 𝓝 x₀, ∀ n,
        dist (klDiagPartialSum f lam n x₀) (klDiagPartialSum f lam n x) < 1 :=
      Metric.equicontinuousAt_iff_right.mp (heq x₀) 1 zero_lt_one
    filter_upwards [hU] with x hx
    rw [hB_bdd x]
    refine ⟨M + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hx₀_le : klDiagPartialSum f lam n x₀ ≤ M := hM ⟨n, rfl⟩
    have hdiff : klDiagPartialSum f lam n x - klDiagPartialSum f lam n x₀ < 1 := by
      have hlt := abs_lt.mp (by simpa only [Real.dist_eq] using hx n)
      linarith
    linarith
  have hopen_Bc : IsOpen Bᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    have hU : ∀ᶠ x in 𝓝 x₀, ∀ n,
        dist (klDiagPartialSum f lam n x₀) (klDiagPartialSum f lam n x) < 1 :=
      Metric.equicontinuousAt_iff_right.mp (heq x₀) 1 zero_lt_one
    filter_upwards [hU] with x hx hBx
    apply hx₀
    obtain ⟨M, hM⟩ := (hB_bdd x).mp hBx
    rw [hB_bdd x₀]
    refine ⟨M + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hx_le : klDiagPartialSum f lam n x ≤ M := hM ⟨n, rfl⟩
    have hdiff : klDiagPartialSum f lam n x₀ - klDiagPartialSum f lam n x < 1 := by
      have hlt := abs_lt.mp (by simpa only [Real.dist_eq] using hx n)
      exact hlt.2
    linarith
  exact ⟨isOpen_compl_iff.mp hopen_Bc, hopen_B⟩

private theorem klDiagPartialSum_tendsto_of_ae_of_forall_clopen {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (hD_clopen : ∀ U : Set D, IsClopen U → U.Nonempty →
      (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) U ≠ 0)
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam_nonneg : ∀ n, 0 ≤ lam n) (hlam_sum : Summable lam)
    (heq : Equicontinuous (fun n (x : D) ↦ klDiagPartialSum f lam n x)) :
    ∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  let B : Set D := {x : D | ∃ y : ℝ, Tendsto (fun n ↦ klDiagPartialSum f lam n x) atTop (𝓝 y)}
  have hB_clopen : IsClopen B := isClopen_setOf_exists_tendsto_klDiagPartialSum hlam_nonneg heq
  have hae : ∀ᵐ x ∂μ, x ∈ B := ae_exists_tendsto_klDiagPartialSum hD hf_ortho hlam_nonneg hlam_sum
  have hμBc : μ Bᶜ = 0 := ae_iff.mp hae
  have hBc_empty : Bᶜ = ∅ := by
    by_contra hne
    exact hD_clopen Bᶜ hB_clopen.compl (Set.nonempty_iff_ne_empty.mpr hne) hμBc
  have hB_univ : ∀ x : D, ∃ y : ℝ, Tendsto (fun n ↦ klDiagPartialSum f lam n x) atTop (𝓝 y) := by
    intro x
    have hx : x ∉ Bᶜ := fun h ↦ by rw [hBc_empty] at h; exact h
    exact not_not.mp hx
  choose v hv using hB_univ
  have hv_cont : Continuous v :=
    Filter.Tendsto.continuous_of_equicontinuous (tendsto_pi_nhds.mpr hv) heq
  have hunif_v : TendstoUniformly (fun n x ↦ klDiagPartialSum f lam n x) v atTop :=
    Monotone.tendstoUniformly_of_forall_tendsto
      (fun n ↦ (klDiagPartialSum f lam n).continuous)
      (fun m n hmn x ↦ klDiagPartialSum_mono f hlam_nonneg x hmn) hv_cont hv
  have hv_ex : ∃ v' : C(D, ℝ), TendstoUniformly (fun n x ↦ klDiagPartialSum f lam n x) v' atTop :=
    ⟨⟨v, hv_cont⟩, hunif_v⟩
  exact ((klKernelPartialSum_convergence_tfae hD hlam_nonneg (f := f)).out 1 5).mpr hv_ex

/-- Sharp clopen-positivity characterization of uniform convergence of Karhunen–Loève partial
sums: on a compact domain `D ⊆ ℝ^d` where every nonempty clopen subset has positive subtype
Lebesgue measure, an `L²(D)`-orthonormal continuous family `(f_n)` with nonnegative summable weights
`lam` gives uniform convergence of `klKernelPartialSum f lam n` to a continuous covariance kernel if
and only if the diagonal partial sums `klDiagPartialSum f lam n` are equicontinuous on `D`. -/
theorem klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_clopen_measure_ne_zero
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (hD_clopen : ∀ U : Set D, IsClopen U → U.Nonempty →
      (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) U ≠ 0)
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam_nonneg : ∀ n, 0 ≤ lam n) (hlam_sum : Summable lam) :
    (∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
    Equicontinuous (fun n x ↦ klDiagPartialSum f lam n x) := by
  refine ⟨fun ⟨K, _, hunif⟩ ↦ (equicontinuous_klDiagPartialSum_of_tendstoUniformly hD hunif).2,
    fun heq ↦ klDiagPartialSum_tendsto_of_ae_of_forall_clopen hD hD_clopen hf_ortho
      hlam_nonneg hlam_sum heq⟩

/-- Characterization of when an `L²(D)`-orthonormal continuous family `(f_n)` and a summable
sequence of strictly positive weights `(lam_n)` on a compact domain `D ⊆ ℝ^d` with open-positive
subtype Lebesgue measure yield uniform convergence of `klKernelPartialSum f lam n` to a continuous
covariance kernel: this holds if and only if the diagonal sums `klDiagPartialSum f lam n` are
equicontinuous on `D`. -/
theorem klKernelPartialSum_tendstoUniformly_iff_equicontinuous
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    [(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume).IsOpenPosMeasure]
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_sum : Summable lam) :
    (∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
    Equicontinuous (fun n x ↦ klDiagPartialSum f lam n x) := by
  refine ⟨fun ⟨K, _, hunif⟩ ↦ (equicontinuous_klDiagPartialSum_of_tendstoUniformly hD hunif).2,
    fun heq ↦ ?_⟩
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let μ := Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume
  have hlam_nonneg : ∀ n, 0 ≤ lam n := fun n ↦ (hlam_pos n).le
  have hae : ∀ᵐ x ∂μ,
      ∃ y : ℝ, Tendsto (fun n ↦ klDiagPartialSum f lam n x) atTop (𝓝 y) :=
    ae_exists_tendsto_klDiagPartialSum hD hf_ortho hlam_nonneg hlam_sum
  have hdense : Dense {x : D | ∃ y : ℝ, Tendsto (fun n ↦ klDiagPartialSum f lam n x) atTop (𝓝 y)} :=
    Measure.dense_of_ae (μ := μ) hae
  obtain ⟨v, hv⟩ := exists_continuousMap_tendsto_of_equicontinuous_of_dense heq hdense fun _ hx ↦ hx
  have hunif_v : TendstoUniformly (fun n x ↦ klDiagPartialSum f lam n x) v atTop :=
    Monotone.tendstoUniformly_of_forall_tendsto
      (fun n ↦ (klDiagPartialSum f lam n).continuous)
      (fun m n hmn x ↦ klDiagPartialSum_mono f hlam_nonneg x hmn) v.continuous hv
  have hv_ex : ∃ v' : C(D, ℝ), TendstoUniformly (fun n x ↦ klDiagPartialSum f lam n x) v' atTop :=
    ⟨v, hunif_v⟩
  exact ((klKernelPartialSum_convergence_tfae hD hlam_nonneg (f := f)).out 1 5).mpr hv_ex

/-- Version of `klKernelPartialSum_tendstoUniformly_iff_equicontinuous` assuming `Memℓp lam 1`
in place of `Summable lam`. -/
theorem klKernelPartialSum_tendstoUniformly_iff_equicontinuous_memℓp
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    [(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume).IsOpenPosMeasure]
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_l1 : Memℓp lam 1) :
    (∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
    Equicontinuous (fun n x ↦ klDiagPartialSum f lam n x) :=
  klKernelPartialSum_tendstoUniformly_iff_equicontinuous hD hf_ortho hlam_pos
    ((memℓp_one_iff_summable_of_nonneg fun n ↦ (hlam_pos n).le).mp hlam_l1)

/-- Version of `klKernelPartialSum_tendstoUniformly_iff_equicontinuous` for regular closed
compact domains `D ⊆ closure (interior D)`, without an explicit `IsOpenPosMeasure` instance. -/
theorem klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_subset_closure_interior
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (hD_int : D ⊆ closure (interior D))
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_sum : Summable lam) :
    (∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
    Equicontinuous (fun n x ↦ klDiagPartialSum f lam n x) := by
  let _ : (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume).IsOpenPosMeasure :=
    isOpenPosMeasure_comap_subtype_volume_of_subset_closure_interior hD hD_int
  exact klKernelPartialSum_tendstoUniformly_iff_equicontinuous hD hf_ortho hlam_pos hlam_sum

/-- Version of `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_subset_closure_interior`
assuming `Memℓp lam 1` in place of `Summable lam`. -/
theorem klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_subset_closure_interior_memℓp
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (hD_int : D ⊆ closure (interior D))
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_l1 : Memℓp lam 1) :
    (∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
    Equicontinuous (fun n x ↦ klDiagPartialSum f lam n x) :=
  klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_subset_closure_interior
    hD hD_int hf_ortho hlam_pos
    ((memℓp_one_iff_summable_of_nonneg fun n ↦ (hlam_pos n).le).mp hlam_l1)

/-- Preconnected-domain characterization of uniform convergence of Karhunen–Loève partial sums:
for any compact preconnected domain `D ⊆ ℝ^d`, no open-positivity assumption on the subtype
Lebesgue measure is needed because `hf_ortho` forces `μ univ ≠ 0` and every nonempty clopen subset
of `D` equals `univ`. -/
theorem klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_isPreconnected
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hD_conn : IsPreconnected D)
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_sum : Summable lam) :
    (∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
    Equicontinuous (fun n x ↦ klDiagPartialSum f lam n x) := by
  let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD_conn
  have hclopen : ∀ U : Set D, IsClopen U → U.Nonempty →
      (Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume) U ≠ 0 := by
    intro U hU hUne
    rw [hU.eq_univ hUne]
    exact measure_univ_ne_zero_of_orthonormal_toCompactDomainL2 hf_ortho
  exact klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_clopen_measure_ne_zero
    hD hclopen hf_ortho (fun n ↦ (hlam_pos n).le) hlam_sum

/-- Version of `klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_isPreconnected`
assuming `Memℓp lam 1` in place of `Summable lam`. -/
theorem klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_isPreconnected_memℓp
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hD_conn : IsPreconnected D)
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_l1 : Memℓp lam 1) :
    (∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
    Equicontinuous (fun n x ↦ klDiagPartialSum f lam n x) :=
  klKernelPartialSum_tendstoUniformly_iff_equicontinuous_of_isPreconnected
    hD hD_conn hf_ortho hlam_pos
    ((memℓp_one_iff_summable_of_nonneg fun n ↦ (hlam_pos n).le).mp hlam_l1)

end RepairedCharacterization

/-! ### 3. Six-way `L²(D × D)` and uniform convergence equivalence -/

section L2AndUniformEquivalence

/-- Six-way equivalence extending `klKernelPartialSum_convergence_tfae` on an open-positive
compact domain `D ⊆ ℝ^d` with `L²(D × D)` convergence of `klKernelPartialSum f lam n` to a
continuous kernel `K : C(D × D, ℝ)`. -/
theorem klKernelPartialSum_convergence_tfae_of_isOpenPosMeasure
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    [(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume).IsOpenPosMeasure]
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    List.TFAE [
      ∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
        TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop,
      ∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
        ∀ p : D × D, Tendsto (fun n ↦ klKernelPartialSum f lam n p) atTop (𝓝 (K p)),
      ∃ K : C(D × D, ℝ),
        TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop,
      ∃ K : C(D × D, ℝ),
        ∀ p : D × D, Tendsto (fun n ↦ klKernelPartialSum f lam n p) atTop (𝓝 (K p)),
      ∃ v : C(D, ℝ),
        TendstoUniformly (fun n x ↦ klDiagPartialSum f lam n x) v atTop,
      ∃ K : C(D × D, ℝ),
        Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) atTop
          (𝓝 (toCompactProdL2 hD K))
    ] := by
  have htfae := klKernelPartialSum_convergence_tfae hD hlam (f := f)
  tfae_have 1 → 2 := (htfae.out 1 2).mp
  tfae_have 2 → 3 := (htfae.out 2 3).mp
  tfae_have 3 → 4 := (htfae.out 3 4).mp
  tfae_have 4 → 5 := (htfae.out 4 5).mp
  tfae_have 5 → 1 := (htfae.out 5 1).mp
  tfae_have 3 → 6 := fun ⟨K, hunif⟩ ↦ ⟨K, tendsto_toCompactProdL2_of_tendstoUniformly hD hunif⟩
  tfae_have 6 → 1 := fun ⟨K, hL2⟩ ↦
    ⟨K, tendstoUniformly_of_tendsto_toCompactProdL2 hD hf_ortho hlam hL2⟩
  tfae_finish

/-- On an open-positive compact domain `D ⊆ ℝ^d`, `klKernelPartialSum f lam n` converges uniformly
to a continuous covariance kernel if and only if it converges in `L²(D × D)` to the embedding of
some continuous kernel `K : C(D × D, ℝ)` (`\label{Eq:LimitExpansion}`). -/
theorem klKernelPartialSum_tendstoUniformly_iff_tendsto_toCompactProdL2
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    [(Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume).IsOpenPosMeasure]
    {f : ℕ → C(D, ℝ)} (hf_ortho : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)))
    {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    (∃ K : C(D × D, ℝ), ProbabilityTheory.IsCovarianceKernel (Function.curry K) ∧
      TendstoUniformly (fun n p ↦ klKernelPartialSum f lam n p) K atTop) ↔
    (∃ K : C(D × D, ℝ),
      Tendsto (fun n ↦ toCompactProdL2 hD (klKernelPartialSum f lam n)) atTop
        (𝓝 (toCompactProdL2 hD K))) :=
  (klKernelPartialSum_convergence_tfae_of_isOpenPosMeasure hD hf_ortho hlam).out 1 6

end L2AndUniformEquivalence

end Papers.arxiv_2208_14779

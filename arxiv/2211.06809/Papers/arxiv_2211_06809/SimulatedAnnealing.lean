module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai,
"Stochastic optimization: Glauber dynamics versus stochastic cellular automata",
arXiv:2211.06809 (v1), https://arxiv.org/abs/2211.06809v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied. See
README.md. -/

public import Papers.arxiv_2211_06809.InhomogeneousErgodicity
public import Papers.arxiv_2211_06809.MaxCutAndWitnesses
public import Papers.arxiv_2211_06809.ZeroTempLimit

/-!
# Simulated Annealing Ergodic Convergence for Pinned SCA

Weak ergodicity and convergence to the uniform ground-state distribution $\pi^{\mathrm{G}}_\infty$
for the time-inhomogeneous pinned stochastic cellular automaton Markov chain
$\mu P^{\mathrm{SCA}}_{\beta_j, \boldsymbol{q}} P^{\mathrm{SCA}}_{\beta_{j+1}, \boldsymbol{q}}
\cdots P^{\mathrm{SCA}}_{\beta_t, \boldsymbol{q}}$ under the logarithmic inverse-temperature
schedule $\beta_t = \log t / \Gamma$ and spectral pinning condition $q_x \ge \lambda / 2$,
formalizing Theorem 2.3 of Fukushima-Kimura,
Kamijima, Kawamura, and Sakai (`arXiv:2211.06809v1`).

## Main declarations

- `tendsto_sup_tvDistVec_isingSCAMatrix_annealing`: uniform-over-$\mu$ total-variation convergence
  $\lim_{t \to \infty} \sup_\mu \|\mu P^{\mathrm{SCA}}_{\beta_j, \boldsymbol{q}} \cdots
  P^{\mathrm{SCA}}_{\beta_t, \boldsymbol{q}} - \pi^{\mathrm{G}}_\infty\|_{\mathrm{TV}} = 0$
  (Theorem 2.3).
- `tendsto_tvDistVec_vecMul_inhomogMarkovProd_isingSCAMatrix_annealing`: pointwise convergence
  from any initial probability distribution $\mu$.
- `tendsto_sup_tvDistVec_triangleAntiferroJ_annealing`: concrete instantiation of Theorem 2.3 on
  the antiferromagnetic triangle graph $K_3$.

## Source correspondence

In `ISCIE.tex` (`\label{sec:MT}`, lines 273–288):
- Theorem 2.3:
  `tendsto_sup_tvDistVec_isingSCAMatrix_annealing`,
  `tendsto_tvDistVec_vecMul_inhomogMarkovProd_isingSCAMatrix_annealing`,
  `tendsto_sup_tvDistVec_triangleAntiferroJ_annealing`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2211_06809

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

section SimulatedAnnealing

private lemma isingNegCouplingMaxEig_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {J : Matrix V V ℝ} (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0) :
    0 ≤ isingNegCouplingMaxEig J hJ := by
  by_contra hlt
  push Not at hlt
  let hA := isHermitian_iff_isSymm.mpr hJ.neg
  have htr : ∑ i : V, hA.eigenvalues i = 0 := by
    simpa [Matrix.trace, hdiag] using hA.trace_eq_sum_eigenvalues.symm
  have hneg : ∑ i : V, hA.eigenvalues i < 0 :=
    Finset.sum_neg (fun i _ ↦ (isingNegCouplingMaxEig_ge_eigenvalue J hJ i).trans_lt hlt)
      Finset.univ_nonempty
  linarith

private lemma isingAnnealingScale_nonneg_of_pin {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {J : Matrix V V ℝ} (h : V → ℝ) {q : V → ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x : V, J x x = 0) (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x) :
    0 ≤ isingAnnealingScale J h q := by
  have hlam : 0 ≤ isingNegCouplingMaxEig J hJ := isingNegCouplingMaxEig_nonneg hJ hdiag
  rw [isingAnnealingScale_def]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  rw [isingAnnealingSiteBound_def]
  have hqx : 0 ≤ q x := by linarith [hq x]
  have hJsum : 0 ≤ ∑ y : V, |J x y| := Finset.sum_nonneg fun y _ ↦ abs_nonneg _
  linarith [abs_nonneg (h x)]

private lemma eq_zero_of_isingAnnealingScale_eq_zero {V : Type*} [Fintype V] {J : Matrix V V ℝ}
    {h q : V → ℝ} (hq : ∀ x : V, 0 ≤ q x) (hΓ : isingAnnealingScale J h q = 0) :
    J = 0 ∧ h = 0 ∧ q = 0 := by
  rw [isingAnnealingScale_def] at hΓ
  have hsite (x : V) : isingAnnealingSiteBound J h q x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
      rw [isingAnnealingSiteBound_def]
      have hJsum : 0 ≤ ∑ z : V, |J y z| := Finset.sum_nonneg fun z _ ↦ abs_nonneg _
      linarith [hq y, abs_nonneg (h y)]).mp hΓ x (Finset.mem_univ x)
  have hall (x : V) : q x = 0 ∧ h x = 0 ∧ ∀ y : V, J x y = 0 := by
    have hs := hsite x
    rw [isingAnnealingSiteBound_def] at hs
    have hJsum : 0 ≤ ∑ y : V, |J x y| := Finset.sum_nonneg fun y _ ↦ abs_nonneg _
    have hh_nn : 0 ≤ |h x| := abs_nonneg _
    have hq0 : q x = 0 := by linarith [hq x]
    have hh0 : h x = 0 := abs_eq_zero.mp (by linarith [hq x])
    have hJ0 : ∑ y : V, |J x y| = 0 := by linarith [hq x]
    refine ⟨hq0, hh0, fun y ↦ abs_eq_zero.mp ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ abs_nonneg _).mp hJ0 y (Finset.mem_univ y)
  refine ⟨Matrix.ext fun x y ↦ (hall x).2.2 y, funext fun x ↦ (hall x).2.1,
    funext fun x ↦ (hall x).1⟩

private lemma tendsto_sup_tvDistVec_isingSCAMatrix_annealing_of_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (j : ℕ) :
    Tendsto (fun t : ℕ ↦
      sSup {r : ℝ | ∃ μ : (V → Bool) → ℝ, IsProbDist μ ∧
        r = tvDistVec
          (μ ᵥ* inhomogMarkovProd
            (fun k ↦ isingSCAMatrix
              (isingAnnealingBeta (isingAnnealingScale (0 : Matrix V V ℝ) 0 0) k)
              (0 : Matrix V V ℝ) 0 0) j t)
          (isingGroundUniformVec (0 : Matrix V V ℝ) 0)})
      atTop (nhds 0) := by
  have hunif (σ : V → Bool) :
      isingGroundUniformVec (0 : Matrix V V ℝ) 0 σ = 1 / (Fintype.card (V → Bool) : ℝ) := by
    have hgs : isingGroundStateFinset (0 : Matrix V V ℝ) 0 = Finset.univ := by
      ext τ
      simp only [mem_isingGroundStateFinset_iff, isIsingGroundState_iff, isingHamiltonian_zero,
        le_rfl, forall_const, Finset.mem_univ]
    rw [isingGroundUniformVec_apply, hgs, Finset.card_univ]
    simp
  have hstep (k : ℕ) (σ τ : V → Bool) :
      isingSCAMatrix
        (isingAnnealingBeta (isingAnnealingScale (0 : Matrix V V ℝ) 0 0) k)
        (0 : Matrix V V ℝ) 0 0 σ τ = 1 / (Fintype.card (V → Bool) : ℝ) := by
    rw [isingSCAMatrix_apply]
    simp_rw [isingSCALocalProb_def]
    simp [isingCavityField_def, Fintype.card_bool]
  have hprod_step (t : ℕ) (ht : j ≤ t) (μ : (V → Bool) → ℝ) (hμ : IsProbDist μ) :
      μ ᵥ* inhomogMarkovProd
        (fun k ↦ isingSCAMatrix
          (isingAnnealingBeta (isingAnnealingScale (0 : Matrix V V ℝ) 0 0) k)
          (0 : Matrix V V ℝ) 0 0) j t =
      isingGroundUniformVec (0 : Matrix V V ℝ) 0 := by
    induction t, ht using Nat.le_induction with
    | base =>
      rw [inhomogMarkovProd_self]
      ext τ
      simp only [vecMul, dotProduct, hstep, hunif, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]
    | succ t ht ih =>
      rw [inhomogMarkovProd_succ _ ht, ← Matrix.vecMul_vecMul, ih]
      ext τ
      have hsum1 : ∑ _i : V → Bool, (1 / (Fintype.card (V → Bool) : ℝ)) = 1 := by
        simp
      simp only [vecMul, dotProduct, hstep, hunif, ← Finset.sum_mul, hsum1, one_mul]
  have heventually : ∀ᶠ t : ℕ in atTop,
      sSup {r : ℝ | ∃ μ : (V → Bool) → ℝ, IsProbDist μ ∧
        r = tvDistVec
          (μ ᵥ* inhomogMarkovProd
            (fun k ↦ isingSCAMatrix
              (isingAnnealingBeta (isingAnnealingScale (0 : Matrix V V ℝ) 0 0) k)
              (0 : Matrix V V ℝ) 0 0) j t)
          (isingGroundUniformVec (0 : Matrix V V ℝ) 0)} = 0 := by
    refine Filter.eventually_atTop.mpr ⟨j, fun t ht ↦ ?_⟩
    have hset : {r : ℝ | ∃ μ : (V → Bool) → ℝ, IsProbDist μ ∧
        r = tvDistVec
          (μ ᵥ* inhomogMarkovProd
            (fun k ↦ isingSCAMatrix
              (isingAnnealingBeta (isingAnnealingScale (0 : Matrix V V ℝ) 0 0) k)
              (0 : Matrix V V ℝ) 0 0) j t)
          (isingGroundUniformVec (0 : Matrix V V ℝ) 0)} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨isingGroundUniformVec 0 0, isProbDist_isingGroundUniformVec 0 0, ?_⟩⟩
      · rintro ⟨μ, hμ, rfl⟩
        rw [hprod_step t ht μ hμ, tvDistVec_self]
      · rw [hr, hprod_step t ht _ (isProbDist_isingGroundUniformVec 0 0), tvDistVec_self]
    rw [hset, csSup_singleton]
  exact tendsto_const_nhds.congr' (heventually.mono fun _ h ↦ h.symm)

private lemma log_succ_sub_log_le {k : ℕ} (hk : 2 ≤ k) :
    Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) ≤ 1 / ((k - 1 : ℕ) : ℝ) := by
  have hm_ge : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by linarith
  have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    have hnat : k = k - 1 + 1 := by omega
    conv_lhs => rw [hnat]
    push_cast
    ring
  rw [← Real.log_div (by linarith) hm_pos.ne', hk_eq, add_div, div_self hm_pos.ne', add_comm]
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / ((k - 1 : ℕ) : ℝ) + 1 by positivity)]

private lemma tendsto_rpow_neg_shift_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ (-c)) atTop (nhds 0) := by
  have hshift : Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    exact ⟨N + 1, fun k hk ↦ hN.trans (Nat.cast_le.mpr (by omega))⟩
  have hpow : Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp hshift
  have hinv := hpow.inv_tendsto_atTop
  refine hinv.congr fun k ↦ ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  rfl

private lemma tendsto_mul_tvDistVec_isingSCAGibbsVec_annealing {V : Type*} [Fintype V]
    [DecidableEq V] {J : Matrix V V ℝ} (h : V → ℝ) {q : V → ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x : V, J x x = 0) (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x)
    {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun k : ℕ ↦ (k - 1 : ℝ) *
      tvDistVec
        (isingSCAGibbsVec (isingAnnealingBeta Γ (k - 1)) J h q)
        (isingSCAGibbsVec (isingAnnealingBeta Γ k) J h q))
      atTop (nhds 0) := by
  obtain ⟨C, Δ, hC, hΔ, hbound⟩ := exists_isingSCAGibbsVec_tvDist_sub_le h hJ hdiag hq
  have hdom : Tendsto (fun k : ℕ ↦ (C / Γ) * ((k - 1 : ℕ) : ℝ) ^ (-(Δ / Γ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_shift_atTop (div_pos hΔ hΓ)).const_mul (C / Γ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    have hk1 : (0 : ℝ) ≤ (k - 1 : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
      linarith
    exact mul_nonneg hk1 (tvDistVec_nonneg _ _)
  · refine Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    have hm_ge : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by linarith
    have hm_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ k)
    have hβ1_nn : 0 ≤ isingAnnealingBeta Γ (k - 1) :=
      div_nonneg (Real.log_nonneg hm_ge) hΓ.le
    have hβ_le : isingAnnealingBeta Γ (k - 1) ≤ isingAnnealingBeta Γ k :=
      div_le_div_of_nonneg_right
        (Real.log_le_log hm_pos (Nat.cast_le.mpr (Nat.sub_le k 1))) hΓ.le
    have hβ_diff : isingAnnealingBeta Γ k - isingAnnealingBeta Γ (k - 1) ≤
        1 / (Γ * ((k - 1 : ℕ) : ℝ)) := by
      rw [isingAnnealingBeta_def, isingAnnealingBeta_def, ← sub_div, mul_comm Γ, ← div_div]
      exact div_le_div_of_nonneg_right (log_succ_sub_log_le hk) hΓ.le
    have hexp_eq : Real.exp (-isingAnnealingBeta Γ (k - 1) * Δ) =
        ((k - 1 : ℕ) : ℝ) ^ (-(Δ / Γ)) := by
      rw [isingAnnealingBeta_def, Real.rpow_def_of_pos hm_pos]
      congr 1; ring
    have htv := hbound hβ1_nn hβ_le
    rw [hexp_eq] at htv
    calc (k - 1 : ℝ) *
          tvDistVec
            (isingSCAGibbsVec (isingAnnealingBeta Γ (k - 1)) J h q)
            (isingSCAGibbsVec (isingAnnealingBeta Γ k) J h q)
        ≤ ((k - 1 : ℕ) : ℝ) *
            (C * (isingAnnealingBeta Γ k - isingAnnealingBeta Γ (k - 1)) *
              ((k - 1 : ℕ) : ℝ) ^ (-(Δ / Γ))) := by
          rw [← hm_cast]
          exact mul_le_mul_of_nonneg_left htv (Nat.cast_nonneg _)
      _ ≤ ((k - 1 : ℕ) : ℝ) *
            (C * (1 / (Γ * ((k - 1 : ℕ) : ℝ))) * ((k - 1 : ℕ) : ℝ) ^ (-(Δ / Γ))) := by
          gcongr
      _ = (C / Γ) * ((k - 1 : ℕ) : ℝ) ^ (-(Δ / Γ)) := by
          field_simp [hΓ.ne', hm_pos.ne']

private lemma tendsto_tvDistVec_isingSCAGibbsVec_annealing {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (h : V → ℝ) {q : V → ℝ} (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x) {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun t : ℕ ↦
      tvDistVec (isingSCAGibbsVec (isingAnnealingBeta Γ t) J h q) (isingGroundUniformVec J h))
      atTop (nhds 0) := by
  have hlog : Tendsto (fun t : ℕ ↦ isingAnnealingBeta Γ t) atTop atTop :=
    Tendsto.atTop_div_const hΓ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact (tendsto_tvDistVec_isingSCAGibbsVec_atTop h hJ hdiag hq).comp hlog

/-- **Theorem 2.3**: Assume that each pinning
parameter satisfies $q_x \ge \lambda / 2$, where $\lambda = \lambda_{\max}(-J)$ is the largest
eigenvalue of $[-J_{x,y}]_{x,y \in V}$. Under the logarithmic inverse-temperature schedule
$\beta_t = \log t / \Gamma$ with $\Gamma = \sum_{x \in V} \Gamma_x$ and
$\Gamma_x = q_x + |h_x| + \sum_{y \in V} |J_{x,y}|$, for any initial step $j \in \mathbb{N}$,
$$\lim_{t \to \infty} \sup_\mu \big\|\mu P^{\mathrm{SCA}}_{\beta_j, \boldsymbol{q}}
P^{\mathrm{SCA}}_{\beta_{j+1}, \boldsymbol{q}} \cdots P^{\mathrm{SCA}}_{\beta_t, \boldsymbol{q}} -
\pi^{\mathrm{G}}_\infty\big\|_{\mathrm{TV}} = 0.$$ -/
theorem tendsto_sup_tvDistVec_isingSCAMatrix_annealing {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {J : Matrix V V ℝ} (h : V → ℝ) {q : V → ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x : V, J x x = 0) (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x)
    (j : ℕ) :
    Tendsto (fun t : ℕ ↦
      sSup {r : ℝ | ∃ μ : (V → Bool) → ℝ, IsProbDist μ ∧
        r = tvDistVec
          (μ ᵥ* inhomogMarkovProd
            (fun k ↦ isingSCAMatrix
              (isingAnnealingBeta (isingAnnealingScale J h q) k) J h q) j t)
          (isingGroundUniformVec J h)})
      atTop (nhds 0) := by
  have hlam_nn : 0 ≤ isingNegCouplingMaxEig J hJ := isingNegCouplingMaxEig_nonneg hJ hdiag
  have hq_nn : ∀ x : V, 0 ≤ q x := fun x ↦ by linarith [hq x]
  have hΓ_nn : 0 ≤ isingAnnealingScale J h q :=
    isingAnnealingScale_nonneg_of_pin h hJ hdiag hq
  rcases eq_or_lt_of_le hΓ_nn with hΓ0 | hΓpos
  · obtain ⟨rfl, rfl, rfl⟩ := eq_zero_of_isingAnnealingScale_eq_zero hq_nn hΓ0.symm
    exact tendsto_sup_tvDistVec_isingSCAMatrix_annealing_of_zero j
  · let Γ := isingAnnealingScale J h q
    let P : ℕ → Matrix (V → Bool) (V → Bool) ℝ :=
      fun k ↦ isingSCAMatrix (isingAnnealingBeta Γ k) J h q
    let π : ℕ → (V → Bool) → ℝ :=
      fun k ↦ isingSCAGibbsVec (isingAnnealingBeta Γ k) J h q
    let π_inf : (V → Bool) → ℝ := isingGroundUniformVec J h
    have hP_stoch : ∀ k, IsStochasticMatrix (P k) :=
      fun k ↦ isStochasticMatrix_isingSCAMatrix _ J h q
    have hπ_prob : ∀ k, IsProbDist (π k) :=
      fun k ↦ isProbDist_isingSCAGibbsVec _ J h q
    have hπ_stat : ∀ k, IsStationaryMeasure (P k) (π k) :=
      fun k ↦ isStationaryMeasure_isingSCAMatrix _ h q hJ
    have hdoeblin : ∀ k : ℕ, 1 ≤ k → ∀ σ τ : V → Bool,
        (1 / (Fintype.card (V → Bool) : ℝ)) * (1 / (k : ℝ)) ≤ P k σ τ :=
      fun k hk σ τ ↦ isingSCAMatrix_isingAnnealingBeta_ge hΓpos J h q rfl hq_nn hk σ τ
    have hvar : Tendsto (fun k : ℕ ↦ (k - 1 : ℝ) * tvDistVec (π (k - 1)) (π k)) atTop (nhds 0) :=
      tendsto_mul_tvDistVec_isingSCAGibbsVec_annealing h hJ hdiag hq hΓpos
    have herg := tendsto_sup_tvDistVec_inhomogMarkovProd_of_doeblin j hP_stoch hπ_prob hπ_stat
      hdoeblin hvar
    have hlim := tendsto_tvDistVec_isingSCAGibbsVec_annealing h hJ hdiag hq hΓpos
    have hsum : Tendsto (fun t : ℕ ↦
        sSup {r : ℝ | ∃ μ : (V → Bool) → ℝ, IsProbDist μ ∧
          r = tvDistVec (μ ᵥ* inhomogMarkovProd P j t) (π t)} +
        tvDistVec (π t) π_inf) atTop (nhds 0) := by
      simpa using herg.add hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun t ↦ ?_) (fun t ↦ ?_)
    · have hbdd : BddAbove {r : ℝ | ∃ μ : (V → Bool) → ℝ, IsProbDist μ ∧
          r = tvDistVec (μ ᵥ* inhomogMarkovProd P j t) π_inf} := by
        refine ⟨1, ?_⟩
        rintro r ⟨μ, hμ, rfl⟩
        exact tvDistVec_le_one
          ((isStochasticMatrix_inhomogMarkovProd hP_stoch j t).vecMul_isProbDist hμ)
          (isProbDist_isingGroundUniformVec J h)
      exact le_csSup_of_le hbdd
        ⟨π_inf, isProbDist_isingGroundUniformVec J h, rfl⟩ (tvDistVec_nonneg _ _)
    · have hbdd_t : BddAbove {r : ℝ | ∃ μ : (V → Bool) → ℝ, IsProbDist μ ∧
          r = tvDistVec (μ ᵥ* inhomogMarkovProd P j t) (π t)} := by
        refine ⟨1, ?_⟩
        rintro r ⟨μ, hμ, rfl⟩
        exact tvDistVec_le_one
          ((isStochasticMatrix_inhomogMarkovProd hP_stoch j t).vecMul_isProbDist hμ) (hπ_prob t)
      refine csSup_le
        ⟨tvDistVec (π_inf ᵥ* inhomogMarkovProd P j t) π_inf,
          π_inf, isProbDist_isingGroundUniformVec J h, rfl⟩ ?_
      rintro r ⟨μ, hμ, rfl⟩
      have htri := tvDistVec_triangle (μ ᵥ* inhomogMarkovProd P j t) (π t) π_inf
      have hle := le_csSup hbdd_t ⟨μ, hμ, rfl⟩
      linarith

/-- Pointwise simulated annealing convergence for any fixed initial probability distribution
$\mu$ on `V → Bool`. -/
theorem tendsto_tvDistVec_vecMul_inhomogMarkovProd_isingSCAMatrix_annealing {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {J : Matrix V V ℝ} (h : V → ℝ) {q : V → ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x) (j : ℕ)
    {μ : (V → Bool) → ℝ} (hμ : IsProbDist μ) :
    Tendsto (fun t : ℕ ↦
      tvDistVec
        (μ ᵥ* inhomogMarkovProd
          (fun k ↦ isingSCAMatrix
            (isingAnnealingBeta (isingAnnealingScale J h q) k) J h q) j t)
        (isingGroundUniformVec J h))
      atTop (nhds 0) := by
  have hsup := tendsto_sup_tvDistVec_isingSCAMatrix_annealing h hJ hdiag hq j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup
    (fun _ ↦ tvDistVec_nonneg _ _) (fun t ↦ ?_)
  have hbdd : BddAbove {r : ℝ | ∃ ν : (V → Bool) → ℝ, IsProbDist ν ∧
      r = tvDistVec
        (ν ᵥ* inhomogMarkovProd
          (fun k ↦ isingSCAMatrix
            (isingAnnealingBeta (isingAnnealingScale J h q) k) J h q) j t)
        (isingGroundUniformVec J h)} := by
    refine ⟨1, ?_⟩
    rintro r ⟨ν, hν, rfl⟩
    exact tvDistVec_le_one
      ((isStochasticMatrix_inhomogMarkovProd
        (fun k ↦ isStochasticMatrix_isingSCAMatrix _ J h q) j t).vecMul_isProbDist hν)
      (isProbDist_isingGroundUniformVec J h)
  exact le_csSup hbdd ⟨μ, hμ, rfl⟩

/-- Concrete instantiation of Theorem 2.3 on the antiferromagnetic
triangle graph $K_3$ (`triangleAntiferroJ`, $h = 0$, $q \equiv 1$, $\lambda_{\max}(-J) = 2$). -/
theorem tendsto_sup_tvDistVec_triangleAntiferroJ_annealing (j : ℕ) :
    Tendsto (fun t : ℕ ↦
      sSup {r : ℝ | ∃ μ : (Fin 3 → Bool) → ℝ, IsProbDist μ ∧
        r = tvDistVec
          (μ ᵥ* inhomogMarkovProd
            (fun k ↦ isingSCAMatrix
              (isingAnnealingBeta (isingAnnealingScale triangleAntiferroJ 0 (fun _ ↦ 1)) k)
              triangleAntiferroJ 0 (fun _ ↦ 1)) j t)
          (isingGroundUniformVec triangleAntiferroJ 0)})
      atTop (nhds 0) :=
  tendsto_sup_tvDistVec_isingSCAMatrix_annealing 0 isSymm_triangleAntiferroJ
    diag_triangleAntiferroJ
    (fun _ ↦ by rw [isingNegCouplingMaxEig_triangleAntiferroJ]; norm_num) j

end SimulatedAnnealing

end Papers.arxiv_2211_06809

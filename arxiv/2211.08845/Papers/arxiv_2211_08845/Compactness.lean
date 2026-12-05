/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma and Ajay K. Sharma,
   "Compact and order bounded sum of weighted differentiation composition operators",
   arXiv:2211.08845v1, https://arxiv.org/abs/2211.08845. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08845.Boundedness

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Compactness of $S_{\vec{u},\tau}^n$: Lemma 4 and Section 4 Step Lemmas

This module formalizes Lemma 4 and the core Section 4 test-function
and boundary-vanishing implications of Aakriti Sharma and Ajay K. Sharma, *"Compact and order
bounded sum of weighted differentiation composition operators"* (`arXiv:2211.08845v1`):

1. **Sequential compactness characterization (,
   `isCompactDiskOperator_iff_bounded_and_tendsto_zero`)**: proved via Montel's normal-family
   theorem on $\mathbb{D}$, showing $S_{\vec{u},\tau}^n : X \to H_\nu^\infty$ is compact iff it
   is bounded and $\|S_{\vec{u},\tau}^n(f_m)\|_{H_\nu^\infty} \to 0$ for every bounded sequence
   $(f_m)$ in $X$ converging locally uniformly to `0` on $\mathbb{D}$.
2. **Monomial convergence and `(v) ⇒ (iv)` for $\gamma > 0$**:
   `tendstoLocallyUniformlyOn_monomial_zero` proves $z^m \to 0$ locally uniformly on $\mathbb{D}$,
   and `tendsto_norm_diskKernelMoebiusPow_zero_of_pos` proves `(v) ⇒ (iv)` for $\gamma > 0$
   under per-monomial weighted bounds `hmon_bd`.
3. **Downward induction `(iv) ⇒ (iii)` (`compactness_iv_imp_iii`)**:
   $\lim_{|a|\to 1} \|S_{\vec{u},\tau}^n(f_a \sigma_a^k)\|_{H_\nu^\infty} = 0$ ($0 \le k \le n$)
   implies $\lim_{|\tau(z)|\to 1} \nu(z)|u_k(z)| / (1 - |\tau(z)|^2)^{k+\gamma} = 0$.
4. **Sufficiency `(ii) ⇒ (i)` (`compactness_ii_imp_i`)**:
   $\lim_{|\tau(z)|\to 1} \sum_{k=0}^n \nu(z)|u_k(z)| / (1 - |\tau(z)|^2)^{k+\gamma} = 0$
   implies compactness of $S_{\vec{u},\tau}^n : X \to H_\nu^\infty$ via Lemma 4.

## Main declarations

* `Papers.arxiv_2211_08845.HasVanishingMoebiusTestNorm`
* `Papers.arxiv_2211_08845.HasVanishingMonomialWeightedNorm`
* `Papers.arxiv_2211_08845.isCompactDiskOperator_iff_bounded_and_tendsto_zero`
* `Papers.arxiv_2211_08845.tendstoLocallyUniformlyOn_monomial_zero`
* `Papers.arxiv_2211_08845.tendsto_norm_diskKernelMoebiusPow_zero_of_pos`
* `Papers.arxiv_2211_08845.compactness_iv_imp_iii`
* `Papers.arxiv_2211_08845.compactness_ii_imp_i`

## Source correspondence

* `Sum_of_WCO.tex` (`arXiv:2211.08845v1`):
  - Section 2, Lemma 4 (, lines 139–141):
    `isCompactDiskOperator_iff_bounded_and_tendsto_zero`.
  - Section 4, Theorem 2 (, lines 395–484):
    `compactness_iv_imp_iii` (`(iv) ⇒ (iii)`), `compactness_ii_imp_i` (`(ii) ⇒ (i)`).

## Formalization notes

* In Theorem 2(A)(iv) (`Sum_of_WCO.tex:329`), $\lim_{|a|\to 1} \|S_{\vec{u},\tau}^n(f_a
  \sigma_a^k)\|_{H_\nu^\infty} = 0$ holds for $0 \le k \le n$ when $\gamma > 0$ ($X = A^{-\alpha}$,
  $\alpha > 0$, matching line 362 `"Since \gamma > 0"`), but fails for $X = H^\infty$ ($\gamma = 0$)
  for every $0 \le k \le n$ whenever $u_0 \not\equiv 0$ (proved in `Witnesses.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08845

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

private lemma hasSum_nat_add_sub {α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] {f : ℕ → α} {L : α} (k : ℕ) (hf : HasSum f L) :
    HasSum (fun n ↦ f (n + k)) (L - ∑ i ∈ Finset.range k, f i) :=
  (hasSum_nat_add_iff (f := f) k).mpr (by rwa [sub_add_cancel])

/-- Condition (iv) of Theorem 2:
$\lim_{|a| \to 1} \|S_{\vec{u},\tau}^n(f_a \sigma_a^k)\|_{H_\nu^\infty} = 0$ for $0 \le k \le n$. -/
@[expose]
def HasVanishingMoebiusTestNorm (ν : ℂ → ℝ) (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ)
    (n : ℕ) : Prop :=
  ∀ k ≤ n, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ a : ℂ, a ∈ ball (0 : ℂ) 1 → r < ‖a‖ →
      ∀ z ∈ ball (0 : ℂ) 1,
        ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a) z‖ < ε

/-- Condition (v) of Theorem 2(A):
$\lim_{m \to \infty} m^\gamma \|S_{\vec{u},\tau}^n(p_m)\|_{H_\nu^\infty} = 0$. -/
@[expose]
def HasVanishingMonomialWeightedNorm (ν : ℂ → ℝ) (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ)
    (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∀ z ∈ ball (0 : ℂ) 1,
      ν z * ((m : ℝ) ^ γ * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖) < ε

/-- Lemma 4 (, lines 139–141 of `Sum_of_WCO.tex`): for a quasi-Banach holomorphic
function space `X` on $\mathbb{D}$ satisfying compact-evaluation and locally-uniform closed-ball
completeness (`hX_*`), an operator $T : X \to H_\nu^\infty$ realizing $S_{\vec{u},\tau}^n$ is
compact iff $T$ is bounded and `‖T (f m)‖ → 0` for every norm-bounded sequence `(f m)` in $X$
converging locally uniformly to `0` on `Metric.ball (0 : ℂ) 1`. -/
theorem isCompactDiskOperator_iff_bounded_and_tendsto_zero {X : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X] [Bornology X] [FunLike X ℂ ℂ]
    {ν : ℂ → ℝ} [IsDiskWeight ν] {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hτ : IsHolomorphicSelfMapOnDisk τ)
    {T : X → DiskWeightedBanachSpace ν}
    (hT_apply : ∀ (f : X) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z)
    (hX_sub : ∀ (f g : X) (z : ℂ), (f - g) z = f z - g z)
    (hX_holo : ∀ f : X, DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hX_bdd : ∀ s : Set X, Bornology.IsBounded s ↔ ∃ C : ℝ, ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ C)
    (hX_norm_smul : ∀ (c : ℂ) (x : X), ‖c • x‖ = ‖c‖ * ‖x‖)
    (hX_tri : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : X, ‖x - y‖ ≤ K * (‖x‖ + ‖y‖))
    (hX_compact_eval : ∀ r : ℝ, 0 < r → r < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : X) (z : ℂ), ‖z‖ ≤ r → ‖f z‖ ≤ C * ‖f‖)
    (hX_closed_ball : ∀ (f : ℕ → X) (M : ℝ), 0 ≤ M → (∀ m : ℕ, ‖f m‖ ≤ M) →
      ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
        TendstoLocallyUniformlyOn (fun m ↦ (f m : ℂ → ℂ)) g atTop (ball (0 : ℂ) 1) →
          ∃ g₀ : X, ‖g₀‖ ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1, g₀ z = g z) :
    IsCompactDiskOperator T ↔
      IsBoundedDiskOperator T ∧
        ∀ f : ℕ → X, (∃ M : ℝ, ∀ m : ℕ, ‖f m‖ ≤ M) →
          TendstoLocallyUniformlyOn (fun m ↦ (f m : ℂ → ℂ)) (fun _ ↦ 0) atTop
            (ball (0 : ℂ) 1) →
          Tendsto (fun m ↦ ‖T (f m)‖) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := hX_tri
  constructor
  · intro hT_comp
    refine ⟨hT_comp.isBoundedDiskOperator, fun f ⟨M, hf_bd⟩ hf_loc ↦ ?_⟩
    refine tendsto_of_subseq_tendsto fun φ hφ_mono ↦ ?_
    have hrange_bdd : Bornology.IsBounded (Set.range fun m ↦ f (φ m)) := by
      rw [hX_bdd]
      refine ⟨K * (max M 0 + max M 0), ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      calc ‖f (φ i) - f (φ j)‖ ≤ K * (‖f (φ i)‖ + ‖f (φ j)‖) := hK _ _
        _ ≤ K * (max M 0 + max M 0) := by
            gcongr
            · exact (hf_bd (φ i)).trans (le_max_left _ _)
            · exact (hf_bd (φ j)).trans (le_max_left _ _)
    have hcomp_cl : IsCompact (closure (T '' Set.range fun m ↦ f (φ m))) :=
      (isCompactDiskOperator_def T).mp hT_comp _ hrange_bdd
    obtain ⟨y₀, _, ψ, hψ_mono, hψ_tend⟩ :=
      isCompact_iff_isSeqCompact.mp hcomp_cl fun m ↦
        subset_closure ⟨f (φ m), ⟨m, rfl⟩, rfl⟩
    refine ⟨ψ, ?_⟩
    have hy0_zero : y₀ = 0 := by
      refine DiskWeightedBanachSpace.ext fun z hz ↦ ?_
      have hev1 : Tendsto (fun m ↦ T (f (φ (ψ m))) z) atTop (𝓝 (y₀ z)) :=
        DiskWeightedBanachSpace.tendsto_eval_of_tendsto hψ_tend hz
      have hsub_loc :
          TendstoLocallyUniformlyOn (fun m ↦ (f (φ (ψ m)) : ℂ → ℂ)) (fun _ ↦ 0) atTop
            (ball (0 : ℂ) 1) := by
        intro u hu x hx
        obtain ⟨t, ht, hmem⟩ := hf_loc u hu x hx
        exact ⟨t, ht, (hφ_mono.comp hψ_mono.tendsto_atTop).eventually hmem⟩
      have hF_holo : ∀ᶠ m in atTop,
          DifferentiableOn ℂ (fun w : ℂ ↦ (f (φ (ψ m)) : ℂ → ℂ) w) (ball (0 : ℂ) 1) :=
        Eventually.of_forall fun m ↦ hX_holo (f (φ (ψ m)))
      have hev2 : Tendsto (fun m ↦ T (f (φ (ψ m))) z) atTop (𝓝 0) := by
        have hsum_eq : (fun m ↦ T (f (φ (ψ m))) z) =
            fun m ↦ ∑ k ∈ Finset.range (n + 1),
              u k z * iteratedDeriv k (f (φ (ψ m))) (τ z) := by
          ext m
          rw [hT_apply, sumWeightedDiffComp_apply_of_mem u τ n _ hz]
        rw [hsum_eq]
        have hτz : τ z ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
        suffices hsum_tend : ∀ d : ℕ, Tendsto
            (fun m ↦ ∑ k ∈ Finset.range d, u k z * iteratedDeriv k (f (φ (ψ m))) (τ z))
            atTop (𝓝 0) from hsum_tend (n + 1)
        intro d
        induction d with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact tendsto_const_nhds
        | succ d ih =>
          simp_rw [Finset.sum_range_succ]
          have hdk := (hsub_loc.iteratedDeriv hF_holo isOpen_ball d).tendsto_at hτz
          rw [iteratedDeriv_const] at hdk
          simpa using ih.add (hdk.const_mul (u d z))
      rw [DiskWeightedBanachSpace.zero_apply]
      exact tendsto_nhds_unique hev1 hev2
    rw [hy0_zero] at hψ_tend
    have hnorm_tend := (continuous_norm.tendsto (0 : DiskWeightedBanachSpace ν)).comp hψ_tend
    rw [norm_zero] at hnorm_tend
    exact hnorm_tend
  · rintro ⟨_, hseq⟩
    rw [isCompactDiskOperator_def]
    intro s hs
    refine isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_
    by_cases hs_ne : s.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hs_ne
      rw [hX_bdd] at hs
      obtain ⟨B, hB⟩ := hs
      set M : ℝ := K * (max B 0 + max ‖x₀‖ 0)
      have hM0 : 0 ≤ M := mul_nonneg hK0 (add_nonneg (le_max_right _ _) (le_max_right _ _))
      have hnorm_le : ∀ x ∈ s, ‖x‖ ≤ M := by
        intro x hx
        have hx_eq : x = (x - x₀) - ((-1 : ℂ) • x₀) := by
          simp [sub_neg_eq_add, sub_add_cancel]
        have hneg : ‖(-1 : ℂ) • x₀‖ = ‖x₀‖ := by
          rw [hX_norm_smul, norm_neg, norm_one, one_mul]
        calc ‖x‖ = ‖(x - x₀) - ((-1 : ℂ) • x₀)‖ := by conv_lhs => rw [hx_eq]
          _ ≤ K * (‖x - x₀‖ + ‖(-1 : ℂ) • x₀‖) := hK _ _
          _ = K * (‖x - x₀‖ + ‖x₀‖) := by rw [hneg]
          _ ≤ K * (max B 0 + max ‖x₀‖ 0) := by
              gcongr
              · exact (hB x hx x₀ hx₀).trans (le_max_left _ _)
              · exact le_max_left _ _
      have hex_f : ∀ m : ℕ, ∃ f_m ∈ s, dist (y m) (T f_m) < 1 / ((m : ℝ) + 1) := by
        intro m
        obtain ⟨z_m, ⟨f_m, hf_m, rfl⟩, hdist⟩ :=
          Metric.mem_closure_iff.mp (hy m) (1 / ((m : ℝ) + 1)) (by positivity)
        exact ⟨f_m, hf_m, hdist⟩
      choose f hf_mem hf_dist using hex_f
      have hcompact_bd : ∀ r : ℝ, 0 < r → r < 1 →
          ∃ Mr : ℝ, ∀ (m : ℕ) (z : ℂ), ‖z‖ ≤ r → ‖(f m : ℂ → ℂ) z‖ ≤ Mr := by
        intro r hr0 hr1
        obtain ⟨Cr, hCr0, hCr⟩ := hX_compact_eval r hr0 hr1
        refine ⟨Cr * M, fun m z hz ↦ ?_⟩
        calc ‖(f m : ℂ → ℂ) z‖ ≤ Cr * ‖f m‖ := hCr (f m) z hz
          _ ≤ Cr * M := by
              gcongr
              exact hnorm_le (f m) (hf_mem m)
      obtain ⟨φ, g, hφ_mono, hg_holo, hg_loc⟩ :=
        exists_tendstoLocallyUniformlyOn_of_compact_bound
          (fun m ↦ hX_holo (f m)) hcompact_bd
      obtain ⟨g₀, hg₀_norm, hg₀_eq⟩ :=
        hX_closed_ball (fun m ↦ f (φ m)) M hM0
          (fun m ↦ hnorm_le (f (φ m)) (hf_mem (φ m))) g hg_holo hg_loc
      let h : ℕ → X := fun m ↦ f (φ m) - g₀
      have hh_bd : ∃ Mh : ℝ, ∀ m : ℕ, ‖h m‖ ≤ Mh := by
        refine ⟨K * (M + M), fun m ↦ ?_⟩
        calc ‖f (φ m) - g₀‖ ≤ K * (‖f (φ m)‖ + ‖g₀‖) := hK _ _
          _ ≤ K * (M + M) := by
              gcongr
              exact hnorm_le (f (φ m)) (hf_mem (φ m))
      have hh_loc : TendstoLocallyUniformlyOn (fun m ↦ (h m : ℂ → ℂ)) (fun _ ↦ 0) atTop
          (ball (0 : ℂ) 1) := by
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hg_loc ⊢
        intro K' hK'sub hK'comp
        have h1 := hg_loc K' hK'sub hK'comp
        rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
        intro ε hε
        filter_upwards [h1 ε hε] with m hm z hz
        have hsub_z : (h m : ℂ → ℂ) z = (f (φ m) : ℂ → ℂ) z - g z := by
          rw [hX_sub, hg₀_eq z (hK'sub hz)]
        rw [dist_zero_left, hsub_z, ← dist_eq_norm, dist_comm]
        exact hm z hz
      have hTh_tend : Tendsto (fun m ↦ ‖T (h m)‖) atTop (𝓝 0) := hseq h hh_bd hh_loc
      have hTf_tend : Tendsto (fun m ↦ T (f (φ m))) atTop (𝓝 (T g₀)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine hTh_tend.congr fun m ↦ ?_
        congr 1
        refine DiskWeightedBanachSpace.ext fun z hz ↦ ?_
        rw [DiskWeightedBanachSpace.sub_apply, hT_apply, hT_apply, hT_apply]
        have hh_eq : ((h m : X) : ℂ → ℂ) = (f (φ m) : ℂ → ℂ) - (g₀ : ℂ → ℂ) := by
          ext w
          exact hX_sub (f (φ m)) g₀ w
        rw [hh_eq]
        exact sumWeightedDiffComp_sub u hτ n (hX_holo (f (φ m))) (hX_holo g₀) z
      have hy_tend : Tendsto (fun m ↦ y (φ m)) atTop (𝓝 (T g₀)) := by
        rw [Metric.tendsto_nhds] at hTf_tend ⊢
        intro ε hε
        have h1_tend : Tendsto (fun m ↦ 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          exact h0.comp hφ_mono.tendsto_atTop
        have h1_ev : ∀ᶠ m in atTop, 1 / ((φ m : ℝ) + 1) < ε / 2 :=
          (Metric.tendsto_nhds.mp h1_tend (ε / 2) (half_pos hε)).mono fun m hm ↦ by
            rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
            exact hm
        filter_upwards [hTf_tend (ε / 2) (half_pos hε), h1_ev] with m hm1 hm2
        calc dist (y (φ m)) (T g₀) ≤ dist (y (φ m)) (T (f (φ m))) + dist (T (f (φ m))) (T g₀) :=
              dist_triangle _ _ _
          _ < 1 / ((φ m : ℝ) + 1) + ε / 2 := add_lt_add (hf_dist (φ m)) hm1
          _ < ε / 2 + ε / 2 := add_lt_add_left hm2 _
          _ = ε := add_halves ε
      refine ⟨T g₀, isClosed_closure.mem_of_tendsto hy_tend ?_, φ, hφ_mono, hy_tend⟩
      exact Eventually.of_forall fun m ↦ hy (φ m)
    · rw [Set.not_nonempty_iff_eq_empty] at hs_ne
      exfalso
      have hy0 := hy 0
      simp [hs_ne] at hy0

/-- Monomials $p_m(z) = z^m$ converge locally uniformly to `0` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_monomial_zero :
    TendstoLocallyUniformlyOn (fun (m : ℕ) (z : ℂ) ↦ z ^ m) (fun _ ↦ 0) atTop
      (ball (0 : ℂ) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKsub hKcomp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hKne : K.Nonempty
  · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
    have hr_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀_mem)
    have hpow_tend : Tendsto (fun m : ℕ ↦ ‖z₀‖ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z₀) hr_lt
    filter_upwards [(Metric.tendsto_nhds.mp hpow_tend ε hε)] with m hm z hz
    rw [dist_zero_left, norm_pow]
    have hzr : ‖z‖ ≤ ‖z₀‖ := hz₀_max hz
    have hm' : ‖z₀‖ ^ m < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg z₀) m)] at hm
      exact hm
    exact (pow_le_pow_left₀ (norm_nonneg z) hzr m).trans_lt hm'
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact Eventually.of_forall fun m z hz ↦ by simp [hKne] at hz

/-- Boundary-vanishing limit `(v) ⇒ (iv)` for $\gamma > 0$ (`Sum_of_WCO.tex:337-393`):
assuming per-monomial weighted bounds `hmon_bd` and
$\lim_{m \to \infty} m^\gamma \|S_{\vec{u},\tau}^n(p_m)\|_{H_\nu^\infty} = 0$, one has
$\lim_{|a| \to 1} \|S_{\vec{u},\tau}^n(f_a \sigma_a^k)\|_{H_\nu^\infty} = 0$ for all $k \le n$. -/
theorem tendsto_norm_diskKernelMoebiusPow_zero_of_pos {ν : ℂ → ℝ} [IsDiskWeight ν]
    (u : ℕ → ℂ → ℂ) {τ : ℂ → ℂ} (hτ : IsHolomorphicSelfMapOnDisk τ) (n : ℕ)
    {γ : ℝ} (hγ : 0 < γ)
    (hmon_bd : ∀ m : ℕ, ∃ Mm : ℝ, 0 ≤ Mm ∧ ∀ z ∈ ball (0 : ℂ) 1,
      ν z * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ ≤ Mm)
    (hv : HasVanishingMonomialWeightedNorm ν u τ γ n) :
    HasVanishingMoebiusTestNorm ν u τ γ n := by
  choose Mm hMm0 hMm using hmon_bd
  intro k _ ε hε
  set C_tail : ℝ := (2 : ℝ) ^ (γ + 1) * Real.exp γ * (3 : ℝ) ^ k
  have hC_tail_pos : 0 < C_tail := by positivity
  obtain ⟨N, hN⟩ := hv (ε / (3 * C_tail)) (by positivity)
  set C_j : ℕ → ℝ := fun j ↦
    ∑ m ∈ Finset.range (N + 1), risingCoeff (2 * γ + (j : ℝ)) m * Mm (m + j)
  set C_head : ℝ := ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * C_j j
  have hC_head_nn : 0 ≤ C_head :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (risingCoeff_nonneg (by positivity) m) (hMm0 _))
  have hmain : ∀ (a : ℂ), a ∈ ball (0 : ℂ) 1 → ∀ z ∈ ball (0 : ℂ) 1,
      ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a) z‖ ≤
        (1 - ‖a‖ ^ 2) ^ γ * C_head + ε / 3 := by
    intro a ha z hz
    have ha_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a, mem_ball_zero_iff.mp ha]
    have ha1 : ‖a‖ ≤ 1 := (mem_ball_zero_iff.mp ha).le
    have ha_sq1 : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    have hν_pos : 0 < ν z := IsDiskWeight.pos hz
    have hdecomp : diskKernelMoebiusPow γ k a =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) •
            fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j := by
      ext w
      simp [diskKernelMoebiusPow_eq_sum_sub γ k a w]
    have hterm_holo : ∀ j : ℕ,
        DifferentiableOn ℂ (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j)
          (ball (0 : ℂ) 1) := fun j ↦
      (differentiableOn_diskKernelPower γ ha).mul
        ((differentiableOn_const a).sub (differentiableOn_diskMoebius ha) |>.pow j)
    have hS_sum : sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a) z =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
            sumWeightedDiffComp u τ n
              (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z := by
      rw [hdecomp]
      have hlin : ∀ d : ℕ,
          sumWeightedDiffComp u τ n
            (∑ j ∈ Finset.range (d + 1),
              ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) •
                fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z =
          ∑ j ∈ Finset.range (d + 1),
            ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
              sumWeightedDiffComp u τ n
                (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z := by
        intro d
        induction d with
        | zero =>
          simp only [zero_add, Finset.range_one, Finset.sum_singleton]
          exact sumWeightedDiffComp_smul u τ n _ _ z
        | succ m ih =>
          have hsum_holo : DifferentiableOn ℂ
              (∑ j ∈ Finset.range (m + 1),
                ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) •
                  fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j)
              (ball (0 : ℂ) 1) := by
            have h1 : DifferentiableOn ℂ
                (fun w : ℂ ↦ ∑ j ∈ Finset.range (m + 1),
                  ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
                    (diskKernelPower γ a w * (a - diskMoebius a w) ^ j))
                (ball (0 : ℂ) 1) :=
              DifferentiableOn.fun_sum fun j _ ↦ (hterm_holo j).const_mul _
            exact h1.congr fun w _ ↦ by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1),
            sumWeightedDiffComp_add u hτ n hsum_holo ((hterm_holo (m + 1)).const_smul _) z,
            ih, sumWeightedDiffComp_smul u τ n _ _ z]
      exact hlin k
    have hj_bound : ∀ j : ℕ,
        ν z * ‖sumWeightedDiffComp u τ n
          (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z‖ ≤
          (1 - ‖a‖ ^ 2) ^ γ * C_j j +
            (2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ * (ε / (3 * C_tail)) := by
      intro j
      have hseries := hasSum_sumWeightedDiffComp_kernelSubPow u hτ n hγ.le j ha hz
      rw [← hseries.tsum_eq, ← Summable.sum_add_tsum_nat_add (N + 1) hseries.summable]
      have hhead_le :
          ν z * ‖∑ m ∈ Finset.range (N + 1),
              (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
                (risingCoeff (2 * γ + (j : ℝ)) m : ℂ) * (star a) ^ m *
                sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + j)) z‖ ≤
            (1 - ‖a‖ ^ 2) ^ γ * C_j j := by
        calc ν z * ‖∑ m ∈ Finset.range (N + 1),
                (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
                  (risingCoeff (2 * γ + (j : ℝ)) m : ℂ) * (star a) ^ m *
                  sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + j)) z‖
            ≤ ν z * ∑ m ∈ Finset.range (N + 1),
                ‖(((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
                  (risingCoeff (2 * γ + (j : ℝ)) m : ℂ) * (star a) ^ m *
                  sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + j)) z‖ := by
              gcongr; exact norm_sum_le _ _
          _ ≤ (1 - ‖a‖ ^ 2) ^ γ * C_j j := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_le_sum fun m _ ↦ ?_
              have hrc_nn : 0 ≤ risingCoeff (2 * γ + (j : ℝ)) m :=
                risingCoeff_nonneg (by positivity) m
              simp only [norm_mul, norm_pow, norm_star, Complex.norm_real,
                Real.norm_of_nonneg (Real.rpow_pos_of_pos ha_pos _).le, Real.norm_of_nonneg hrc_nn]
              have hrpow_j : (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) ≤ (1 - ‖a‖ ^ 2) ^ γ :=
                Real.rpow_le_rpow_of_exponent_ge ha_pos ha_sq1
                  (by linarith [Nat.cast_nonneg (α := ℝ) j])
              have ham1 : ‖a‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg a) ha1
              calc ν z * ((1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) *
                      risingCoeff (2 * γ + (j : ℝ)) m * ‖a‖ ^ m *
                      ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + j)) z‖)
                  = (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * risingCoeff (2 * γ + (j : ℝ)) m *
                      ‖a‖ ^ m *
                      (ν z * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + j)) z‖) := by
                      ring
                _ ≤ (1 - ‖a‖ ^ 2) ^ γ * risingCoeff (2 * γ + (j : ℝ)) m * 1 * Mm (m + j) := by
                    gcongr; exact hMm (m + j) z hz
                _ = (1 - ‖a‖ ^ 2) ^ γ * (risingCoeff (2 * γ + (j : ℝ)) m * Mm (m + j)) := by ring
      have htail_le :
          ν z * ‖∑' m : ℕ,
              (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
                (risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1)) : ℂ) * (star a) ^ (m + (N + 1)) *
                sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖ ≤
            (2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ * (ε / (3 * C_tail)) := by
        rw [← le_div_iff₀' hν_pos]
        have hr_full := hasSum_one_sub_mul_rpow_real (norm_nonneg a) (mem_ball_zero_iff.mp ha)
          (γ + (j : ℝ))
        have hr_shift := (hasSum_nat_add_sub (N + 1) hr_full).mul_left
          ((1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * ((ε / (3 * C_tail)) / ν z)))
        have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (N + 1),
            risingCoeff (γ + (j : ℝ)) i * ‖a‖ ^ i :=
          Finset.sum_nonneg fun i _ ↦
            mul_nonneg (risingCoeff_nonneg (by positivity) i) (pow_nonneg (norm_nonneg a) i)
        have hfac : 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) := by ring
        have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr (mem_ball_zero_iff.mp ha)
        have h2pow : (2 : ℝ) ^ (γ + (j : ℝ) + 1) = (2 : ℝ) ^ (γ + (j : ℝ)) * 2 := by
          rw [Real.rpow_add two_pos, Real.rpow_one]
        have hterm_le : ∀ m : ℕ,
            ‖(((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
                (risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1)) : ℂ) * (star a) ^ (m + (N + 1)) *
                sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖ ≤
              (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * ((ε / (3 * C_tail)) / ν z)) *
                (risingCoeff (γ + (j : ℝ)) (m + (N + 1)) * ‖a‖ ^ (m + (N + 1))) := by
          intro m
          have hrc_nn : 0 ≤ risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1)) :=
            risingCoeff_nonneg (by positivity) (m + (N + 1))
          simp only [norm_mul, norm_pow, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_pos_of_pos ha_pos _).le, Real.norm_of_nonneg hrc_nn]
          have hidx_geN : N ≤ m + (N + 1) + j := by omega
          have hratio : risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1)) ≤
              2 * Real.exp γ * ((m + (N + 1) + j : ℕ) : ℝ) ^ γ *
                risingCoeff (γ + (j : ℝ)) (m + (N + 1)) := by
            have hm1 : 1 ≤ m + (N + 1) := by omega
            have h1 := risingCoeff_ratio_le hγ j (m + (N + 1)) hm1
            have hle : ((m + (N + 1) : ℕ) : ℝ) ^ γ ≤ ((m + (N + 1) + j : ℕ) : ℝ) ^ γ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right _ j) hγ.le
            have hrc' : 0 ≤ risingCoeff (γ + (j : ℝ)) (m + (N + 1)) :=
              risingCoeff_nonneg (by positivity) _
            calc risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1))
                ≤ 2 * Real.exp γ * ((m + (N + 1) : ℕ) : ℝ) ^ γ *
                    risingCoeff (γ + (j : ℝ)) (m + (N + 1)) := h1
              _ ≤ 2 * Real.exp γ * ((m + (N + 1) + j : ℕ) : ℝ) ^ γ *
                    risingCoeff (γ + (j : ℝ)) (m + (N + 1)) := by gcongr
          have hS_bound :
              ((m + (N + 1) + j : ℕ) : ℝ) ^ γ *
                ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖ ≤
              (ε / (3 * C_tail)) / ν z := by
            rw [le_div_iff₀' hν_pos]
            exact (hN _ hidx_geN z hz).le
          have hrc' : 0 ≤ risingCoeff (γ + (j : ℝ)) (m + (N + 1)) :=
            risingCoeff_nonneg (by positivity) _
          calc (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) *
                  risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1)) * ‖a‖ ^ (m + (N + 1)) *
                  ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖
              ≤ (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) *
                  (2 * Real.exp γ * ((m + (N + 1) + j : ℕ) : ℝ) ^ γ *
                    risingCoeff (γ + (j : ℝ)) (m + (N + 1))) *
                  ‖a‖ ^ (m + (N + 1)) *
                  ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖ := by gcongr
            _ = (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ) *
                  (risingCoeff (γ + (j : ℝ)) (m + (N + 1)) * ‖a‖ ^ (m + (N + 1))) *
                  (((m + (N + 1) + j : ℕ) : ℝ) ^ γ *
                    ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖) := by ring
            _ ≤ (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ) *
                  (risingCoeff (γ + (j : ℝ)) (m + (N + 1)) * ‖a‖ ^ (m + (N + 1))) *
                  ((ε / (3 * C_tail)) / ν z) := by gcongr
            _ = (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * ((ε / (3 * C_tail)) / ν z)) *
                  (risingCoeff (γ + (j : ℝ)) (m + (N + 1)) * ‖a‖ ^ (m + (N + 1))) := by ring
        have hnorm_summable : Summable (fun m : ℕ ↦
            ‖(((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
                (risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1)) : ℂ) * (star a) ^ (m + (N + 1)) *
                sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hr_shift.summable
        have hnorm_sum_le :
            ‖∑' m : ℕ,
              (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
                (risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1)) : ℂ) * (star a) ^ (m + (N + 1)) *
                sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖ ≤
              (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * ((ε / (3 * C_tail)) / ν z)) *
                ((1 - ‖a‖) ^ (-(γ + (j : ℝ))) -
                  ∑ i ∈ Finset.range (N + 1), risingCoeff (γ + (j : ℝ)) i * ‖a‖ ^ i) := by
          calc ‖∑' m : ℕ,
                  (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
                    (risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1)) : ℂ) * (star a) ^ (m + (N + 1)) *
                    sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖
              ≤ ∑' m : ℕ,
                  ‖(((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
                    (risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1)) : ℂ) * (star a) ^ (m + (N + 1)) *
                    sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖ :=
                norm_tsum_le_tsum_norm hnorm_summable
            _ ≤ ∑' m : ℕ,
                  (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * ((ε / (3 * C_tail)) / ν z)) *
                    (risingCoeff (γ + (j : ℝ)) (m + (N + 1)) * ‖a‖ ^ (m + (N + 1))) :=
                hnorm_summable.tsum_le_tsum hterm_le hr_shift.summable
            _ = (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * ((ε / (3 * C_tail)) / ν z)) *
                  ((1 - ‖a‖) ^ (-(γ + (j : ℝ))) -
                    ∑ i ∈ Finset.range (N + 1), risingCoeff (γ + (j : ℝ)) i * ‖a‖ ^ i) :=
                hr_shift.tsum_eq
        calc ‖∑' m : ℕ,
                (((1 - ‖a‖ ^ 2 : ℝ) ^ (γ + (j : ℝ)) : ℝ) : ℂ) *
                  (risingCoeff (2 * γ + (j : ℝ)) (m + (N + 1)) : ℂ) * (star a) ^ (m + (N + 1)) *
                  sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ (m + (N + 1) + j)) z‖
            ≤ (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * ((ε / (3 * C_tail)) / ν z)) *
                ((1 - ‖a‖) ^ (-(γ + (j : ℝ))) -
                  ∑ i ∈ Finset.range (N + 1), risingCoeff (γ + (j : ℝ)) i * ‖a‖ ^ i) :=
              hnorm_sum_le
          _ ≤ (1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * ((ε / (3 * C_tail)) / ν z)) *
                (1 - ‖a‖) ^ (-(γ + (j : ℝ))) := by gcongr; linarith
          _ = ((1 - ‖a‖ ^ 2) ^ (γ + (j : ℝ)) * (1 - ‖a‖) ^ (-(γ + (j : ℝ)))) *
                (2 * Real.exp γ * ((ε / (3 * C_tail)) / ν z)) := by ring
          _ ≤ (2 : ℝ) ^ (γ + (j : ℝ)) * (2 * Real.exp γ * ((ε / (3 * C_tail)) / ν z)) := by
              gcongr
              rw [hfac, Real.mul_rpow h1a.le (by positivity), mul_right_comm, ← Real.rpow_add h1a,
                add_neg_cancel, Real.rpow_zero, one_mul]
              exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          _ = ((2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ * (ε / (3 * C_tail))) / ν z := by
              rw [h2pow]
              ring
      calc ν z * ‖(∑ m ∈ Finset.range (N + 1), _) + ∑' m : ℕ, _‖
          ≤ ν z * (‖∑ m ∈ Finset.range (N + 1), _‖ + ‖∑' m : ℕ, _‖) := by
            gcongr; exact norm_add_le _ _
        _ = ν z * ‖∑ m ∈ Finset.range (N + 1), _‖ + ν z * ‖∑' m : ℕ, _‖ := by ring
        _ ≤ (1 - ‖a‖ ^ 2) ^ γ * C_j j +
              (2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ * (ε / (3 * C_tail)) :=
            add_le_add hhead_le htail_le
    rw [hS_sum]
    calc ν z * ‖∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
              sumWeightedDiffComp u τ n
                (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z‖
        ≤ ν z * ∑ j ∈ Finset.range (k + 1),
            ‖((Nat.choose k j : ℂ) * (-1 : ℂ) ^ j * a ^ (k - j)) *
              sumWeightedDiffComp u τ n
                (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) *
              ((1 - ‖a‖ ^ 2) ^ γ * C_j j +
                (2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ * (ε / (3 * C_tail))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_neg, norm_one, one_pow, mul_one]
          have hak : ‖a‖ ^ (k - j) ≤ 1 := pow_le_one₀ (norm_nonneg a) ha1
          calc ν z * ((Nat.choose k j : ℝ) * ‖a‖ ^ (k - j) *
                ‖sumWeightedDiffComp u τ n
                  (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z‖)
              = (Nat.choose k j : ℝ) * ‖a‖ ^ (k - j) *
                  (ν z * ‖sumWeightedDiffComp u τ n
                    (fun w : ℂ ↦ diskKernelPower γ a w * (a - diskMoebius a w) ^ j) z‖) := by ring
            _ ≤ (Nat.choose k j : ℝ) * 1 *
                  ((1 - ‖a‖ ^ 2) ^ γ * C_j j +
                    (2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ * (ε / (3 * C_tail))) := by
                gcongr
                exact hj_bound j
            _ = (Nat.choose k j : ℝ) *
                  ((1 - ‖a‖ ^ 2) ^ γ * C_j j +
                    (2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ * (ε / (3 * C_tail))) := by ring
      _ = (1 - ‖a‖ ^ 2) ^ γ * C_head + ε / 3 := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · dsimp only [C_head]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          have h2pow : ∀ j : ℕ,
              (2 : ℝ) ^ (γ + (j : ℝ) + 1) = (2 : ℝ) ^ (γ + 1) * (2 : ℝ) ^ j := by
            intro j
            have hadd : γ + (j : ℝ) + 1 = (γ + 1) + (j : ℝ) := by ring
            rw [hadd, Real.rpow_add two_pos, Real.rpow_natCast]
          have hbin : ∑ j ∈ Finset.range (k + 1),
              (Nat.choose k j : ℝ) * ((2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ *
                (ε / (3 * C_tail))) =
              C_tail * (ε / (3 * C_tail)) := by
            calc ∑ j ∈ Finset.range (k + 1),
                    (Nat.choose k j : ℝ) * ((2 : ℝ) ^ (γ + (j : ℝ) + 1) * Real.exp γ *
                      (ε / (3 * C_tail)))
                = ((2 : ℝ) ^ (γ + 1) * Real.exp γ * (ε / (3 * C_tail))) *
                    ∑ j ∈ Finset.range (k + 1),
                      (2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [h2pow j]; ring
              _ = ((2 : ℝ) ^ (γ + 1) * Real.exp γ * (ε / (3 * C_tail))) * ((2 : ℝ) + 1) ^ k := by
                  rw [← add_pow]
              _ = C_tail * (ε / (3 * C_tail)) := by
                  have h3 : ((2 : ℝ) + 1) ^ k = (3 : ℝ) ^ k := by norm_num
                  rw [h3, show C_tail = (2 : ℝ) ^ (γ + 1) * Real.exp γ * (3 : ℝ) ^ k from rfl]
                  ring
          rw [hbin]
          field_simp [hC_tail_pos.ne']
  -- Choose `r ∈ (0, 1)` so `(1 - r^2)^γ * C_head < ε / 3`
  set δ : ℝ := (ε / (3 * (C_head + 1))) ^ (1 / γ)
  set r : ℝ := max (1 / 2) (Real.sqrt (max 0 (1 - δ / 2)))
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hr1 : r < 1 := by
    rw [max_lt_iff]
    refine ⟨by norm_num, ?_⟩
    rw [Real.sqrt_lt' zero_lt_one]
    simp only [one_pow, max_lt_iff]
    exact ⟨zero_lt_one, by linarith⟩
  refine ⟨r, hr0, hr1, fun a ha hra z hz ↦ ?_⟩
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a2_lt : 1 - ‖a‖ ^ 2 < δ := by
    have hsqrt_le : Real.sqrt (max 0 (1 - δ / 2)) < ‖a‖ :=
      lt_of_le_of_lt (le_max_right _ _) hra
    have hsq : max 0 (1 - δ / 2) < ‖a‖ ^ 2 := by
      rw [← Real.sqrt_sq (norm_nonneg a)] at hsqrt_le
      exact (Real.sqrt_lt_sqrt_iff (le_max_left _ _)).mp hsqrt_le
    linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
  have h1a2_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hrpow_lt : (1 - ‖a‖ ^ 2) ^ γ < δ ^ γ := Real.rpow_lt_rpow h1a2_pos.le h1a2_lt hγ
  have hδ_pow : δ ^ γ = ε / (3 * (C_head + 1)) := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
  calc ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a) z‖
      ≤ (1 - ‖a‖ ^ 2) ^ γ * C_head + ε / 3 := hmain a ha z hz
    _ ≤ δ ^ γ * C_head + ε / 3 := by gcongr
    _ = (ε / (3 * (C_head + 1))) * C_head + ε / 3 := by rw [hδ_pow]
    _ ≤ ε / 3 + ε / 3 := by
        gcongr
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    _ < ε := by linarith

/-- Implication `(iv) ⇒ (iii)` in Theorem 2 (`Sum_of_WCO.tex:395-460`): given the uniform
derivative growth bound `hderiv` on the Möbius test functions $f_a \sigma_a^k$ and
`HasVanishingMoebiusTestNorm`, downward induction from $k = n$ to $k = 0$ yields
`HasVanishingDiskWeightQuotient ν u τ γ k` for all $k \le n$. -/
theorem compactness_iv_imp_iii {ν : ℂ → ℝ} [IsDiskWeight ν] (u : ℕ → ℂ → ℂ) {τ : ℂ → ℂ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ) (n : ℕ)
    (hderiv : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ n →
      ∀ (a : ℂ), a ∈ ball (0 : ℂ) 1 → ∀ (i : ℕ), i ≤ n →
        ∀ w ∈ ball (0 : ℂ) 1,
          ‖iteratedDeriv i (diskKernelMoebiusPow γ k a) w‖ ≤
            C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + γ)))
    (hiv : HasVanishingMoebiusTestNorm ν u τ γ n) :
    ∀ k ≤ n, HasVanishingDiskWeightQuotient ν u τ γ k := by
  obtain ⟨C, hC0, hderiv⟩ := hderiv
  suffices hdown : ∀ d ≤ n, HasVanishingDiskWeightQuotient ν u τ γ (n - d) by
    intro k hk
    have heq : n - (n - k) = k := Nat.sub_sub_self hk
    rw [← heq]
    exact hdown (n - k) (Nat.sub_le n k)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd_le
    cases d with
    | zero =>
      rw [Nat.sub_zero]
      intro ε hε
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      obtain ⟨r, hr0, hr1, hr⟩ := hiv n le_rfl (ε * (n.factorial : ℝ)) (mul_pos hε hfac_pos)
      refine ⟨r, hr0, hr1, fun z hz hτz ↦ ?_⟩
      have hτz_mem : τ z ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
      have hS_eq : sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ n (τ z)) z =
          u n z * iteratedDeriv n (diskKernelMoebiusPow γ n (τ z)) (τ z) := by
        rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz, Finset.sum_range_succ]
        have hzero : ∑ i ∈ Finset.range n,
            u i z * iteratedDeriv i (diskKernelMoebiusPow γ n (τ z)) (τ z) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [iteratedDeriv_diskKernelMoebiusPow_self_of_lt γ (Finset.mem_range.mp hi) hτz_mem,
            mul_zero]
        rw [hzero, zero_add]
      have hnorm_eq :
          ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ n (τ z)) z‖ =
            (n.factorial : ℝ) * diskWeightQuotient ν u τ γ n z := by
        rw [hS_eq, norm_mul, norm_iteratedDeriv_diskKernelMoebiusPow_self γ n hτz_mem,
          diskWeightQuotient_def]
        ring
      rw [← mul_lt_mul_iff_right₀ hfac_pos, ← hnorm_eq, mul_comm (n.factorial : ℝ) ε]
      exact hr (τ z) hτz_mem hτz z hz
    | succ d =>
      set k : ℕ := n - (d + 1)
      have hk_le : k ≤ n := Nat.sub_le n (d + 1)
      have hhigher : ∀ i : ℕ, k < i → i ≤ n → HasVanishingDiskWeightQuotient ν u τ γ i := by
        intro i hki hin
        have heq : n - (n - i) = i := Nat.sub_sub_self hin
        rw [← heq]
        exact ih (n - i) (by omega) (by omega)
      intro ε hε
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      set m_cnt : ℝ := (n - k : ℝ) + 1
      have hm_pos : 0 < m_cnt := by
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
        linarith
      have hε_each : 0 < ε * (k.factorial : ℝ) / (2 * (C + 1) * m_cnt) := by positivity
      choose r_i hr0_i hr1_i hr_i using
        fun i (hi : k < i ∧ i ≤ n) ↦ hhigher i hi.1 hi.2 _ hε_each
      obtain ⟨r0, hr0_0, hr0_1, hr0_bd⟩ :=
        hiv k hk_le (ε * (k.factorial : ℝ) / 2) (by positivity)
      set fR : ℕ → ℝ := fun i ↦ if hi : k < i ∧ i ≤ n then r_i i hi else r0
      set R : ℝ := Finset.sup' (insert k (Finset.Ioc k n)) (Finset.insert_nonempty _ _) fR
      have hfR_k : fR k = r0 :=
        dite_eq_right_of_eq_false (eq_false (fun hk' ↦ Nat.lt_irrefl k hk'.1))
      refine ⟨R, ?_, ?_, fun z hz hτz ↦ ?_⟩
      · calc (0 : ℝ) < r0 := hr0_0
          _ = fR k := hfR_k.symm
          _ ≤ R := Finset.le_sup' fR (Finset.mem_insert_self _ _)
      · rw [Finset.sup'_lt_iff]
        intro i _
        dsimp only [fR]
        split_ifs with hi
        · exact hr1_i i hi
        · exact hr0_1
      · have hτz_mem : τ z ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
        have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
        have hr0_lt : r0 < ‖τ z‖ := by
          have hle : r0 ≤ R := by
            calc r0 = fR k := hfR_k.symm
              _ ≤ R := Finset.le_sup' fR (Finset.mem_insert_self _ _)
          exact lt_of_le_of_lt hle hτz
        have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
        have hsplit : sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z =
            u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z) +
              ∑ i ∈ (Finset.range (n + 1)).erase k,
                u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z) := by
          rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz, ← Finset.add_sum_erase _ _ hk_mem]
        have htri : ‖u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ ≤
            ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z‖ +
              ‖∑ i ∈ (Finset.range (n + 1)).erase k,
                u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by
          have heq : u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z) =
              sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z -
                ∑ i ∈ (Finset.range (n + 1)).erase k,
                  u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z) := by
            rw [hsplit, add_sub_cancel_right]
          rw [heq]
          exact norm_sub_le _ _
        have hsub_eq : (Finset.range (n + 1)).erase k = Finset.range k ∪ Finset.Ioc k n := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
          omega
        have hdisj : Disjoint (Finset.range k) (Finset.Ioc k n) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_range, Finset.mem_Ioc] at hi1 hi2
          omega
        have htail_lt :
            ν z * ‖∑ i ∈ (Finset.range (n + 1)).erase k,
                u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ <
              ε * (k.factorial : ℝ) / 2 := by
          rw [hsub_eq, Finset.sum_union hdisj]
          have hlow_zero : ∑ i ∈ Finset.range k,
              u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [iteratedDeriv_diskKernelMoebiusPow_self_of_lt γ (Finset.mem_range.mp hi) hτz_mem,
              mul_zero]
          rw [hlow_zero, zero_add]
          calc ν z * ‖∑ i ∈ Finset.Ioc k n,
                  u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖
              ≤ ν z * ∑ i ∈ Finset.Ioc k n,
                  ‖u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by
                gcongr; exact norm_sum_le _ _
            _ = ∑ i ∈ Finset.Ioc k n,
                  ν z * (‖u i z‖ * ‖iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul]
            _ ≤ ∑ i ∈ Finset.Ioc k n, C * diskWeightQuotient ν u τ γ i z := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi' : k < i ∧ i ≤ n := Finset.mem_Ioc.mp hi
                have hd_i := hderiv k hk_le (τ z) hτz_mem i hi'.2 (τ z) hτz_mem
                calc ν z * (‖u i z‖ * ‖iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖)
                    ≤ ν z * (‖u i z‖ * (C * (1 - ‖τ z‖ ^ 2) ^ (-((i : ℝ) + γ)))) := by gcongr
                  _ = C * diskWeightQuotient ν u τ γ i z := by
                      rw [diskWeightQuotient_def]; ring
            _ ≤ ∑ _i ∈ Finset.Ioc k n, (C * (ε * (k.factorial : ℝ) / (2 * (C + 1) * m_cnt))) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi' : k < i ∧ i ≤ n := Finset.mem_Ioc.mp hi
                have hri_le : r_i i hi' ≤ R := by
                  calc r_i i hi' = fR i := (dite_eq_left_of_eq_true (eq_true hi')).symm
                    _ ≤ R := Finset.le_sup' fR (Finset.mem_insert_of_mem hi)
                exact mul_le_mul_of_nonneg_left
                  (hr_i i hi' z hz (lt_of_le_of_lt hri_le hτz)).le hC0.le
            _ = ((n - k : ℕ) : ℝ) * (C * (ε * (k.factorial : ℝ) / (2 * (C + 1) * m_cnt))) := by
                simp [Nat.card_Ioc, nsmul_eq_mul]
            _ < ε * (k.factorial : ℝ) / 2 := by
                have hnk : ((n - k : ℕ) : ℝ) ≤ m_cnt := by
                  rw [Nat.cast_sub hk_le]
                  linarith [show 0 < (1 : ℝ) by norm_num]
                have hC_lt : C < C + 1 := by linarith
                calc ((n - k : ℕ) : ℝ) * (C * (ε * (k.factorial : ℝ) / (2 * (C + 1) * m_cnt)))
                    ≤ m_cnt * (C * (ε * (k.factorial : ℝ) / (2 * (C + 1) * m_cnt))) := by
                      gcongr
                  _ < m_cnt * ((C + 1) * (ε * (k.factorial : ℝ) / (2 * (C + 1) * m_cnt))) := by
                      gcongr
                  _ = ε * (k.factorial : ℝ) / 2 := by
                      field_simp [hm_pos.ne', (show (C + 1) ≠ 0 by positivity)]
        have hnorm_lhs : (k.factorial : ℝ) * diskWeightQuotient ν u τ γ k z =
            ν z * ‖u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by
          rw [norm_mul, norm_iteratedDeriv_diskKernelMoebiusPow_self γ k hτz_mem,
            diskWeightQuotient_def]
          ring
        rw [← mul_lt_mul_iff_right₀ hfac_pos, hnorm_lhs, mul_comm (k.factorial : ℝ) ε]
        calc ν z * ‖u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z)‖
            ≤ ν z * (‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z‖ +
                ‖∑ i ∈ (Finset.range (n + 1)).erase k,
                  u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖) := by gcongr
          _ = ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z‖ +
                ν z * ‖∑ i ∈ (Finset.range (n + 1)).erase k,
                  u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by ring
          _ < ε * (k.factorial : ℝ) / 2 + ε * (k.factorial : ℝ) / 2 :=
              add_lt_add (hr0_bd (τ z) hτz_mem hr0_lt z hz) htail_lt
          _ = ε * (k.factorial : ℝ) := add_halves _

/-- Implication `(ii) ⇒ (i)` in Theorem 2 (`Sum_of_WCO.tex:462-478`): on a quasi-Banach
holomorphic function space `X` satisfying `hX_*` and the Lemma 2 derivative bound `hderiv`, if
$T : X \to H_\nu^\infty$ is bounded, the weighted coefficients $\nu |u_k|$ are bounded (`hu_bd`),
and `HasVanishingDiskWeightSum ν u τ γ n` holds, then $T$ is compact. -/
theorem compactness_ii_imp_i {X : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X] [Bornology X] [FunLike X ℂ ℂ]
    {ν : ℂ → ℝ} [IsDiskWeight ν] {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ)
    {T : X → DiskWeightedBanachSpace ν}
    (hT_apply : ∀ (f : X) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z)
    (hT_bdd : IsBoundedDiskOperator T)
    (hu_bd : ∀ k ≤ n, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖u k z‖ ≤ Ck)
    (hX_sub : ∀ (f g : X) (z : ℂ), (f - g) z = f z - g z)
    (hX_holo : ∀ f : X, DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hX_bdd : ∀ s : Set X, Bornology.IsBounded s ↔ ∃ C : ℝ, ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ C)
    (hX_norm_smul : ∀ (c : ℂ) (x : X), ‖c • x‖ = ‖c‖ * ‖x‖)
    (hX_tri : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : X, ‖x - y‖ ≤ K * (‖x‖ + ‖y‖))
    (hX_compact_eval : ∀ r : ℝ, 0 < r → r < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : X) (z : ℂ), ‖z‖ ≤ r → ‖f z‖ ≤ C * ‖f‖)
    (hX_closed_ball : ∀ (f : ℕ → X) (M : ℝ), 0 ≤ M → (∀ m : ℕ, ‖f m‖ ≤ M) →
      ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
        TendstoLocallyUniformlyOn (fun m ↦ (f m : ℂ → ℂ)) g atTop (ball (0 : ℂ) 1) →
          ∃ g₀ : X, ‖g₀‖ ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1, g₀ z = g z)
    (hderiv : ∃ C : ℝ, 0 < C ∧ ∀ (f : X) (k : ℕ), k ≤ n →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖iteratedDeriv k f z‖ ≤ C * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + γ)))
    (hii : HasVanishingDiskWeightSum ν u τ γ n) :
    IsCompactDiskOperator T := by
  rw [isCompactDiskOperator_iff_bounded_and_tendsto_zero hτ hT_apply hX_sub hX_holo hX_bdd
    hX_norm_smul hX_tri hX_compact_eval hX_closed_ball]
  refine ⟨hT_bdd, fun f ⟨M0, hf_bd⟩ hf_loc ↦ ?_⟩
  obtain ⟨Cd, hCd0, hderiv⟩ := hderiv
  choose Ck hCk0 hCk using fun k (hk : k ≤ n) ↦ hu_bd k hk
  set M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set Cu : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), if hk : k ≤ n then Ck k hk else 0
  have hCu_pos : 0 < Cu := by
    have : 0 ≤ ∑ k ∈ Finset.range (n + 1), if hk : k ≤ n then Ck k hk else 0 := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      split_ifs with hk
      · exact hCk0 k hk
      · exact le_rfl
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr0, hr1, hr⟩ := hii (ε / (3 * Cd * M)) (by positivity)
  have hK_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr1
  have hF_holo : ∀ᶠ m in atTop,
      DifferentiableOn ℂ (fun w : ℂ ↦ (f m : ℂ → ℂ) w) (ball (0 : ℂ) 1) :=
    Eventually.of_forall fun m ↦ hX_holo (f m)
  have hderiv_unif : ∀ k ≤ n, ∀ᶠ m in atTop, ∀ w ∈ closedBall (0 : ℂ) r,
      ‖iteratedDeriv k (f m) w‖ < ε / (3 * Cu) := by
    intro k _
    have h1 := ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      (hf_loc.iteratedDeriv hF_holo isOpen_ball k)) (closedBall (0 : ℂ) r) hK_sub
      (isCompact_closedBall (x := (0 : ℂ)) (r := r))
    rw [Metric.tendstoUniformlyOn_iff] at h1
    filter_upwards [h1 (ε / (3 * Cu)) (by positivity)] with m hm w hw
    have hm' := hm w hw
    simp only [iteratedDeriv_const, ite_self, dist_zero_left] at hm'
    exact hm'
  have hall_unif : ∀ᶠ m in atTop, ∀ k ≤ n, ∀ w ∈ closedBall (0 : ℂ) r,
      ‖iteratedDeriv k (f m) w‖ < ε / (3 * Cu) := by
    have hfin : ∀ᶠ m in atTop, ∀ k ∈ Finset.range (n + 1), ∀ w ∈ closedBall (0 : ℂ) r,
        ‖iteratedDeriv k (f m) w‖ < ε / (3 * Cu) :=
      (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun k hk ↦
        hderiv_unif k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    filter_upwards [hfin] with m hm k hk w hw
    exact hm k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) w hw
  filter_upwards [hall_unif] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hnorm_le : ‖T (f m)‖ ≤ ε / 3 := by
    refine DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ ?_
    rw [hT_apply, sumWeightedDiffComp_apply_of_mem u τ n _ hz]
    have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
    by_cases hτr : r < ‖τ z‖
    · calc ν z * ‖∑ k ∈ Finset.range (n + 1), u k z * iteratedDeriv k (f m) (τ z)‖
          ≤ ν z * ∑ k ∈ Finset.range (n + 1), ‖u k z * iteratedDeriv k (f m) (τ z)‖ := by
            gcongr; exact norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (n + 1), ν z * (‖u k z‖ * ‖iteratedDeriv k (f m) (τ z)‖) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul]
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              ν z * (‖u k z‖ * (Cd * ‖f m‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            gcongr
            exact hderiv (f m) k hk_le (τ z) (hτ.mapsTo hz)
        _ = (Cd * ‖f m‖) * ∑ k ∈ Finset.range (n + 1), diskWeightQuotient ν u τ γ k z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [diskWeightQuotient_def]; ring
        _ ≤ (Cd * M) * (ε / (3 * Cd * M)) := by
            gcongr
            · exact Finset.sum_nonneg fun k _ ↦ diskWeightQuotient_nonneg u hτ γ k hz
            · exact (hf_bd m).trans (le_max_left _ _)
            · exact (hr z hz hτr).le
        _ = ε / 3 := by
            field_simp [hCd0.ne', hM_pos.ne']
    · push Not at hτr
      have hτz_cb : τ z ∈ closedBall (0 : ℂ) r := by
        simpa [mem_closedBall_zero_iff] using hτr
      calc ν z * ‖∑ k ∈ Finset.range (n + 1), u k z * iteratedDeriv k (f m) (τ z)‖
          ≤ ν z * ∑ k ∈ Finset.range (n + 1), ‖u k z * iteratedDeriv k (f m) (τ z)‖ := by
            gcongr; exact norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (n + 1), (ν z * ‖u k z‖) * ‖iteratedDeriv k (f m) (τ z)‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul]; ring
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              (if hk : k ≤ n then Ck k hk else 0) * (ε / (3 * Cu)) := by
            refine Finset.sum_le_sum fun k hk_mem ↦ ?_
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
            rw [dite_eq_left_of_eq_true (eq_true hk_le)]
            exact mul_le_mul (hCk k hk_le z hz) (hm k hk_le (τ z) hτz_cb).le
              (norm_nonneg _) (hCk0 k hk_le)
        _ = (∑ k ∈ Finset.range (n + 1), if hk : k ≤ n then Ck k hk else 0) * (ε / (3 * Cu)) := by
            rw [Finset.sum_mul]
        _ ≤ Cu * (ε / (3 * Cu)) := by
            gcongr
            linarith [show 0 ≤ (1 : ℝ) by norm_num]
        _ = ε / 3 := by
            field_simp [hCu_pos.ne']
  linarith

end Papers.arxiv_2211_08845

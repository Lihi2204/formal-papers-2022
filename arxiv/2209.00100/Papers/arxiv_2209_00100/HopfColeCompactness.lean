module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.LocalWeakProkhorov
public import Papers.arxiv_2209_00100.HopfColeBounds

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Locally Uniform Hopf--Cole Compactness and Local Weak* Compactness of Density

Locally uniform Arzel\`a--Ascoli compactness of the Hopf--Cole phases
$\varphi_\varepsilon(t, x) = \varepsilon \ln u_\varepsilon(t, x)$ on $[0, \infty) \times \mathbb{R}$
and local weak* Prokhorov compactness of the space-time density measures
$\mathbf{1}_{(0, \infty) \times \mathbb{R}} u_\varepsilon(t, x)\,dt\,dx$ as $\varepsilon \to 0$
(`arXiv:2209.00100`, Section 3, lines 496--515).

## Main declarations

- `exists_subseq_tendsto_uniform_fullHopfCole`: extracts a locally uniformly convergent
  subsequence $\varphi_{\varepsilon_{\varphi(n)}} \to \varphi_{\mathrm{lim}}$ on
  $[0, \infty) \times \mathbb{R}$ via Arzel\`a--Ascoli and Cantor diagonalization, establishing
  the linear-in-$|x|$ lower bound, nonpositivity $\varphi_{\mathrm{lim}} \le 0$, and spatial
  Lipschitz bound.
- `spaceTimeDensityMeasure`: space-time density measure
  $\mathbf{1}_{(0, \infty) \times \mathbb{R}} u(t, x)\,dt\,dx$ on $\mathbb{R} \times \mathbb{R}$.
- `exists_subseq_tendstoLocalWeak_u`: extracts a locally weakly* convergent subsequence of
  `spaceTimeDensityMeasure (u n)` to a boundedly finite Borel measure $\nu$ supported on
  $[0, \infty) \times \mathbb{R}$ via `MeasureTheory.isLocallyTightBounded_iff_seqPrecompact`.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`Convergence as \varepsilon \to 0`, lines 496--515).

## Formalization notes

None.
-/

public section


namespace Papers.arxiv_2209_00100

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal Topology

noncomputable section

/-! ### Arzel\`a--Ascoli sequential compactness on compact metric spaces -/

private lemma exists_subseq_tendsto_continuousMap_of_modulus {K : Type*} [MetricSpace K]
    [CompactSpace K] {M : ℝ} (_hM : 0 ≤ M) {ω : ℝ → ℝ}
    (hω_lim : Tendsto ω (𝓝 0) (𝓝 0))
    (g : ℕ → C(K, ℝ))
    (hg_bd : ∀ n (p : K), |g n p| ≤ M)
    (hg_mod : ∀ n (p q : K), |g n p - g n q| ≤ ω (dist p q)) :
    ∃ (g_lim : C(K, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 g_lim) := by
  let S : Set C(K, ℝ) :=
    {f : C(K, ℝ) | (∀ p, |f p| ≤ M) ∧ ∀ p q, |f p - f q| ≤ ω (dist p q)}
  have hS_eq : Equicontinuous ((↑) : S → K → ℝ) :=
    Metric.equicontinuous_of_continuity_modulus ω hω_lim ((↑) : S → K → ℝ)
      fun p q ⟨_, hf⟩ ↦ hf.2 p q
  have hS_img_eq : ContinuousMap.toFun '' S =
      {h : K → ℝ | (∀ p, |h p| ≤ M) ∧ ∀ p q, |h p - h q| ≤ ω (dist p q)} := by
    ext h
    simp only [mem_image, mem_ofPred_eq, S]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · rintro ⟨hh_bd, hh_mod⟩
      have hh_cont : Continuous h := by
        rw [Metric.continuous_iff]
        intro p ε hε
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhds_nhds.mp hω_lim ε hε
        refine ⟨δ₀, hδ₀_pos, fun q hqp ↦ ?_⟩
        rw [Real.dist_eq]
        have hd_lt : dist (dist q p) 0 < δ₀ := by
          simpa [Real.dist_eq, abs_dist] using hqp
        have hω_lt : |ω (dist q p)| < ε := by
          simpa [Real.dist_eq] using hδ₀ hd_lt
        exact (hh_mod q p).trans_lt ((le_abs_self _).trans_lt hω_lt)
      exact ⟨⟨h, hh_cont⟩, ⟨hh_bd, hh_mod⟩, rfl⟩
  have hS_img_compact : IsCompact (ContinuousMap.toFun '' S) := by
    rw [hS_img_eq]
    have hclosed : IsClosed
        {h : K → ℝ | (∀ p, |h p| ≤ M) ∧ ∀ p q, |h p - h q| ≤ ω (dist p q)} := by
      have h1 : IsClosed (⋂ p : K, {h : K → ℝ | h p ∈ Icc (-M) M}) :=
        isClosed_iInter fun p ↦ isClosed_Icc.preimage (continuous_apply p)
      have h2 : IsClosed
          (⋂ p : K, ⋂ q : K, {h : K → ℝ | |h p - h q| ≤ ω (dist p q)}) :=
        isClosed_iInter fun p ↦ isClosed_iInter fun q ↦
          isClosed_le ((continuous_apply p).sub (continuous_apply q)).abs continuous_const
      have heq : {h : K → ℝ | (∀ p, |h p| ≤ M) ∧ ∀ p q, |h p - h q| ≤ ω (dist p q)} =
          (⋂ p : K, {h : K → ℝ | h p ∈ Icc (-M) M}) ∩
          (⋂ p : K, ⋂ q : K, {h : K → ℝ | |h p - h q| ≤ ω (dist p q)}) := by
        ext h
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Icc, abs_le]
      rw [heq]
      exact h1.inter h2
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (s := fun _ : K ↦ Icc (-M) M) fun _ ↦ isCompact_Icc) hclosed ?_
    intro h hh p _
    exact abs_le.mp (hh.1 p)
  have hS_compact : IsCompact S :=
    ArzelaAscoli.isCompact_of_equicontinuous S hS_img_compact hS_eq
  obtain ⟨g_lim, _, φ, hφ_mono, hφ_lim⟩ :=
    hS_compact.isSeqCompact fun n ↦ (⟨hg_bd n, hg_mod n⟩ : g n ∈ S)
  exact ⟨g_lim, φ, hφ_mono, hφ_lim⟩

private lemma mul_log_one_div_le_one {ε : ℝ} (hε : 0 < ε) :
    ε * Real.log (1 / ε) ≤ 1 := by
  have hlog_le : Real.log (1 / ε) ≤ 1 / ε :=
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr hε)).trans (by linarith)
  calc ε * Real.log (1 / ε) ≤ ε * (1 / ε) := mul_le_mul_of_nonneg_left hlog_le hε.le
    _ = 1 := mul_one_div_cancel hε.ne'

/-! ### Locally uniform Arzel\`a--Ascoli compactness of $\varphi_\varepsilon$ -/

/-- **Locally uniform compactness of Hopf--Cole phases (`arXiv:2209.00100`, Section 3,
lines 498--505)**: for any sequence $\varepsilon_n \in (0, 1]$ with $\varepsilon_n \to 0$ and
smooth Hopf--Cole solutions $(u_n, v_n)$ satisfying `\eqref{assumption2}`--`\eqref{assumption1}`,
there exist a subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ and a continuous function
$\varphi_{\mathrm{lim}}$ on $[0, \infty) \times \mathbb{R}$ such that
$\varphi_{\varepsilon_{\varphi(n)}} \to \varphi_{\mathrm{lim}}$ uniformly on every compact box
$[0, T] \times [-R, R]$, with
$-(\mu + C_0) t - C_0 \sqrt{1 + x^2} - C_0 \le \varphi_{\mathrm{lim}}(t, x) \le 0$ and
$|\varphi_{\mathrm{lim}}(t, x_2) - \varphi_{\mathrm{lim}}(t, x_1)| \le
\sqrt{C_0 + C_0^2 + e^{C_0} + \mu}\,|x_2 - x_1|$. -/
theorem exists_subseq_tendsto_uniform_fullHopfCole {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    {μ C₀ : ℝ} (hμ : 0 < μ) (hC₀ : 0 < C₀)
    {u₀ v₀ : ℕ → ℝ → ℝ} {u v : ℕ → ℝ → ℝ → ℝ}
    (hAssump : ∀ n, IsFullInitAssump (ε n) μ C₀ (u₀ n) (v₀ n))
    (hsol : ∀ n, IsSmoothHopfColeSol (ε n) μ (u₀ n) (v₀ n) (u n) (v n)) :
    ∃ (φ_lim : ℝ → ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContinuousOn (Function.uncurry φ_lim) (Ici 0 ×ˢ univ) ∧
      (∀ T R : ℝ, 0 < T → 0 < R →
        TendstoUniformlyOn
          (fun n ↦ Function.uncurry (fullHopfCole (ε (φ n)) (u (φ n))))
          (Function.uncurry φ_lim) atTop (Icc 0 T ×ˢ Icc (-R) R)) ∧
      (∀ t ≥ 0, ∀ x : ℝ,
        -(μ + C₀) * t - C₀ * Real.sqrt (1 + x ^ 2) - C₀ ≤ φ_lim t x ∧ φ_lim t x ≤ 0) ∧
      (∀ t ≥ 0, ∀ x₁ x₂ : ℝ,
        |φ_lim t x₂ - φ_lim t x₁| ≤
          Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ) * |x₂ - x₁|) := by
  let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
  let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
  let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
  let L_φ : ℝ := Real.sqrt (C₁ + μ)
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  have hL_φ_pos : 0 < L_φ := Real.sqrt_pos.mpr (by dsimp only [L_φ, C₁]; positivity)
  have hbox_k : ∀ k : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (g_k : C((Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)), ℝ))
        (θ : ℕ → ℕ),
        StrictMono θ ∧
        Tendsto (fun n ↦
          (⟨fun p ↦ fullHopfCole (ε (σ (θ n))) (u (σ (θ n))) p.1.1 p.1.2, by
            have hu_pos : ∀ p ∈ Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ
                Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1), u (σ (θ n)) p.1 p.2 ≠ 0 :=
              fun p hp ↦ ((hsol (σ (θ n))).1.1.pos_u (hε (σ (θ n))).1
                (fun z ↦ ((hAssump (σ (θ n))).2.2.2.2.2.1 z).1) p.1 hp.1.1 p.2).ne'
            have hc : ContinuousOn
                (Function.uncurry (fullHopfCole (ε (σ (θ n))) (u (σ (θ n)))))
                (Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
              continuousOn_const.mul
                (((hsol (σ (θ n))).1.1.continuousOn_u.mono
                  (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).log hu_pos)
            exact hc.domRestrict⟩ :
          C((Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)), ℝ)))
          atTop (𝓝 g_k) := by
    intro k σ _
    let T_k : ℝ := (k : ℝ) + 1
    let R_k : ℝ := (k : ℝ) + 1
    have hT_k : 0 < T_k := by positivity
    have hR_k : 0 < R_k := by positivity
    let K_k : Set (ℝ × ℝ) := Icc 0 T_k ×ˢ Icc (-R_k) R_k
    have : CompactSpace K_k := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    let K_mass_hi : ℝ :=
      3 * C₀ + 12 * Real.exp (M₁ + 2 * C₀) + 60 * (C₀ + M₁)
    let M_k : ℝ :=
      (μ + C₀) * T_k + C₀ * Real.sqrt (1 + R_k ^ 2) + C₀ +
      2 + |Real.log (Real.exp 1 * max L_φ 1 * K_mass_hi)|
    have hMk_nn : 0 ≤ M_k := by dsimp only [M_k]; positivity
    let ω_k : ℝ → ℝ := fun r ↦ L_φ * r + (C₁ + μ) * r + 3 * L_φ * Real.sqrt r
    have hω_lim : Tendsto ω_k (𝓝 0) (𝓝 0) := by
      have hc : Continuous ω_k :=
        ((continuous_const.mul continuous_id).add (continuous_const.mul continuous_id)).add
          (continuous_const.mul Real.continuous_sqrt)
      have h0 : ω_k 0 = 0 := by simp [ω_k]
      have htend : Tendsto ω_k (𝓝 0) (𝓝 (ω_k 0)) := hc.continuousAt.tendsto
      rwa [h0] at htend
    let seq_k : ℕ → C(K_k, ℝ) := fun n ↦
      ⟨fun p ↦ fullHopfCole (ε (σ n)) (u (σ n)) p.1.1 p.1.2, by
        have hu_pos : ∀ p ∈ K_k, u (σ n) p.1 p.2 ≠ 0 :=
          fun p hp ↦ ((hsol (σ n)).1.1.pos_u (hε (σ n)).1
            (fun z ↦ ((hAssump (σ n)).2.2.2.2.2.1 z).1) p.1 hp.1.1 p.2).ne'
        have hc : ContinuousOn (Function.uncurry (fullHopfCole (ε (σ n)) (u (σ n)))) K_k :=
          continuousOn_const.mul
            (((hsol (σ n)).1.1.continuousOn_u.mono
              (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).log hu_pos)
        exact hc.domRestrict⟩
    have hseq_bd : ∀ n (p : K_k), |seq_k n p| ≤ M_k := fun n ⟨⟨t, x⟩, ht, hx⟩ ↦ by
      change |fullHopfCole (ε (σ n)) (u (σ n)) t x| ≤ M_k
      have hlo := (hsol (σ n)).fullHopfCole_lower_bound (hAssump (σ n)) ht.1 x
      have hhi := (hsol (σ n)).fullHopfCole_upper_bound (hε (σ n)).2 (hAssump (σ n)) ht.1 x
      have hε_le1 : ε (σ n) ≤ 1 := (hε (σ n)).2
      have hlo' : -((μ + C₀) * T_k + C₀ * Real.sqrt (1 + R_k ^ 2) + C₀) ≤
          fullHopfCole (ε (σ n)) (u (σ n)) t x := by
        have h1 : (μ + ε (σ n) * C₀) * t ≤ (μ + C₀) * T_k :=
          mul_le_mul (by nlinarith) ht.2 ht.1 (by positivity)
        have h2 : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + R_k ^ 2) := by
          apply Real.sqrt_le_sqrt
          have habs_x : |x| ≤ R_k := abs_le.mpr ⟨hx.1, hx.2⟩
          have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
          nlinarith [abs_nonneg x]
        nlinarith
      have hhi' : fullHopfCole (ε (σ n)) (u (σ n)) t x ≤
          2 + |Real.log (Real.exp 1 * max L_φ 1 * K_mass_hi)| := by
        have hm1 : 2 * (ε (σ n) * Real.log (1 / ε (σ n))) ≤ 2 := by
          linarith [mul_log_one_div_le_one (hε (σ n)).1]
        have h1 : ε (σ n) * Real.log (Real.exp 1 * max L_φ 1 * K_mass_hi) ≤
            ε (σ n) * |Real.log (Real.exp 1 * max L_φ 1 * K_mass_hi)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hε (σ n)).1.le
        have h2 : ε (σ n) * |Real.log (Real.exp 1 * max L_φ 1 * K_mass_hi)| ≤
            1 * |Real.log (Real.exp 1 * max L_φ 1 * K_mass_hi)| :=
          mul_le_mul_of_nonneg_right (hε (σ n)).2 (abs_nonneg _)
        dsimp only at hhi
        linarith [hhi, hm1, h1, h2]
      rw [abs_le]
      simp only [M_k]
      have habs_nn : 0 ≤ |Real.log (Real.exp 1 * max L_φ 1 * K_mass_hi)| := abs_nonneg _
      have hpos_m : 0 ≤ (μ + C₀) * T_k + C₀ * Real.sqrt (1 + R_k ^ 2) + C₀ := by positivity
      exact ⟨by linarith, by linarith⟩
    have hseq_mod : ∀ n (p q : K_k), |seq_k n p - seq_k n q| ≤ ω_k (dist p q) :=
      fun n ⟨⟨t₂, x₂⟩, ht₂, hx₂⟩ ⟨⟨t₁, x₁⟩, ht₁, hx₁⟩ ↦ by
        change |fullHopfCole (ε (σ n)) (u (σ n)) t₂ x₂ -
          fullHopfCole (ε (σ n)) (u (σ n)) t₁ x₁| ≤
          ω_k (dist (⟨(t₂, x₂), ⟨ht₂, hx₂⟩⟩ : K_k) ⟨(t₁, x₁), ⟨ht₁, hx₁⟩⟩)
        have hmod := (hsol (σ n)).fullHopfCole_modulus_le (hε (σ n)).2 (hAssump (σ n))
          hT_k ht₁ ht₂ x₁ x₂
        have ht_dist : |t₂ - t₁| ≤ dist (⟨(t₂, x₂), ⟨ht₂, hx₂⟩⟩ : K_k) ⟨(t₁, x₁), ⟨ht₁, hx₁⟩⟩ :=
          (Real.dist_eq t₂ t₁).symm.trans_le (le_max_left _ _)
        have hx_dist : |x₂ - x₁| ≤ dist (⟨(t₂, x₂), ⟨ht₂, hx₂⟩⟩ : K_k) ⟨(t₁, x₁), ⟨ht₁, hx₁⟩⟩ :=
          (Real.dist_eq x₂ x₁).symm.trans_le (le_max_right _ _)
        simp only [ω_k, L_φ, C₁] at hmod ⊢
        have hsqrt : Real.sqrt |t₂ - t₁| ≤
            Real.sqrt (dist (⟨(t₂, x₂), ⟨ht₂, hx₂⟩⟩ : K_k) ⟨(t₁, x₁), ⟨ht₁, hx₁⟩⟩) :=
          Real.sqrt_le_sqrt ht_dist
        have hd_nn : 0 ≤ dist (⟨(t₂, x₂), ⟨ht₂, hx₂⟩⟩ : K_k) ⟨(t₁, x₁), ⟨ht₁, hx₁⟩⟩ :=
          dist_nonneg
        have hc_nn : 0 ≤ C₀ + C₀ ^ 2 + Real.exp C₀ + μ := by positivity
        nlinarith [Real.sqrt_nonneg (C₀ + C₀ ^ 2 + Real.exp C₀ + μ)]
    exact exists_subseq_tendsto_continuousMap_of_modulus hMk_nn hω_lim seq_k hseq_bd hseq_mod
  -- Cantor diagonalization over boxes K_k using Classical.choose
  let chooseLim : ∀ k : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      C((Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)), ℝ) :=
    fun k σ hσ ↦ Classical.choose (hbox_k k σ hσ)
  let chooseSub : ∀ k : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ → (ℕ → ℕ) :=
    fun k σ hσ ↦ Classical.choose (Classical.choose_spec (hbox_k k σ hσ))
  have hchoose_spec : ∀ k : ℕ, ∀ σ : ℕ → ℕ, ∀ hσ : StrictMono σ,
      StrictMono (chooseSub k σ hσ) ∧
      Tendsto (fun n ↦
        (⟨fun p ↦ fullHopfCole (ε (σ (chooseSub k σ hσ n))) (u (σ (chooseSub k σ hσ n)))
            p.1.1 p.1.2, by
          have hu_pos : ∀ p ∈ Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ
              Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1),
              u (σ (chooseSub k σ hσ n)) p.1 p.2 ≠ 0 :=
            fun p hp ↦ ((hsol (σ (chooseSub k σ hσ n))).1.1.pos_u (hε (σ (chooseSub k σ hσ n))).1
              (fun z ↦ ((hAssump (σ (chooseSub k σ hσ n))).2.2.2.2.2.1 z).1)
              p.1 hp.1.1 p.2).ne'
          have hc : ContinuousOn
              (Function.uncurry (fullHopfCole (ε (σ (chooseSub k σ hσ n)))
                (u (σ (chooseSub k σ hσ n)))))
              (Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
            continuousOn_const.mul
              (((hsol (σ (chooseSub k σ hσ n))).1.1.continuousOn_u.mono
                (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).log hu_pos)
          exact hc.domRestrict⟩ :
        C((Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)), ℝ)))
        atTop (𝓝 (chooseLim k σ hσ)) :=
    fun k σ hσ ↦ Classical.choose_spec (Classical.choose_spec (hbox_k k σ hσ))
  let step : ∀ k : ℕ, { σ : ℕ → ℕ // StrictMono σ } :=
    Nat.rec
      ⟨chooseSub 0 id strictMono_id, (hchoose_spec 0 id strictMono_id).1⟩
      (fun k prev ↦
        ⟨prev.1 ∘ chooseSub (k + 1) prev.1 prev.2,
          prev.2.comp (hchoose_spec (k + 1) prev.1 prev.2).1⟩)
  let limK : ∀ k : ℕ,
      C((Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)), ℝ) :=
    Nat.rec
      (chooseLim 0 id strictMono_id)
      (fun k _ ↦ chooseLim (k + 1) (step k).1 (step k).2)
  have hlimK_tendsto : ∀ k : ℕ,
      Tendsto (fun n ↦
        (⟨fun p ↦ fullHopfCole (ε ((step k).1 n)) (u ((step k).1 n)) p.1.1 p.1.2, by
          have hu_pos : ∀ p ∈ Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ
              Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1), u ((step k).1 n) p.1 p.2 ≠ 0 :=
            fun p hp ↦ ((hsol ((step k).1 n)).1.1.pos_u (hε ((step k).1 n)).1
              (fun z ↦ ((hAssump ((step k).1 n)).2.2.2.2.2.1 z).1) p.1 hp.1.1 p.2).ne'
          have hc : ContinuousOn
              (Function.uncurry (fullHopfCole (ε ((step k).1 n)) (u ((step k).1 n))))
              (Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
            continuousOn_const.mul
              (((hsol ((step k).1 n)).1.1.continuousOn_u.mono
                (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).log hu_pos)
          exact hc.domRestrict⟩ :
        C((Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)), ℝ)))
        atTop (𝓝 (limK k))
    | 0 => (hchoose_spec 0 id strictMono_id).2
    | k + 1 => (hchoose_spec (k + 1) (step k).1 (step k).2).2
  have hsub_of_le : ∀ j k : ℕ, j ≤ k → ∃ α : ℕ → ℕ, StrictMono α ∧
      (step k).1 = (step j).1 ∘ α := by
    intro j k hjk
    induction hjk with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨α, hα_mono, hα_eq⟩ := ih
      refine ⟨α ∘ chooseSub (m + 1) (step m).1 (step m).2,
        hα_mono.comp (hchoose_spec (m + 1) (step m).1 (step m).2).1, ?_⟩
      ext n
      change (step m).1 (chooseSub (m + 1) (step m).1 (step m).2 n) =
        (step j).1 (α (chooseSub (m + 1) (step m).1 (step m).2 n))
      exact congrFun hα_eq _
  let φ : ℕ → ℕ := fun n ↦ (step n).1 n
  have hφ_mono : StrictMono φ := by
    intro a b hab
    obtain ⟨α, hα_mono, hα_eq⟩ := hsub_of_le a b hab.le
    have hα_ge : b ≤ α b := hα_mono.id_le b
    calc (step a).1 a < (step a).1 (α b) := (step a).2 (hab.trans_le hα_ge)
      _ = (step b).1 b := by rw [hα_eq, Function.comp_apply]
  have hφ_sub_k : ∀ k : ℕ, ∃ β : ℕ → ℕ, StrictMono β ∧
      ∀ n, φ (n + k) = (step k).1 (β n) := by
    intro k
    have hchoose : ∀ n : ℕ, ∃ m : ℕ, (step (n + k)).1 (n + k) = (step k).1 m := fun n ↦ by
      obtain ⟨α, _, hα_eq⟩ := hsub_of_le k (n + k) (Nat.le_add_left k n)
      exact ⟨α (n + k), by rw [hα_eq, Function.comp_apply]⟩
    choose β hβ_eq using hchoose
    refine ⟨β, fun a b hab ↦ ?_, hβ_eq⟩
    have hlt : (step k).1 (β a) < (step k).1 (β b) := by
      rw [← hβ_eq a, ← hβ_eq b]
      exact hφ_mono (Nat.add_lt_add_right hab k)
    exact (step k).2.lt_iff_lt.mp hlt
  have hbox_conv_k : ∀ (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ((k : ℝ) + 1))
      (x : ℝ) (hx : x ∈ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)),
      Tendsto (fun n ↦ fullHopfCole (ε (φ n)) (u (φ n)) t x) atTop
        (𝓝 (limK k ⟨(t, x), ⟨ht, hx⟩⟩)) := by
    intro k t ht x hx
    obtain ⟨β, hβ_mono, hβ_eq⟩ := hφ_sub_k k
    rw [← tendsto_add_atTop_iff_nat k]
    have hc_eval : Continuous
        (fun f : C((Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)), ℝ) ↦
          f ⟨(t, x), ⟨ht, hx⟩⟩) :=
      continuous_eval_const
        (⟨(t, x), ⟨ht, hx⟩⟩ : (Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)))
    have heval := hc_eval.continuousAt.tendsto.comp
      ((hlimK_tendsto k).comp hβ_mono.tendsto_atTop)
    refine heval.congr fun n ↦ ?_
    change fullHopfCole (ε ((step k).1 (β n))) (u ((step k).1 (β n))) t x =
      fullHopfCole (ε (φ (n + k))) (u (φ (n + k))) t x
    rw [hβ_eq n]
  let idxOf : ℝ → ℝ → ℕ := fun t x ↦ Nat.ceil (max |t| |x|)
  have hmem_idx : ∀ t ≥ 0, ∀ x : ℝ,
      t ∈ Icc (0 : ℝ) ((idxOf t x : ℝ) + 1) ∧
      x ∈ Icc (-((idxOf t x : ℝ) + 1)) ((idxOf t x : ℝ) + 1) := fun t ht x ↦ by
    have hceil : max |t| |x| ≤ (idxOf t x : ℝ) := Nat.le_ceil _
    have ht_le : t ≤ (idxOf t x : ℝ) + 1 := by
      linarith [le_abs_self t, le_max_left |t| |x|]
    have hx_abs : |x| ≤ (idxOf t x : ℝ) + 1 := by
      linarith [le_max_right |t| |x|]
    exact ⟨⟨ht, ht_le⟩, abs_le.mp hx_abs⟩
  let φ_lim : ℝ → ℝ → ℝ := fun t x ↦
    if ht : 0 ≤ t then limK (idxOf t x) ⟨(t, x), hmem_idx t ht x⟩ else 0
  have hpt_lim : ∀ t ≥ 0, ∀ x : ℝ,
      Tendsto (fun n ↦ fullHopfCole (ε (φ n)) (u (φ n)) t x) atTop (𝓝 (φ_lim t x)) := by
    intro t ht x
    have hm := hmem_idx t ht x
    have h1 := hbox_conv_k (idxOf t x) t hm.1 x hm.2
    have hφ_eq : φ_lim t x = limK (idxOf t x) ⟨(t, x), hm⟩ := by
      dsimp only [φ_lim]; split_ifs with h0
      · rfl
      · exact False.elim (h0 ht)
    rwa [hφ_eq]
  have hagree_k : ∀ (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ((k : ℝ) + 1))
      (x : ℝ) (hx : x ∈ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)),
      φ_lim t x = limK k ⟨(t, x), ⟨ht, hx⟩⟩ := fun k t ht x hx ↦
    tendsto_nhds_unique (hpt_lim t ht.1 x) (hbox_conv_k k t ht x hx)
  have hunif : ∀ T R : ℝ, 0 < T → 0 < R →
      TendstoUniformlyOn
        (fun n ↦ Function.uncurry (fullHopfCole (ε (φ n)) (u (φ n))))
        (Function.uncurry φ_lim) atTop (Icc 0 T ×ˢ Icc (-R) R) := by
    intro T R hT hR
    let k : ℕ := Nat.ceil (max T R)
    have : CompactSpace (Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
      isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    have hkT : T ≤ (k : ℝ) + 1 := by
      linarith [Nat.le_ceil (max T R), le_max_left T R]
    have hkR : R ≤ (k : ℝ) + 1 := by
      linarith [Nat.le_ceil (max T R), le_max_right T R]
    obtain ⟨β, hβ_mono, hβ_eq⟩ := hφ_sub_k k
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hdist_lim :=
      Metric.tendsto_atTop.mp ((hlimK_tendsto k).comp hβ_mono.tendsto_atTop) η hη
    obtain ⟨N₀, hN₀⟩ := hdist_lim
    filter_upwards [eventually_ge_atTop (N₀ + k)] with m hm p hp
    have hp_k : p ∈ Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) :=
      ⟨⟨hp.1.1, hp.1.2.trans hkT⟩, ⟨by linarith [hp.2.1], hp.2.2.trans hkR⟩⟩
    have hm_sub : m - k + k = m := Nat.sub_add_cancel (by omega)
    have hdn := hN₀ (m - k) (by omega)
    rw [ContinuousMap.dist_lt_iff hη] at hdn
    have hpt : dist (fullHopfCole (ε ((step k).1 (β (m - k)))) (u ((step k).1 (β (m - k)))) p.1 p.2)
        (limK k ⟨p, hp_k⟩) < η := hdn ⟨p, hp_k⟩
    rw [← hβ_eq (m - k), hm_sub, ← hagree_k k p.1 hp_k.1 p.2 hp_k.2, dist_comm] at hpt
    exact hpt
  have hcont : ContinuousOn (Function.uncurry φ_lim) (Ici 0 ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    let k : ℕ := Nat.ceil (max (t + 1) (|x| + 1))
    have htk : t + 1 ≤ (k : ℝ) + 1 := by
      linarith [Nat.le_ceil (max (t + 1) (|x| + 1)), le_max_left (t + 1) (|x| + 1)]
    have hxk : |x| + 1 ≤ (k : ℝ) + 1 := by
      linarith [Nat.le_ceil (max (t + 1) (|x| + 1)), le_max_right (t + 1) (|x| + 1)]
    have hunif_k := hunif ((k : ℝ) + 1) ((k : ℝ) + 1) (by positivity) (by positivity)
    have hcont_k : ContinuousOn (Function.uncurry φ_lim)
        (Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
      hunif_k.continuousOn ((Eventually.of_forall fun n ↦ by
        have hu_pos : ∀ p ∈ Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ
            Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1), u (φ n) p.1 p.2 ≠ 0 :=
          fun p hp ↦ ((hsol (φ n)).1.1.pos_u (hε (φ n)).1
            (fun z ↦ ((hAssump (φ n)).2.2.2.2.2.1 z).1) p.1 hp.1.1 p.2).ne'
        exact continuousOn_const.mul
          (((hsol (φ n)).1.1.continuousOn_u.mono
            (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).log hu_pos)).frequently)
    have hnhds : Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) ∈
        𝓝[(Ici 0 ×ˢ univ)] (t, x) := by
      rw [nhdsWithin_prod_eq]
      refine Filter.prod_mem_prod ?_ ?_
      · rw [mem_nhdsWithin]
        refine ⟨Iio ((k : ℝ) + 1), isOpen_Iio, show t < (k : ℝ) + 1 by linarith,
          fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
      · rw [nhdsWithin_univ]
        refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith [neg_abs_le x])
          (by linarith [le_abs_self x])) fun y hy ↦ ⟨hy.1.le, hy.2.le⟩
    have hmem_pt : (t, x) ∈ Icc (0 : ℝ) ((k : ℝ) + 1) ×ˢ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) :=
      ⟨⟨ht, by linarith [htk]⟩, abs_le.mp (by linarith [hxk])⟩
    exact (hcont_k.continuousWithinAt hmem_pt).mono_of_mem_nhdsWithin hnhds
  have hbounds : ∀ t ≥ 0, ∀ x : ℝ,
      -(μ + C₀) * t - C₀ * Real.sqrt (1 + x ^ 2) - C₀ ≤ φ_lim t x ∧ φ_lim t x ≤ 0 := by
    intro t ht x
    refine ⟨?_, ?_⟩
    · have hlim_lo : Tendsto
          (fun n ↦ -(μ + ε (φ n) * C₀) * t - C₀ * Real.sqrt (1 + x ^ 2) - C₀)
          atTop (𝓝 (-μ * t - C₀ * Real.sqrt (1 + x ^ 2) - C₀)) := by
        have hε_sub := hε0.comp hφ_mono.tendsto_atTop
        have hmul : Tendsto (fun n ↦ ε (φ n) * C₀) atTop (𝓝 0) := by
          simpa using hε_sub.mul_const C₀
        have h1 : Tendsto (fun n ↦ -(μ + ε (φ n) * C₀) * t - C₀ * Real.sqrt (1 + x ^ 2) - C₀)
            atTop (𝓝 (-(μ + 0) * t - C₀ * Real.sqrt (1 + x ^ 2) - C₀)) := by
          refine (((tendsto_const_nhds.add hmul).neg.mul_const t).sub
            tendsto_const_nhds).sub tendsto_const_nhds
        convert h1 using 2
        ring
      have hle_mu := le_of_tendsto_of_tendsto hlim_lo (hpt_lim t ht x)
        (Eventually.of_forall fun n ↦
          (hsol (φ n)).fullHopfCole_lower_bound (hAssump (φ n)) ht x)
      nlinarith
    · let C_hi : ℝ := Real.log
        (Real.exp 1 * max L_φ 1 * (3 * C₀ + 12 * Real.exp (M₁ + 2 * C₀) + 60 * (C₀ + M₁)))
      have hε_sub := hε0.comp hφ_mono.tendsto_atTop
      have hlim_hi : Tendsto (fun n ↦ 2 * ε (φ n) * Real.log (1 / ε (φ n)) + ε (φ n) * C_hi)
          atTop (𝓝 0) := by
        have hlog_eq : ∀ n, 2 * ε (φ n) * Real.log (1 / ε (φ n)) =
            4 * (ε (φ n) * Real.log (1 / Real.sqrt (ε (φ n)))) := by
          intro n
          have hpos : 0 < ε (φ n) := (hε (φ n)).1
          have hinv : 1 / ε (φ n) = (1 / Real.sqrt (ε (φ n))) ^ 2 := by
            rw [one_div_pow, Real.sq_sqrt hpos.le]
          rw [hinv, Real.log_pow]
          ring
        have hsqrt_lim : Tendsto (fun n ↦ 4 * Real.sqrt (ε (φ n))) atTop (𝓝 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hε_sub).const_mul 4
        have hterm1_lim : Tendsto (fun n ↦ 2 * ε (φ n) * Real.log (1 / ε (φ n))) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_lim
            (fun n ↦ mul_nonneg (mul_nonneg (by norm_num) (hε (φ n)).1.le)
              (Real.log_nonneg ((one_le_div (hε (φ n)).1).mpr (hε (φ n)).2)))
            (fun n ↦ ?_)
          rw [hlog_eq n]
          have hpos : 0 < ε (φ n) := (hε (φ n)).1
          have hlog_le : Real.log (1 / Real.sqrt (ε (φ n))) ≤ 1 / Real.sqrt (ε (φ n)) :=
            (Real.log_le_sub_one_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hpos))).trans
              (by linarith)
          have hmul_sq : ε (φ n) * (1 / Real.sqrt (ε (φ n))) = Real.sqrt (ε (φ n)) := by
            rw [mul_one_div, Real.div_sqrt]
          calc 4 * (ε (φ n) * Real.log (1 / Real.sqrt (ε (φ n))))
              ≤ 4 * (ε (φ n) * (1 / Real.sqrt (ε (φ n)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hpos.le) (by norm_num)
            _ = 4 * Real.sqrt (ε (φ n)) := by rw [hmul_sq]
        simpa using hterm1_lim.add (hε_sub.mul_const C_hi)
      exact le_of_tendsto_of_tendsto (hpt_lim t ht x) hlim_hi
        (Eventually.of_forall fun n ↦
          (hsol (φ n)).fullHopfCole_upper_bound (hε (φ n)).2 (hAssump (φ n)) ht x)
  have hlip : ∀ t ≥ 0, ∀ x₁ x₂ : ℝ,
      |φ_lim t x₂ - φ_lim t x₁| ≤
        Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ) * |x₂ - x₁| := by
    intro t ht x₁ x₂
    have hdiff_lim : Tendsto
        (fun n ↦ |fullHopfCole (ε (φ n)) (u (φ n)) t x₂ - fullHopfCole (ε (φ n)) (u (φ n)) t x₁|)
        atTop (𝓝 |φ_lim t x₂ - φ_lim t x₁|) :=
      ((hpt_lim t ht x₂).sub (hpt_lim t ht x₁)).abs
    refine le_of_tendsto hdiff_lim (Eventually.of_forall fun n ↦ ?_)
    have hcd := (hsol (φ n)).1.contDiff_fullHopfCole_x (hε (φ n)).1
      (fun z ↦ ((hAssump (φ n)).2.2.2.2.2.1 z).1) ht
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hcd.differentiable (by norm_num)).differentiableAt)
      (fun z _ ↦ by
        rw [Real.norm_eq_abs]
        exact (hsol (φ n)).fullHopfCole_abs_deriv_x_le (hAssump (φ n)) ht z)
      (convex_segment x₁ x₂) (left_mem_segment ℝ x₁ x₂) (right_mem_segment ℝ x₁ x₂)
    simpa [Real.norm_eq_abs, dist_eq_norm] using hmvt
  exact ⟨φ_lim, φ, hφ_mono, hcont, hunif, hbounds, hlip⟩

/-! ### Local weak* Prokhorov compactness of the space-time density $u_\varepsilon$ -/

/-- Space-time density measure $\nu_u = \mathbf{1}_{(0, \infty) \times \mathbb{R}}\,u(t, x)\,dt\,dx$
on $\mathbb{R} \times \mathbb{R}$. -/
@[expose]
def spaceTimeDensityMeasure (u : ℝ → ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).withDensity
    (fun p ↦ ENNReal.ofReal (u p.1 p.2))

/-- Definitional unfolding of `Papers.arxiv_2209_00100.spaceTimeDensityMeasure`. -/
lemma spaceTimeDensityMeasure_def (u : ℝ → ℝ → ℝ) :
    spaceTimeDensityMeasure u =
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).withDensity
        (fun p ↦ ENNReal.ofReal (u p.1 p.2)) :=
  rfl

/-- **Local weak* Prokhorov compactness of the population density (`arXiv:2209.00100`,
Section 3, lines 512--515)**: by `\eqref{est:utimeint}`, the space-time density measures
$\nu_n = \mathbf{1}_{(0, \infty) \times \mathbb{R}} u_n(t, x)\,dt\,dx$ are uniformly bounded on
bounded subsets of $\mathbb{R} \times \mathbb{R}$, hence admit a subsequence converging in
`MeasureTheory.TendstoLocalWeak` to a boundedly finite Borel measure $\nu$ supported on
$[0, \infty) \times \mathbb{R}$. -/
theorem exists_subseq_tendstoLocalWeak_u {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1)
    {μ C₀ : ℝ} (_hμ : 0 < μ) (hC₀ : 0 < C₀)
    {u₀ v₀ : ℕ → ℝ → ℝ} {u v : ℕ → ℝ → ℝ → ℝ}
    (hAssump : ∀ n, IsFullInitAssump (ε n) μ C₀ (u₀ n) (v₀ n))
    (hsol : ∀ n, IsClassicalFullSol (ε n) μ (u₀ n) (v₀ n) (u n) (v n)) :
    ∃ (ν : Measure (ℝ × ℝ)) (θ : ℕ → ℕ),
      StrictMono θ ∧
      IsBoundedlyFinite ν ∧
      ν {p : ℝ × ℝ | p.1 < 0} = 0 ∧
      TendstoLocalWeak (fun n ↦ spaceTimeDensityMeasure (u (θ n))) ν := by
  let ν_seq : ℕ → Measure (ℝ × ℝ) := fun n ↦ spaceTimeDensityMeasure (u n)
  have hunif_bd : ∀ S : Set (ℝ × ℝ), IsBounded S → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ν_seq n S ≤ ENNReal.ofReal M := by
    intro S hS
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_subset_closedBall ((0 : ℝ), (0 : ℝ)) |>.mp hS
    let R : ℝ := max R₀ 1
    have hR : 0 < R := by dsimp only [R]; positivity
    let B_box : Set (ℝ × ℝ) := Ioc 0 R ×ˢ Ioc (-R) R
    have hB_meas : MeasurableSet B_box := measurableSet_Ioc.prod measurableSet_Ioc
    let M₁ : ℝ := max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)
    let B_bound : ℝ := 2 * (R + 1) * (C₀ + M₁)
    have hB_nn : 0 ≤ B_bound := by
      have : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
      dsimp only [B_bound]; positivity
    refine ⟨B_bound, hB_nn, fun n ↦ ?_⟩
    have hS_sub_open : S ⊆ Metric.ball ((0 : ℝ), (0 : ℝ)) (R + 1) :=
      (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))).trans
        (Metric.closedBall_subset_ball (by linarith))
    refine (measure_mono hS_sub_open).trans ?_
    let R₁ : ℝ := R + 1
    let B_box₁ : Set (ℝ × ℝ) := Ioc 0 R₁ ×ˢ Ioc (-R₁) R₁
    have hB₁_meas : MeasurableSet B_box₁ := measurableSet_Ioc.prod measurableSet_Ioc
    have hball₁_sub :
        Metric.ball ((0 : ℝ), (0 : ℝ)) R₁ ∩ (Ioi 0 ×ˢ univ) ⊆ B_box₁ := by
      rintro ⟨t, x⟩ ⟨hpB, ht_pos, _⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        max_lt_iff] at hpB
      exact ⟨⟨ht_pos, (le_abs_self t).trans hpB.1.le⟩,
        (abs_lt.mp hpB.2).1, (abs_lt.mp hpB.2).2.le⟩
    dsimp only [ν_seq, spaceTimeDensityMeasure]
    rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
    have hsub_meas :
        (∫⁻ p in Metric.ball ((0 : ℝ), (0 : ℝ)) R₁,
          ENNReal.ofReal (u n p.1 p.2) ∂volume.restrict (Ioi 0 ×ˢ univ)) ≤
        ∫⁻ p in B_box₁, ENNReal.ofReal (u n p.1 p.2) ∂volume := by
      rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
      exact lintegral_mono_set hball₁_sub
    have hint_box : IntegrableOn (fun p : ℝ × ℝ ↦ u n p.1 p.2) B_box₁ volume := by
      have hc : ContinuousOn (Function.uncurry (u n)) (Icc 0 R₁ ×ˢ Icc (-R₁) R₁) :=
        (hsol n).1.continuousOn_u.mono (Set.prod_mono Icc_subset_Ici_self (subset_univ _))
      exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hu_nn : ∀ p ∈ B_box₁, 0 ≤ u n p.1 p.2 := fun p hp ↦
      (hsol n).1.nonneg_u (hε n).1 (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1.le) p.1 hp.1.1.le p.2
    rw [← ofReal_integral_eq_lintegral_ofReal hint_box (ae_restrict_of_forall_mem hB₁_meas hu_nn)]
      at hsub_meas
    refine hsub_meas.trans (ENNReal.ofReal_le_ofReal ?_)
    have hfub : (∫ p in B_box₁, u n p.1 p.2) =
        ∫ x in (-R₁)..R₁, ∫ t in (0 : ℝ)..R₁, u n t x := by
      dsimp only [B_box₁]
      rw [Measure.volume_eq_prod, setIntegral_prod _ hint_box, MeasureTheory.integral_integral_swap
        (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]),
        intervalIntegral.integral_of_le (by dsimp only [R₁]; linarith : -R₁ ≤ R₁)]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦
        (intervalIntegral.integral_of_le (by dsimp only [R₁]; positivity : 0 ≤ R₁)).symm
    rw [hfub]
    have hslice : ∀ x ∈ Icc (-R₁) R₁, (∫ t in (0 : ℝ)..R₁, u n t x) ≤ C₀ + M₁ := fun x _ ↦
      (hsol n).integral_u_time_le (hε n).2 (hAssump n) (T := R₁)
        (by dsimp only [R₁]; positivity) x
    have hconst := intervalIntegral.integral_mono_on (μ := volume)
      (by dsimp only [R₁]; linarith : -R₁ ≤ R₁)
      (by
        have h_int2 : IntegrableOn (Function.uncurry (u n)) (Ioc 0 R₁ ×ˢ Ioc (-R₁) R₁) volume :=
          ((hsol n).1.continuousOn_u.mono
            (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc) |>.mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int2
        have h_on : IntegrableOn (fun x ↦ ∫ t in Ioc 0 R₁, u n t x) (Ioc (-R₁) R₁) volume :=
          h_int2.integral_prod_right
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by dsimp only [R₁]; linarith : -R₁ ≤ R₁)]
        exact h_on.congr_fun (fun x _ ↦ by
          rw [intervalIntegral.integral_of_le
            (by dsimp only [R₁]; positivity : 0 ≤ R₁)]) measurableSet_Ioc)
      intervalIntegrable_const hslice
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    dsimp only [B_bound, R₁]
    nlinarith
  have hS_bf : ∀ μ ∈ range ν_seq, IsBoundedlyFinite μ := by
    rintro _ ⟨n, rfl⟩ S hS
    obtain ⟨M, _, hM⟩ := hunif_bd S hS
    exact (hM n).trans_lt ENNReal.ofReal_lt_top
  have htight : IsLocallyTightBounded ((0 : ℝ), (0 : ℝ)) (range ν_seq) := by
    refine ⟨fun r _ ↦ ?_, fun r _ η _ ↦ ?_⟩
    · obtain ⟨M, hM0, hM⟩ := hunif_bd (Metric.closedBall ((0 : ℝ), (0 : ℝ)) r) isBounded_closedBall
      refine ⟨⟨M, hM0⟩, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (hM n).trans_eq (ENNReal.ofReal_eq_coe_nnreal hM0)
    · refine ⟨Metric.closedBall ((0 : ℝ), (0 : ℝ)) r,
        ProperSpace.isCompact_closedBall ((0 : ℝ), (0 : ℝ)) r, ?_⟩
      rintro _ ⟨n, rfl⟩
      simp
  obtain ⟨ν, θ, hν_bf, hθ_mono, hθ_lim⟩ :=
    (isLocallyTightBounded_iff_seqPrecompact ((0 : ℝ), (0 : ℝ)) hS_bf).mp htight
      ν_seq fun n ↦ ⟨n, rfl⟩
  have hν_supp : ν {p : ℝ × ℝ | p.1 < 0} = 0 := by
    have hunion : {p : ℝ × ℝ | p.1 < 0} =
        ⋃ k : ℕ, Metric.ball ((-((k : ℝ) + 1), (0 : ℝ))) ((k : ℝ) + 1) := by
      ext ⟨t, x⟩
      simp only [mem_ofPred_eq, mem_iUnion, Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
        sub_neg_eq_add, sub_zero, max_lt_iff]
      refine ⟨fun ht ↦ ?_, fun ⟨k, hk1, _⟩ ↦ by linarith [(abs_lt.mp hk1).2]⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (max (-t) |x|)
      refine ⟨k, ?_, ?_⟩
      · have hk1 : -t < (k : ℝ) := (le_max_left _ _).trans_lt hk
        rw [abs_lt]
        exact ⟨by linarith, by linarith⟩
      · exact ((le_max_right _ _).trans_lt hk).trans (by linarith)
    rw [hunion, measure_iUnion_null_iff]
    intro k
    have hball_zero : ∀ n,
        ν_seq (θ n) (Metric.ball ((-((k : ℝ) + 1), (0 : ℝ))) ((k : ℝ) + 1)) = 0 :=
      fun n ↦ by
        dsimp only [ν_seq, spaceTimeDensityMeasure]
        rw [withDensity_apply _ Metric.isOpen_ball.measurableSet,
          Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
        have hemp :
            Metric.ball ((-((k : ℝ) + 1), (0 : ℝ))) ((k : ℝ) + 1) ∩ (Ioi 0 ×ˢ univ) = ∅ := by
          ext ⟨t, x⟩
          simp only [mem_inter_iff, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_neg_eq_add,
            sub_zero, max_lt_iff, mem_prod, mem_Ioi, mem_univ, and_true, mem_empty_iff_false,
            iff_false, not_and]
          rintro ⟨hk1, _⟩ ht_pos
          linarith [(abs_lt.mp hk1).2]
        rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
    have hliminf := hθ_lim.measure_ball_le_liminf (fun n ↦ hS_bf _ ⟨θ n, rfl⟩) hν_bf
      (tendsto_const_nhds (x := (-((k : ℝ) + 1), (0 : ℝ))))
      (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    have h0 : Filter.liminf
        (fun n ↦ ν_seq (θ n) (Metric.ball ((-((k : ℝ) + 1), (0 : ℝ))) ((k : ℝ) + 1)))
        atTop = 0 := by
      simp only [hball_zero]
      exact (tendsto_const_nhds (x := (0 : ℝ≥0∞))).liminf_eq
    dsimp only [Function.comp_apply] at hliminf
    rw [h0] at hliminf
    exact le_antisymm hliminf zero_le
  exact ⟨ν, θ, hθ_mono, hν_bf, hν_supp, hθ_lim⟩

end

end Papers.arxiv_2209_00100
